import Assembly
import PadNet

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Layer

noncomputable def scaleOutput {m n : ℕ} (c : ℝ) (L : Layer m n) : Layer m n where
  W := c • L.W
  b := c • L.b

@[simp] lemma apply_scaleOutput {m n : ℕ} (c : ℝ) (L : Layer m n) (x : Fin n → ℝ) :
    (scaleOutput c L).apply x = c • L.apply x := by
  ext i
  simp only [scaleOutput, apply, Matrix.smul_mulVec, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  simp [mul_add, add_comm]

end Layer

namespace Net

/-- The identically zero scalar network. -/
noncomputable def zeroNet (d : ℕ) : Net d 1 :=
  Net.affine ⟨0, 0⟩

/-- A constant scalar network. -/
noncomputable def constNet (d : ℕ) (c : ℝ) : Net d 1 :=
  Net.affine ⟨0, fun _ => c⟩

@[simp] lemma depth_zeroNet (d : ℕ) : (zeroNet d).depth = 0 := rfl
@[simp] lemma depth_constNet (d : ℕ) (c : ℝ) : (constNet d c).depth = 0 := rfl

@[simp] lemma evalVec_zeroNet (d : ℕ) (x : Fin d → ℝ) :
    evalVec (zeroNet d) x = 0 := by
  ext i
  simp [zeroNet, evalVec, Layer.apply]

@[simp] lemma eval_zeroNet (d : ℕ) (x : E d) : eval (zeroNet d) x = 0 := by
  simp [eval]

@[simp] lemma eval_constNet (d : ℕ) (c : ℝ) (x : E d) :
    eval (constNet d c) x = c := by
  simp [eval, constNet, evalVec, Layer.apply]

@[simp] lemma width_zeroNet (d : ℕ) : (zeroNet d).width = max d 1 := rfl
@[simp] lemma width_constNet (d : ℕ) (c : ℝ) : (constNet d c).width = max d 1 := rfl

lemma submatrixNorm_zeroMatrix {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    submatrixNorm (0 : Matrix (Fin m) (Fin n) ℝ) S T = 0 := by
  classical
  unfold submatrixNorm
  have hzero : (0 : Matrix (Fin m) (Fin n) ℝ).submatrix
      (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1) = 0 := by
    ext i j
    simp
  rw [hzero, norm_zero]

lemma layerFactor_zeroMatrix {m n : ℕ} (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor (0 : Matrix (Fin m) (Fin n) ℝ) b prev hprev = 0 := by
  classical
  unfold layerFactor
  let cur := admissibleSets (0 : Matrix (Fin m) (Fin n) ℝ) b
  let vals := (cur.product prev).image
    (fun ST => submatrixNorm (0 : Matrix (Fin m) (Fin n) ℝ) ST.1 ST.2)
  have hvals : vals.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := admissibleSets_nonempty (0 : Matrix (Fin m) (Fin n) ℝ) b
    exact ⟨submatrixNorm (0 : Matrix (Fin m) (Fin n) ℝ) S T,
      Finset.mem_image.mpr ⟨(S, T), Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hzero : ∀ x ∈ vals, x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨S, T⟩, _, rfl⟩
    exact submatrixNorm_zeroMatrix S T
  have hsup : vals.sup' hvals _root_.id = 0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ ?_
      intro x hx
      rw [_root_.id, hzero x hx]
    · obtain ⟨x, hx⟩ := hvals
      have := Finset.le_sup' (s := vals) _root_.id hx
      simpa [hzero x hx] using this
  exact hsup

lemma ssnppAux_zeroNet (d : ℕ) (prev : Finset (Finset (Fin d))) (hprev : prev.Nonempty) :
    Net.ssnppAux (zeroNet d) prev hprev = 0 := by
  classical
  unfold zeroNet Net.ssnppAux
  exact layerFactor_zeroMatrix 0 prev hprev

lemma ssnpp_zeroNet (d : ℕ) : Net.ssnpp (zeroNet d) = 0 := by
  unfold ssnpp
  exact ssnppAux_zeroNet d _ _

lemma ssnpp_constNet (d : ℕ) (c : ℝ) : Net.ssnpp (constNet d c) = 0 := by
  unfold ssnpp constNet Net.ssnppAux
  exact layerFactor_zeroMatrix _ _ _

/-- Scale the output of a network by `c`, preserving its hidden layers and width. -/
noncomputable def scaleFinal {d : ℕ} (c : ℝ) : Net d 1 → Net d 1
  | Net.affine L => Net.affine (Layer.scaleOutput c L)
  | Net.relu L rest => Net.relu L (scaleFinal c rest)

lemma evalVec_scaleFinal {d : ℕ} (c : ℝ) : (net : Net d 1) → (x : Fin d → ℝ) →
    Net.evalVec (scaleFinal c net) x = c • Net.evalVec net x
  | Net.affine L, x => by
      simp [scaleFinal, evalVec, Layer.apply_scaleOutput]
  | Net.relu L rest, x => by
      simp only [scaleFinal, evalVec]
      rw [evalVec_scaleFinal c rest]

lemma eval_scaleFinal {d : ℕ} (c : ℝ) (net : Net d 1) (x : E d) :
    Net.eval (scaleFinal c net) x = c * Net.eval net x := by
  simp [eval, evalVec_scaleFinal]

lemma depth_scaleFinal {d : ℕ} (c : ℝ) : (net : Net d 1) →
    (scaleFinal c net).depth = net.depth
  | Net.affine L => by simp [scaleFinal, depth]
  | Net.relu L rest => by simp [scaleFinal, depth, depth_scaleFinal c rest]

lemma width_scaleFinal {d : ℕ} (c : ℝ) : (net : Net d 1) →
    (scaleFinal c net).width = net.width
  | Net.affine L => by simp [scaleFinal, width]
  | Net.relu L rest => by simp [scaleFinal, width, width_scaleFinal c rest]

lemma ssnppAux_scaleFinal_le {d : ℕ} (c : ℝ) (hc : 0 ≤ c) :
    (net : Net d 1) → (prev : Finset (Finset (Fin d))) → (hprev : prev.Nonempty) →
    Net.ssnppAux (scaleFinal c net) prev hprev ≤ c * Net.ssnppAux net prev hprev
  | Net.affine L, prev, hprev => by
      by_cases hc0 : c = 0
      · subst c
        simp [scaleFinal, Net.ssnppAux, Layer.scaleOutput,
          layerFactor_zeroMatrix]
      · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        simp only [scaleFinal, Net.ssnppAux, Layer.scaleOutput]
        rw [Layer.layerFactor_scale c hpos]
  | Net.relu L rest, prev, hprev => by
      simp only [scaleFinal, Net.ssnppAux]
      have hfac0 : 0 ≤ layerFactor L.W L.b prev hprev :=
        Layer.layerFactor_nonneg _ _ _ _
      have hrec := ssnppAux_scaleFinal_le c hc rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty _ _)
      calc
        layerFactor L.W L.b prev hprev *
            Net.ssnppAux (scaleFinal c rest) (admissibleSets L.W L.b)
              (admissibleSets_nonempty L.W L.b)
            ≤ layerFactor L.W L.b prev hprev *
                (c * Net.ssnppAux rest (admissibleSets L.W L.b)
                  (admissibleSets_nonempty L.W L.b)) :=
                mul_le_mul_of_nonneg_left hrec hfac0
        _ = c * (layerFactor L.W L.b prev hprev *
                Net.ssnppAux rest (admissibleSets L.W L.b)
                  (admissibleSets_nonempty L.W L.b)) := by ring

lemma ssnpp_scaleFinal_le {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (net : Net d 1) :
    Net.ssnpp (scaleFinal c net) ≤ c * Net.ssnpp net :=
  ssnppAux_scaleFinal_le c hc net {Finset.univ} (singleton_univ_nonempty d)

/-- Pad a scalar network with `padSplitToDepth` to an exact depth. -/
noncomputable def padToExactDepth {d : ℕ} (net : Net d 1) (L : ℕ) : Net d 1 :=
  padSplitToDepth net (L - net.depth)

lemma padToExactDepth_depth {d : ℕ} (net : Net d 1) (L : ℕ)
    (hL : net.depth ≤ L) :
    (padToExactDepth net L).depth = L := by
  rw [padToExactDepth, padSplitToDepth_depth]
  omega

lemma padToExactDepth_eval {d : ℕ} (net : Net d 1) (L : ℕ)
    (hL : net.depth ≤ L) (x : E d) :
    Net.eval (padToExactDepth net L) x = Net.eval net x := by
  simp only [eval, padToExactDepth, padSplitToDepth_evalVec]

lemma padToExactDepth_width {d : ℕ} (net : Net d 1) (L : ℕ)
    (hL : net.depth ≤ L) :
    (padToExactDepth net L).width ≤ max 2 net.width :=
  padSplitToDepth_width_le net (L - net.depth)

lemma padToExactDepth_ssnpp {d : ℕ} (net : Net d 1) (L : ℕ)
    (hL : net.depth ≤ L) :
    Net.ssnpp (padToExactDepth net L) ≤ Net.ssnpp net :=
  padSplitToDepth_ssnpp_le net (L - net.depth)

end Net

end LipschitzNN
