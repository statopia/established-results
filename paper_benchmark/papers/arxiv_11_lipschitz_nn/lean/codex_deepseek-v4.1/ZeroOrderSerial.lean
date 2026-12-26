import ZeroCoarse
import ZeroLiftEval
import ZeroLiftUniform
import LiftedNonzero
import HighOrderSSNP
import SerialShift

set_option maxHeartbeats 16000000
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open BigOperators

namespace LipschitzNN

/-! ## Serial realization of the zero-order grid interpolant -/

noncomputable def coarseBoolCount (d : ℕ) : ℕ :=
  Fintype.card (Fin d → Bool)

noncomputable def coarseBoolEquiv (d : ℕ) :
    (Fin d → Bool) ≃ Fin (coarseBoolCount d) :=
  Fintype.equivFin (Fin d → Bool)

lemma coarseBoolCount_eq (d : ℕ) : coarseBoolCount d = 2 ^ d := by
  simp [coarseBoolCount]

noncomputable def coarseFeatureLayer (d : ℕ) : Layer (coarseBoolCount d * d) d where
  W := Matrix.of fun r j =>
    let g := (finProdFinEquiv.symm r).1
    let i := (finProdFinEquiv.symm r).2
    let ε := (coarseBoolEquiv d).symm g
    if j = i then (if ε i then (1 : ℝ) else -1) else 0
  b := fun r =>
    let g := (finProdFinEquiv.symm r).1
    let i := (finProdFinEquiv.symm r).2
    let ε := (coarseBoolEquiv d).symm g
    if ε i then 0 else 1

lemma coarseFeatureLayer_apply (d : ℕ) (x : Fin d → ℝ)
    (g : Fin (coarseBoolCount d)) (i : Fin d) :
    (coarseFeatureLayer d).apply x (finProdFinEquiv (g, i)) =
      rhoBool ((coarseBoolEquiv d).symm g i) (x i) := by
  classical
  rw [Layer.apply]
  simp only [coarseFeatureLayer, Matrix.mulVec, dotProduct, Matrix.of_apply,
    finProdFinEquiv_symm_pair, Pi.add_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hb : (coarseBoolEquiv d).symm g i <;> simp [rhoBool, hb] <;> ring
  · intro j _ hj
    have hji : j ≠ i := hj
    simp [hji]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

lemma coarseFeatureLayer_range (d : ℕ) (x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∀ r, 0 ≤ (coarseFeatureLayer d).apply x r ∧
      (coarseFeatureLayer d).apply x r ≤ 1 := by
  intro r
  let p := finProdFinEquiv.symm r
  have hr : r = finProdFinEquiv (p.1, p.2) := by
    exact (Equiv.apply_symm_apply finProdFinEquiv r).symm
  rw [hr, coarseFeatureLayer_apply]
  exact ⟨rhoBool_nonneg (hx p.2).1 (hx p.2).2,
    rhoBool_le_one (hx p.2).1 (hx p.2).2⟩

lemma coarseFeatureLayer_fullBound (d : ℕ) :
    Layer.FullBound (coarseFeatureLayer d).W
      ((d : ℝ) * Real.sqrt ((coarseBoolCount d * d : ℕ) : ℝ)) := by
  classical
  have hM : (0 : ℝ) ≤ 1 := by norm_num
  have hentry : ∀ r j, |(coarseFeatureLayer d).W r j| ≤ 1 := by
    intro r j
    simp only [coarseFeatureLayer, Matrix.of_apply]
    split_ifs <;> norm_num
  have h := Layer.fullBound_of_entry_bound (coarseFeatureLayer d).W hM hentry
  simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h

lemma coarseFeature_start_fineBound (d : ℕ) :
    ActNet.FineBound (ActNet.start (coarseFeatureLayer d)) {Finset.univ}
      ((d : ℝ) * Real.sqrt ((coarseBoolCount d * d : ℕ) : ℝ)) :=
  ActNet.fineBound_start_of_fullBound (coarseFeatureLayer d) (coarseFeatureLayer_fullBound d)

noncomputable def coarseReadoutLayer (d : ℕ) (f : E d → ℝ) :
    Layer 1 (coarseBoolCount d * 1) where
  W := Matrix.of fun _ c =>
    f (endpointPoint d ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1))
  b := fun _ => 0

lemma coarseReadoutLayer_apply (d : ℕ) (f : E d → ℝ)
    (z : Fin (coarseBoolCount d * 1) → ℝ) :
    (coarseReadoutLayer d f).apply z 0 =
      ∑ c : Fin (coarseBoolCount d * 1),
        f (endpointPoint d ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1)) * z c := by
  simp [coarseReadoutLayer, Layer.apply, Matrix.mulVec, dotProduct]

lemma coarseReadoutLayer_boundOn (d : ℕ) {f : E d → ℝ}
    (hf : ∀ x ∈ cube d, |f x| ≤ 1)
    (prev : Finset (Finset (Fin (coarseBoolCount d * 1)))) :
    Layer.BoundOn (coarseReadoutLayer d f).W (coarseReadoutLayer d f).b prev
      (coarseBoolCount d : ℝ) := by
  classical
  have hfullM : (0 : ℝ) ≤ 1 := by norm_num
  have hentry : ∀ r c, |(coarseReadoutLayer d f).W r c| ≤ 1 := by
    intro r c
    simp only [coarseReadoutLayer, Matrix.of_apply]
    exact hf _ (endpointPoint_mem_cube d _)
  have hfull := Layer.fullBound_of_entry_bound (coarseReadoutLayer d f).W hfullM hentry
  have hfull' : Layer.FullBound (coarseReadoutLayer d f).W (coarseBoolCount d : ℝ) := by
    simpa [coarseBoolCount, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1)] using hfull
  exact Layer.boundOn_of_bound (Layer.fullBound_to_bound hfull' (coarseReadoutLayer d f).b) prev

noncomputable def coarseAct (d B : ℕ) (hd : 2 ≤ d) : ActNet d (coarseBoolCount d * 1) :=
  ActNet.comp (ActNet.start (coarseFeatureLayer d))
    (ActNet.par (coarseBoolCount d) (prodNet d B hd))

noncomputable def coarseNet (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ) : Net d 1 :=
  ActNet.finish (coarseAct d B hd) (coarseReadoutLayer d f)

lemma coarseAct_eval (d B : ℕ) (hd : 2 ≤ d) (hB : 1 ≤ B)
    (x : E d) (hx : ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1)
    (c : Fin (coarseBoolCount d * 1)) :
    ActNet.evalVec (coarseAct d B hd) (fun i => x.ofLp i) c =
      ActNet.evalVec (prodNet d B hd)
        (fun i => rhoBool
          ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1 i) (x.ofLp i)) 0 := by
  classical
  let xv : Fin d → ℝ := fun i => x.ofLp i
  let z := (coarseFeatureLayer d).apply xv
  have hz : ∀ r, 0 ≤ z r := fun r => (coarseFeatureLayer_range d xv hx r).1
  have hstart : ActNet.evalVec (ActNet.start (coarseFeatureLayer d)) xv = z := by
    funext r
    simp only [ActNet.start, ActNet.evalVec_relu, reluVec, ActNet.evalVec_id]
    rw [max_eq_left (hz r)]
  unfold coarseAct
  rw [ActNet.evalVec_comp, hstart]
  have hblock : z = blockJoin (fun g : Fin (coarseBoolCount d) =>
      fun i : Fin d => rhoBool ((coarseBoolEquiv d).symm g i) (xv i)) := by
    funext r
    let p := finProdFinEquiv.symm r
    have hr : r = finProdFinEquiv (p.1, p.2) :=
      (Equiv.apply_symm_apply finProdFinEquiv r).symm
    rw [hr]
    change z (finProdFinEquiv (p.1, p.2)) = _
    dsimp [z]
    rw [coarseFeatureLayer_apply]
    rw [blockJoin_apply]
  rw [hblock, ActNet.evalVec_par]
  let p := finProdFinEquiv.symm c
  have hc : c = finProdFinEquiv (p.1, p.2) :=
    (Equiv.apply_symm_apply finProdFinEquiv c).symm
  rw [hc, blockJoin_apply]
  have hp2 : p.2 = (0 : Fin 1) := Subsingleton.elim _ _
  simp [hp2, xv, finProdFinEquiv.symm_apply_apply]

noncomputable def coarseErrFactor (d B : ℕ) : ℝ :=
  6 * ((2 : ℝ) ^ Nat.clog 2 d - 1) * (1 / 2 : ℝ) ^ (2 * B)

lemma coarseNet_eval (d B : ℕ) (hd : 2 ≤ d) (hB : 1 ≤ B)
    (f : E d → ℝ) (x : E d) (hx : ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1) :
    Net.eval (coarseNet d B hd f) x =
      ∑ c : Fin (coarseBoolCount d * 1),
        f (endpointPoint d ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1)) *
          ActNet.evalVec (prodNet d B hd)
            (fun i => rhoBool
              ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1 i) (x.ofLp i)) 0 := by
  classical
  rw [Net.eval, coarseNet, ActNet.evalVec_finish, coarseReadoutLayer_apply]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [coarseAct_eval d B hd hB x hx c]

lemma coarseNet_error (d B : ℕ) (hd : 2 ≤ d) (hB : 1 ≤ B)
    (f : E d → ℝ) (hf : ∀ x ∈ cube d, |f x| ≤ 1)
    (x : E d) (hx : x ∈ cube d) :
    |Net.eval (coarseNet d B hd f) x - zeroInterp d 1 f x| ≤
      (coarseBoolCount d : ℝ) * coarseErrFactor d B := by
  classical
  let hx01 : ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := fun i => ⟨(hx i).1, (hx i).2⟩
  rw [coarseNet_eval d B hd hB f x hx01, zeroInterp_one_eq_endpoint d f hx]
  let e := coarseBoolEquiv d
  have hsum :
      (∑ c : Fin (coarseBoolCount d * 1),
        f (endpointPoint d ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1)) *
          ActNet.evalVec (prodNet d B hd)
            (fun i => rhoBool
              ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1 i) (x.ofLp i)) 0) =
      ∑ ε : Fin d → Bool,
        f (endpointPoint d ε) *
          ActNet.evalVec (prodNet d B hd)
            (fun i => rhoBool (ε i) (x.ofLp i)) 0 := by
    let F : (Fin d → Bool) → ℝ := fun ε =>
      f (endpointPoint d ε) * ActNet.evalVec (prodNet d B hd)
        (fun i => rhoBool (ε i) (x.ofLp i)) 0
    calc
      (∑ c : Fin (coarseBoolCount d * 1),
          f (endpointPoint d ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1)) *
            ActNet.evalVec (prodNet d B hd)
              (fun i => rhoBool
                ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1 i) (x.ofLp i)) 0)
          = ∑ p : Fin (coarseBoolCount d) × Fin 1,
              F ((coarseBoolEquiv d).symm p.1) := by
            simpa [F] using
              (Equiv.sum_comp finProdFinEquiv.symm
                (fun p : Fin (coarseBoolCount d) × Fin 1 =>
                  F ((coarseBoolEquiv d).symm p.1)))
      _ = ∑ g : Fin (coarseBoolCount d), ∑ _k : Fin 1, F ((coarseBoolEquiv d).symm g) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ g : Fin (coarseBoolCount d), F ((coarseBoolEquiv d).symm g) := by
            simp
      _ = ∑ ε : Fin d → Bool, F ε :=
            Equiv.sum_comp (coarseBoolEquiv d).symm F
  have hsum2 :
      (∑ ε : Fin d → Bool, f (endpointPoint d ε) *
          ∏ i : Fin d, rhoBool (ε i) (x.ofLp i)) =
      zeroInterp d 1 f x := by
    exact (zeroInterp_one_eq_endpoint d f hx).symm
  calc
    |(∑ c : Fin (coarseBoolCount d * 1),
        f (endpointPoint d ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1)) *
          ActNet.evalVec (prodNet d B hd)
            (fun i => rhoBool
              ((coarseBoolEquiv d).symm (finProdFinEquiv.symm c).1 i) (x.ofLp i)) 0) -
      (∑ ε : Fin d → Bool, f (endpointPoint d ε) *
          ∏ i : Fin d, rhoBool (ε i) (x.ofLp i))| ≤
      ∑ ε : Fin d → Bool,
        |f (endpointPoint d ε) *
            ActNet.evalVec (prodNet d B hd)
              (fun i => rhoBool (ε i) (x.ofLp i)) 0 -
          f (endpointPoint d ε) * ∏ i : Fin d, rhoBool (ε i) (x.ofLp i)| := by
      rw [hsum, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ε : Fin d → Bool, coarseErrFactor d B := by
      refine Finset.sum_le_sum ?_
      intro ε _
      rw [← mul_sub, abs_mul]
      have hfε := hf (endpointPoint d ε) (endpointPoint_mem_cube d ε)
      have hprod : ∀ i : Fin d, 0 ≤ rhoBool (ε i) (x.ofLp i) ∧
          rhoBool (ε i) (x.ofLp i) ≤ 1 := fun i =>
        ⟨rhoBool_nonneg (hx i).1 (hx i).2, rhoBool_le_one (hx i).1 (hx i).2⟩
      have herr := prodNet_error d B hd hB
        (fun i => rhoBool (ε i) (x.ofLp i)) hprod
      have hprod1 : ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) =
          ∏ i, rhoBool (ε i) (x.ofLp i) := rfl
      calc
        |f (endpointPoint d ε)| *
            |ActNet.evalVec (prodNet d B hd)
                (fun i => rhoBool (ε i) (x.ofLp i)) 0 -
              ∏ i : Fin d, rhoBool (ε i) (x.ofLp i)|
            ≤ 1 * coarseErrFactor d B :=
              mul_le_mul hfε herr (abs_nonneg _) (by norm_num)
        _ = coarseErrFactor d B := one_mul _
    _ = (coarseBoolCount d : ℝ) * coarseErrFactor d B := by
      simp [Finset.sum_const, coarseBoolCount, card_boolVec, nsmul_eq_mul]
