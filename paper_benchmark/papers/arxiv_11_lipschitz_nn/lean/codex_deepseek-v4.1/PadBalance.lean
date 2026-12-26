import ScalarOps

set_option maxHeartbeats 3000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

lemma singleton_mem_admissibleSets {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (i : Fin m) :
    ({i} : Finset (Fin m)) ∈ admissibleSets A b := by
  classical
  simp [admissibleSets, Admissible]

lemma submatrixNorm_empty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Finset (Fin n)) :
    submatrixNorm A (∅ : Finset (Fin m)) T = 0 := by
  classical
  unfold submatrixNorm
  have hz : A.submatrix (fun i : {i // i ∈ (∅ : Finset (Fin m))} => i.1)
      (fun j : {j // j ∈ T} => j.1) = 0 := by
    ext i
    exact False.elim ((Finset.notMem_empty i.1) i.2)
  rw [hz, norm_zero]

namespace Layer

lemma admissibleSets_id (n : ℕ) :
    admissibleSets (Layer.id n).W (Layer.id n).b = Finset.univ := by
  classical
  ext S
  simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro _; trivial
  · intro _
    intro i hi j hj hij hop
    have hcoord : (Layer.id n).W i i = - (Layer.id n).W j i := by
      simpa using congrFun hop.1 i
    have h1 : (Layer.id n).W i i = 1 := by simp [Layer.id]
    have hji : j ≠ i := Ne.symm hij
    have hdiv : (Layer.id n).W j i = 0 := by
      simp [Layer.id, hji]
    rw [hdiv, h1] at hcoord
    norm_num at hcoord

lemma boundOn_id (n : ℕ) (prev : Finset (Finset (Fin n))) :
    Layer.BoundOn (Layer.id n).W (Layer.id n).b prev 1 :=
  Layer.boundOn_of_bound (Layer.fullBound_to_bound (Layer.fullBound_id n) _) prev

lemma layerFactor_le_of_mem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {prev : Finset (Finset (Fin n))} {hprev : prev.Nonempty}
    {S : Finset (Fin m)} {T : Finset (Fin n)}
    (hS : S ∈ admissibleSets A b) (hT : T ∈ prev) :
    submatrixNorm A S T ≤ layerFactor A b prev hprev := by
  classical
  unfold layerFactor
  let vals := ((admissibleSets A b).product prev).image
    (fun ST => submatrixNorm A ST.1 ST.2)
  have hmem : submatrixNorm A S T ∈ vals := by
    refine Finset.mem_image.mpr ⟨(S, T), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨hS, hT⟩
  exact Finset.le_sup' (s := vals) _root_.id hmem

lemma admissibleSets_scalar_eq (n : ℕ) (A : Matrix (Fin 1) (Fin n) ℝ) (b : Fin 1 → ℝ) :
    admissibleSets A b = Finset.univ := by
  classical
  ext S
  simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro _; trivial
  · intro _ i hi j hj hij hop
    exact hij (Subsingleton.elim i j)

lemma layerFactor_scalar_le_splitPair {n : ℕ} (L : Layer 1 n)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor L.W L.b prev hprev ≤
      layerFactor (splitPairLayer L).W (splitPairLayer L).b prev hprev := by
  classical
  conv_lhs => unfold layerFactor
  refine Finset.sup'_le _ _ ?_
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨⟨S, T⟩, hST, rfl⟩
  rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
  by_cases hS0 : (0 : Fin 1) ∈ S
  · have hSeq : S = {0} := by
      ext i
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      simp [hS0]
    subst hSeq
    have hPmem : ({0} : Finset (Fin (1 + 1))) ∈
        admissibleSets (splitPairLayer L).W (splitPairLayer L).b :=
      singleton_mem_admissibleSets (splitPairLayer L).W (splitPairLayer L).b (0 : Fin (1 + 1))
    have h := layerFactor_le_of_mem (A := (splitPairLayer L).W)
      (b := (splitPairLayer L).b) (hprev := hprev) hPmem hT
    simpa [submatrixNorm_splitPair_zero L T] using h
  · have hSempty : S = ∅ := by
      ext i
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      simp [hS0]
    subst hSempty
    have h0 : submatrixNorm L.W ∅ T = 0 := submatrixNorm_empty L.W T
    have hnonneg : 0 ≤ layerFactor (splitPairLayer L).W (splitPairLayer L).b prev hprev :=
      layerFactor_nonneg _ _ _ _
    simpa [h0] using hnonneg

lemma splitReadout_layerFactor_pos {n : ℕ} (L : Layer 1 n)
    (hprev : (admissibleSets (splitPairLayer L).W (splitPairLayer L).b).Nonempty) :
    0 < layerFactor (splitReadout 1).W (splitReadout 1).b
      (admissibleSets (splitPairLayer L).W (splitPairLayer L).b) hprev := by
  classical
  let prev := admissibleSets (splitPairLayer L).W (splitPairLayer L).b
  have hT0 : ({0} : Finset (Fin (1 + 1))) ∈ prev := by
    simpa [prev] using singleton_mem_admissibleSets (splitPairLayer L).W (splitPairLayer L).b (0 : Fin (1 + 1))
  have hS0 : ({0} : Finset (Fin 1)) ∈ admissibleSets (splitReadout 1).W (splitReadout 1).b :=
    singleton_mem_admissibleSets (splitReadout 1).W (splitReadout 1).b 0
  have hle : submatrixNorm (splitReadout 1).W {0} {0} ≤
      layerFactor (splitReadout 1).W (splitReadout 1).b prev hprev := by
    exact layerFactor_le_of_mem (hprev := hprev) hS0 hT0
  let M := (splitReadout 1).W.submatrix
    (fun i : {i // i ∈ ({0} : Finset (Fin 1))} => i.1)
    (fun j : {j // j ∈ ({0} : Finset (Fin (1 + 1)))} => j.1)
  have hMentry : M ⟨0, by simp⟩ ⟨0, by simp⟩ = 1 := by
    simp [M, splitReadout, symm_zero_two]
  have hMne : M ≠ 0 := by
    intro hzero
    have h := congrFun (congrFun hzero ⟨0, by simp⟩) ⟨0, by simp⟩
    simp [hMentry] at h
  have hpos : 0 < submatrixNorm (splitReadout 1).W {0} {0} := by
    unfold submatrixNorm
    exact norm_pos_iff.mpr hMne
  exact lt_of_lt_of_le hpos hle

end Layer

namespace Net

lemma ssnppAux_pos_padSplitOne {d : ℕ} :
    (net : Net d 1) → (prev : Finset (Finset (Fin d))) → (hprev : prev.Nonempty) →
    0 < ssnppAux net prev hprev →
    0 < ssnppAux (padSplitOne net) prev hprev
  | .affine L, prev, hprev, hpos => by
      simp only [padSplitOne, ssnppAux] at hpos ⊢
      have hpair : 0 < layerFactor (splitPairLayer L).W (splitPairLayer L).b prev hprev :=
        lt_of_lt_of_le hpos (Layer.layerFactor_scalar_le_splitPair L prev hprev)
      have hread := Layer.splitReadout_layerFactor_pos L
        (admissibleSets_nonempty (splitPairLayer L).W (splitPairLayer L).b)
      exact mul_pos hpair hread
  | .relu L rest, prev, hprev, hpos => by
      simp only [padSplitOne, ssnppAux] at hpos ⊢
      have hfacpos : 0 < layerFactor L.W L.b prev hprev :=
        layerFactor_pos_of_ssnppAux_pos (.relu L rest) prev hprev hpos
      have htailpos : 0 < ssnppAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) :=
        tail_ssnppAux_pos_of_relu_pos L rest prev hprev hpos
      have hrec := ssnppAux_pos_padSplitOne rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty L.W L.b) htailpos
      exact mul_pos hfacpos hrec

lemma ssnppAux_pos_padSplitToDepth {d : ℕ} (net : Net d 1) :
    (q : ℕ) → (prev : Finset (Finset (Fin d))) → (hprev : prev.Nonempty) →
    0 < ssnppAux net prev hprev →
    0 < ssnppAux (padSplitToDepth net q) prev hprev
  | 0, prev, hprev, hpos => by simpa [padSplitToDepth] using hpos
  | q + 1, prev, hprev, hpos => by
      simp only [padSplitToDepth]
      exact ssnppAux_pos_padSplitOne (padSplitToDepth net q) prev hprev
        (ssnppAux_pos_padSplitToDepth net q prev hprev hpos)

lemma ssnpp_pos_padSplitToDepth {d : ℕ} (net : Net d 1) (q : ℕ)
    (hpos : 0 < ssnpp net) : 0 < ssnpp (padSplitToDepth net q) := by
  simpa [ssnpp] using ssnppAux_pos_padSplitToDepth net q
    {Finset.univ} (singleton_univ_nonempty d) (by simpa [ssnpp] using hpos)

lemma depth_balanceAux {n m : ℕ} (net : Net n m) :
    ∀ (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty)
      (first last sPrev : ℝ),
      (balanceAux net prev hprev first last sPrev).depth = net.depth := by
  induction net with
  | affine L =>
      intro prev hprev first last sPrev
      rfl
  | relu L rest ih =>
      intro prev hprev first last sPrev
      simp only [balanceAux, Net.depth]
      rw [ih]

lemma width_balanceAux {n m : ℕ} (net : Net n m) :
    ∀ (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty)
      (first last sPrev : ℝ),
      (balanceAux net prev hprev first last sPrev).width = net.width := by
  induction net with
  | affine L =>
      intro prev hprev first last sPrev
      simp [balanceAux, Net.width, Layer.rescale]
  | relu L rest ih =>
      intro prev hprev first last sPrev
      simp only [balanceAux, Net.width]
      rw [ih]

noncomputable def constChain (d : ℕ) (c : ℝ) : ℕ → Net d 1
  | 0 => constNet d c
  | L + 1 => Net.relu (Layer.id d) (constChain d c L)

lemma depth_constChain (d : ℕ) (c : ℝ) (L : ℕ) :
    (constChain d c L).depth = L := by
  induction L with
  | zero => simp [constChain]
  | succ L ih => simp [constChain, Net.depth, ih]

lemma width_constChain (d : ℕ) (c : ℝ) (L : ℕ) :
    (constChain d c L).width = max d 1 := by
  induction L with
  | zero => simp [constChain]
  | succ L ih => simp only [constChain, Net.width, ih]; omega

lemma evalVec_constChain (d : ℕ) (c : ℝ) (L : ℕ) :
    ∀ x : Fin d → ℝ, evalVec (constChain d c L) x = fun _ => c := by
  induction L with
  | zero =>
      intro x
      simp [constChain, constNet, Net.evalVec, Layer.apply]
  | succ L ih =>
      intro x
      simp only [constChain, Net.evalVec, Layer.apply_id]
      exact ih (reluVec x)

lemma ssnppAux_constChain (d : ℕ) (c : ℝ) (L : ℕ) :
    ∀ (prev : Finset (Finset (Fin d))) (hprev : prev.Nonempty),
      ssnppAux (constChain d c L) prev hprev = 0 := by
  induction L with
  | zero =>
      intro prev hprev
      change layerFactor (0 : Matrix (Fin 1) (Fin d) ℝ) (fun _ => c) prev hprev = 0
      exact layerFactor_zeroMatrix (fun _ => c) prev hprev
  | succ L ih =>
      intro prev hprev
      rw [constChain]
      change layerFactor (Layer.id d).W (Layer.id d).b prev hprev *
        ssnppAux (constChain d c L)
          (admissibleSets (Layer.id d).W (Layer.id d).b)
          (admissibleSets_nonempty _ _) = 0
      rw [ih _ _]
      exact mul_zero _

lemma ssnpp_constChain (d : ℕ) (c : ℝ) (L : ℕ) :
    ssnpp (constChain d c L) = 0 :=
  ssnppAux_constChain d c L {Finset.univ} (singleton_univ_nonempty d)

lemma constChain_balancedTail (d : ℕ) (c : ℝ) (L : ℕ) :
    BalancedTail (constChain d c L) Finset.univ 0 := by
  induction L with
  | zero =>
      change BalancedTail (Net.affine ⟨0, fun _ => c⟩) Finset.univ 0
      apply BalancedTail.affine
      intro S T hS hT
      have h0 : submatrixNorm (0 : Matrix (Fin 1) (Fin d) ℝ) S T = 0 :=
        Net.submatrixNorm_zeroMatrix S T
      simpa [h0]
  | succ L ih =>
      rw [constChain]
      apply BalancedTail.relu
      exact Layer.boundOn_id d Finset.univ
      rw [Layer.admissibleSets_id]
      exact ih

lemma constChain_balanced (d : ℕ) (c : ℝ) (L : ℕ) :
    Balanced (constChain d c (L + 1)) {Finset.univ} 1 0 := by
  rw [constChain]
  apply Balanced.relu
  exact Layer.boundOn_id d {Finset.univ}
  rw [Layer.admissibleSets_id]
  exact constChain_balancedTail d c L

/-- Exact-depth padding that also yields a balanced certificate whenever the original
network has positive SSNP. The basic padding is applied first; balancing is then
performed at the target depth. -/
lemma exists_balanced_pad_pos {d : ℕ} (net : Net d 1) (L : ℕ)
    (hdep : net.depth ≤ L) (hL : 1 ≤ L) (hpos : 0 < ssnpp net) :
    ∃ net' : Net d 1,
      net'.depth = L ∧
      net'.width ≤ max 2 net.width ∧
      ssnpp net' ≤ ssnpp net ∧
      0 < ssnpp net' ∧
      Balanced net' {Finset.univ} 1 (ssnpp net') ∧
      ∀ x, evalVec net' x = evalVec net x := by
  let q := L - net.depth
  let padded := padSplitToDepth net q
  have hdepthPad : padded.depth = L := by
    dsimp [padded, q]
    rw [padSplitToDepth_depth]
    omega
  have hposPad : 0 < ssnpp padded := by
    dsimp [padded]
    exact ssnpp_pos_padSplitToDepth net q hpos
  cases hpad : padded with
  | affine L0 =>
      have h0 : padded.depth = 0 := by rw [hpad]; rfl
      omega
  | relu L0 rest0 =>
      have hposR : 0 < ssnpp (Net.relu L0 rest0) := by
        rwa [hpad] at hposPad
      let bal := balance (Net.relu L0 rest0) 1
      have hbalR : Balanced bal {Finset.univ} 1 (ssnpp (Net.relu L0 rest0)) := by
        simpa [bal] using balance_relu_balanced L0 rest0 1 (by norm_num) hposR
      have hbal : Balanced bal {Finset.univ} 1 (ssnpp padded) := by
        simpa [hpad] using hbalR
      have hdepthBal : bal.depth = L := by
        have h := depth_balanceAux (Net.relu L0 rest0) {Finset.univ}
          (singleton_univ_nonempty d) 1 (ssnpp (Net.relu L0 rest0)) 1
        have h' : bal.depth = (Net.relu L0 rest0).depth := by
          simpa [bal, balance] using h
        rw [h', ← hpad]
        exact hdepthPad
      have hwidthBal : bal.width = padded.width := by
        have h := width_balanceAux (Net.relu L0 rest0) {Finset.univ}
          (singleton_univ_nonempty d) 1 (ssnpp (Net.relu L0 rest0)) 1
        have h' : bal.width = (Net.relu L0 rest0).width := by
          simpa [bal, balance] using h
        rw [h', ← hpad]
      have hevalBal : ∀ x, evalVec bal x = evalVec padded x := by
        intro x
        have h' : evalVec bal x = evalVec (Net.relu L0 rest0) x := by
          have hb := evalVec_balance (Net.relu L0 rest0) 1 (by norm_num) hposR
          simpa [bal, balance] using congrFun hb x
        rw [h', ← hpad]
      have hssBal : ssnpp bal = ssnpp padded := by
        have h' : ssnpp bal = ssnpp (Net.relu L0 rest0) := by
          simpa [bal, balance] using
            ssnpp_balance (Net.relu L0 rest0) 1 (by norm_num) hposR
        rw [h', ← hpad]
      have hposBal : 0 < ssnpp bal := by rw [hssBal]; exact hposPad
      refine ⟨bal, hdepthBal, ?_, ?_, hposBal, ?_, ?_⟩
      · rw [hwidthBal]
        exact padSplitToDepth_width_le net q
      · rw [hssBal]
        exact padSplitToDepth_ssnpp_le net q
      · simpa [hssBal] using hbal
      · intro x
        rw [hevalBal, padSplitToDepth_evalVec]

end Net

end LipschitzNN
