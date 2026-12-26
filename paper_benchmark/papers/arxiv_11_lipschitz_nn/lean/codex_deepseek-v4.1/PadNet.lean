import Balanced
import Gadgets
import SquareBound

set_option maxHeartbeats 2000000
open BigOperators
open scoped Matrix Matrix.Norms.L2Operator

namespace LipschitzNN

lemma finConcat_castAdd {m n : ℕ} (v : Fin m → ℝ) (w : Fin n → ℝ) (i : Fin m) :
    Layer.finConcat v w (Fin.castAdd n i) = v i := by
  simp [Layer.finConcat]

lemma finConcat_natAdd {m n : ℕ} (v : Fin m → ℝ) (w : Fin n → ℝ) (j : Fin n) :
    Layer.finConcat v w (Fin.natAdd m j) = w j := by
  simp [Layer.finConcat]

lemma finConcat_addNat_same {m : ℕ} (v w : Fin m → ℝ) (j : Fin m) :
    Layer.finConcat v w (Fin.addNat j m) = w j := by
  rw [← Fin.natAdd_eq_addNat]
  exact finConcat_natAdd v w j

lemma symm_addNat_same {m : ℕ} (j : Fin m) :
    finSumFinEquiv.symm (Fin.addNat j m) = Sum.inr j := by
  rw [← Fin.natAdd_eq_addNat]
  exact symm_finSumFinEquiv_inr j

lemma symm_zero_two :
    (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = Sum.inl 0 := by
  rw [show (0 : Fin 2) = Fin.castAdd 1 0 from rfl]
  exact symm_finSumFinEquiv_inl 0

lemma symm_one_two :
    (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = Sum.inr 0 := by
  rw [show (1 : Fin 2) = Fin.addNat 0 1 from rfl]
  exact symm_addNat_same 0

/-- The two ReLU rows `(y,-y)` used to pad a scalar network by one hidden layer. -/
noncomputable def splitPairLayer {m n : ℕ} (L : Layer m n) : Layer (m + m) n where
  W := Matrix.of fun i j =>
    match finSumFinEquiv.symm i with
    | Sum.inl a => L.W a j
    | Sum.inr a => -L.W a j
  b := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl a => L.b a
    | Sum.inr a => -L.b a

/-- The affine readout `(z₀,z₁) ↦ z₀-z₁` from `2*m` coordinates to `m`. -/
noncomputable def splitReadout (m : ℕ) : Layer m (m + m) where
  W := Matrix.of fun i j =>
    match finSumFinEquiv.symm j with
    | Sum.inl a => if i = a then (1 : ℝ) else 0
    | Sum.inr a => if i = a then (-1 : ℝ) else 0
  b := 0

lemma splitPairLayer_W_zero {n : ℕ} (L : Layer 1 n) (j : Fin n) :
    (splitPairLayer L).W 0 j = L.W 0 j := by
  rw [splitPairLayer]
  change (match finSumFinEquiv.symm (0 : Fin 2) with
    | Sum.inl a => L.W a j
    | Sum.inr a => -L.W a j) = L.W 0 j
  rw [symm_zero_two]

lemma splitPairLayer_W_one {n : ℕ} (L : Layer 1 n) (j : Fin n) :
    (splitPairLayer L).W 1 j = -L.W 0 j := by
  rw [splitPairLayer]
  change (match finSumFinEquiv.symm (1 : Fin 2) with
    | Sum.inl a => L.W a j
    | Sum.inr a => -L.W a j) = -L.W 0 j
  rw [symm_one_two]

lemma splitPairLayer_b_zero {n : ℕ} (L : Layer 1 n) :
    (splitPairLayer L).b 0 = L.b 0 := by
  rw [splitPairLayer]
  change (match finSumFinEquiv.symm (0 : Fin 2) with
    | Sum.inl a => L.b a
    | Sum.inr a => -L.b a) = L.b 0
  rw [symm_zero_two]

lemma splitPairLayer_b_one {n : ℕ} (L : Layer 1 n) :
    (splitPairLayer L).b 1 = -L.b 0 := by
  rw [splitPairLayer]
  change (match finSumFinEquiv.symm (1 : Fin 2) with
    | Sum.inl a => L.b a
    | Sum.inr a => -L.b a) = -L.b 0
  rw [symm_one_two]

lemma splitPairLayer_apply {m n : ℕ} (L : Layer m n) (x : Fin n → ℝ) :
    (splitPairLayer L).apply x = Layer.finConcat (L.apply x) (-L.apply x) := by
  funext i
  cases h : finSumFinEquiv.symm i with
  | inl a =>
      have hi : i = Fin.castAdd m a := by
        have := congrArg finSumFinEquiv h
        simpa using this
      subst hi
      change ((∑ j : Fin n, (match finSumFinEquiv.symm (Fin.castAdd m a) with
          | Sum.inl a => L.W a j
          | Sum.inr a => -L.W a j) * x j) +
          (match finSumFinEquiv.symm (Fin.castAdd m a) with
          | Sum.inl a => L.b a
          | Sum.inr a => -L.b a)) = _
      simp [Layer.apply, Matrix.mulVec, dotProduct, finConcat_castAdd]
  | inr a =>
      have hi : i = Fin.addNat a m := by
        have := congrArg finSumFinEquiv h
        simpa using this
      subst hi
      change ((∑ j : Fin n, (match finSumFinEquiv.symm (Fin.addNat a m) with
          | Sum.inl a => L.W a j
          | Sum.inr a => -L.W a j) * x j) +
          (match finSumFinEquiv.symm (Fin.addNat a m) with
          | Sum.inl a => L.b a
          | Sum.inr a => -L.b a)) = _
      simp [symm_addNat_same, Layer.apply, Matrix.mulVec, dotProduct, finConcat_addNat_same]
      ring

lemma splitPairLayer_relu {m n : ℕ} (L : Layer m n) (x : Fin n → ℝ) :
    reluVec ((splitPairLayer L).apply x) =
      Layer.finConcat (reluVec (L.apply x)) (fun i => max (-L.apply x i) 0) := by
  funext i
  rw [splitPairLayer_apply]
  cases h : finSumFinEquiv.symm i with
  | inl a =>
      have hi : i = Fin.castAdd m a := by
        have := congrArg finSumFinEquiv h
        simpa using this
      subst hi
      simp [reluVec, finConcat_castAdd]
  | inr a =>
      have hi : i = Fin.addNat a m := by
        have := congrArg finSumFinEquiv h
        simpa using this
      subst hi
      simp [reluVec, finConcat_addNat_same]

lemma splitReadout_apply (m : ℕ) (x : Fin (m + m) → ℝ) :
    (splitReadout m).apply x = fun i : Fin m =>
      x (Fin.castAdd m i) - x (Fin.addNat i m) := by
  funext i
  change ((∑ j : Fin (m + m), (splitReadout m).W i j * x j) + 0) = _
  simp only [add_zero]
  rw [← Fintype.sum_equiv finSumFinEquiv
    (fun k : Fin m ⊕ Fin m =>
      match k with
      | Sum.inl a => (if i = a then (1 : ℝ) else 0) * x (Fin.castAdd m a)
      | Sum.inr a => (if i = a then (-1 : ℝ) else 0) * x (Fin.addNat a m))
    (fun k : Fin (m + m) => (splitReadout m).W i k * x k) ?_]
  · rw [Fintype.sum_sum_type]
    have hleft : (∑ a : Fin m, (if i = a then (1 : ℝ) else 0) * x (Fin.castAdd m a)) =
        x (Fin.castAdd m i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [Ne.symm hbi]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hright : (∑ a : Fin m, (if i = a then (-1 : ℝ) else 0) * x (Fin.addNat a m)) =
        -x (Fin.addNat i m) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [Ne.symm hbi]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hleft, hright]
    ring
  · intro k
    cases k with
    | inl a => simp [splitReadout]
    | inr a => simp [splitReadout, symm_addNat_same]

lemma split_pair_layer_apply_eval {m n : ℕ} (L : Layer m n) (x : Fin n → ℝ) :
    (splitReadout m).apply (reluVec ((splitPairLayer L).apply x)) =
      L.apply x := by
  rw [splitReadout_apply, splitPairLayer_relu]
  funext i
  rw [finConcat_castAdd, finConcat_addNat_same, reluVec]
  exact relu_sub_neg (L.apply x i)

lemma splitPairLayer_opposite (L : Layer 1 n) :
    OppositeRow (splitPairLayer L).W (splitPairLayer L).b 0 1 := by
  constructor
  · funext j
    change (splitPairLayer L).W 0 j = -(splitPairLayer L).W 1 j
    rw [splitPairLayer_W_zero, splitPairLayer_W_one]
    simp
  · rw [splitPairLayer_b_zero, splitPairLayer_b_one]
    simp

lemma splitPairLayer_admissible_omit_zero (L : Layer 1 n) {S : Finset (Fin 2)}
    (hS : Admissible (splitPairLayer L).W (splitPairLayer L).b S) :
    (0 : Fin 2) ∉ S ∨ (1 : Fin 2) ∉ S := by
  by_contra h
  push_neg at h
  exact hS 0 h.1 1 h.2 (by norm_num) (splitPairLayer_opposite L)

lemma finset_subset_singleton_two {S : Finset (Fin 2)} {a : Fin 2}
    (hmissing : (1 - a) ∉ S) : S ⊆ {a} := by
  intro i hi
  fin_cases i <;> fin_cases a <;> simp_all

lemma finset_sum_subset_singleton_two {S : Finset (Fin 2)} {a : Fin 2}
    (hsub : S ⊆ {a}) (f : Fin 2 → ℝ) :
    S.sum f = if a ∈ S then f a else 0 := by
  by_cases ha : a ∈ S
  · have hS : S = {a} := by
      ext x
      constructor
      · intro hx
        have hxa := hsub hx
        simpa using hxa
      · intro hx
        have hxa : x = a := by simpa using hx
        subst hxa
        exact ha
    subst hS
    simp
  · have hS : S = ∅ := by
      ext x
      by_cases hx : x ∈ S
      · have hxa := hsub hx
        have hxa' : x = a := by simpa using hxa
        subst hxa'
        exact (ha hx).elim
      · simp [hx]
    subst hS
    simp

lemma submatrixNorm_splitPair_zero {n : ℕ} (L : Layer 1 n) (T : Finset (Fin n)) :
    submatrixNorm (splitPairLayer L).W {0} T = submatrixNorm L.W {0} T := by
  classical
  let e : {i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} ≃
      {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))} :=
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun x => Subtype.ext (by
        have hx : x.1 = 0 := Finset.mem_singleton.mp x.2
        exact hx.symm)
      right_inv := fun x => Subtype.ext (by
        have hx : x.1 = 0 := Finset.mem_singleton.mp x.2
        exact hx.symm) }
  have hmat : (splitPairLayer L).W.submatrix
        (fun i : {i // i ∈ ({0} : Finset (Fin 2))} => i.1)
        (fun j : {j // j ∈ T} => j.1) =
      (L.W.submatrix (fun i : {i // i ∈ ({0} : Finset (Fin 1))} => i.1)
        (fun j : {j // j ∈ T} => j.1)).reindex e.symm (Equiv.refl _) := by
    ext i j
    have hi : i.1 = 0 := Finset.mem_singleton.mp i.2
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    change (splitPairLayer L).W i.1 j.1 = L.W (e i).1 j.1
    rw [hi]
    change (splitPairLayer L).W 0 j.1 = L.W 0 j.1
    rw [splitPairLayer_W_zero]
  unfold submatrixNorm
  rw [hmat, Matrix.norm_reindex_eq]

lemma submatrixNorm_splitPair_one {n : ℕ} (L : Layer 1 n) (T : Finset (Fin n)) :
    submatrixNorm (splitPairLayer L).W {1} T = submatrixNorm L.W {0} T := by
  classical
  let e : {i : Fin 2 // i ∈ ({1} : Finset (Fin 2))} ≃
      {i : Fin 1 // i ∈ ({0} : Finset (Fin 1))} :=
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ => ⟨1, by simp⟩
      left_inv := fun x => Subtype.ext (by
        have hx : x.1 = 1 := Finset.mem_singleton.mp x.2
        exact hx.symm)
      right_inv := fun x => Subtype.ext (by
        have hx : x.1 = 0 := Finset.mem_singleton.mp x.2
        exact hx.symm) }
  have hmat : (splitPairLayer L).W.submatrix
        (fun i : {i // i ∈ ({1} : Finset (Fin 2))} => i.1)
        (fun j : {j // j ∈ T} => j.1) =
      ((-L.W.submatrix (fun i : {i // i ∈ ({0} : Finset (Fin 1))} => i.1)
        (fun j : {j // j ∈ T} => j.1)).reindex e.symm (Equiv.refl _)) := by
    ext i j
    have hi : i.1 = 1 := Finset.mem_singleton.mp i.2
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.neg_apply]
    change (splitPairLayer L).W i.1 j.1 = -L.W (e i).1 j.1
    rw [hi]
    change (splitPairLayer L).W 1 j.1 = -L.W 0 j.1
    rw [splitPairLayer_W_one]
  unfold submatrixNorm
  rw [hmat]
  have hneg : (-L.W.submatrix (fun i : {i // i ∈ ({0} : Finset (Fin 1))} => i.1)
        (fun j : {j // j ∈ T} => j.1)).reindex e.symm (Equiv.refl _) =
      -(L.W.submatrix (fun i : {i // i ∈ ({0} : Finset (Fin 1))} => i.1)
        (fun j : {j // j ∈ T} => j.1)).reindex e.symm (Equiv.refl _) := by
    ext i j
    simp [Matrix.reindex_apply]
  rw [hneg, norm_neg, Matrix.norm_reindex_eq]

lemma splitPairLayer_boundOn {n : ℕ} (L : Layer 1 n)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    Layer.BoundOn (splitPairLayer L).W (splitPairLayer L).b prev
      (layerFactor L.W L.b prev hprev) := by
  intro S T hS hT
  have hL := Layer.boundOn_layerFactor L.W L.b prev hprev
  have hL0 : submatrixNorm L.W {0} T ≤ layerFactor L.W L.b prev hprev := by
    exact hL {0} T (by simp [Admissible]) hT
  have homit := splitPairLayer_admissible_omit_zero L hS
  rcases homit with h0 | h1
  · have hsub : S ⊆ {1} := finset_subset_singleton_two (a := 1) (by
      simpa using h0)
    calc
      submatrixNorm (splitPairLayer L).W S T
          ≤ submatrixNorm (splitPairLayer L).W {1} T :=
            submatrixNorm_mono _ hsub subset_rfl
      _ = submatrixNorm L.W {0} T := submatrixNorm_splitPair_one L T
      _ ≤ layerFactor L.W L.b prev hprev := hL0
  · have hsub : S ⊆ {0} := finset_subset_singleton_two (a := 0) (by
      simpa using h1)
    calc
      submatrixNorm (splitPairLayer L).W S T
          ≤ submatrixNorm (splitPairLayer L).W {0} T :=
            submatrixNorm_mono _ hsub subset_rfl
      _ = submatrixNorm L.W {0} T := submatrixNorm_splitPair_zero L T
      _ ≤ layerFactor L.W L.b prev hprev := hL0

lemma splitReadout_W_zero_zero : (splitReadout 1).W 0 0 = 1 := by
  rw [splitReadout]
  change (match finSumFinEquiv.symm (0 : Fin 2) with
    | Sum.inl a => if (0 : Fin 1) = a then (1 : ℝ) else 0
    | Sum.inr a => if (0 : Fin 1) = a then (-1 : ℝ) else 0) = 1
  rw [symm_zero_two]
  simp

lemma splitReadout_W_zero_one : (splitReadout 1).W 0 1 = -1 := by
  rw [splitReadout]
  change (match finSumFinEquiv.symm (1 : Fin 2) with
    | Sum.inl a => if (0 : Fin 1) = a then (1 : ℝ) else 0
    | Sum.inr a => if (0 : Fin 1) = a then (-1 : ℝ) else 0) = -1
  rw [symm_one_two]
  simp

lemma splitReadout_row_sum_le_one (T : Finset (Fin 2))
    (hT : T ⊆ {0} ∨ T ⊆ {1}) (i : Fin 1) :
    (∑ j : {j // j ∈ T}, ((splitReadout 1).W i j.1) ^ 2) ≤ 1 := by
  rw [Finset.sum_coe_sort T (fun j => ((splitReadout 1).W i j) ^ 2)]
  rcases hT with hT0 | hT1
  · rw [finset_sum_subset_singleton_two hT0 (fun j => ((splitReadout 1).W i j) ^ 2)]
    split_ifs
    · fin_cases i
      simp [splitReadout_W_zero_zero]
    · norm_num
  · rw [finset_sum_subset_singleton_two hT1 (fun j => ((splitReadout 1).W i j) ^ 2)]
    split_ifs
    · fin_cases i
      simp [splitReadout_W_zero_one]
    · norm_num

lemma splitReadout_boundOn {n : ℕ} (L : Layer 1 n) :
    Layer.BoundOn (splitReadout 1).W (splitReadout 1).b
      (admissibleSets (splitPairLayer L).W (splitPairLayer L).b) 1 := by
  intro S T _ hTmem
  have hTadm : Admissible (splitPairLayer L).W (splitPairLayer L).b T := by
    simpa [admissibleSets] using hTmem
  have homit := splitPairLayer_admissible_omit_zero L hTadm
  have hTsub : T ⊆ {0} ∨ T ⊆ {1} := by
    rcases homit with h0 | h1
    · right
      exact finset_subset_singleton_two (a := 1) (by simpa using h0)
    · left
      exact finset_subset_singleton_two (a := 0) (by simpa using h1)
  unfold submatrixNorm
  refine Matrix.norm_le_of_row_orth
    ((splitReadout 1).W.submatrix
      (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1)) (by norm_num) ?_ ?_
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i
    change (∑ k : {k // k ∈ T}, ((splitReadout 1).W i.1 k.1) ^ 2) ≤ (1 : ℝ) ^ 2
    simpa using splitReadout_row_sum_le_one T hTsub i.1

lemma splitReadout_factor_le_one {n : ℕ} (L : Layer 1 n) :
    layerFactor (splitReadout 1).W (splitReadout 1).b
      (admissibleSets (splitPairLayer L).W (splitPairLayer L).b)
      (admissibleSets_nonempty _ _) ≤ 1 := by
  exact Layer.layerFactor_le_of_boundOn (splitReadout 1).W (splitReadout 1).b
    (admissibleSets (splitPairLayer L).W (splitPairLayer L).b)
    (admissibleSets (splitPairLayer L).W (splitPairLayer L).b)
    (admissibleSets_nonempty _ _) subset_rfl (splitReadout_boundOn L)

lemma split_factor_le_layerFactor {n : ℕ} (L : Layer 1 n)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor (splitPairLayer L).W (splitPairLayer L).b prev hprev *
      layerFactor (splitReadout 1).W (splitReadout 1).b
        (admissibleSets (splitPairLayer L).W (splitPairLayer L).b)
        (admissibleSets_nonempty _ _) ≤
      layerFactor L.W L.b prev hprev := by
  have hA : layerFactor (splitPairLayer L).W (splitPairLayer L).b prev hprev ≤
      layerFactor L.W L.b prev hprev :=
    Layer.layerFactor_le_of_boundOn (splitPairLayer L).W (splitPairLayer L).b
      prev prev hprev subset_rfl (splitPairLayer_boundOn L prev hprev)
  have hB := splitReadout_factor_le_one L
  have hA0 : 0 ≤ layerFactor (splitReadout 1).W (splitReadout 1).b
      (admissibleSets (splitPairLayer L).W (splitPairLayer L).b)
      (admissibleSets_nonempty _ _) :=
    Layer.layerFactor_nonneg _ _ _ _
  have hB0 : 0 ≤ layerFactor L.W L.b prev hprev :=
    Layer.layerFactor_nonneg _ _ _ _
  calc
    layerFactor (splitPairLayer L).W (splitPairLayer L).b prev hprev *
        layerFactor (splitReadout 1).W (splitReadout 1).b
          (admissibleSets (splitPairLayer L).W (splitPairLayer L).b)
          (admissibleSets_nonempty _ _)
        ≤ layerFactor L.W L.b prev hprev * 1 := mul_le_mul hA hB hA0 hB0
    _ = layerFactor L.W L.b prev hprev := mul_one _

noncomputable def padSplitOne {d : ℕ} : Net d 1 → Net d 1
  | Net.affine L => Net.relu (splitPairLayer L) (Net.affine (splitReadout 1))
  | Net.relu L rest => Net.relu L (padSplitOne rest)

lemma padSplitOne_depth {d : ℕ} : (net : Net d 1) →
    (padSplitOne net).depth = net.depth + 1
  | Net.affine L => by
      simp [padSplitOne, Net.depth]
  | Net.relu L rest => by
      simp [padSplitOne, Net.depth, padSplitOne_depth rest]

lemma padSplitOne_evalVec {d : ℕ} : (net : Net d 1) → (x : Fin d → ℝ) →
    Net.evalVec (padSplitOne net) x = Net.evalVec net x
  | Net.affine L, x => by
      simp [padSplitOne, Net.evalVec, split_pair_layer_apply_eval]
  | Net.relu L rest, x => by
      simp [padSplitOne, Net.evalVec, padSplitOne_evalVec rest]

lemma padSplitOne_width_le {d : ℕ} : (net : Net d 1) →
    (padSplitOne net).width ≤ max 2 net.width
  | Net.affine L => by
      simp [padSplitOne, Net.width, splitReadout]
      omega
  | Net.relu L rest => by
      have ih := padSplitOne_width_le rest
      simp only [padSplitOne, Net.width]
      omega

lemma padSplitOne_ssnppAux_le {d : ℕ} :
    (net : Net d 1) → (prev : Finset (Finset (Fin d))) → (hprev : prev.Nonempty) →
    Net.ssnppAux (padSplitOne net) prev hprev ≤ Net.ssnppAux net prev hprev
  | Net.affine L, prev, hprev => by
      simp only [padSplitOne, Net.ssnppAux]
      exact split_factor_le_layerFactor L prev hprev
  | Net.relu L rest, prev, hprev => by
      simp only [padSplitOne, Net.ssnppAux]
      have hih := padSplitOne_ssnppAux_le rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty _ _)
      have hfac0 : 0 ≤ layerFactor L.W L.b prev hprev :=
        Layer.layerFactor_nonneg _ _ _ _
      exact mul_le_mul_of_nonneg_left hih hfac0

lemma padSplitOne_ssnpp_le {d : ℕ} (net : Net d 1) :
    Net.ssnpp (padSplitOne net) ≤ Net.ssnpp net :=
  padSplitOne_ssnppAux_le net {Finset.univ} (singleton_univ_nonempty d)

noncomputable def padSplitToDepth {d : ℕ} (net : Net d 1) : ℕ → Net d 1
  | 0 => net
  | q + 1 => padSplitOne (padSplitToDepth net q)

lemma padSplitToDepth_depth {d : ℕ} (net : Net d 1) (q : ℕ) :
    (padSplitToDepth net q).depth = net.depth + q := by
  induction q with
  | zero => simp [padSplitToDepth]
  | succ q ih =>
      simp only [padSplitToDepth, padSplitOne_depth, ih]
      omega

lemma padSplitToDepth_evalVec {d : ℕ} (net : Net d 1) (q : ℕ) (x : Fin d → ℝ) :
    Net.evalVec (padSplitToDepth net q) x = Net.evalVec net x := by
  induction q with
  | zero => simp [padSplitToDepth]
  | succ q ih =>
      simp only [padSplitToDepth, padSplitOne_evalVec, ih]

lemma padSplitToDepth_width_le {d : ℕ} (net : Net d 1) (q : ℕ) :
    (padSplitToDepth net q).width ≤ max 2 net.width := by
  induction q with
  | zero => simp [padSplitToDepth]
  | succ q ih =>
      calc
        (padSplitToDepth net (q + 1)).width
            = (padSplitOne (padSplitToDepth net q)).width := rfl
        _ ≤ max 2 (padSplitToDepth net q).width := padSplitOne_width_le _
        _ ≤ max 2 (max 2 net.width) := max_le_max_left 2 ih
        _ = max 2 net.width := by omega

lemma padSplitToDepth_ssnpp_le {d : ℕ} (net : Net d 1) (q : ℕ) :
    Net.ssnpp (padSplitToDepth net q) ≤ Net.ssnpp net := by
  induction q with
  | zero => simp [padSplitToDepth]
  | succ q ih =>
      exact (padSplitOne_ssnpp_le (padSplitToDepth net q)).trans ih

end LipschitzNN
