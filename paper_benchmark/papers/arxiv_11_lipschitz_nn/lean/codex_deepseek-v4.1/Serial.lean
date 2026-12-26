import ActNet
import Gadgets

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Matrix

/-- Stacking an identity block above a matrix `A` has norm at most `sqrt (1 + ‖A‖^2)`. -/
lemma norm_stack_identity_le {m k : ℕ} (A : Matrix (Fin k) (Fin m) ℝ) :
    ‖Matrix.of (fun (i : Fin (m + k)) (j : Fin m) =>
      match finSumFinEquiv.symm i with
      | Sum.inl r => if r = j then (1 : ℝ) else 0
      | Sum.inr r => A r j)‖ ≤ Real.sqrt (1 + ‖A‖ ^ 2) := by
  classical
  let B : Matrix (Fin (m + k)) (Fin m) ℝ := Matrix.of fun i j =>
    match finSumFinEquiv.symm i with
    | Sum.inl r => if r = j then (1 : ℝ) else 0
    | Sum.inr r => A r j
  have h1 : 0 ≤ Real.sqrt (1 + ‖A‖ ^ 2) := Real.sqrt_nonneg _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ h1 ?_
  intro x
  change ‖Matrix.toEuclideanLin B x‖ ≤ Real.sqrt (1 + ‖A‖ ^ 2) * ‖x‖
  let y := Matrix.toEuclideanLin B x
  have hxnorm : 0 ≤ ‖x‖ := norm_nonneg x
  have hy_norm_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq y, EuclideanSpace.norm_sq_eq x]
    have hy := Fintype.sum_equiv finSumFinEquiv.symm
      (fun i : Fin (m + k) => ‖y.ofLp i‖ ^ 2)
      (fun i : Fin m ⊕ Fin k => match i with
        | Sum.inl r => ‖y.ofLp (finSumFinEquiv (Sum.inl r))‖ ^ 2
        | Sum.inr r => ‖y.ofLp (finSumFinEquiv (Sum.inr r))‖ ^ 2) (by
        intro i
        cases h : finSumFinEquiv.symm i with
        | inl r =>
            have hi : i = finSumFinEquiv (Sum.inl r) := by
              simpa using congrArg finSumFinEquiv h
            rw [hi]
        | inr r =>
            have hi : i = finSumFinEquiv (Sum.inr r) := by
              simpa using congrArg finSumFinEquiv h
            rw [hi])
    rw [hy, Fintype.sum_sum_type]
    have hleft : (∑ i : Fin m, ‖y.ofLp (finSumFinEquiv (Sum.inl i))‖ ^ 2) =
        ∑ i : Fin m, ‖x.ofLp i‖ ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hBrow : B (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin k)) =
          fun j : Fin m => if i = j then (1 : ℝ) else 0 := by
        ext j
        simp only [B, Matrix.of_apply]
        have hsym : finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin k)) =
            (Sum.inl i : Fin m ⊕ Fin k) :=
          Equiv.symm_apply_apply _ _
        simp
      have : y.ofLp (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin k)) = x.ofLp i := by
        simp only [y, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec, dotProduct, hBrow]
        simp
      rw [this]
    have hright : (∑ i : Fin k, ‖y.ofLp (finSumFinEquiv (Sum.inr i))‖ ^ 2) =
        ∑ i : Fin k, ‖(Matrix.toEuclideanLin A x).ofLp i‖ ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hBrow : B (finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin k)) = A i := by
        ext j
        simp only [B, Matrix.of_apply]
        have hsym : finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin k)) =
            (Sum.inr i : Fin m ⊕ Fin k) :=
          Equiv.symm_apply_apply _ _
        simp
      have : y.ofLp (finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin k)) =
          (Matrix.toEuclideanLin A x).ofLp i := by
        simp only [y, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec, dotProduct, hBrow]
      rw [this]
    rw [hleft, hright]
    rw [EuclideanSpace.norm_sq_eq (Matrix.toEuclideanLin A x)]
  have hA : ‖Matrix.toEuclideanLin A x‖ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x
  have hsq : ‖y‖ ^ 2 ≤ (1 + ‖A‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [hy_norm_sq]
    have hA2 : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
      exact sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin A x), norm_nonneg A, hxnorm]) hA
    nlinarith [sq_nonneg ‖x‖]
  have hroot : Real.sqrt (1 + ‖A‖ ^ 2) ^ 2 = 1 + ‖A‖ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
  have hrhs : (Real.sqrt (1 + ‖A‖ ^ 2) * ‖x‖) ^ 2 = (1 + ‖A‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [mul_pow, hroot]
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hrhs0 : 0 ≤ Real.sqrt (1 + ‖A‖ ^ 2) * ‖x‖ := mul_nonneg h1 hxnorm
  exact (sq_le_sq₀ hy0 hrhs0).mp (by rw [hrhs]; exact hsq)

end Matrix

namespace Layer

/-- First `p` coordinates of a concatenated vector. -/
noncomputable def headPart (p n : ℕ) (x : Fin (p + n) → ℝ) : Fin p → ℝ :=
  fun i => x (Fin.castAdd n i)

/-- Last `n` coordinates of a concatenated vector. -/
noncomputable def tailPart (p n : ℕ) (x : Fin (p + n) → ℝ) : Fin n → ℝ :=
  fun j => x (Fin.natAdd p j)

/-- Matrix rows of `finSumFinEquiv` projection selecting the last `d` coordinates. -/
noncomputable def tailProj (q d : ℕ) : Matrix (Fin d) (Fin (q + d)) ℝ :=
  Matrix.of fun l j => if j = Fin.natAdd q l then 1 else 0

lemma tailProj_mulVec (q d : ℕ) (x : Fin (q + d) → ℝ) :
    tailProj q d *ᵥ x = tailPart q d x := by
  ext l
  simp [tailProj, tailPart, Matrix.mulVec, dotProduct]

/-- Embed a scalar-network first layer into a global state, retaining the full state. -/
noncomputable def embedFirst (q d w : ℕ) (L : Layer w d) : Layer (q + d + w) (q + d) where
  W := Matrix.of fun i j =>
    match finSumFinEquiv.symm i with
    | Sum.inl r => if r = j then 1 else 0
    | Sum.inr r => (L.W * tailProj q d) r j
  b := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl _ => 0
    | Sum.inr r => L.b r

/-- Embed a scalar layer after a persistent state. -/
noncomputable def embedNext (p w₁ w₂ : ℕ) (L : Layer w₂ w₁) : Layer (p + w₂) (p + w₁) where
  W := Layer.blockDiagFin (1 : Matrix (Fin p) (Fin p) ℝ) L.W
  b := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl _ => 0
    | Sum.inr r => L.b r

/-- Merge a scalar final layer into a persistent state, adding its output to accumulator `acc`. -/
noncomputable def mergeAcc (p w : ℕ) (acc : Fin p) (L : Layer 1 w) : Layer p (p + w) where
  W := Matrix.of fun i j =>
    match finSumFinEquiv.symm j with
    | Sum.inl s => if s = i then 1 else 0
    | Sum.inr k => if i = acc then L.W 0 k else 0
  b := fun i => if i = acc then L.b 0 else 0

/-- Add an affine readout of the last `d` coordinates to accumulator `acc`. -/
noncomputable def mergeTailAcc (q d : ℕ) (acc : Fin (q + d)) (L : Layer 1 d) :
    Layer (q + d) (q + d) where
  W := Matrix.of fun i j =>
    (if j = i then (1 : ℝ) else 0) +
      if i = acc then (L.W * tailProj q d) 0 j else 0
  b := fun i => if i = acc then L.b 0 else 0

lemma embedFirst_apply {q d w : ℕ} (L : Layer w d) (x : Fin (q + d) → ℝ) :
    (embedFirst q d w L).apply x = finConcat x (L.apply (tailPart q d x)) := by
  ext i
  cases hi : finSumFinEquiv.symm i with
  | inl r =>
      have hi' : i = finSumFinEquiv (Sum.inl r) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp [Layer.apply, finConcat, embedFirst, Matrix.mulVec, dotProduct]
  | inr r =>
      have hi' : i = Fin.natAdd (q + d) r := by
        have hi_eq : i = finSumFinEquiv (Sum.inr r) := by
          rw [← hi, Equiv.apply_symm_apply]
        have hnat : Fin.natAdd (q + d) r = finSumFinEquiv (Sum.inr r) := by
          simpa using congrArg finSumFinEquiv
            (symm_finSumFinEquiv_inr (m := q + d) (n := w) r)
        exact hi_eq.trans hnat.symm
      rw [hi']
      have hrow : (embedFirst q d w L).W (Fin.natAdd (q + d) r) =
          (L.W * tailProj q d) r := by
        ext j
        simp [embedFirst, symm_finSumFinEquiv_inr]
      have hb : (embedFirst q d w L).b (Fin.natAdd (q + d) r) = L.b r := by
        simp [embedFirst, symm_finSumFinEquiv_inr]
      have hmul : ((embedFirst q d w L).W *ᵥ x) (Fin.natAdd (q + d) r) =
          ((L.W * tailProj q d) *ᵥ x) r := by
        simp only [Matrix.mulVec, dotProduct, hrow]
      simp only [Layer.apply, Pi.add_apply, hrow, hb, finConcat,
        symm_finSumFinEquiv_inr]
      rw [hmul]
      congr 1
      rw [← Matrix.mulVec_mulVec, tailProj_mulVec]

lemma embedNext_apply {p w₁ w₂ : ℕ} (L : Layer w₂ w₁) (x : Fin (p + w₁) → ℝ) :
    (embedNext p w₁ w₂ L).apply x =
      finConcat (headPart p w₁ x) (L.apply (tailPart p w₁ x)) := by
  rw [Layer.apply]
  conv_lhs => rw [finConcat_eta x]
  change Layer.blockDiagFin (1 : Matrix (Fin p) (Fin p) ℝ) L.W *ᵥ
      Layer.finConcat (fun i : Fin p => x (Fin.castAdd w₁ i))
        (fun j : Fin w₁ => x (Fin.natAdd p j)) +
      (fun i : Fin (p + w₂) => match finSumFinEquiv.symm i with
        | Sum.inl _ => 0
        | Sum.inr r => L.b r) =
    finConcat (headPart p w₁ x) (fun i : Fin w₂ => (L.W *ᵥ tailPart p w₁ x) i + L.b i)
  rw [Layer.blockDiagFin_mulVec]
  ext i
  cases hi : finSumFinEquiv.symm i with
  | inl r =>
      have hi' : i = finSumFinEquiv (Sum.inl r) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp [finConcat, headPart, Matrix.one_mulVec]
  | inr r =>
      have hi' : i = finSumFinEquiv (Sum.inr r) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp [finConcat, tailPart]
      rfl

lemma mergeAcc_apply {p w : ℕ} (acc : Fin p) (L : Layer 1 w)
    (x : Fin (p + w) → ℝ) :
    (mergeAcc p w acc L).apply x =
      fun i => headPart p w x i +
        if i = acc then L.apply (tailPart p w x) 0 else 0 := by
  ext i
  simp only [Layer.apply, mergeAcc, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
  have hsum : (∑ j : Fin (p + w),
      (match finSumFinEquiv.symm j with
        | Sum.inl s => if s = i then (1 : ℝ) else 0
        | Sum.inr k => if i = acc then L.W 0 k else 0) * x j) =
      (∑ s : Fin p, (if s = i then (1 : ℝ) else 0) * x (Fin.castAdd w s)) +
      (∑ k : Fin w, (if i = acc then L.W 0 k else 0) * x (Fin.natAdd p k)) := by
    rw [Fintype.sum_equiv finSumFinEquiv.symm
      (fun j : Fin (p + w) => (match finSumFinEquiv.symm j with
        | Sum.inl s => if s = i then (1 : ℝ) else 0
        | Sum.inr k => if i = acc then L.W 0 k else 0) * x j)
      (fun u : Fin p ⊕ Fin w => match u with
        | Sum.inl s => (if s = i then (1 : ℝ) else 0) * x (Fin.castAdd w s)
        | Sum.inr k => (if i = acc then L.W 0 k else 0) * x (Fin.natAdd p k)) ?_]
    · rw [Fintype.sum_sum_type]
    · intro j
      cases hj : finSumFinEquiv.symm j with
      | inl s =>
          have hj' : j = Fin.castAdd w s := by
            have hj_eq : j = finSumFinEquiv (Sum.inl s) := by
              simpa using congrArg finSumFinEquiv hj
            have hcast : Fin.castAdd w s = finSumFinEquiv (Sum.inl s) := by
              simpa using congrArg finSumFinEquiv (symm_finSumFinEquiv_inl (m := p) (n := w) s)
            exact hj_eq.trans hcast.symm
          rw [hj']
          simp [symm_finSumFinEquiv_inl]
      | inr k =>
          have hj' : j = Fin.natAdd p k := by
            have hj_eq : j = finSumFinEquiv (Sum.inr k) := by
              simpa using congrArg finSumFinEquiv hj
            have hcast : Fin.natAdd p k = finSumFinEquiv (Sum.inr k) := by
              simpa using congrArg finSumFinEquiv (symm_finSumFinEquiv_inr (m := p) (n := w) k)
            exact hj_eq.trans hcast.symm
          rw [hj']
          simp [symm_finSumFinEquiv_inr]
  rw [hsum]
  have hstate : (∑ s : Fin p, (if s = i then (1 : ℝ) else 0) * x (Fin.castAdd w s)) =
      x (Fin.castAdd w i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hsi
      have hne : s ≠ i := hsi
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  have hscalar : (∑ k : Fin w, (if i = acc then L.W 0 k else (0 : ℝ)) *
        x (Fin.natAdd p k)) =
      if i = acc then (L.W *ᵥ tailPart p w x) 0 else 0 := by
    split_ifs with h
    · simp [Matrix.mulVec, dotProduct, tailPart]
    · simp
  rw [hstate, hscalar]
  by_cases h : i = acc
  · subst h
    simp only [if_true, headPart, Layer.apply]
    rw [add_assoc]
    rfl
  · simp [h, headPart]

lemma mergeTailAcc_apply {q d : ℕ} (acc : Fin (q + d)) (L : Layer 1 d)
    (x : Fin (q + d) → ℝ) :
    (mergeTailAcc q d acc L).apply x =
      fun i => x i + if i = acc then L.apply (tailPart q d x) 0 else 0 := by
  ext i
  simp only [Layer.apply, mergeTailAcc, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
  have hsplit : (∑ j : Fin (q + d),
      ((if j = i then (1 : ℝ) else 0) +
        if i = acc then (L.W * tailProj q d) 0 j else 0) * x j) =
      (∑ j : Fin (q + d), (if j = i then (1 : ℝ) else 0) * x j) +
      (if i = acc then ∑ j : Fin (q + d), (L.W * tailProj q d) 0 j * x j else 0) := by
    calc
      (∑ j : Fin (q + d),
          ((if j = i then (1 : ℝ) else 0) +
            if i = acc then (L.W * tailProj q d) 0 j else 0) * x j)
          = ∑ j : Fin (q + d),
              ((if j = i then (1 : ℝ) else 0) * x j +
                (if i = acc then (L.W * tailProj q d) 0 j else 0) * x j) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [add_mul]
      _ = (∑ j : Fin (q + d), (if j = i then (1 : ℝ) else 0) * x j) +
            (∑ j : Fin (q + d),
              (if i = acc then (L.W * tailProj q d) 0 j else 0) * x j) :=
            Finset.sum_add_distrib
      _ = (∑ j : Fin (q + d), (if j = i then (1 : ℝ) else 0) * x j) +
            (if i = acc then ∑ j : Fin (q + d), (L.W * tailProj q d) 0 j * x j else 0) := by
            congr 1
            split_ifs with h
            · simp
            · simp
  rw [hsplit]
  have h1 : (∑ j : Fin (q + d), (if j = i then (1 : ℝ) else 0) * x j) = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  rw [h1]
  by_cases h : i = acc
  · subst h
    simp only [if_true]
    have hmul : (∑ j : Fin (q + d), (L.W * tailProj q d) 0 j * x j) =
        (L.W *ᵥ tailPart q d x) 0 := by
      calc
        (∑ j : Fin (q + d), (L.W * tailProj q d) 0 j * x j) =
            ((L.W * tailProj q d) *ᵥ x) 0 := rfl
        _ = (L.W *ᵥ (tailProj q d *ᵥ x)) 0 := by rw [← Matrix.mulVec_mulVec]
        _ = (L.W *ᵥ tailPart q d x) 0 := by rw [tailProj_mulVec]
    rw [hmul]
    rw [add_assoc]
    rfl
  · simp [h]

end Layer

end LipschitzNN

namespace LipschitzNN

namespace Matrix

lemma norm_selector_rows_le {m : ℕ} (S : Finset (Fin m)) :
    ‖Matrix.of (fun (r : Fin m) (i : {i // i ∈ S}) =>
      if r = i.1 then (1 : ℝ) else 0)‖ ≤ 1 := by
  classical
  let R : Matrix (Fin m) {i // i ∈ S} ℝ :=
    Matrix.of fun r i => if r = i.1 then 1 else 0
  refine norm_le_of_row_orth R (by norm_num) ?_ ?_
  · intro r s hrs
    apply Finset.sum_eq_zero
    intro i _
    by_cases hri : r = i.1 <;> by_cases hsi : s = i.1
    · exact False.elim (hrs (hri.trans hsi.symm))
    · simp [R, hri, hsi]
    · simp [R, hri, hsi]
    · simp [R, hri, hsi]
  · intro r
    by_cases hr : r ∈ S
    · have hsum : (∑ i : {i // i ∈ S}, (R r i) ^ 2) = 1 := by
        rw [Finset.sum_eq_single (⟨r, hr⟩ : {i // i ∈ S})]
        · simp [R]
        · intro i _ hne
          have : r ≠ i.1 := by
            intro h
            apply hne
            exact Subtype.ext h.symm
          simp [R, this]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hsum]
      norm_num
    · have hsum : (∑ i : {i // i ∈ S}, (R r i) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have : r ≠ i.1 := by
          intro h
          exact hr (h ▸ i.2)
        simp [R, this]
      rw [hsum]
      norm_num

lemma norm_selector_cols_le {n : ℕ} (T : Finset (Fin n)) :
    ‖Matrix.of (fun (j : {j // j ∈ T}) (c : Fin n) =>
      if j.1 = c then (1 : ℝ) else 0)‖ ≤ 1 := by
  classical
  let C : Matrix {j // j ∈ T} (Fin n) ℝ :=
    Matrix.of fun j c => if j.1 = c then 1 else 0
  refine norm_le_of_row_orth C (by norm_num) ?_ ?_
  · intro j k hjk
    apply Finset.sum_eq_zero
    intro c _
    by_cases hjc : j.1 = c <;> by_cases hkc : k.1 = c
    · apply False.elim
      apply hjk
      exact Subtype.ext (hjc.trans hkc.symm)
    · simp [C, hjc, hkc]
    · simp [C, hjc, hkc]
    · simp [C, hjc, hkc]
  · intro j
    rw [Finset.sum_eq_single j.1]
    · simp [C]
    · intro c _ hne
      have : j.1 ≠ c := Ne.symm hne
      simp [C, this]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))

lemma norm_colMask_rowMask_eq_submatrixNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ‖Layer.colMask T (Layer.rowMask S A)‖ = submatrixNorm A S T := by
  classical
  let B : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)
  let R : Matrix (Fin m) {i // i ∈ S} ℝ :=
    Matrix.of fun r i => if r = i.1 then 1 else 0
  let C : Matrix {j // j ∈ T} (Fin n) ℝ :=
    Matrix.of fun j c => if j.1 = c then 1 else 0
  have hfac : Layer.colMask T (Layer.rowMask S A) = R * B * C := by
    ext r c
    symm
    change (R * B * C) r c = _
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    by_cases hr : r ∈ S
    · have hrowR : (∑ i : {i // i ∈ S}, R r i * (B * C) i c) = (B * C) ⟨r, hr⟩ c := by
        rw [Finset.sum_eq_single (⟨r, hr⟩ : {i // i ∈ S})]
        · simp [R]
        · intro i _ hne
          have : r ≠ i.1 := fun h => hne (Subtype.ext h.symm)
          simp [R, this]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hrowR, Matrix.mul_apply]
      by_cases hc : c ∈ T
      · have hcolC : (∑ j : {j // j ∈ T}, B ⟨r, hr⟩ j * C j c) =
            B ⟨r, hr⟩ ⟨c, hc⟩ := by
          rw [Finset.sum_eq_single (⟨c, hc⟩ : {j // j ∈ T})]
          · simp [C]
          · intro j _ hne
            have : j.1 ≠ c := fun h => hne (Subtype.ext h)
            simp [C, this]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        rw [hcolC]
        simp [Layer.colMask, Layer.rowMask, B, hr, hc]
      · have hcolC : (∑ j : {j // j ∈ T}, B ⟨r, hr⟩ j * C j c) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have : j.1 ≠ c := fun h => hc (h ▸ j.2)
          simp [C, this]
        rw [hcolC]
        simp [Layer.colMask, Layer.rowMask, hr, hc]
    · have hrowR : (∑ i : {i // i ∈ S}, R r i * (B * C) i c) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have : r ≠ i.1 := fun h => hr (h ▸ i.2)
        simp [R, this]
      rw [hrowR]
      simp [Layer.colMask, Layer.rowMask, hr]
  rw [hfac]
  have hR := norm_selector_rows_le S
  have hC := norm_selector_cols_le T
  have hB : ‖B‖ = submatrixNorm A S T := rfl
  have hupper : ‖R * B * C‖ ≤ submatrixNorm A S T := by
    calc
      ‖R * B * C‖ = ‖(R * B) * C‖ := rfl
      _ ≤ ‖R * B‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖R‖ * ‖B‖) * ‖C‖ := by
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖B‖) * 1 := by
        have hRB : ‖R‖ * ‖B‖ ≤ 1 * ‖B‖ :=
          mul_le_mul_of_nonneg_right hR (norm_nonneg B)
        have hRC : (‖R‖ * ‖B‖) * ‖C‖ ≤ (1 * ‖B‖) * 1 := by
          refine mul_le_mul hRB hC (norm_nonneg C) ?_
          nlinarith [norm_nonneg B]
        exact hRC
      _ = submatrixNorm A S T := by simp [hB]
  have hlower : submatrixNorm A S T ≤ ‖Layer.colMask T (Layer.rowMask S A)‖ := by
    let M := Layer.colMask T (Layer.rowMask S A)
    have hrow := Matrix.norm_rowsub_le M S
    have hcol := Matrix.norm_colsub_le (M.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id) T
    have hsub : (M.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id).submatrix
        _root_.id (fun j : {j // j ∈ T} => j.1) = B := by
      ext i j
      simp [M, B, Layer.colMask, Layer.rowMask, Matrix.submatrix_apply]
    have hnorm := hcol.trans hrow
    rw [hsub] at hnorm
    exact hnorm
  have hlower' : submatrixNorm A S T ≤ ‖R * B * C‖ := by
    simpa [hfac] using hlower
  exact le_antisymm hupper hlower'

end Matrix

end LipschitzNN

namespace LipschitzNN

namespace Matrix

lemma norm_rowMask_le {m n : ℕ} (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Layer.rowMask S A‖ ≤ ‖A‖ := by
  classical
  let D : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal (fun i => if i ∈ S then (1 : ℝ) else 0)
  have hD : ‖D‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    by_cases hi : i ∈ S <;> simp [D, hi]
  have hEq : Layer.rowMask S A = D * A := by
    ext i j
    by_cases hi : i ∈ S <;> simp [D, Layer.rowMask, hi, Matrix.diagonal_mul]
  rw [hEq]
  exact (Matrix.l2_opNorm_mul D A).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg A) |>.trans_eq (one_mul _))

lemma norm_colMask_le {m n : ℕ} (T : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Layer.colMask T A‖ ≤ ‖A‖ := by
  classical
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun j => if j ∈ T then (1 : ℝ) else 0)
  have hD : ‖D‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro j
    by_cases hj : j ∈ T <;> simp [D, hj]
  have hEq : Layer.colMask T A = A * D := by
    ext i j
    by_cases hj : j ∈ T <;> simp [D, Layer.colMask, hj, Matrix.mul_diagonal]
  rw [hEq]
  exact (Matrix.l2_opNorm_mul A D).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg A) |>.trans_eq (mul_one _))

lemma fullBound_of_norm_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {g : ℝ}
    (h : ‖A‖ ≤ g) : Layer.FullBound A g := by
  refine ⟨norm_nonneg A |>.trans h, ?_⟩
  intro S T
  exact (norm_colMask_le T (Layer.rowMask S A)).trans ((norm_rowMask_le S A).trans h)

end Matrix

namespace Layer

lemma tailProj_norm_le (q d : ℕ) : ‖tailProj q d‖ ≤ 1 := by
  classical
  let P : Matrix (Fin d) (Fin (q + d)) ℝ := tailProj q d
  refine Matrix.norm_le_of_row_orth P (by norm_num) ?_ ?_
  · intro i j hij
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : k = Fin.natAdd q i
    · have hjk : k ≠ Fin.natAdd q j := by
        intro h
        have h' : Fin.natAdd q i = Fin.natAdd q j := hik.symm.trans h
        exact hij ((Fin.natAdd_inj q).mp h')
      simp [P, tailProj, hik, hjk, hij]
    · simp [P, tailProj, hik]
  · intro i
    rw [Finset.sum_eq_single (Fin.natAdd q i)]
    · simp [P, tailProj]
    · intro k _ hki
      simp [P, tailProj, hki]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))

lemma fullBound_scale {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {g c : ℝ}
    (h : FullBound A g) : FullBound (c • A) (|c| * g) := by
  refine ⟨mul_nonneg (abs_nonneg c) h.1, ?_⟩
  intro S T
  have hmask : colMask T (rowMask S (c • A)) = c • colMask T (rowMask S A) := by
    ext i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ T <;>
      simp [rowMask, colMask, hi, hj]
  rw [hmask, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.2 S T) (abs_nonneg c)

lemma fullBound_embedFirst {q d w : ℕ} {L : Layer w d} {g : ℝ} (hg0 : 0 ≤ g)
    (hL : FullBound L.W g) :
    FullBound (embedFirst q d w L).W (Real.sqrt (1 + g ^ 2)) := by
  classical
  let A : Matrix (Fin w) (Fin (q + d)) ℝ := L.W * tailProj q d
  have hA : ‖A‖ ≤ g := by
    calc
      ‖A‖ ≤ ‖L.W‖ * ‖tailProj q d‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ g * 1 := by
        refine mul_le_mul ?_ (tailProj_norm_le q d) (norm_nonneg _) hg0
        have hW : ‖L.W‖ ≤ g := by
          have h := hL.2 Finset.univ Finset.univ
          simpa only [Layer.rowMask_univ, Layer.colMask_univ] using h
        exact hW
      _ = g := mul_one g
  have hstack : ‖(embedFirst q d w L).W‖ ≤ Real.sqrt (1 + ‖A‖ ^ 2) := by
    have hEq : (embedFirst q d w L).W =
        Matrix.of (fun (i : Fin ((q + d) + w)) (j : Fin (q + d)) =>
          match finSumFinEquiv.symm i with
          | Sum.inl r => if r = j then (1 : ℝ) else 0
          | Sum.inr r => A r j) := by
      ext i j
      rfl
    rw [hEq]
    convert Matrix.norm_stack_identity_le (m := q + d) (k := w) A using 3
    ext i j
    cases h : finSumFinEquiv.symm i <;> simp
  have hAg : ‖A‖ ^ 2 ≤ g ^ 2 := by
    exact sq_le_sq' (by linarith [norm_nonneg A, hg0]) hA
  have hroot : Real.sqrt (1 + ‖A‖ ^ 2) ≤ Real.sqrt (1 + g ^ 2) := by
    exact Real.sqrt_le_sqrt (by linarith)
  exact Matrix.fullBound_of_norm_le (hstack.trans hroot)

lemma fullBound_embedNext {p w₁ w₂ : ℕ} {L : Layer w₂ w₁} {g : ℝ} (hg1 : 1 ≤ g)
    (hL : FullBound L.W g) :
    FullBound (embedNext p w₁ w₂ L).W g := by
  have h := Layer.fullBound_blockDiag (A := (1 : Matrix (Fin p) (Fin p) ℝ))
    (B := L.W) (g₁ := 1) (g₂ := g) (fullBound_id p) hL
  simpa [embedNext, max_eq_right hg1] using h

lemma fullBound_mergeAcc (p w : ℕ) (acc : Fin p) (L : Layer 1 w) {g : ℝ}
    (hL : FullBound L.W g) :
    FullBound (mergeAcc p w acc L).W (1 + g) := by
  classical
  let P : Matrix (Fin p) (Fin (p + w)) ℝ :=
    Matrix.of fun i j => if j = Fin.castAdd w i then (1 : ℝ) else 0
  let E : Matrix (Fin p) (Fin (p + w)) ℝ :=
    Matrix.of fun i j => if i = acc then (L.W * tailProj p w) 0 j else 0
  have hP : ‖P‖ ≤ 1 := by
    refine Matrix.norm_le_of_row_orth P (by norm_num) ?_ ?_
    · intro i k hik
      apply Finset.sum_eq_zero
      intro j _
      by_cases hji : j = Fin.castAdd w i
      · have hjk : j ≠ Fin.castAdd w k := by
          intro h
          apply hik
          exact Fin.castAdd_inj.mp (hji.symm.trans h)
        simp [P, hji, hjk, hik]
      · simp [P, hji]
    · intro i
      rw [Finset.sum_eq_single (Fin.castAdd w i)]
      · simp [P]
      · intro j _ hji
        simp [P, hji]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
  have hE : ‖E‖ ≤ g := by
    have hLnorm : ‖L.W‖ ≤ g := by
      have h := hL.2 Finset.univ Finset.univ
      simpa only [Layer.rowMask_univ, Layer.colMask_univ] using h
    have hP : ‖L.W * tailProj p w‖ ≤ g := by
      calc
        ‖L.W * tailProj p w‖ ≤ ‖L.W‖ * ‖tailProj p w‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ g * 1 := mul_le_mul hLnorm (tailProj_norm_le p w) (norm_nonneg _) hL.1
        _ = g := mul_one g
    let R : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ => if i = acc then 1 else 0
    have hEeq : E = R * (L.W * tailProj p w) := by
      ext i j
      by_cases hi : i = acc
      · subst hi
        simp [E, R, Matrix.mul_apply]
      · simp [E, R, Matrix.mul_apply, hi]
    have hR : ‖R‖ ≤ 1 := by
      refine Matrix.norm_le_of_col_orth R (by norm_num) ?_ ?_
      · intro j k hjk
        exact False.elim (hjk (Subsingleton.elim j k))
      · intro j
        rw [Finset.sum_eq_single acc]
        · simp [R]
        · intro i _ hne
          simp [R, hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
    rw [hEeq]
    calc
      ‖R * (L.W * tailProj p w)‖ ≤ ‖R‖ * ‖L.W * tailProj p w‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * g := mul_le_mul hR hP (norm_nonneg _) (by norm_num)
      _ = g := one_mul g
  have hEq : (mergeAcc p w acc L).W = P + E := by
    ext i j
    have htail_cast (s : Fin p) : (L.W * tailProj p w) 0 (Fin.castAdd w s) = 0 := by
      simp only [Matrix.mul_apply, tailProj, Matrix.of_apply]
      apply Finset.sum_eq_zero
      intro l _
      have hne : Fin.castAdd w s ≠ Fin.natAdd p l := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp [hne]
    have htail_nat (k : Fin w) : (L.W * tailProj p w) 0 (Fin.natAdd p k) = L.W 0 k := by
      simp only [Matrix.mul_apply, tailProj, Matrix.of_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        have hne : Fin.natAdd p k ≠ Fin.natAdd p l := by
          intro h
          exact hlk (Fin.natAdd_inj p |>.mp h).symm
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    cases hj : finSumFinEquiv.symm j with
    | inl s =>
        have hj' : j = Fin.castAdd w s := by
          have hj_eq : j = finSumFinEquiv (Sum.inl s) := by
            simpa using congrArg finSumFinEquiv hj
          have hcast : Fin.castAdd w s = finSumFinEquiv (Sum.inl s) := by
            simpa using congrArg finSumFinEquiv (symm_finSumFinEquiv_inl (m := p) (n := w) s)
          exact hj_eq.trans hcast.symm
        rw [hj']
        have hE0 : E i (Fin.castAdd w s) = 0 := by
          simp [E, htail_cast s]
        simp only [mergeAcc, Matrix.of_apply, symm_finSumFinEquiv_inl]
        change (if s = i then (1 : ℝ) else 0) =
          P i (Fin.castAdd w s) + E i (Fin.castAdd w s)
        rw [hE0]
        simp [P]
    | inr k =>
        have hj' : j = Fin.natAdd p k := by
          have hj_eq : j = finSumFinEquiv (Sum.inr k) := by
            simpa using congrArg finSumFinEquiv hj
          have hcast : Fin.natAdd p k = finSumFinEquiv (Sum.inr k) := by
            simpa using congrArg finSumFinEquiv (symm_finSumFinEquiv_inr (m := p) (n := w) k)
          exact hj_eq.trans hcast.symm
        rw [hj']
        have hnecast : Fin.natAdd p k ≠ Fin.castAdd w i := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        have hP0 : P i (Fin.natAdd p k) = 0 := by simp [P, hnecast]
        have hEn : E i (Fin.natAdd p k) = if i = acc then L.W 0 k else 0 := by
          split_ifs with hi
          · simp [E, hi, htail_nat k]
          · simp [E, hi]
        simp only [mergeAcc, Matrix.of_apply, symm_finSumFinEquiv_inr]
        change (if i = acc then L.W 0 k else 0) =
          P i (Fin.natAdd p k) + E i (Fin.natAdd p k)
        rw [hP0, hEn]
        simp
  rw [hEq]
  have hnorm : ‖P + E‖ ≤ 1 + g :=
    (norm_add_le P E).trans (add_le_add hP hE)
  exact Matrix.fullBound_of_norm_le hnorm

lemma fullBound_mergeTailAcc {q d : ℕ} (acc : Fin (q + d)) (L : Layer 1 d) {g : ℝ}
    (hL : FullBound L.W g) :
    FullBound (mergeTailAcc q d acc L).W (1 + g) := by
  classical
  let E : Matrix (Fin (q + d)) (Fin (q + d)) ℝ :=
    Matrix.of fun i j => if i = acc then (L.W * tailProj q d) 0 j else 0
  have hE : ‖E‖ ≤ g := by
    have hLnorm : ‖L.W‖ ≤ g := by
      have h := hL.2 Finset.univ Finset.univ
      simpa only [Layer.rowMask_univ, Layer.colMask_univ] using h
    have hP : ‖L.W * tailProj q d‖ ≤ g := by
      calc
        ‖L.W * tailProj q d‖ ≤ ‖L.W‖ * ‖tailProj q d‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ g * 1 := mul_le_mul hLnorm (tailProj_norm_le q d) (norm_nonneg _) hL.1
        _ = g := mul_one g
    let R : Matrix (Fin (q + d)) (Fin 1) ℝ := Matrix.of fun i _ => if i = acc then 1 else 0
    have hEeq : E = R * (L.W * tailProj q d) := by
      ext i j
      by_cases hi : i = acc
      · subst hi
        simp [E, R, Matrix.mul_apply]
      · simp [E, R, Matrix.mul_apply, hi]
    have hR : ‖R‖ ≤ 1 := by
      refine Matrix.norm_le_of_col_orth R (by norm_num) ?_ ?_
      · intro j k hjk
        exact False.elim (hjk (Subsingleton.elim j k))
      · intro j
        rw [Finset.sum_eq_single acc]
        · simp [R]
        · intro i _ hne
          simp [R, hne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
    rw [hEeq]
    calc
      ‖R * (L.W * tailProj q d)‖ ≤ ‖R‖ * ‖L.W * tailProj q d‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * g := mul_le_mul hR hP (norm_nonneg _) (by norm_num)
      _ = g := one_mul g
  have hEq : (mergeTailAcc q d acc L).W = (1 : Matrix (Fin (q + d)) (Fin (q + d)) ℝ) + E := by
    ext i j
    simp [mergeTailAcc, E, Matrix.one_apply, eq_comm]
  rw [hEq]
  have hnorm : ‖((1 : Matrix (Fin (q + d)) (Fin (q + d)) ℝ) + E)‖ ≤ 1 + g := by
    calc
      ‖(1 : Matrix (Fin (q + d)) (Fin (q + d)) ℝ) + E‖ ≤ ‖(1 : Matrix _ _ ℝ)‖ + ‖E‖ := norm_add_le _ _
      _ ≤ 1 + g := by
        have h1 : ‖(1 : Matrix (Fin (q + d)) (Fin (q + d)) ℝ)‖ ≤ 1 := by
          simpa [Layer.id] using (Layer.fullBound_id (q + d)).2 Finset.univ Finset.univ
        linarith
  exact Matrix.fullBound_of_norm_le hnorm

end Layer

end LipschitzNN
