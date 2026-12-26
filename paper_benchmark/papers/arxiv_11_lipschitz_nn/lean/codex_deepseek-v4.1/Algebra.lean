import Global

set_option maxHeartbeats 1000000

open scoped Matrix Matrix.Norms.L2Operator
open Set BigOperators

namespace LipschitzNN

namespace Matrix

/-- Restricting rows to a subset cannot increase the Euclidean operator norm. -/
lemma norm_rowsub_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (S : Finset m) :
    ‖A.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id‖ ≤ ‖A‖ := by
  classical
  let Q : Matrix {i // i ∈ S} m ℝ := fun i j => if j = i.1 then 1 else 0
  have hQ : ‖Q‖ ≤ 1 := by
    apply Matrix.norm_le_of_row_orth Q (by norm_num : (0 : ℝ) ≤ 1)
    · intro i j hij
      apply Finset.sum_eq_zero
      intro k _
      have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp only [Q]
      by_cases hik : k = i.1
      · have hjk : k ≠ j.1 := by rw [hik]; exact hne
        rw [if_pos hik, if_neg hjk]
        simp
      · rw [if_neg hik]
        simp
    · intro i
      rw [Finset.sum_eq_single i.1]
      · simp [Q]
      · intro j _ hji
        simp [Q, hji]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i.1))
  have hsub : A.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id = Q * A := by
    ext i j
    simp [Q, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hsub]
  calc
    ‖Q * A‖ ≤ ‖Q‖ * ‖A‖ := Matrix.l2_opNorm_mul Q A
    _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hQ (norm_nonneg A)
    _ = ‖A‖ := one_mul _


lemma norm_reindex_le {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e : m ≃ m') (f : n ≃ n') (A : Matrix m n ℝ) :
    ‖A.reindex e f‖ ≤ ‖A‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) ?_
  intro x
  change ‖Matrix.toEuclideanLin (A.reindex e f) x‖ ≤ ‖A‖ * ‖x‖
  let x0 : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j => x.ofLp (f j))
  have hxnorm : ‖x0‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq x0, EuclideanSpace.norm_eq x]
    congr 1
    refine Fintype.sum_equiv f
      (fun j : n => ‖x.ofLp (f j)‖ ^ 2)
      (fun j' : n' => ‖x.ofLp j'‖ ^ 2) ?_
    intro j
    simp
  let y := Matrix.toEuclideanLin (A.reindex e f) x
  let y0 := Matrix.toEuclideanLin A x0
  have hy : ∀ i : m, y.ofLp (e i) = y0.ofLp i := by
    intro i
    simp only [y, y0, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, x0]
    exact Fintype.sum_equiv f.symm
      (fun j' : n' => (A.reindex e f) (e i) j' * x.ofLp j')
      (fun j : n => A i j * x.ofLp (f j))
      (by intro j'; simp [Matrix.reindex_apply])
  have hynorm : ‖y‖ = ‖y0‖ := by
    rw [EuclideanSpace.norm_eq y, EuclideanSpace.norm_eq y0]
    congr 1
    have hsum := Fintype.sum_equiv e
      (fun i : m => ‖y0.ofLp i‖ ^ 2)
      (fun i' : m' => ‖y.ofLp i'‖ ^ 2) (by
        intro i
        change ‖y0.ofLp i‖ ^ 2 = ‖y.ofLp (e i)‖ ^ 2
        rw [hy i])
    exact hsum.symm
  have hmul : ‖y0‖ ≤ ‖A‖ * ‖x0‖ := Matrix.l2_opNorm_mulVec A x0
  rw [hynorm]
  simpa [hxnorm] using hmul

lemma norm_reindex_eq {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e : m ≃ m') (f : n ≃ n') (A : Matrix m n ℝ) :
    ‖A.reindex e f‖ = ‖A‖ := by
  apply le_antisymm (norm_reindex_le e f A)
  have h := norm_reindex_le e.symm f.symm (A.reindex e f)
  have hA : (A.reindex e f).reindex e.symm f.symm = A := by
    ext i j
    simp [Matrix.reindex_apply]
  simpa [hA] using h

lemma norm_fromBlocks_diag_le {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks A 0 0 B‖ ≤ max ‖A‖ ‖B‖ := by
  classical
  let g := max ‖A‖ ‖B‖
  have hg : 0 ≤ g := le_max_iff.mpr (Or.inl (norm_nonneg A))
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hg ?_
  intro x
  change ‖Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 B) x‖ ≤ g * ‖x‖
  let x₁ : EuclideanSpace ℝ n₁ := WithLp.toLp 2 (fun i => x.ofLp (Sum.inl i))
  let x₂ : EuclideanSpace ℝ n₂ := WithLp.toLp 2 (fun i => x.ofLp (Sum.inr i))
  let y := Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 B) x
  let y₁ := (EuclideanSpace.equiv m₁ ℝ).symm (A *ᵥ x₁.ofLp)
  let y₂ := (EuclideanSpace.equiv m₂ ℝ).symm (B *ᵥ x₂.ofLp)
  have hxnorm : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq x₁, EuclideanSpace.norm_sq_eq x₂,
      EuclideanSpace.norm_sq_eq x]
    simp [x₁, x₂, Fintype.sum_sum_type]
  have hy₁eq : ∀ i : m₁, y.ofLp (Sum.inl i) = y₁.ofLp i := by
    intro i
    simp only [y, y₁, x₁, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      EuclideanSpace.equiv, WithLp.ofLp_toLp]
    simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hy₂eq : ∀ i : m₂, y.ofLp (Sum.inr i) = y₂.ofLp i := by
    intro i
    simp only [y, y₂, x₂, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      EuclideanSpace.equiv, WithLp.ofLp_toLp]
    simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hynorm : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq y, EuclideanSpace.norm_sq_eq y₁,
      EuclideanSpace.norm_sq_eq y₂, Fintype.sum_sum_type]
    simp [hy₁eq, hy₂eq]
  have hAx₁ : ‖y₁‖ ≤ ‖A‖ * ‖x₁‖ := Matrix.l2_opNorm_mulVec A x₁
  have hBx₂ : ‖y₂‖ ≤ ‖B‖ * ‖x₂‖ := Matrix.l2_opNorm_mulVec B x₂
  have hsq : ‖y‖ ^ 2 ≤ g ^ 2 * ‖x‖ ^ 2 := by
    rw [hynorm]
    have h1 : ‖y₁‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x₁‖ ^ 2 := by
      nlinarith [hAx₁, norm_nonneg y₁, norm_nonneg A,
        sq_nonneg (‖A‖ * ‖x₁‖ - ‖y₁‖), sq_nonneg (‖A‖ * ‖x₁‖ + ‖y₁‖)]
    have h2 : ‖y₂‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖x₂‖ ^ 2 := by
      nlinarith [hBx₂, norm_nonneg y₂, norm_nonneg B,
        sq_nonneg (‖B‖ * ‖x₂‖ - ‖y₂‖), sq_nonneg (‖B‖ * ‖x₂‖ + ‖y₂‖)]
    calc
      _ ≤ ‖A‖ ^ 2 * ‖x₁‖ ^ 2 + ‖B‖ ^ 2 * ‖x₂‖ ^ 2 := add_le_add h1 h2
      _ ≤ g ^ 2 * ‖x₁‖ ^ 2 + g ^ 2 * ‖x₂‖ ^ 2 := by
        have ha : ‖A‖ ^ 2 ≤ g ^ 2 := by
          have hle : ‖A‖ ≤ g := le_max_left _ _
          nlinarith [norm_nonneg A]
        have hb : ‖B‖ ^ 2 ≤ g ^ 2 := by
          have hle : ‖B‖ ≤ g := le_max_right _ _
          nlinarith [norm_nonneg B]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      _ = g ^ 2 * ‖x‖ ^ 2 := by rw [← mul_add, ← hxnorm]
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hgx0 : 0 ≤ g * ‖x‖ := mul_nonneg hg (norm_nonneg x)
  have hsq' : ‖y‖ ^ 2 ≤ (g * ‖x‖) ^ 2 := by
    rw [mul_pow]
    exact hsq
  exact (sq_le_sq₀ hy0 hgx0).mp hsq'

end Matrix

namespace Layer

/-- Restrict a matrix to rows in `S`, represented without changing its dimension. -/
noncomputable def rowMask {m n : ℕ} (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if i ∈ S then A i j else 0

/-- Restrict a matrix to columns in `T`, represented without changing its dimension. -/
noncomputable def colMask {m n : ℕ} (T : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if j ∈ T then A i j else 0

/-- A norm bound for every masked row/column submatrix. -/
def FullBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (g : ℝ) : Prop :=
  0 ≤ g ∧ ∀ (S : Finset (Fin m)) (T : Finset (Fin n)),
    ‖colMask T (rowMask S A)‖ ≤ g

lemma norm_colMask_rowMask_submatrix_le {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {g : ℝ}
    (h : FullBound A g) (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ‖A.submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1)‖ ≤ g := by
  let C := colMask T (rowMask S A)
  have hB : A.submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1) =
      (C.submatrix _root_.id (fun j : {j // j ∈ T} => j.1)).submatrix
        (fun i : {i // i ∈ S} => i.1) _root_.id := by
    ext i j
    simp [C, colMask, rowMask, Matrix.submatrix_apply, i.2, j.2]
  rw [hB]
  exact (Matrix.norm_rowsub_le _ S).trans (Matrix.norm_colsub_le C T) |>.trans (h.2 S T)

lemma fullBound_to_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {g : ℝ}
    (h : FullBound A g) (b : Fin m → ℝ) : Bound A b g :=
  ⟨h.1, fun S T _ => norm_colMask_rowMask_submatrix_le h S T⟩

lemma rowMask_add {m n : ℕ} (S : Finset (Fin m)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    rowMask S (A + B) = rowMask S A + rowMask S B := by
  ext i j
  by_cases hi : i ∈ S <;> simp [rowMask, hi]

lemma colMask_add {m n : ℕ} (T : Finset (Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    colMask T (A + B) = colMask T A + colMask T B := by
  ext i j
  by_cases hj : j ∈ T <;> simp [colMask, hj]

lemma rowMask_sub {m n : ℕ} (S : Finset (Fin m)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    rowMask S (A - B) = rowMask S A - rowMask S B := by
  ext i j
  by_cases hi : i ∈ S <;> simp [rowMask, hi]

lemma colMask_sub {m n : ℕ} (T : Finset (Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    colMask T (A - B) = colMask T A - colMask T B := by
  ext i j
  by_cases hj : j ∈ T <;> simp [colMask, hj]

@[simp] lemma rowMask_univ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    rowMask Finset.univ A = A := by
  ext i j
  simp [rowMask]

@[simp] lemma colMask_univ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    colMask Finset.univ A = A := by
  ext i j
  simp [colMask]

lemma rowMask_mul {m k n : ℕ} (S : Finset (Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    rowMask S (A * B) = rowMask S A * B := by
  ext i j
  by_cases hi : i ∈ S
  · simp only [rowMask, Matrix.of_apply, if_pos hi]
    simp [Matrix.mul_apply, hi]
  · simp only [rowMask, Matrix.of_apply, if_neg hi]
    rw [Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro l _
    simp [rowMask, hi]

lemma colMask_mul {m k n : ℕ} (T : Finset (Fin n))
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    colMask T (A * B) = A * colMask T B := by
  ext i j
  by_cases hj : j ∈ T
  · simp only [colMask, Matrix.of_apply, if_pos hj]
    simp [Matrix.mul_apply, hj]
  · simp only [colMask, Matrix.of_apply, if_neg hj]
    rw [Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro l _
    simp [colMask, hj]

lemma masked_comp_eq {m k n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n))
    (L₂ : Layer m k) (L₁ : Layer k n) :
    colMask T (rowMask S (L₂.W * L₁.W)) = rowMask S L₂.W * colMask T L₁.W := by
  rw [rowMask_mul, colMask_mul]

/-- Restricting to rows in `S` and columns in `T` cannot increase the norm
compared with the fully masked matrix. -/
lemma norm_submatrix_le_mask {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ‖A.submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1)‖ ≤ ‖colMask T (rowMask S A)‖ := by
  let C := colMask T (rowMask S A)
  have hB : A.submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1) =
      (C.submatrix _root_.id (fun j : {j // j ∈ T} => j.1)).submatrix
        (fun i : {i // i ∈ S} => i.1) _root_.id := by
    ext i j
    simp [C, colMask, rowMask, Matrix.submatrix_apply, i.2, j.2]
  rw [hB]
  exact (Matrix.norm_rowsub_le _ S).trans (Matrix.norm_colsub_le C T)

/-- The fully masked matrix cannot exceed the norm of the corresponding
row/column submatrix. -/
lemma norm_mask_le_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ‖colMask T (rowMask S A)‖ ≤
      ‖A.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1)‖ := by
  classical
  let B : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)
  let Q : Matrix (Fin m) {i // i ∈ S} ℝ := fun i i' => if i = i'.1 then 1 else 0
  let P : Matrix {j // j ∈ T} (Fin n) ℝ := fun j' j => if j'.1 = j then 1 else 0
  have hQ : ‖Q‖ ≤ 1 := by
    apply Matrix.norm_le_of_row_orth Q (by norm_num : (0 : ℝ) ≤ 1)
    · intro i k hik
      apply Finset.sum_eq_zero
      intro a _
      by_cases hia : i = a.1
      · have hka : k ≠ a.1 := fun h => hik (hia.trans h.symm)
        simp [Q, hia, hka]
      · simp [Q, hia]
    · intro i
      by_cases hi : i ∈ S
      · have hrow : ∑ a : {i // i ∈ S}, (Q i a) ^ 2 = 1 := by
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp [Q]
          · intro a _ ha
            have hne : i ≠ a.1 := fun h => ha (Subtype.ext h.symm)
            simp [Q, hne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        exact hrow.trans_le (by norm_num)
      · have hrow : ∑ a : {i // i ∈ S}, (Q i a) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro a _
          have hne : i ≠ a.1 := fun h => hi (h ▸ a.2)
          simp [Q, hne]
        exact hrow.trans_le (by norm_num)
  have hP : ‖P‖ ≤ 1 := by
    apply Matrix.norm_le_of_row_orth P (by norm_num : (0 : ℝ) ≤ 1)
    · intro j k hjk
      apply Finset.sum_eq_zero
      intro a _
      by_cases hja : j.1 = a
      · have hka : k.1 ≠ a := fun h => hjk (Subtype.ext (hja.trans h.symm))
        simp [P, hja, hka]
      · simp [P, hja]
    · intro j
      rw [Finset.sum_eq_single j.1]
      · simp [P]
      · intro a _ ha
        have hne : j.1 ≠ a := fun h => ha h.symm
        simp [P, hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
  have hQB : ∀ (i : Fin m) (x : {j // j ∈ T}),
      (∑ x' : {i // i ∈ S}, Q i x' * B x' x) =
        if i ∈ S then A i x.1 else 0 := by
    intro i x
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : {i // i ∈ S})]
      · simp [Q, B, hi]
      · intro x' _ hx'
        have hne : i ≠ x'.1 := fun h => hx' (Subtype.ext h.symm)
        simp [Q, hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro x' _
        have hne : i ≠ x'.1 := fun h => hi (h ▸ x'.2)
        simp [Q, hne]
  have hC : colMask T (rowMask S A) = Q * B * P := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply]
    have hsum : (∑ x : {j // j ∈ T},
        (∑ x' : {i // i ∈ S}, Q i x' * B x' x) * P x j) =
        ∑ x : {j // j ∈ T}, (if i ∈ S then A i x.1 else 0) *
          (if x.1 = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hQB i x]
    rw [hsum]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : {j // j ∈ T})]
      · simp [Q, P, colMask, rowMask, hi, hj]
      · intro x _ hx
        have hne : x.1 ≠ j := fun h => hx (Subtype.ext h)
        simp [hi, hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero]
      · simp [colMask, rowMask, hi, hj]
      · intro x _
        have hne : x.1 ≠ j := fun h => hj (h ▸ x.2)
        simp [hi, hne]
    · rw [Finset.sum_eq_zero]
      · simp [colMask, rowMask, hi, hj]
      · intro x _
        simp [hi]
    · rw [Finset.sum_eq_zero]
      · simp [colMask, rowMask, hi, hj]
      · intro x _
        simp [hi]
  have hQBnorm : ‖Q * B‖ ≤ ‖B‖ := by
    calc
      ‖Q * B‖ ≤ ‖Q‖ * ‖B‖ := Matrix.l2_opNorm_mul Q B
      _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right hQ (norm_nonneg B)
      _ = ‖B‖ := one_mul _
  calc
    ‖colMask T (rowMask S A)‖ = ‖Q * B * P‖ := by rw [hC]
    _ ≤ ‖Q * B‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖B‖ * 1 := mul_le_mul hQBnorm hP (norm_nonneg P) (norm_nonneg B)
    _ = ‖B‖ := mul_one _

lemma fullBound_comp {m k n : ℕ} (L₂ : Layer m k) (L₁ : Layer k n) {g₂ g₁ : ℝ}
    (h₂ : FullBound L₂.W g₂) (h₁ : FullBound L₁.W g₁) :
    FullBound (L₂.comp L₁).W (g₂ * g₁) := by
  refine ⟨mul_nonneg h₂.1 h₁.1, ?_⟩
  intro S T
  rw [Layer.comp, masked_comp_eq]
  have hA : ‖rowMask S L₂.W‖ ≤ g₂ := by
    simpa [colMask] using h₂.2 S Finset.univ
  have hB : ‖colMask T L₁.W‖ ≤ g₁ := by
    simpa [rowMask] using h₁.2 Finset.univ T
  calc
    ‖rowMask S L₂.W * colMask T L₁.W‖ ≤
        ‖rowMask S L₂.W‖ * ‖colMask T L₁.W‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ g₂ * g₁ := mul_le_mul hA hB (norm_nonneg _) h₂.1

lemma fullBound_rescale {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {g c : ℝ}
    (h : FullBound A g) (hc : 0 ≤ c) : FullBound (c • A) (c * g) := by
  refine ⟨mul_nonneg hc h.1, ?_⟩
  intro S T
  have hmask : colMask T (rowMask S (c • A)) = c • colMask T (rowMask S A) := by
    ext i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ T <;> simp [rowMask, colMask, hi, hj]
  rw [hmask, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h.2 S T) hc

noncomputable def finConcat {m n : ℕ} (v : Fin m → ℝ) (w : Fin n → ℝ) : Fin (m + n) → ℝ :=
  fun i => match finSumFinEquiv.symm i with
    | Sum.inl j => v j
    | Sum.inr k => w k

noncomputable def blockDiagFin {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv

lemma blockDiagFin_mulVec {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    blockDiagFin A B *ᵥ finConcat x y = finConcat (A *ᵥ x) (B *ᵥ y) := by
  ext i
  cases hi : finSumFinEquiv.symm i with
  | inl i₁ =>
      have hi' : i = finSumFinEquiv (Sum.inl i₁) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp only [Matrix.mulVec, dotProduct]
      change (∑ k : Fin (n₁ + n₂),
          blockDiagFin A B (finSumFinEquiv (Sum.inl i₁)) k *
            (match finSumFinEquiv.symm k with
              | Sum.inl j => x j
              | Sum.inr l => y l)) =
        (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i₁)) with
          | Sum.inl j => ∑ k, A j k * x k
          | Sum.inr l => ∑ k, B l k * y k)
      simp only [Equiv.symm_apply_apply]
      have hsum := Fintype.sum_equiv finSumFinEquiv.symm
        (fun k : Fin (n₁ + n₂) => blockDiagFin A B (finSumFinEquiv (Sum.inl i₁)) k *
          (match finSumFinEquiv.symm k with
            | Sum.inl j => x j
            | Sum.inr l => y l))
        (fun k : Fin n₁ ⊕ Fin n₂ => match k with
          | Sum.inl j => A i₁ j * x j
          | Sum.inr l => 0) ?_
      · rw [hsum]
        simp [Fintype.sum_sum_type]
      · intro k
        cases hk : finSumFinEquiv.symm k with
        | inl j =>
            have hk' : k = finSumFinEquiv (Sum.inl j) := by
              rw [← hk, Equiv.apply_symm_apply]
            rw [hk']
            simp [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks]
        | inr l =>
            have hk' : k = finSumFinEquiv (Sum.inr l) := by
              rw [← hk, Equiv.apply_symm_apply]
            rw [hk']
            simp [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks]
  | inr i₂ =>
      have hi' : i = finSumFinEquiv (Sum.inr i₂) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp only [Matrix.mulVec, dotProduct]
      change (∑ k : Fin (n₁ + n₂),
          blockDiagFin A B (finSumFinEquiv (Sum.inr i₂)) k *
            (match finSumFinEquiv.symm k with
              | Sum.inl j => x j
              | Sum.inr l => y l)) =
        (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i₂)) with
          | Sum.inl j => ∑ k, A j k * x k
          | Sum.inr l => ∑ k, B l k * y k)
      simp only [Equiv.symm_apply_apply]
      have hsum := Fintype.sum_equiv finSumFinEquiv.symm
        (fun k : Fin (n₁ + n₂) => blockDiagFin A B (finSumFinEquiv (Sum.inr i₂)) k *
          (match finSumFinEquiv.symm k with
            | Sum.inl j => x j
            | Sum.inr l => y l))
        (fun k : Fin n₁ ⊕ Fin n₂ => match k with
          | Sum.inl j => 0
          | Sum.inr l => B i₂ l * y l) ?_
      · rw [hsum]
        simp [Fintype.sum_sum_type]
      · intro k
        cases hk : finSumFinEquiv.symm k with
        | inl j =>
            have hk' : k = finSumFinEquiv (Sum.inl j) := by
              rw [← hk, Equiv.apply_symm_apply]
            rw [hk']
            simp [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks]
        | inr l =>
            have hk' : k = finSumFinEquiv (Sum.inr l) := by
              rw [← hk, Equiv.apply_symm_apply]
            rw [hk']
            simp [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks]

lemma fullBound_blockDiag {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {B : Matrix (Fin m₂) (Fin n₂) ℝ}
    {g₁ g₂ : ℝ} (hA : FullBound A g₁) (hB : FullBound B g₂) :
    FullBound (blockDiagFin A B) (max g₁ g₂) := by
  refine ⟨le_max_iff.mpr (Or.inl hA.1), ?_⟩
  intro S T
  let S₁ : Finset (Fin m₁) := Finset.univ.filter (fun i => finSumFinEquiv (Sum.inl i) ∈ S)
  let S₂ : Finset (Fin m₂) := Finset.univ.filter (fun i => finSumFinEquiv (Sum.inr i) ∈ S)
  let T₁ : Finset (Fin n₁) := Finset.univ.filter (fun j => finSumFinEquiv (Sum.inl j) ∈ T)
  let T₂ : Finset (Fin n₂) := Finset.univ.filter (fun j => finSumFinEquiv (Sum.inr j) ∈ T)
  let M := Matrix.fromBlocks (colMask T₁ (rowMask S₁ A)) 0 0
    (colMask T₂ (rowMask S₂ B))
  have hEq : colMask T (rowMask S (blockDiagFin A B)) =
      M.reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp only [blockDiagFin, M, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks, Matrix.of_apply, rowMask, colMask]
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ =>
        have hi' : i = finSumFinEquiv (Sum.inl i₁) := by
          rw [← hi, Equiv.apply_symm_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl j₁ =>
            have hj' : j = finSumFinEquiv (Sum.inl j₁) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [S₁, T₁, hi', hj']
        | inr j₂ =>
            have hj' : j = finSumFinEquiv (Sum.inr j₂) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [S₁, T₂, hi', hj']
    | inr i₂ =>
        have hi' : i = finSumFinEquiv (Sum.inr i₂) := by
          rw [← hi, Equiv.apply_symm_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl j₁ =>
            have hj' : j = finSumFinEquiv (Sum.inl j₁) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [S₂, T₁, hi', hj']
        | inr j₂ =>
            have hj' : j = finSumFinEquiv (Sum.inr j₂) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [S₂, T₂, hi', hj']
  rw [hEq, Matrix.norm_reindex_eq]
  calc
    ‖M‖ ≤ max ‖colMask T₁ (rowMask S₁ A)‖ ‖colMask T₂ (rowMask S₂ B)‖ :=
      Matrix.norm_fromBlocks_diag_le _ _
    _ ≤ max g₁ g₂ := by
      apply max_le
      · exact (hA.2 S₁ T₁).trans (le_max_left g₁ g₂)
      · exact (hB.2 S₂ T₂).trans (le_max_right g₁ g₂)

lemma fullBound_id (n : ℕ) : FullBound (Layer.id n).W 1 := by
  refine ⟨by norm_num, ?_⟩
  intro S T
  let B : Matrix (Fin n) (Fin n) ℝ := colMask T (rowMask S (Layer.id n).W)
  have hBdiag : B = Matrix.diagonal (fun i => if i ∈ S ∧ i ∈ T then (1 : ℝ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;>
        simp [B, Layer.id, rowMask, colMask, Matrix.one_apply, hi, hj]
    · simp [B, Layer.id, rowMask, colMask, Matrix.one_apply, hij]
  rw [show colMask T (rowMask S (Layer.id n).W) = B from rfl, hBdiag]
  rw [Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  by_cases hi : i ∈ S ∧ i ∈ T
  · simp [hi]
  · simp [hi]

lemma oppositeRow_blockDiagFin_inl_iff {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (bA : Fin m₁ → ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (bB : Fin m₂ → ℝ) (i j : Fin m₁) :
    OppositeRow (blockDiagFin A B)
        (fun k => match finSumFinEquiv.symm k with
          | Sum.inl a => bA a | Sum.inr c => bB c)
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) ↔
      OppositeRow A bA i j := by
  constructor
  · intro h
    constructor
    · ext k
      have hk := congrFun h.1 (finSumFinEquiv (Sum.inl k))
      simpa [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks] using hk
    · simpa using h.2
  · intro h
    constructor
    · ext k
      cases hk : finSumFinEquiv.symm k with
      | inl a =>
          have hk' : k = finSumFinEquiv (Sum.inl a) := by
            rw [← hk, Equiv.apply_symm_apply]
          rw [hk']
          simp [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks, h.1]
      | inr a =>
          have hk' : k = finSumFinEquiv (Sum.inr a) := by
            rw [← hk, Equiv.apply_symm_apply]
          rw [hk']
          simp [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks]
    · simpa using h.2

lemma oppositeRow_blockDiagFin_inr_iff {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (bA : Fin m₁ → ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (bB : Fin m₂ → ℝ) (i j : Fin m₂) :
    OppositeRow (blockDiagFin A B)
        (fun k => match finSumFinEquiv.symm k with
          | Sum.inl a => bA a | Sum.inr c => bB c)
        (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) ↔
      OppositeRow B bB i j := by
  constructor
  · intro h
    constructor
    · ext k
      have hk := congrFun h.1 (finSumFinEquiv (Sum.inr k))
      simpa [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks] using hk
    · simpa using h.2
  · intro h
    constructor
    · ext k
      cases hk : finSumFinEquiv.symm k with
      | inl a =>
          have hk' : k = finSumFinEquiv (Sum.inl a) := by
            rw [← hk, Equiv.apply_symm_apply]
          rw [hk']
          simp [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks]
      | inr a =>
          have hk' : k = finSumFinEquiv (Sum.inr a) := by
            rw [← hk, Equiv.apply_symm_apply]
          rw [hk']
          simp [blockDiagFin, Matrix.reindex_apply, Matrix.fromBlocks, h.1]
    · simpa using h.2

lemma bound_blockDiagFin {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {bA : Fin m₁ → ℝ}
    {B : Matrix (Fin m₂) (Fin n₂) ℝ} {bB : Fin m₂ → ℝ}
    {gA gB : ℝ} (hA : Bound A bA gA) (hB : Bound B bB gB) :
    Bound (blockDiagFin A B)
      (fun k => match finSumFinEquiv.symm k with
        | Sum.inl a => bA a | Sum.inr c => bB c)
      (max gA gB) := by
  classical
  let b : Fin (m₁ + m₂) → ℝ := fun k =>
    match finSumFinEquiv.symm k with
    | Sum.inl a => bA a | Sum.inr c => bB c
  refine ⟨le_max_iff.mpr (Or.inl hA.1), ?_⟩
  intro S T hS
  let S1 : Finset (Fin m₁) := Finset.univ.filter (fun i => finSumFinEquiv (Sum.inl i) ∈ S)
  let S2 : Finset (Fin m₂) := Finset.univ.filter (fun i => finSumFinEquiv (Sum.inr i) ∈ S)
  let T1 : Finset (Fin n₁) := Finset.univ.filter (fun i => finSumFinEquiv (Sum.inl i) ∈ T)
  let T2 : Finset (Fin n₂) := Finset.univ.filter (fun i => finSumFinEquiv (Sum.inr i) ∈ T)
  have hS1 : Admissible A bA S1 := by
    intro i hi j hj hij hop
    have hi' : finSumFinEquiv (Sum.inl i) ∈ S := (Finset.mem_filter.mp hi).2
    have hj' : finSumFinEquiv (Sum.inl j) ∈ S := (Finset.mem_filter.mp hj).2
    have hij' : finSumFinEquiv (Sum.inl i : Fin m₁ ⊕ Fin m₂) ≠
        finSumFinEquiv (Sum.inl j : Fin m₁ ⊕ Fin m₂) :=
      fun h => hij (by simpa using finSumFinEquiv.injective h)
    exact hS _ hi' _ hj' hij' ((oppositeRow_blockDiagFin_inl_iff A bA B bB i j).mpr hop)
  have hS2 : Admissible B bB S2 := by
    intro i hi j hj hij hop
    have hi' : finSumFinEquiv (Sum.inr i) ∈ S := (Finset.mem_filter.mp hi).2
    have hj' : finSumFinEquiv (Sum.inr j) ∈ S := (Finset.mem_filter.mp hj).2
    have hij' : finSumFinEquiv (Sum.inr i : Fin m₁ ⊕ Fin m₂) ≠
        finSumFinEquiv (Sum.inr j : Fin m₁ ⊕ Fin m₂) :=
      fun h => hij (by simpa using finSumFinEquiv.injective h)
    exact hS _ hi' _ hj' hij' ((oppositeRow_blockDiagFin_inr_iff A bA B bB i j).mpr hop)
  let C := colMask T (rowMask S (blockDiagFin A B))
  let M := Matrix.fromBlocks (colMask T1 (rowMask S1 A)) 0 0
    (colMask T2 (rowMask S2 B))
  have hEq : C = M.reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp only [C, M, blockDiagFin, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks, Matrix.of_apply, rowMask, colMask]
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ =>
        have hi' : i = finSumFinEquiv (Sum.inl i₁) := by
          rw [← hi, Equiv.apply_symm_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl j₁ =>
            have hj' : j = finSumFinEquiv (Sum.inl j₁) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [S1, T1, hi', hj']
        | inr j₂ =>
            have hj' : j = finSumFinEquiv (Sum.inr j₂) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [S1, T2, hi', hj']
    | inr i₂ =>
        have hi' : i = finSumFinEquiv (Sum.inr i₂) := by
          rw [← hi, Equiv.apply_symm_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl j₁ =>
            have hj' : j = finSumFinEquiv (Sum.inl j₁) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [S2, T1, hi', hj']
        | inr j₂ =>
            have hj' : j = finSumFinEquiv (Sum.inr j₂) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [S2, T2, hi', hj']
  calc
    ‖(blockDiagFin A B).submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1)‖ ≤ ‖C‖ :=
      norm_submatrix_le_mask _ S T
    _ = ‖M‖ := by rw [hEq, Matrix.norm_reindex_eq]
    _ ≤ max ‖colMask T1 (rowMask S1 A)‖ ‖colMask T2 (rowMask S2 B)‖ :=
      Matrix.norm_fromBlocks_diag_le _ _
    _ ≤ max gA gB := by
      apply max_le
      · exact (norm_mask_le_submatrix A S1 T1).trans
          ((hA.2 S1 T1 hS1).trans (le_max_left gA gB))
      · exact (norm_mask_le_submatrix B S2 T2).trans
          ((hB.2 S2 T2 hS2).trans (le_max_right gA gB))

end Layer

namespace Net

/-- Full-submatrix norm certificate for a network, with multiplicative product tracking. -/
inductive StrongBound : {n m : ℕ} → Net n m → ℝ → Prop
  | affine {n m : ℕ} (L : Layer m n) (g : ℝ) :
      Layer.FullBound L.W g → StrongBound (.affine L) g
  | relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) (g₁ g₂ : ℝ) :
      Layer.FullBound L.W g₁ → StrongBound rest g₂ →
      StrongBound (.relu L rest) (g₁ * g₂)

lemma strongBound_to_global {n m : ℕ} {net : Net n m} {g : ℝ}
    (h : StrongBound net g) : GlobalBound net g :=
  match net, h with
  | .affine L, .affine _ _ hb => .affine L _ (Layer.fullBound_to_bound hb L.b)
  | .relu _ _, .relu _ _ _ _ hb hr =>
      .relu _ _ _ _ (Layer.fullBound_to_bound hb _) (strongBound_to_global hr)

lemma ssnpp_le_of_strongBound {d : ℕ} (net : Net d 1) {g : ℝ}
    (h : StrongBound net g) : ssnpp net ≤ g :=
  ssnpp_le_of_globalBound net (strongBound_to_global h)

lemma comp_strongBound : {n m k : ℕ} → (net₁ : Net n m) → (net₂ : Net m k) →
    {g₁ g₂ : ℝ} → StrongBound net₁ g₁ → StrongBound net₂ g₂ →
    StrongBound (comp net₁ net₂) (g₁ * g₂)
  | _, _, _, .affine L₁, net₂, g₁, g₂, h₁, h₂ => by
      cases net₂ with
      | affine L₂ =>
          cases h₁ with
          | affine _ _ hb₁ =>
              cases h₂ with
              | affine _ _ hb₂ =>
                  have hc : Layer.FullBound (L₂.comp L₁).W (g₂ * g₁) :=
                    Layer.fullBound_comp L₂ L₁ (g₂ := g₂) (g₁ := g₁) hb₂ hb₁
                  have hnet : StrongBound (.affine (L₂.comp L₁)) (g₂ * g₁) :=
                    .affine (L₂.comp L₁) (g₂ * g₁) hc
                  convert hnet using 1 <;> ring
      | relu L₂ rest =>
          cases h₁ with
          | affine _ _ hb₁ =>
              cases h₂ with
              | relu _ _ g₂a g₂b hb₂ hrest =>
                  have hc : Layer.FullBound (L₂.comp L₁).W (g₂a * g₁) :=
                    Layer.fullBound_comp L₂ L₁ (g₂ := g₂a) (g₁ := g₁) hb₂ hb₁
                  have hnet : StrongBound (.relu (L₂.comp L₁) rest) ((g₂a * g₁) * g₂b) :=
                    .relu (L₂.comp L₁) rest (g₂a * g₁) g₂b hc hrest
                  convert hnet using 1 <;> ring
  | _, _, _, .relu L₁ rest₁, net₂, g₁, g₂, h₁, h₂ => by
      cases h₁ with
      | relu _ _ g₁a g₁b hb₁ hrest₁ =>
          have hrec : StrongBound (comp rest₁ net₂) (g₁b * g₂) :=
            comp_strongBound rest₁ net₂ hrest₁ h₂
          have hnet : StrongBound (.relu L₁ (comp rest₁ net₂)) (g₁a * (g₁b * g₂)) :=
            .relu L₁ (comp rest₁ net₂) g₁a (g₁b * g₂) hb₁ hrec
          convert hnet using 1 <;> ring

def promote {n m : ℕ} (net : Net n m) (c : Fin m → ℝ) : Net n m :=
  match net with
  | .affine L => .relu ⟨L.W, L.b + c⟩ (.affine ⟨1, -c⟩)
  | .relu L rest => .relu L (promote rest c)

lemma evalVec_promote {n m : ℕ} (net : Net n m) (c : Fin m → ℝ) (x : Fin n → ℝ) :
    evalVec (promote net c) x = reluVec (evalVec net x + c) - c := by
  induction net with
  | affine L =>
      ext i
      simp [promote, evalVec, Layer.apply, reluVec, Pi.add_apply, Pi.sub_apply]
      ring_nf
  | relu L rest ih =>
      simp only [promote, evalVec]
      rw [ih]

lemma evalVec_promote_of_nonneg {n m : ℕ} (net : Net n m) (c : Fin m → ℝ)
    (x : Fin n → ℝ) (h : ∀ i, 0 ≤ evalVec net x i + c i) :
    evalVec (promote net c) x = evalVec net x := by
  rw [evalVec_promote]
  ext i
  simp only [reluVec, Pi.sub_apply, Pi.add_apply]
  rw [max_eq_left (h i)]
  simp

lemma depth_promote {n m : ℕ} (net : Net n m) (c : Fin m → ℝ) :
    (promote net c).depth = net.depth + 1 := by
  induction net with
  | affine L => rfl
  | relu L rest ih => simp [promote, depth, ih]

lemma width_promote {n m : ℕ} (net : Net n m) (c : Fin m → ℝ) :
    (promote net c).width = net.width := by
  induction net with
  | affine L => simp [promote, width, Layer.id]
  | relu L rest ih => simp [promote, width, ih]

lemma strongBound_promote : {n m : ℕ} → (net : Net n m) → (c : Fin m → ℝ) →
    ∀ {g : ℝ}, StrongBound net g → StrongBound (promote net c) g
  | n, m, .affine L, c, g, h => by
      cases h with
      | affine _ _ hb =>
          have hid : Layer.FullBound (Layer.id m).W 1 := Layer.fullBound_id m
          have hnet : StrongBound (.relu (⟨L.W, L.b + c⟩ : Layer m n)
              (.affine (⟨1, -c⟩ : Layer m m))) (g * 1) :=
            .relu _ _ g 1 hb (.affine _ 1 hid)
          simpa using hnet
  | n, m, .relu L rest, c, g, h => by
      cases h with
      | relu _ _ g₁ g₂ hb hr =>
          have htail := strongBound_promote rest c hr
          exact .relu L (promote rest c) g₁ g₂ hb htail

def insertLast {n m : ℕ} (net : Net n m) : Net n m :=
  match net with
  | .affine L => .relu (Layer.id n) (.affine L)
  | .relu L rest => .relu L (insertLast rest)

lemma depth_insertLast {n m : ℕ} (net : Net n m) :
    (insertLast net).depth = net.depth + 1 := by
  induction net with
  | affine L => rfl
  | relu L rest ih => simp [insertLast, depth, ih]

lemma width_insertLast {n m : ℕ} (net : Net n m) :
    (insertLast net).width = net.width := by
  induction net with
  | affine L => simp [insertLast, width, Layer.id]
  | relu L rest ih => simp [insertLast, width, ih]

def FinalInputNonneg {n m : ℕ} : Net n m → (Fin n → ℝ) → Prop
  | .affine _, x => ∀ i, 0 ≤ x i
  | .relu L rest, x => FinalInputNonneg rest (reluVec (L.apply x))

lemma evalVec_insertLast : {n m : ℕ} → (net : Net n m) → (x : Fin n → ℝ) →
    FinalInputNonneg net x → evalVec (insertLast net) x = evalVec net x
  | _, _, .affine L, x, h => by
      simp only [insertLast, evalVec, Layer.apply_id]
      rw [show reluVec x = x by
        ext i
        simp [reluVec, max_eq_left (h i)]]
  | _, _, .relu L rest, x, h => by
      simp only [insertLast, evalVec]
      exact evalVec_insertLast rest (reluVec (L.apply x)) h

lemma strongBound_insertLast : {n m : ℕ} → (net : Net n m) →
    ∀ {g : ℝ}, StrongBound net g → StrongBound (insertLast net) g
  | n, m, .affine L, g, h => by
      cases h with
      | affine _ _ hb =>
          have hid : Layer.FullBound (Layer.id n).W 1 := Layer.fullBound_id n
          have hnet : StrongBound (.relu (Layer.id n) (.affine L)) (1 * g) :=
            .relu (Layer.id n) (.affine L) 1 g hid (.affine L g hb)
          simpa using hnet
  | n, m, .relu L rest, g, h => by
      cases h with
      | relu _ _ g₁ g₂ hb hr =>
          exact .relu L (insertLast rest) g₁ g₂ hb (strongBound_insertLast rest hr)

lemma finalInputNonneg_promote : {n m : ℕ} → (net : Net n m) → (c : Fin m → ℝ) →
    (x : Fin n → ℝ) → FinalInputNonneg (promote net c) x
  | _, _, .affine L, c, x => by
      simp [promote, FinalInputNonneg, Layer.apply, reluVec]
  | _, _, .relu L rest, c, x => by
      simp only [promote, FinalInputNonneg]
      exact finalInputNonneg_promote rest c (reluVec (L.apply x))

def insertLastAux {n m : ℕ} (net : Net n m) : ℕ → Net n m
  | 0 => net
  | q + 1 => insertLast (insertLastAux net q)

lemma depth_insertLastAux {n m : ℕ} (net : Net n m) (q : ℕ) :
    (insertLastAux net q).depth = net.depth + q := by
  induction q with
  | zero => simp [insertLastAux]
  | succ q ih => simp [insertLastAux, depth_insertLast, ih, Nat.add_assoc]

lemma width_insertLastAux {n m : ℕ} (net : Net n m) (q : ℕ) :
    (insertLastAux net q).width = net.width := by
  induction q with
  | zero => simp [insertLastAux]
  | succ q ih => simp [insertLastAux, width_insertLast, ih]

lemma finalInputNonneg_insertLast : {n m : ℕ} → (net : Net n m) → (x : Fin n → ℝ) →
    FinalInputNonneg net x → FinalInputNonneg (insertLast net) x
  | _, _, .affine L, x, h => by
      simp only [insertLast, FinalInputNonneg, Layer.apply_id]
      intro i
      exact le_max_right _ _
  | _, _, .relu L rest, x, h => by
      simp only [insertLast, FinalInputNonneg]
      exact finalInputNonneg_insertLast rest (reluVec (L.apply x)) h

lemma finalInputNonneg_insertLastAux {n m : ℕ} (net : Net n m) (q : ℕ) (x : Fin n → ℝ)
    (h : FinalInputNonneg net x) : FinalInputNonneg (insertLastAux net q) x := by
  induction q with
  | zero => simpa [insertLastAux] using h
  | succ q ih =>
      simpa [insertLastAux] using finalInputNonneg_insertLast (insertLastAux net q) x ih

lemma evalVec_insertLastAux {n m : ℕ} (net : Net n m) (q : ℕ) (x : Fin n → ℝ)
    (h : FinalInputNonneg net x) :
    evalVec (insertLastAux net q) x = evalVec net x := by
  induction q with
  | zero => simp [insertLastAux]
  | succ q ih =>
      simp only [insertLastAux]
      have hfin := finalInputNonneg_insertLastAux net q x h
      rw [evalVec_insertLast (insertLastAux net q) x hfin, ih]

lemma strongBound_insertLastAux {n m : ℕ} {net : Net n m} {g : ℝ} (q : ℕ)
    (h : StrongBound net g) : StrongBound (insertLastAux net q) g := by
  induction q with
  | zero => simpa [insertLastAux] using h
  | succ q ih => simpa [insertLastAux] using strongBound_insertLast (insertLastAux net q) ih

def padToDepth {n m : ℕ} (net : Net n m) (c : Fin m → ℝ) : ℕ → Net n m
  | 0 => net
  | q + 1 => insertLastAux (promote net c) q

lemma depth_padToDepth {n m : ℕ} (net : Net n m) (c : Fin m → ℝ) (q : ℕ) :
    (padToDepth net c q).depth = net.depth + q := by
  cases q with
  | zero => simp [padToDepth]
  | succ q =>
      simp [padToDepth, depth_insertLastAux, depth_promote, Nat.add_assoc, Nat.add_comm]

lemma width_padToDepth {n m : ℕ} (net : Net n m) (c : Fin m → ℝ) (q : ℕ) :
    (padToDepth net c q).width = net.width := by
  cases q with
  | zero => simp [padToDepth]
  | succ q => simp [padToDepth, width_insertLastAux, width_promote]

lemma evalVec_padToDepth {n m : ℕ} (net : Net n m) (c : Fin m → ℝ) (q : ℕ)
    (x : Fin n → ℝ) (hpos : ∀ i, 0 ≤ evalVec net x i + c i) :
    evalVec (padToDepth net c q) x = evalVec net x := by
  cases q with
  | zero => simp [padToDepth]
  | succ q =>
      simp only [padToDepth]
      have hprom := evalVec_promote_of_nonneg net c x hpos
      have hfin : FinalInputNonneg (promote net c) x := finalInputNonneg_promote net c x
      rw [evalVec_insertLastAux _ q x hfin, hprom]

lemma strongBound_padToDepth {n m : ℕ} {net : Net n m} {g : ℝ} (c : Fin m → ℝ) (q : ℕ)
    (h : StrongBound net g) : StrongBound (padToDepth net c q) g := by
  cases q with
  | zero => simpa [padToDepth] using h
  | succ q =>
      exact strongBound_insertLastAux q (strongBound_promote net c h)

end Net

end LipschitzNN
