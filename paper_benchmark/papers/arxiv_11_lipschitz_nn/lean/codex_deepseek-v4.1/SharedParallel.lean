import Binary
import Balanced
import ScalarOps

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open scoped BigOperators
open BigOperators

namespace LipschitzNN

/-- Left block of a subset of a sum index. -/
def sumSplitLeft {n₁ n₂ : ℕ} (T : Finset (Fin (n₁ + n₂))) : Finset (Fin n₁) :=
  Finset.univ.filter (fun i => finSumFinEquiv (Sum.inl i) ∈ T)

/-- Right block of a subset of a sum index. -/
def sumSplitRight {n₁ n₂ : ℕ} (T : Finset (Fin (n₁ + n₂))) : Finset (Fin n₂) :=
  Finset.univ.filter (fun i => finSumFinEquiv (Sum.inr i) ∈ T)

/-- Cartesian product of admissible-set families for two disjoint coordinate blocks. -/
def prodPrevFamily {n₁ n₂ : ℕ} (p₁ : Finset (Finset (Fin n₁)))
    (p₂ : Finset (Finset (Fin n₂))) : Finset (Finset (Fin (n₁ + n₂))) :=
  Finset.univ.filter (fun T => sumSplitLeft T ∈ p₁ ∧ sumSplitRight T ∈ p₂)

lemma mem_prodPrevFamily {n₁ n₂ : ℕ} {p₁ : Finset (Finset (Fin n₁))}
    {p₂ : Finset (Finset (Fin n₂))} {T : Finset (Fin (n₁ + n₂))} :
    T ∈ prodPrevFamily p₁ p₂ ↔ sumSplitLeft T ∈ p₁ ∧ sumSplitRight T ∈ p₂ := by
  simp [prodPrevFamily]

lemma mem_sumSplitLeft {n₁ n₂ : ℕ} (T : Finset (Fin (n₁ + n₂))) (i : Fin n₁) :
    i ∈ sumSplitLeft T ↔ finSumFinEquiv (Sum.inl i) ∈ T := by
  simp [sumSplitLeft]

lemma mem_sumSplitRight {n₁ n₂ : ℕ} (T : Finset (Fin (n₁ + n₂))) (i : Fin n₂) :
    i ∈ sumSplitRight T ↔ finSumFinEquiv (Sum.inr i) ∈ T := by
  simp [sumSplitRight]

lemma reluVec_finConcat' {m n : ℕ} (v : Fin m → ℝ) (w : Fin n → ℝ) :
    reluVec (Layer.finConcat v w) = Layer.finConcat (reluVec v) (reluVec w) := by
  ext i
  cases hi : finSumFinEquiv.symm i with
  | inl j =>
      have hi' : i = finSumFinEquiv (Sum.inl j) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp [reluVec, Layer.finConcat]
  | inr k =>
      have hi' : i = finSumFinEquiv (Sum.inr k) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp [reluVec, Layer.finConcat]

lemma sum_finset_sumIndex {m₁ m₂ : ℕ} {α : Type*} [AddCommMonoid α]
    (S : Finset (Fin (m₁ + m₂))) (f : Fin (m₁ + m₂) → α) :
    (∑ i ∈ S, f i) =
      (∑ a ∈ sumSplitLeft S, f (finSumFinEquiv (Sum.inl a))) +
      (∑ b ∈ sumSplitRight S, f (finSumFinEquiv (Sum.inr b))) := by
  classical
  calc
    (∑ i ∈ S, f i) = ∑ i : Fin (m₁ + m₂), if i ∈ S then f i else 0 := by
      rw [← Finset.sum_filter]
      congr
      ext i
      simp
    _ = ∑ p : Fin m₁ ⊕ Fin m₂,
          if finSumFinEquiv p ∈ S then f (finSumFinEquiv p) else 0 := by
      symm
      exact Fintype.sum_equiv finSumFinEquiv
        (fun p : Fin m₁ ⊕ Fin m₂ =>
          if finSumFinEquiv p ∈ S then f (finSumFinEquiv p) else 0)
        (fun i : Fin (m₁ + m₂) => if i ∈ S then f i else 0)
        (by intro p; simp)
    _ = (∑ a : Fin m₁, if finSumFinEquiv (Sum.inl a) ∈ S then
            f (finSumFinEquiv (Sum.inl a)) else 0) +
          (∑ b : Fin m₂, if finSumFinEquiv (Sum.inr b) ∈ S then
            f (finSumFinEquiv (Sum.inr b)) else 0) := by
      rw [Fintype.sum_sum_type]
    _ = (∑ a ∈ sumSplitLeft S, f (finSumFinEquiv (Sum.inl a))) +
          (∑ b ∈ sumSplitRight S, f (finSumFinEquiv (Sum.inr b))) := by
      congr 1
      · rw [← Finset.sum_filter]
        congr
      · rw [← Finset.sum_filter]
        congr

lemma submatrix_mulVec_eq_full {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin n)) (x : {j : Fin n // j ∈ T} → ℝ)
    {i : Fin m} (hi : i ∈ S) :
    (A.submatrix (fun r : {r : Fin m // r ∈ S} => r.1)
        (fun c : {c : Fin n // c ∈ T} => c.1) *ᵥ x) ⟨i, hi⟩ =
      (A *ᵥ (fun j : Fin n => if h : j ∈ T then x ⟨j, h⟩ else 0)) i := by
  let xFull : Fin n → ℝ := fun j => if h : j ∈ T then x ⟨j, h⟩ else 0
  have hL :
      (∑ j : {j : Fin n // j ∈ T}, A i j.1 * x j) =
        ∑ j ∈ T, A i j * xFull j := by
    let f : Fin n → ℝ := fun j => A i j * xFull j
    have h1 : (∑ j : {j : Fin n // j ∈ T}, A i j.1 * x j) =
        ∑ j : {j : Fin n // j ∈ T}, f j.1 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      simp [f, xFull, j.2]
    exact h1.trans (Finset.sum_coe_sort T f)
  have hR : (∑ j : Fin n, A i j * xFull j) = ∑ j ∈ T, A i j * xFull j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) ?_
    intro j _ hj
    simp [xFull, hj]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact hL.trans hR.symm

lemma norm_sq_submatrix_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin n)) (x : EuclideanSpace ℝ {j : Fin n // j ∈ T}) :
    ‖Matrix.toEuclideanLin
        (A.submatrix (fun r : {r : Fin m // r ∈ S} => r.1)
          (fun c : {c : Fin n // c ∈ T} => c.1)) x‖ ^ 2 =
      ∑ i ∈ S, (A *ᵥ (fun j : Fin n => if h : j ∈ T then x.ofLp ⟨j, h⟩ else 0)) i ^ 2 := by
  let xFull : Fin n → ℝ := fun j => if h : j ∈ T then x.ofLp ⟨j, h⟩ else 0
  let g : Fin m → ℝ := fun i => (A *ᵥ xFull) i ^ 2
  rw [euclidean_norm_sq]
  have h1 : (∑ i : {i : Fin m // i ∈ S},
      ((Matrix.toEuclideanLin
        (A.submatrix (fun r : {r : Fin m // r ∈ S} => r.1)
          (fun c : {c : Fin n // c ∈ T} => c.1)) x).ofLp i) ^ 2) =
      ∑ i : {i : Fin m // i ∈ S}, g i.1 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    have hcoord := submatrix_mulVec_eq_full A S T x.ofLp i.2
    have hcoord' :
        ((Matrix.toEuclideanLin
          (A.submatrix (fun r : {r : Fin m // r ∈ S} => r.1)
            (fun c : {c : Fin n // c ∈ T} => c.1)) x).ofLp i) =
          (A *ᵥ xFull) i.1 := by
      simpa [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp] using hcoord
    simp [g, hcoord']
  exact h1.trans (Finset.sum_coe_sort S g)

/-- Matrix obtained by vertically stacking two matrices with the same column index. -/
noncomputable def vStackMatrix {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin n) ℝ :=
  Matrix.of fun i j => match finSumFinEquiv.symm i with
    | Sum.inl a => A a j
    | Sum.inr a => B a j

lemma vStackMatrix_mulVec_left {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ)
    (x : Fin n → ℝ) (a : Fin m₁) :
    (vStackMatrix A B *ᵥ x) (finSumFinEquiv (Sum.inl a)) = (A *ᵥ x) a := by
  simp [Matrix.mulVec, dotProduct, vStackMatrix]

lemma vStackMatrix_mulVec_right {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ)
    (x : Fin n → ℝ) (b : Fin m₂) :
    (vStackMatrix A B *ᵥ x) (finSumFinEquiv (Sum.inr b)) = (B *ᵥ x) b := by
  simp [Matrix.mulVec, dotProduct, vStackMatrix]

namespace Layer

/-- Block-diagonal layer on two disjoint input and output blocks. -/
noncomputable def blockDiagLayer {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : Layer m₁ n₁) (L₂ : Layer m₂ n₂) : Layer (m₁ + m₂) (n₁ + n₂) where
  W := blockDiagFin L₁.W L₂.W
  b := finConcat L₁.b L₂.b

/-- Vertical stack of two layers that share the same input. -/
noncomputable def stackLayer {m₁ m₂ n : ℕ} (L₁ : Layer m₁ n) (L₂ : Layer m₂ n) :
    Layer (m₁ + m₂) n where
  W := vStackMatrix L₁.W L₂.W
  b := finConcat L₁.b L₂.b

lemma submatrixNorm_vStackMatrix_le {m₁ m₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ)
    (S : Finset (Fin (m₁ + m₂))) (T : Finset (Fin n)) :
    submatrixNorm (vStackMatrix A B) S T ≤
      Real.sqrt (submatrixNorm A (sumSplitLeft S) T ^ 2 +
        submatrixNorm B (sumSplitRight S) T ^ 2) := by
  classical
  let S₁ := sumSplitLeft S
  let S₂ := sumSplitRight S
  let M : Matrix {i : Fin (m₁ + m₂) // i ∈ S} {j : Fin n // j ∈ T} ℝ :=
    (vStackMatrix A B).submatrix (fun i => i.1) (fun j => j.1)
  let A' : Matrix {i : Fin m₁ // i ∈ S₁} {j : Fin n // j ∈ T} ℝ :=
    A.submatrix (fun i => i.1) (fun j => j.1)
  let B' : Matrix {i : Fin m₂ // i ∈ S₂} {j : Fin n // j ∈ T} ℝ :=
    B.submatrix (fun i => i.1) (fun j => j.1)
  have hsubM : submatrixNorm (vStackMatrix A B) S T = ‖M‖ := rfl
  have hsubA : submatrixNorm A S₁ T = ‖A'‖ := rfl
  have hsubB : submatrixNorm B S₂ T = ‖B'‖ := rfl
  rw [hsubM, hsubA, hsubB, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
  intro x
  change ‖Matrix.toEuclideanLin M x‖ ≤
    Real.sqrt (‖A'‖ ^ 2 + ‖B'‖ ^ 2) * ‖x‖
  let xFull : Fin n → ℝ := fun j => if h : j ∈ T then x.ofLp ⟨j, h⟩ else 0
  have hMnorm := norm_sq_submatrix_mulVec (vStackMatrix A B) S T x
  have hAnorm := norm_sq_submatrix_mulVec A S₁ T x
  have hBnorm := norm_sq_submatrix_mulVec B S₂ T x
  have hAnorm' :
      ‖Matrix.toEuclideanLin A' x‖ ^ 2 = ∑ a ∈ S₁, (A *ᵥ xFull) a ^ 2 := by
    simpa [A', S₁, xFull] using hAnorm
  have hBnorm' :
      ‖Matrix.toEuclideanLin B' x‖ ^ 2 = ∑ b ∈ S₂, (B *ᵥ xFull) b ^ 2 := by
    simpa [B', S₂, xFull] using hBnorm
  have hMn := norm_sq_submatrix_mulVec (vStackMatrix A B) S T x
  have hMnorm_sq :
      ‖Matrix.toEuclideanLin M x‖ ^ 2 =
        ‖Matrix.toEuclideanLin A' x‖ ^ 2 + ‖Matrix.toEuclideanLin B' x‖ ^ 2 := by
    have hMn' :
        ‖Matrix.toEuclideanLin M x‖ ^ 2 =
          ∑ i ∈ S, (vStackMatrix A B *ᵥ xFull) i ^ 2 := by
      simpa [M, xFull] using hMn
    rw [hMn']
    rw [sum_finset_sumIndex S (fun i => (vStackMatrix A B *ᵥ xFull) i ^ 2)]
    simp_rw [vStackMatrix_mulVec_left, vStackMatrix_mulVec_right]
    rw [← hAnorm', ← hBnorm']
  have hA_bound := Matrix.l2_opNorm_mulVec A' x
  have hB_bound := Matrix.l2_opNorm_mulVec B' x
  have hA_sq : ‖Matrix.toEuclideanLin A' x‖ ^ 2 ≤ (‖A'‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hA_bound 2
  have hB_sq : ‖Matrix.toEuclideanLin B' x‖ ^ 2 ≤ (‖B'‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hB_bound 2
  have hsum_sq :
      ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ (‖A'‖ ^ 2 + ‖B'‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [hMnorm_sq]
    calc
      ‖Matrix.toEuclideanLin A' x‖ ^ 2 + ‖Matrix.toEuclideanLin B' x‖ ^ 2
          ≤ (‖A'‖ * ‖x‖) ^ 2 + (‖B'‖ * ‖x‖) ^ 2 := add_le_add hA_sq hB_sq
      _ = (‖A'‖ ^ 2 + ‖B'‖ ^ 2) * ‖x‖ ^ 2 := by ring
  have hsqle :
      ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤
        (Real.sqrt (‖A'‖ ^ 2 + ‖B'‖ ^ 2) * ‖x‖) ^ 2 := by
    calc
      ‖Matrix.toEuclideanLin M x‖ ^ 2
          ≤ (‖A'‖ ^ 2 + ‖B'‖ ^ 2) * ‖x‖ ^ 2 := hsum_sq
      _ = (Real.sqrt (‖A'‖ ^ 2 + ‖B'‖ ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hleft0 : 0 ≤ ‖Matrix.toEuclideanLin M x‖ := norm_nonneg _
  have hright0 : 0 ≤ Real.sqrt (‖A'‖ ^ 2 + ‖B'‖ ^ 2) * ‖x‖ := by positivity
  exact (sq_le_sq₀ hleft0 hright0).mp hsqle

/-- Sum of two scalar affine readouts on disjoint input blocks. -/
noncomputable def sumAffineLayer {n₁ n₂ : ℕ} (L₁ : Layer 1 n₁) (L₂ : Layer 1 n₂) :
    Layer 1 (n₁ + n₂) where
  W := Matrix.of fun i j => match finSumFinEquiv.symm j with
    | Sum.inl k => L₁.W i k
    | Sum.inr k => L₂.W i k
  b := fun i => L₁.b i + L₂.b i

/-- Sum of two scalar affine readouts on the same input. -/
noncomputable def addAffineLayer {n : ℕ} (L₁ L₂ : Layer 1 n) : Layer 1 n where
  W := L₁.W + L₂.W
  b := fun i => L₁.b i + L₂.b i

@[simp] lemma blockDiagLayer_apply {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : Layer m₁ n₁) (L₂ : Layer m₂ n₂) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    (blockDiagLayer L₁ L₂).apply (finConcat x y) =
      finConcat (L₁.apply x) (L₂.apply y) := by
  ext i
  rw [Layer.apply]
  change (blockDiagFin L₁.W L₂.W *ᵥ finConcat x y + finConcat L₁.b L₂.b) i = _
  rw [blockDiagFin_mulVec]
  cases hi : finSumFinEquiv.symm i with
  | inl j =>
      have hi' : i = finSumFinEquiv (Sum.inl j) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp [Pi.add_apply, finConcat, Layer.apply]
  | inr j =>
      have hi' : i = finSumFinEquiv (Sum.inr j) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp [Pi.add_apply, finConcat, Layer.apply]

lemma stackLayer_apply {m₁ m₂ n : ℕ} (L₁ : Layer m₁ n) (L₂ : Layer m₂ n)
    (x : Fin n → ℝ) :
    (stackLayer L₁ L₂).apply x = finConcat (L₁.apply x) (L₂.apply x) := by
  ext i
  cases hi : finSumFinEquiv.symm i with
  | inl r₁ =>
      have hi' : i = finSumFinEquiv (Sum.inl r₁) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp only [Layer.apply, stackLayer, Matrix.mulVec, dotProduct, Pi.add_apply,
        finConcat, Equiv.symm_apply_apply]
      have hrow : vStackMatrix L₁.W L₂.W (finSumFinEquiv (Sum.inl r₁)) = L₁.W r₁ := by
        funext j
        simp [vStackMatrix]
      rw [hrow]
  | inr r₂ =>
      have hi' : i = finSumFinEquiv (Sum.inr r₂) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      simp only [Layer.apply, stackLayer, Matrix.mulVec, dotProduct, Pi.add_apply,
        finConcat, Equiv.symm_apply_apply]
      have hrow : vStackMatrix L₁.W L₂.W (finSumFinEquiv (Sum.inr r₂)) = L₂.W r₂ := by
        funext j
        simp [vStackMatrix]
      rw [hrow]

lemma sumAffineLayer_apply {n₁ n₂ : ℕ} (L₁ : Layer 1 n₁) (L₂ : Layer 1 n₂)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    (sumAffineLayer L₁ L₂).apply (finConcat x y) 0 =
      L₁.apply x 0 + L₂.apply y 0 := by
  simp only [Layer.apply, sumAffineLayer, Matrix.mulVec, dotProduct, Pi.add_apply,
    Matrix.of_apply]
  rw [Fintype.sum_equiv finSumFinEquiv.symm
    (fun j : Fin (n₁ + n₂) =>
      (match finSumFinEquiv.symm j with
        | Sum.inl k => L₁.W 0 k
        | Sum.inr k => L₂.W 0 k) * finConcat x y j)
    (fun j : Fin n₁ ⊕ Fin n₂ => match j with
      | Sum.inl k => L₁.W 0 k * x k
      | Sum.inr k => L₂.W 0 k * y k) (by
        intro j
        cases hj : finSumFinEquiv.symm j with
        | inl k =>
            have hj' : j = finSumFinEquiv (Sum.inl k) := by
              rw [← hj, Equiv.apply_symm_apply]
            rw [hj']
            simp [finConcat]
        | inr k =>
            have hj' : j = finSumFinEquiv (Sum.inr k) := by
              rw [← hj, Equiv.apply_symm_apply]
            rw [hj']
            simp [finConcat])]
  rw [Fintype.sum_sum_type]
  ring

@[simp] lemma addAffineLayer_apply {n : ℕ} (L₁ L₂ : Layer 1 n) (x : Fin n → ℝ) :
    (addAffineLayer L₁ L₂).apply x = L₁.apply x + L₂.apply x := by
  ext i
  simp [addAffineLayer, Layer.apply, Matrix.add_mulVec, Pi.add_apply]
  ring

lemma oppositeRow_stackLayer_inl_iff {m₁ m₂ n : ℕ}
    (L₁ : Layer m₁ n) (L₂ : Layer m₂ n) (i j : Fin m₁) :
    OppositeRow (stackLayer L₁ L₂).W (stackLayer L₁ L₂).b
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) ↔
      OppositeRow L₁.W L₁.b i j := by
  constructor
  · rintro ⟨hW, hb⟩
    refine ⟨?_, ?_⟩
    · funext k
      have hk := congrFun hW k
      simpa [stackLayer, vStackMatrix, Matrix.of_apply] using hk
    · simpa [stackLayer, finConcat] using hb
  · rintro ⟨hW, hb⟩
    refine ⟨?_, ?_⟩
    · funext k
      simp [stackLayer, vStackMatrix, Matrix.of_apply] at hW ⊢
      exact congrFun hW k
    · simpa [stackLayer, finConcat] using hb

lemma oppositeRow_stackLayer_inr_iff {m₁ m₂ n : ℕ}
    (L₁ : Layer m₁ n) (L₂ : Layer m₂ n) (i j : Fin m₂) :
    OppositeRow (stackLayer L₁ L₂).W (stackLayer L₁ L₂).b
        (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) ↔
      OppositeRow L₂.W L₂.b i j := by
  constructor
  · rintro ⟨hW, hb⟩
    refine ⟨?_, ?_⟩
    · funext k
      have hk := congrFun hW k
      simpa [stackLayer, vStackMatrix, Matrix.of_apply] using hk
    · simpa [stackLayer, finConcat] using hb
  · rintro ⟨hW, hb⟩
    refine ⟨?_, ?_⟩
    · funext k
      simp [stackLayer, vStackMatrix, Matrix.of_apply] at hW ⊢
      exact congrFun hW k
    · simpa [stackLayer, finConcat] using hb

lemma admissible_stackLayer_left {m₁ m₂ n : ℕ}
    (L₁ : Layer m₁ n) (L₂ : Layer m₂ n) {S : Finset (Fin (m₁ + m₂))}
    (hS : Admissible (stackLayer L₁ L₂).W (stackLayer L₁ L₂).b S) :
    Admissible L₁.W L₁.b (sumSplitLeft S) := by
  intro i hi j hj hij hop
  have hi' : finSumFinEquiv (Sum.inl i) ∈ S := (mem_sumSplitLeft S i).mp hi
  have hj' : finSumFinEquiv (Sum.inl j) ∈ S := (mem_sumSplitLeft S j).mp hj
  have hij' : finSumFinEquiv (Sum.inl i : Fin m₁ ⊕ Fin m₂) ≠
      finSumFinEquiv (Sum.inl j : Fin m₁ ⊕ Fin m₂) := by
    intro h
    exact hij (Sum.inl.inj (finSumFinEquiv.injective h))
  exact hS _ hi' _ hj' hij' ((oppositeRow_stackLayer_inl_iff L₁ L₂ i j).mpr hop)

lemma admissible_stackLayer_right {m₁ m₂ n : ℕ}
    (L₁ : Layer m₁ n) (L₂ : Layer m₂ n) {S : Finset (Fin (m₁ + m₂))}
    (hS : Admissible (stackLayer L₁ L₂).W (stackLayer L₁ L₂).b S) :
    Admissible L₂.W L₂.b (sumSplitRight S) := by
  intro i hi j hj hij hop
  have hi' : finSumFinEquiv (Sum.inr i) ∈ S := (mem_sumSplitRight S i).mp hi
  have hj' : finSumFinEquiv (Sum.inr j) ∈ S := (mem_sumSplitRight S j).mp hj
  have hij' : finSumFinEquiv (Sum.inr i : Fin m₁ ⊕ Fin m₂) ≠
      finSumFinEquiv (Sum.inr j : Fin m₁ ⊕ Fin m₂) := by
    intro h
    exact hij (Sum.inr.inj (finSumFinEquiv.injective h))
  exact hS _ hi' _ hj' hij' ((oppositeRow_stackLayer_inr_iff L₁ L₂ i j).mpr hop)

lemma admissible_blockDiagLayer_left {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : Layer m₁ n₁) (L₂ : Layer m₂ n₂) {S : Finset (Fin (m₁ + m₂))}
    (hS : Admissible (blockDiagLayer L₁ L₂).W (blockDiagLayer L₁ L₂).b S) :
    Admissible L₁.W L₁.b (sumSplitLeft S) := by
  intro i hi j hj hij hop
  have hi' : finSumFinEquiv (Sum.inl i) ∈ S := (mem_sumSplitLeft S i).mp hi
  have hj' : finSumFinEquiv (Sum.inl j) ∈ S := (mem_sumSplitLeft S j).mp hj
  have hij' : finSumFinEquiv (Sum.inl i : Fin m₁ ⊕ Fin m₂) ≠
      finSumFinEquiv (Sum.inl j : Fin m₁ ⊕ Fin m₂) := by
    intro h
    exact hij (Sum.inl.inj (finSumFinEquiv.injective h))
  exact hS _ hi' _ hj' hij'
    ((oppositeRow_blockDiagFin_inl_iff L₁.W L₁.b L₂.W L₂.b i j).mpr hop)

lemma admissible_blockDiagLayer_right {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : Layer m₁ n₁) (L₂ : Layer m₂ n₂) {S : Finset (Fin (m₁ + m₂))}
    (hS : Admissible (blockDiagLayer L₁ L₂).W (blockDiagLayer L₁ L₂).b S) :
    Admissible L₂.W L₂.b (sumSplitRight S) := by
  intro i hi j hj hij hop
  have hi' : finSumFinEquiv (Sum.inr i) ∈ S := (mem_sumSplitRight S i).mp hi
  have hj' : finSumFinEquiv (Sum.inr j) ∈ S := (mem_sumSplitRight S j).mp hj
  have hij' : finSumFinEquiv (Sum.inr i : Fin m₁ ⊕ Fin m₂) ≠
      finSumFinEquiv (Sum.inr j : Fin m₁ ⊕ Fin m₂) := by
    intro h
    exact hij (Sum.inr.inj (finSumFinEquiv.injective h))
  exact hS _ hi' _ hj' hij'
    ((oppositeRow_blockDiagFin_inr_iff L₁.W L₁.b L₂.W L₂.b i j).mpr hop)

lemma boundOn_stackLayer {m₁ m₂ n : ℕ} (L₁ : Layer m₁ n) (L₂ : Layer m₂ n)
    {prev : Finset (Finset (Fin n))} {g₁ g₂ : ℝ}
    (h₁ : BoundOn L₁.W L₁.b prev g₁) (h₂ : BoundOn L₂.W L₂.b prev g₂)
    {g₃ : ℝ} (hg : Real.sqrt (g₁ ^ 2 + g₂ ^ 2) ≤ g₃) :
    BoundOn (stackLayer L₁ L₂).W (stackLayer L₁ L₂).b prev g₃ := by
  classical
  intro S T hS hT
  have h₁' := h₁ (sumSplitLeft S) T
    (admissible_stackLayer_left L₁ L₂ hS) hT
  have h₂' := h₂ (sumSplitRight S) T
    (admissible_stackLayer_right L₁ L₂ hS) hT
  have h₁0 : 0 ≤ submatrixNorm L₁.W (sumSplitLeft S) T := norm_nonneg _
  have h₂0 : 0 ≤ submatrixNorm L₂.W (sumSplitRight S) T := norm_nonneg _
  have hsq := submatrixNorm_vStackMatrix_le L₁.W L₂.W S T
  have hsq' : Real.sqrt (submatrixNorm L₁.W (sumSplitLeft S) T ^ 2 +
      submatrixNorm L₂.W (sumSplitRight S) T ^ 2) ≤ Real.sqrt (g₁ ^ 2 + g₂ ^ 2) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add (pow_le_pow_left₀ h₁0 h₁' 2) (pow_le_pow_left₀ h₂0 h₂' 2)
  exact (hsq.trans hsq').trans hg

lemma boundOn_blockDiagLayer {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : Layer m₁ n₁) (L₂ : Layer m₂ n₂)
    {prev₁ : Finset (Finset (Fin n₁))} {prev₂ : Finset (Finset (Fin n₂))}
    {g₁ g₂ g₃ : ℝ}
    (h₁ : BoundOn L₁.W L₁.b prev₁ g₁) (h₂ : BoundOn L₂.W L₂.b prev₂ g₂)
    (hg : max g₁ g₂ ≤ g₃) :
    BoundOn (blockDiagLayer L₁ L₂).W (blockDiagLayer L₁ L₂).b
      (prodPrevFamily prev₁ prev₂) g₃ := by
  classical
  intro S T hS hT
  let S₁ := sumSplitLeft S
  let S₂ := sumSplitRight S
  let T₁ := sumSplitLeft T
  let T₂ := sumSplitRight T
  have hTsplit := mem_prodPrevFamily.mp hT
  have hS₁ : Admissible L₁.W L₁.b S₁ :=
    admissible_blockDiagLayer_left L₁ L₂ hS
  have hS₂ : Admissible L₂.W L₂.b S₂ :=
    admissible_blockDiagLayer_right L₁ L₂ hS
  have hle₁ : submatrixNorm L₁.W S₁ T₁ ≤ g₁ := h₁ S₁ T₁ hS₁ hTsplit.1
  have hle₂ : submatrixNorm L₂.W S₂ T₂ ≤ g₂ := h₂ S₂ T₂ hS₂ hTsplit.2
  let M : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ :=
    blockDiagFin L₁.W L₂.W
  let C : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ :=
    Layer.colMask T (Layer.rowMask S M)
  let A : Matrix (Fin m₁) (Fin n₁) ℝ := Layer.colMask T₁ (Layer.rowMask S₁ L₁.W)
  let B : Matrix (Fin m₂) (Fin n₂) ℝ := Layer.colMask T₂ (Layer.rowMask S₂ L₂.W)
  let D : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
    Matrix.fromBlocks A 0 0 B
  have hEq : C = D.reindex finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp only [C, D, M, A, B, Layer.colMask, Layer.rowMask, blockDiagFin,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ =>
        have hi' : i = finSumFinEquiv (Sum.inl i₁) := by
          rw [← hi, Equiv.apply_symm_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl j₁ =>
            have hj' : j = finSumFinEquiv (Sum.inl j₁) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [hi', hj', S₁, T₁, sumSplitLeft, mem_sumSplitLeft]
        | inr j₂ =>
            have hj' : j = finSumFinEquiv (Sum.inr j₂) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [hi', hj', S₁, T₂, sumSplitLeft, sumSplitRight,
              mem_sumSplitLeft, mem_sumSplitRight]
    | inr i₂ =>
        have hi' : i = finSumFinEquiv (Sum.inr i₂) := by
          rw [← hi, Equiv.apply_symm_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl j₁ =>
            have hj' : j = finSumFinEquiv (Sum.inl j₁) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [hi', hj', S₂, T₁, sumSplitLeft, sumSplitRight,
              mem_sumSplitLeft, mem_sumSplitRight]
        | inr j₂ =>
            have hj' : j = finSumFinEquiv (Sum.inr j₂) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [hi', hj', S₂, T₂, sumSplitRight, mem_sumSplitRight]
  have hsub := Layer.norm_submatrix_le_mask M S T
  have hC : ‖C‖ = ‖D‖ := by
    rw [hEq, Matrix.norm_reindex_eq]
  have hD : ‖D‖ ≤ max ‖A‖ ‖B‖ := Matrix.norm_fromBlocks_diag_le A B
  have hA : ‖A‖ ≤ g₁ := (Layer.norm_mask_le_submatrix L₁.W S₁ T₁).trans hle₁
  have hB : ‖B‖ ≤ g₂ := (Layer.norm_mask_le_submatrix L₂.W S₂ T₂).trans hle₂
  have hnorm : submatrixNorm (blockDiagLayer L₁ L₂).W S T ≤ max g₁ g₂ := by
    calc
      submatrixNorm (blockDiagLayer L₁ L₂).W S T ≤ ‖C‖ := hsub
      _ = ‖D‖ := hC
      _ ≤ max ‖A‖ ‖B‖ := hD
      _ ≤ max g₁ g₂ := max_le_max hA hB
  exact hnorm.trans hg

lemma row_sq_le_submatrixNorm_full {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ)
    (T : Finset (Fin n)) :
    (∑ j ∈ T, (A 0 j) ^ 2) ≤ submatrixNorm A Finset.univ T ^ 2 := by
  classical
  let B : Matrix {i // i ∈ (Finset.univ : Finset (Fin 1))} {j // j ∈ T} ℝ :=
    A.submatrix (fun i => i.1) (fun j => j.1)
  change (∑ j ∈ T, (A 0 j) ^ 2) ≤ ‖B‖ ^ 2
  let e : EuclideanSpace ℝ {i // i ∈ (Finset.univ : Finset (Fin 1))} :=
    EuclideanSpace.single ⟨0, Finset.mem_univ _⟩ 1
  let z : EuclideanSpace ℝ {j // j ∈ T} :=
    WithLp.toLp 2 (Bᴴ.mulVec e.ofLp)
  have hz : ‖z‖ ≤ ‖B‖ := by
    have hB' : ‖Bᴴ‖ = ‖B‖ := Matrix.l2_opNorm_conjTranspose B
    have hm := Matrix.l2_opNorm_mulVec Bᴴ e
    have he : ‖e‖ = 1 := by simp [e]
    calc
      ‖z‖ ≤ ‖Bᴴ‖ * ‖e‖ := hm
      _ = ‖B‖ := by rw [hB', he, mul_one]
  have hz_sq : ‖z‖ ^ 2 = ∑ j ∈ T, (A 0 j) ^ 2 := by
    calc
      ‖z‖ ^ 2 = ∑ j : {j // j ∈ T}, ‖z.ofLp j‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq z
      _ = ∑ j : {j // j ∈ T}, (A 0 j.1) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _
        have hzj : z.ofLp j = A 0 j.1 := by
          simp only [z, WithLp.ofLp_toLp, Matrix.conjTranspose_apply, star_trivial,
            Matrix.mulVec, dotProduct, B, Matrix.submatrix_apply, e,
            EuclideanSpace.single_apply]
          rw [Finset.sum_eq_single (⟨0, Finset.mem_univ _⟩ : {i // i ∈ Finset.univ})]
          · simp
          · intro i _ hi
            simp [hi]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        rw [hzj, Real.norm_eq_abs, sq_abs]
      _ = ∑ j ∈ T, (A 0 j) ^ 2 :=
        Finset.sum_coe_sort T (fun j => (A 0 j) ^ 2)
  have hsq : ‖z‖ ^ 2 ≤ ‖B‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) hz 2
  rw [← hz_sq]
  exact hsq

lemma boundOn_sumAffineLayer {n₁ n₂ : ℕ} (L₁ : Layer 1 n₁) (L₂ : Layer 1 n₂)
    {prev₁ : Finset (Finset (Fin n₁))} {prev₂ : Finset (Finset (Fin n₂))}
    {g₁ g₂ g₃ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (h₁ : BoundOn L₁.W L₁.b prev₁ g₁) (h₂ : BoundOn L₂.W L₂.b prev₂ g₂)
    (hg : Real.sqrt (g₁ ^ 2 + g₂ ^ 2) ≤ g₃) :
    BoundOn (sumAffineLayer L₁ L₂).W (sumAffineLayer L₁ L₂).b
      (prodPrevFamily prev₁ prev₂) g₃ := by
  classical
  intro S T hS hT
  have hTsplit := mem_prodPrevFamily.mp hT
  have hS0 : Admissible L₁.W L₁.b S := by
    intro i _ j _ hij _
    fin_cases i
    fin_cases j
    exact (hij rfl).elim
  have hS0' : Admissible L₂.W L₂.b S := by
    intro i _ j _ hij _
    fin_cases i
    fin_cases j
    exact (hij rfl).elim
  have hle₁ : submatrixNorm L₁.W S (sumSplitLeft T) ≤ g₁ :=
    h₁ S (sumSplitLeft T) hS0 hTsplit.1
  have hle₂ : submatrixNorm L₂.W S (sumSplitRight T) ≤ g₂ :=
    h₂ S (sumSplitRight T) hS0' hTsplit.2
  by_cases hSne : S.Nonempty
  · have hS_eq : S = Finset.univ := by
      have hcard : S.card ≤ 1 := by
        simpa using Finset.card_le_univ S
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne
      have hcard1 : S.card = 1 := by omega
      simpa using Finset.eq_univ_of_card S hcard1
    have hsq₁ : ∑ j ∈ sumSplitLeft T, (L₁.W 0 j) ^ 2 ≤ g₁ ^ 2 := by
      have h := row_sq_le_submatrixNorm_full L₁.W (sumSplitLeft T)
      have hle_sq : submatrixNorm L₁.W Finset.univ (sumSplitLeft T) ^ 2 ≤ g₁ ^ 2 := by
        rw [← hS_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) hle₁ 2
      exact h.trans hle_sq
    have hsq₂ : ∑ j ∈ sumSplitRight T, (L₂.W 0 j) ^ 2 ≤ g₂ ^ 2 := by
      have h := row_sq_le_submatrixNorm_full L₂.W (sumSplitRight T)
      have hle_sq : submatrixNorm L₂.W Finset.univ (sumSplitRight T) ^ 2 ≤ g₂ ^ 2 := by
        rw [← hS_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) hle₂ 2
      exact h.trans hle_sq
    have hsum_full : ∑ j ∈ T, ((sumAffineLayer L₁ L₂).W 0 j) ^ 2 ≤
        g₁ ^ 2 + g₂ ^ 2 := by
      rw [sum_finset_sumIndex T (fun j => ((sumAffineLayer L₁ L₂).W 0 j) ^ 2)]
      have hL : (∑ a ∈ sumSplitLeft T,
          ((sumAffineLayer L₁ L₂).W 0 (finSumFinEquiv (Sum.inl a))) ^ 2) =
          ∑ a ∈ sumSplitLeft T, (L₁.W 0 a) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro a _
        simp [sumAffineLayer]
      have hR : (∑ b ∈ sumSplitRight T,
          ((sumAffineLayer L₁ L₂).W 0 (finSumFinEquiv (Sum.inr b))) ^ 2) =
          ∑ b ∈ sumSplitRight T, (L₂.W 0 b) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro b _
        simp [sumAffineLayer]
      rw [hL, hR]
      linarith
    have hbound : submatrixNorm (sumAffineLayer L₁ L₂).W S T ≤
        Real.sqrt (g₁ ^ 2 + g₂ ^ 2) := by
      rw [submatrixNorm, hS_eq]
      let B : Matrix {i // i ∈ (Finset.univ : Finset (Fin 1))} {j // j ∈ T} ℝ :=
        (sumAffineLayer L₁ L₂).W.submatrix (fun i => i.1) (fun j => j.1)
      change ‖B‖ ≤ Real.sqrt (g₁ ^ 2 + g₂ ^ 2)
      refine Matrix.norm_le_of_row_orth B (Real.sqrt_nonneg _) ?_ ?_
      · intro i j hij
        exfalso
        apply hij
        apply Subtype.ext
        fin_cases i
        fin_cases j
        rfl
      · intro i
        have hrow : (∑ j : {j // j ∈ T}, (B i j) ^ 2) =
            ∑ j ∈ T, ((sumAffineLayer L₁ L₂).W 0 j) ^ 2 := by
          have hi0 : i.1 = 0 := by fin_cases i; rfl
          calc
            (∑ j : {j // j ∈ T}, (B i j) ^ 2)
                = ∑ j : {j // j ∈ T},
                    ((sumAffineLayer L₁ L₂).W 0 j.1) ^ 2 := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  simp [B, hi0]
            _ = ∑ j ∈ T, ((sumAffineLayer L₁ L₂).W 0 j) ^ 2 :=
                  Finset.sum_coe_sort T
                    (fun j => ((sumAffineLayer L₁ L₂).W 0 j) ^ 2)
        rw [hrow, Real.sq_sqrt (by positivity)]
        exact hsum_full
    exact hbound.trans hg
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    rw [hSempty]
    unfold submatrixNorm
    have hz : (sumAffineLayer L₁ L₂).W.submatrix
        (fun i : {i // i ∈ (∅ : Finset (Fin 1))} => i.1)
        (fun j : {j // j ∈ T} => j.1) = 0 := by
      ext i
      exact False.elim (Finset.notMem_empty i.1 i.2)
    rw [hz]
    have hg0 : 0 ≤ g₃ := (Real.sqrt_nonneg _).trans hg
    simpa using hg0

end Layer

namespace Net

/-- Sum of two equal-depth scalar networks evaluated on disjoint input blocks. -/
noncomputable def sumAux {n₁ n₂ : ℕ} : Net n₁ 1 → Net n₂ 1 → Net (n₁ + n₂) 1
  | .affine L₁, .affine L₂ => .affine (Layer.sumAffineLayer L₁ L₂)
  | .relu L₁ rest₁, .relu L₂ rest₂ =>
      .relu (Layer.blockDiagLayer L₁ L₂) (sumAux rest₁ rest₂)
  | _, _ => .affine ⟨0, 0⟩

/-- Shared-input sum of two equal-depth scalar networks. -/
noncomputable def sumShared {d : ℕ} : Net d 1 → Net d 1 → Net d 1
  | .affine L₁, .affine L₂ => .affine (Layer.addAffineLayer L₁ L₂)
  | .relu L₁ rest₁, .relu L₂ rest₂ =>
      .relu (Layer.stackLayer L₁ L₂) (sumAux rest₁ rest₂)
  | _, _ => .affine ⟨0, 0⟩

lemma depth_sumAux {n₁ n₂ : ℕ} : (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    r₁.depth = r₂.depth → (sumAux r₁ r₂).depth = r₁.depth
  | .affine L₁, .affine L₂, _ => by simp [sumAux, Net.depth]
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [sumAux, Net.depth]
      exact congrArg (· + 1) (depth_sumAux rest₁ rest₂ hd')

lemma depth_sumShared {d : ℕ} : (n₁ n₂ : Net d 1) →
    n₁.depth = n₂.depth → (sumShared n₁ n₂).depth = n₁.depth
  | .affine L₁, .affine L₂, _ => by simp [sumShared, Net.depth]
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [sumShared, Net.depth]
      exact congrArg (· + 1) (depth_sumAux rest₁ rest₂ hd')

lemma width_sumAux_le {n₁ n₂ : ℕ} : (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    r₁.depth = r₂.depth → (sumAux r₁ r₂).width ≤ r₁.width + r₂.width
  | @Net.affine n₁ _ L₁, @Net.affine n₂ _ L₂, _ => by
      simp only [sumAux, Net.width]
      have hsum : n₁ + n₂ ≤ max n₁ 1 + max n₂ 1 :=
        Nat.add_le_add (le_max_left _ _) (le_max_left _ _)
      have h1 : 1 ≤ max n₁ 1 + max n₂ 1 := by
        have ha : 1 ≤ max n₁ 1 := le_max_right _ _
        have hb : 0 ≤ max n₂ 1 := Nat.zero_le _
        omega
      exact max_le hsum h1
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | @Net.relu n₁ m₁ _ L₁ rest₁, @Net.relu n₂ m₂ _ L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have ihw := width_sumAux_le rest₁ rest₂ hd'
      simp only [sumAux, Net.width]
      refine max_le ?_ ?_
      · have h1 : n₁ ≤ max n₁ rest₁.width := le_max_left n₁ rest₁.width
        have h2 : n₂ ≤ max n₂ rest₂.width := le_max_left n₂ rest₂.width
        exact Nat.add_le_add h1 h2
      · calc (sumAux rest₁ rest₂).width ≤ rest₁.width + rest₂.width := ihw
          _ ≤ max n₁ rest₁.width + max n₂ rest₂.width :=
            Nat.add_le_add (le_max_right _ _) (le_max_right _ _)

lemma width_sumShared_le {d : ℕ} : (n₁ n₂ : Net d 1) →
    n₁.depth = n₂.depth → (sumShared n₁ n₂).width ≤ n₁.width + n₂.width
  | .affine L₁, .affine L₂, _ => by
      simp only [sumShared, Net.width]
      refine max_le ?_ ?_
      · have h := le_max_left d 1
        omega
      · have h : 1 ≤ max d 1 := le_max_right d 1
        omega
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have ihw := width_sumAux_le rest₁ rest₂ hd'
      simp only [sumShared, Net.width]
      refine max_le ?_ ?_
      · have h1 : d ≤ max d rest₁.width := le_max_left _ _
        have h2 : d ≤ max d rest₂.width := le_max_left _ _
        calc d ≤ d + d := Nat.le_add_right d d
          _ ≤ max d rest₁.width + max d rest₂.width := Nat.add_le_add h1 h2
      · calc (sumAux rest₁ rest₂).width ≤ rest₁.width + rest₂.width := ihw
          _ ≤ max d rest₁.width + max d rest₂.width :=
            Nat.add_le_add (le_max_right _ _) (le_max_right _ _)

lemma evalVec_sumAux {n₁ n₂ : ℕ} : (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    r₁.depth = r₂.depth → (x₁ : Fin n₁ → ℝ) → (x₂ : Fin n₂ → ℝ) →
    evalVec (sumAux r₁ r₂) (Layer.finConcat x₁ x₂) 0 =
      evalVec r₁ x₁ 0 + evalVec r₂ x₂ 0
  | .affine L₁, .affine L₂, _, x₁, x₂ => by
      simp [sumAux, evalVec, Layer.sumAffineLayer_apply]
  | .relu L₁ rest₁, .affine L₂, hd, _, _ => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd, _, _ => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd, x₁, x₂ => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [sumAux, evalVec, Layer.blockDiagLayer_apply]
      rw [reluVec_finConcat']
      rw [evalVec_sumAux rest₁ rest₂ hd' (reluVec (L₁.apply x₁)) (reluVec (L₂.apply x₂))]

lemma evalVec_sumShared {d : ℕ} : (n₁ n₂ : Net d 1) →
    n₁.depth = n₂.depth → (x : Fin d → ℝ) →
    evalVec (sumShared n₁ n₂) x 0 = evalVec n₁ x 0 + evalVec n₂ x 0
  | .affine L₁, .affine L₂, _, x => by
      simp [sumShared, evalVec, Layer.addAffineLayer_apply]
  | .relu L₁ rest₁, .affine L₂, hd, _ => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd, _ => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd, x => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [sumShared, evalVec, Layer.stackLayer_apply]
      rw [reluVec_finConcat']
      rw [evalVec_sumAux rest₁ rest₂ hd' (reluVec (L₁.apply x)) (reluVec (L₂.apply x))]

lemma sqrt_max_le_sqrt_sq_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply max_le
  · have hle : a ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
    calc
      a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt hle
  · have hle : b ^ 2 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a]
    calc
      b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb).symm
      _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt hle

lemma admissibleSets_blockDiag_subset_prodPrevFamily {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : Layer m₁ n₁) (L₂ : Layer m₂ n₂) :
    admissibleSets (Layer.blockDiagLayer L₁ L₂).W (Layer.blockDiagLayer L₁ L₂).b ⊆
      prodPrevFamily (admissibleSets L₁.W L₁.b) (admissibleSets L₂.W L₂.b) := by
  classical
  intro S hS
  rw [mem_prodPrevFamily]
  refine ⟨?_, ?_⟩
  · rw [admissibleSets, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact Layer.admissible_blockDiagLayer_left L₁ L₂ ((Finset.mem_filter.mp hS).2)
  · rw [admissibleSets, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact Layer.admissible_blockDiagLayer_right L₁ L₂ ((Finset.mem_filter.mp hS).2)

lemma admissibleSets_stack_subset_prodPrevFamily {m₁ m₂ n : ℕ}
    (L₁ : Layer m₁ n) (L₂ : Layer m₂ n) :
    admissibleSets (Layer.stackLayer L₁ L₂).W (Layer.stackLayer L₁ L₂).b ⊆
      prodPrevFamily (admissibleSets L₁.W L₁.b) (admissibleSets L₂.W L₂.b) := by
  classical
  intro S hS
  rw [mem_prodPrevFamily]
  refine ⟨?_, ?_⟩
  · rw [admissibleSets, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact Layer.admissible_stackLayer_left L₁ L₂ ((Finset.mem_filter.mp hS).2)
  · rw [admissibleSets, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact Layer.admissible_stackLayer_right L₁ L₂ ((Finset.mem_filter.mp hS).2)

lemma balancedTail_mono {n m : ℕ} {net : Net n m}
    {prev₁ prev₂ : Finset (Finset (Fin n))} {last : ℝ}
    (hsub : prev₂ ⊆ prev₁) (h : BalancedTail net prev₁ last) :
    BalancedTail net prev₂ last := by
  induction h with
  | affine L prev last hL =>
      exact BalancedTail.affine L prev₂ last (Layer.boundOn_mono L.W L.b hsub hL)
  | relu L rest prev last hL hTail ih =>
      exact BalancedTail.relu L rest prev₂ last (Layer.boundOn_mono L.W L.b hsub hL) hTail

/-- A disjoint-input balanced tail is again balanced, with the final factor
combined in the paper's Euclidean (`sqrt` of sum of squares) way. -/
lemma balancedTail_sumAux {n₁ n₂ : ℕ} :
    (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    (prev₁ : Finset (Finset (Fin n₁))) → (hprev₁ : prev₁.Nonempty) →
    (prev₂ : Finset (Finset (Fin n₂))) → (hprev₂ : prev₂.Nonempty) →
    (last₁ last₂ : ℝ) →
    r₁.depth = r₂.depth →
    BalancedTail r₁ prev₁ last₁ → BalancedTail r₂ prev₂ last₂ →
    BalancedTail (sumAux r₁ r₂) (prodPrevFamily prev₁ prev₂)
      (Real.sqrt (last₁ ^ 2 + last₂ ^ 2))
  | .affine L₁, .affine L₂, prev₁, hprev₁, prev₂, hprev₂, last₁, last₂, _,
      .affine _ _ _ hL₁, .affine _ _ _ hL₂ => by
      have hbound := Layer.boundOn_sumAffineLayer L₁ L₂
        (Layer.boundOn_nonneg _ _ prev₁ hprev₁ hL₁)
        (Layer.boundOn_nonneg _ _ prev₂ hprev₂ hL₂) hL₁ hL₂ le_rfl
      simpa [sumAux] using
        (BalancedTail.affine (Layer.sumAffineLayer L₁ L₂)
          (prodPrevFamily prev₁ prev₂) (Real.sqrt (last₁ ^ 2 + last₂ ^ 2)) hbound)
  | .relu L₁ rest₁, .affine L₂, _, _, _, _, _, _, hd, _, _ => by
      simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, _, _, _, _, _, _, hd, _, _ => by
      simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, prev₁, hprev₁, prev₂, hprev₂, last₁, last₂, hd,
      .relu _ _ _ _ hL₁ hTail₁, .relu _ _ _ _ hL₂ hTail₂ => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have hblock : Layer.BoundOn (Layer.blockDiagLayer L₁ L₂).W
          (Layer.blockDiagLayer L₁ L₂).b (prodPrevFamily prev₁ prev₂) 1 := by
        apply Layer.boundOn_blockDiagLayer L₁ L₂ hL₁ hL₂
        norm_num
      have htail : BalancedTail (sumAux rest₁ rest₂)
          (prodPrevFamily (admissibleSets L₁.W L₁.b) (admissibleSets L₂.W L₂.b))
          (Real.sqrt (last₁ ^ 2 + last₂ ^ 2)) :=
        balancedTail_sumAux rest₁ rest₂
          (admissibleSets L₁.W L₁.b) (admissibleSets_nonempty L₁.W L₁.b)
          (admissibleSets L₂.W L₂.b) (admissibleSets_nonempty L₂.W L₂.b)
          last₁ last₂ hd' hTail₁ hTail₂
      have hsub := admissibleSets_blockDiag_subset_prodPrevFamily L₁ L₂
      simpa [sumAux] using
        (BalancedTail.relu (Layer.blockDiagLayer L₁ L₂) (sumAux rest₁ rest₂)
          (prodPrevFamily prev₁ prev₂) (Real.sqrt (last₁ ^ 2 + last₂ ^ 2)) hblock
          (balancedTail_mono hsub htail))

/-- Balanced disjoint-input sum. -/
lemma balanced_sumAux {n₁ n₂ : ℕ} (r₁ : Net n₁ 1) (r₂ : Net n₂ 1)
    (prev₁ : Finset (Finset (Fin n₁))) (hprev₁ : prev₁.Nonempty)
    (prev₂ : Finset (Finset (Fin n₂))) (hprev₂ : prev₂.Nonempty)
    (first₁ last₁ first₂ last₂ : ℝ) (hd : r₁.depth = r₂.depth)
    (hB₁ : Balanced r₁ prev₁ first₁ last₁)
    (hB₂ : Balanced r₂ prev₂ first₂ last₂) :
    Balanced (sumAux r₁ r₂) (prodPrevFamily prev₁ prev₂)
      (Real.sqrt (first₁ ^ 2 + first₂ ^ 2))
      (Real.sqrt (last₁ ^ 2 + last₂ ^ 2)) := by
  cases hB₁ with
  | relu L₁ rest₁ _ first₁ last₁ hL₁ hTail₁ =>
      cases hB₂ with
      | relu L₂ rest₂ _ first₂ last₂ hL₂ hTail₂ =>
          have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
          let f₁ := first₁
          let f₂ := first₂
          have hf₁ : 0 ≤ f₁ := Layer.boundOn_nonneg L₁.W L₁.b prev₁ hprev₁ hL₁
          have hf₂ : 0 ≤ f₂ := Layer.boundOn_nonneg L₂.W L₂.b prev₂ hprev₂ hL₂
          have hfirst : Layer.BoundOn (Layer.blockDiagLayer L₁ L₂).W
              (Layer.blockDiagLayer L₁ L₂).b (prodPrevFamily prev₁ prev₂)
              (Real.sqrt (f₁ ^ 2 + f₂ ^ 2)) := by
            apply Layer.boundOn_blockDiagLayer L₁ L₂ hL₁ hL₂
            exact sqrt_max_le_sqrt_sq_add hf₁ hf₂
          have htail := balancedTail_sumAux rest₁ rest₂
            (admissibleSets L₁.W L₁.b) (admissibleSets_nonempty L₁.W L₁.b)
            (admissibleSets L₂.W L₂.b) (admissibleSets_nonempty L₂.W L₂.b)
            last₁ last₂ hd' hTail₁ hTail₂
          have hsub := admissibleSets_blockDiag_subset_prodPrevFamily L₁ L₂
          simpa [sumAux] using
            (Balanced.relu (Layer.blockDiagLayer L₁ L₂) (sumAux rest₁ rest₂)
              (prodPrevFamily prev₁ prev₂) (Real.sqrt (f₁ ^ 2 + f₂ ^ 2))
              (Real.sqrt (last₁ ^ 2 + last₂ ^ 2)) hfirst (balancedTail_mono hsub htail))

/-- Balanced shared-input sum. -/
lemma balanced_sumShared {d : ℕ} (n₁ n₂ : Net d 1)
    (prev : Finset (Finset (Fin d))) (hprev : prev.Nonempty)
    (first₁ last₁ first₂ last₂ : ℝ) (hd : n₁.depth = n₂.depth)
    (hB₁ : Balanced n₁ prev first₁ last₁)
    (hB₂ : Balanced n₂ prev first₂ last₂) :
    Balanced (sumShared n₁ n₂) prev
      (Real.sqrt (first₁ ^ 2 + first₂ ^ 2))
      (Real.sqrt (last₁ ^ 2 + last₂ ^ 2)) := by
  cases hB₁ with
  | relu L₁ rest₁ _ first₁ last₁ hL₁ hTail₁ =>
      cases hB₂ with
      | relu L₂ rest₂ _ first₂ last₂ hL₂ hTail₂ =>
          have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
          have hfirst : Layer.BoundOn (Layer.stackLayer L₁ L₂).W
              (Layer.stackLayer L₁ L₂).b prev (Real.sqrt (first₁ ^ 2 + first₂ ^ 2)) :=
            Layer.boundOn_stackLayer L₁ L₂ hL₁ hL₂ le_rfl
          have htail := balancedTail_sumAux rest₁ rest₂
            (admissibleSets L₁.W L₁.b) (admissibleSets_nonempty L₁.W L₁.b)
            (admissibleSets L₂.W L₂.b) (admissibleSets_nonempty L₂.W L₂.b)
            last₁ last₂ hd' hTail₁ hTail₂
          have hsub := admissibleSets_stack_subset_prodPrevFamily L₁ L₂
          simpa [sumShared] using
            (Balanced.relu (Layer.stackLayer L₁ L₂) (sumAux rest₁ rest₂)
              prev (Real.sqrt (first₁ ^ 2 + first₂ ^ 2))
              (Real.sqrt (last₁ ^ 2 + last₂ ^ 2)) hfirst (balancedTail_mono hsub htail))

end Net

end LipschitzNN
