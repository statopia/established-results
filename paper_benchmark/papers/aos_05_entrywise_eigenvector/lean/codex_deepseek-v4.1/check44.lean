import Mathlib

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable def rowNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin r, (M i j) ^ 2)

noncomputable def norm2Inf {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => rowNorm M i)

lemma rowNorm_sq {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    (rowNorm M i) ^ 2 = ∑ j : Fin r, (M i j) ^ 2 := by
  rw [rowNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

lemma norm2Inf_nonneg {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ norm2Inf hn M := by
  unfold norm2Inf
  exact (Real.sqrt_nonneg _).trans
    (Finset.le_sup' (fun i => rowNorm M i) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))

lemma le_norm2Inf {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowNorm M i ≤ norm2Inf hn M :=
  Finset.le_sup' (fun i => rowNorm M i) (Finset.mem_univ i)

lemma opNorm_le_of_mulVec {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ (Fin r),
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
  intro x
  simpa [Matrix.toEuclideanLin_apply] using h x

def rowColBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = m ∨ j = m then M i j else 0

lemma rowColBlock_mulVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : Fin n)
    (x : Fin n → ℝ) (i : Fin n) :
    (rowColBlock M m *ᵥ x) i =
      if i = m then ∑ j : Fin n, M m j * x j else M i m * x m := by
  by_cases hi : i = m
  · subst i
    simp [Matrix.mulVec, dotProduct, rowColBlock]
  · rw [if_neg hi]
    simp [Matrix.mulVec, dotProduct, rowColBlock, hi]

example {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (m : Fin n) :
    ‖rowColBlock M m‖ ≤ 2 * norm2Inf hn M := by
  have hsymm : ∀ i j, M i j = M j i := by
    have h := hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    intro i j
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun h i) j).symm
  have hC : 0 ≤ 2 * norm2Inf hn M := mul_nonneg (by norm_num) (norm2Inf_nonneg hn M)
  refine opNorm_le_of_mulVec _ hC ?_
  intro x
  let y : Fin n → ℝ := rowColBlock M m *ᵥ x.ofLp
  have hysq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm y‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hxsq : ‖x‖ ^ 2 = ∑ j : Fin n, (x.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hrow_le : rowNorm M m ≤ norm2Inf hn M := le_norm2Inf hn M m
  have hrow_le_sq : (rowNorm M m) ^ 2 ≤ (norm2Inf hn M) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hrow_le 2
  have hcauchy : (∑ j : Fin n, M m j * x.ofLp j) ^ 2 ≤
      (rowNorm M m) ^ 2 * ‖x‖ ^ 2 := by
    calc
      (∑ j : Fin n, M m j * x.ofLp j) ^ 2 ≤
          (∑ j : Fin n, (M m j) ^ 2) * ∑ j : Fin n, (x.ofLp j) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M m j) (fun j => x.ofLp j)
      _ = (rowNorm M m) ^ 2 * ‖x‖ ^ 2 := by rw [← rowNorm_sq, hxsq]
  have hxmem : (x.ofLp m) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hxsq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x.ofLp j)) (Finset.mem_univ m)
  have hcol : ∑ i ∈ Finset.univ.erase m, (M i m * x.ofLp m) ^ 2 ≤
      (norm2Inf hn M) ^ 2 * (x.ofLp m) ^ 2 := by
    calc
      ∑ i ∈ Finset.univ.erase m, (M i m * x.ofLp m) ^ 2 =
          (∑ i ∈ Finset.univ.erase m, (M i m) ^ 2) * (x.ofLp m) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      _ ≤ (∑ i : Fin n, (M i m) ^ 2) * (x.ofLp m) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun i _ _ => sq_nonneg _))
          (sq_nonneg _)
      _ = (∑ i : Fin n, (M m i) ^ 2) * (x.ofLp m) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hsymm i m]
      _ = (rowNorm M m) ^ 2 * (x.ofLp m) ^ 2 := by rw [rowNorm_sq]
      _ ≤ (norm2Inf hn M) ^ 2 * (x.ofLp m) ^ 2 := by gcongr
  have hsplit : ∑ i : Fin n, (y i) ^ 2 =
      (y m) ^ 2 + ∑ i ∈ Finset.univ.erase m, (y i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have hy_m : y m = ∑ j : Fin n, M m j * x.ofLp j := by
    simp [y, rowColBlock_mulVec_apply, dotProduct, Matrix.mulVec]
  have hy_off : ∑ i ∈ Finset.univ.erase m, (y i) ^ 2 =
      ∑ i ∈ Finset.univ.erase m, (M i m * x.ofLp m) ^ 2 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hne : i ≠ m := Finset.ne_of_mem_erase hi
    simp [y, rowColBlock_mulVec_apply, hne]
  have hsum_bound : ∑ i : Fin n, (y i) ^ 2 ≤
      (2 * norm2Inf hn M * ‖x‖) ^ 2 := by
    rw [hsplit, hy_m, hy_off]
    calc
      (∑ j : Fin n, M m j * x.ofLp j) ^ 2 +
          ∑ i ∈ Finset.univ.erase m, (M i m * x.ofLp m) ^ 2
          ≤ (norm2Inf hn M) ^ 2 * ‖x‖ ^ 2 + (norm2Inf hn M) ^ 2 * (x.ofLp m) ^ 2 := by
        exact add_le_add (hcauchy.trans (by gcongr))
          (hcol.trans (by gcongr))
      _ ≤ (norm2Inf hn M) ^ 2 * ‖x‖ ^ 2 + (norm2Inf hn M) ^ 2 * ‖x‖ ^ 2 := by
        gcongr
      _ ≤ (2 * norm2Inf hn M * ‖x‖) ^ 2 := by
        have hN := norm2Inf_nonneg hn M
        nlinarith [sq_nonneg (norm2Inf hn M * ‖x‖)]
  have hR : 0 ≤ 2 * norm2Inf hn M * ‖x‖ :=
    mul_nonneg hC (norm_nonneg x)
  have hsqle : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm y‖ ^ 2 ≤
      (2 * norm2Inf hn M * ‖x‖) ^ 2 := by
    rw [hysq]
    exact hsum_bound
  have hsqrt : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm y‖ ≤ 2 * norm2Inf hn M * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt hsqle
  simpa [y] using hsqrt
