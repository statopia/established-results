import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix MeasureTheory

noncomputable def rowNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin r, (M i j) ^ 2)

noncomputable def frobNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2)

lemma frobNorm_sq {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    (frobNorm M) ^ 2 = ∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2 := by
  rw [frobNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

lemma frobNorm_nonneg {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) : 0 ≤ frobNorm M := Real.sqrt_nonneg _

lemma opNorm_le_frobNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) :
    ‖M‖ ≤ frobNorm M := by
  let T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin r) ≪≫ₗ
      LinearMap.toContinuousLinearMap) M)
  have hT : ‖M‖ = ‖T‖ := rfl
  rw [hT]
  refine ContinuousLinearMap.opNorm_le_bound T (frobNorm_nonneg M) ?_
  intro x
  have hTapply : T x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    simp [T, Matrix.toEuclideanLin_apply]
  rw [hTapply]
  have hnorm : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 = ∑ i : Fin n, ((M *ᵥ x.ofLp) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hxnorm : ‖x‖ ^ 2 = ∑ j : Fin r, (x.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin n, ((M *ᵥ x.ofLp) i) ^ 2 ≤ (frobNorm M) ^ 2 * ‖x‖ ^ 2 := by
    rw [frobNorm_sq, hxnorm]
    calc
      ∑ i : Fin n, ((M *ᵥ x.ofLp) i) ^ 2
          ≤ ∑ i : Fin n, (∑ j : Fin r, (M i j) ^ 2) * (∑ j : Fin r, (x.ofLp j) ^ 2) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
              (fun j => M i j) (fun j => x.ofLp j)
            simpa [Matrix.mulVec, dotProduct] using hcs
      _ = (∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2) * (∑ j : Fin r, (x.ofLp j) ^ 2) := by
            rw [Finset.sum_mul]
  have hleft : 0 ≤ ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ := norm_nonneg _
  have hright : 0 ≤ frobNorm M * ‖x‖ := mul_nonneg (frobNorm_nonneg M) (norm_nonneg x)
  have hsq : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤ (frobNorm M * ‖x‖) ^ 2 := by
    rw [mul_pow, hnorm]
    exact hsum
  nlinarith
