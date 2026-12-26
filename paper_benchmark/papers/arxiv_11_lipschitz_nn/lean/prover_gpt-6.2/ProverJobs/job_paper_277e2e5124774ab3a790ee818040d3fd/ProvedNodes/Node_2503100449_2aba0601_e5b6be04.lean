import ProverJobs.job_paper_277e2e5124774ab3a790ee818040d3fd.Vocabulary
import ProverJobs.job_paper_277e2e5124774ab3a790ee818040d3fd.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.MaxMin
open Statlib.Imported.MaxMin.ReLUNet

namespace Statlib.Imported
open scoped BigOperators
noncomputable section

set_option autoImplicit false in
theorem orthogonal_rows_contraction_2aba0601 : ∀ {R C : Type*} [Fintype R] [Fintype C] (A : Matrix R C ℝ)
    (hOrth : ∀ i k : R, i ≠ k → (∑ j : C, A i j * A k j) = 0)
    (hRow : ∀ i : R, (∑ j : C, (A i j) ^ (2 : ℕ)) ≤ 1),
    letI : DecidableEq C := Classical.decEq C
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ 1 := by
  /- @proof-region region.target-node.session.d323f04e6c3d3812 begin -/
  intro R C _ _ A hOrth hRow
  classical
  letI : DecidableEq C := Classical.decEq C
  apply (ContinuousLinearMap.opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2
  intro x
  rw [one_mul]
  let y : EuclideanSpace ℝ R := Matrix.toEuclideanLin A x
  change ‖y‖ ≤ ‖x‖
  let r (i : R) : EuclideanSpace ℝ C := WithLp.toLp 2 (A i)
  let b : EuclideanSpace ℝ C := ∑ i : R, y.ofLp i • r i
  have hdot (u v : EuclideanSpace ℝ C) :
      inner ℝ u v = ∑ j : C, u.ofLp j * v.ofLp j := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [RCLike.inner_apply]
    change v.ofLp j * u.ofLp j = u.ofLp j * v.ofLp j
    exact mul_comm _ _
  have hy (i : R) : inner ℝ (r i) x = y.ofLp i := by
    rw [hdot]
    change (∑ j : C, A i j * x.ofLp j) = (Matrix.toEuclideanLin A x).ofLp i
    rw [Matrix.ofLp_toEuclideanLin_apply] <;> rfl
  have hrr (i k : R) : inner ℝ (r i) (r k) = ∑ j : C, A i j * A k j :=
    hdot (r i) (r k)
  have hself (i : R) : inner ℝ (r i) (r i) ≤ 1 := by
    rw [hrr]
    simpa only [pow_two] using hRow i
  have hysq : (∑ i : R, y.ofLp i ^ 2) = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply, pow_two] <;> rfl
  have hrb (i : R) : inner ℝ (r i) b = y.ofLp i * inner ℝ (r i) (r i) := by
    change inner ℝ (r i) (∑ k : R, y.ofLp k • r k) = _
    simp only [inner_sum, real_inner_smul_right]
    apply Finset.sum_eq_single i
    · intro k _ hki
      rw [hrr, hOrth i k (Ne.symm hki), mul_zero]
    · simp
  have hb : ‖b‖ ≤ ‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg b) (norm_nonneg y)).1
    rw [← real_inner_self_eq_norm_sq, ← hysq]
    calc
      inner ℝ b b = ∑ i : R, y.ofLp i * inner ℝ (r i) b := by
        conv_lhs => change inner ℝ (∑ i : R, y.ofLp i • r i) b
        simp only [sum_inner, real_inner_smul_left]
      _ = ∑ i : R, y.ofLp i ^ 2 * inner ℝ (r i) (r i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hrb i]
        ring
      _ ≤ ∑ i : R, y.ofLp i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hself i) (sq_nonneg (y.ofLp i))
  have hbx : inner ℝ b x = ‖y‖ ^ 2 := by
    change inner ℝ (∑ i : R, y.ofLp i • r i) x = _
    simp only [sum_inner, real_inner_smul_left, hy, ← pow_two, hysq]
  have hbound : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := calc
    ‖y‖ ^ 2 = inner ℝ b x := hbx.symm
    _ ≤ ‖b‖ * ‖x‖ := real_inner_le_norm b x
    _ ≤ ‖y‖ * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg x)
    _ = ‖x‖ * ‖y‖ := mul_comm _ _
  by_cases hzero : ‖y‖ = 0
  · rw [hzero]
    exact norm_nonneg x
  · rw [pow_two] at hbound
    exact le_of_mul_le_mul_right hbound (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hzero))
  /- @proof-region region.target-node.session.d323f04e6c3d3812 end -/

end

end Statlib.Imported
