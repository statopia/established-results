import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

lemma isUnit_diagonal_of_ne_zero {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d) := by
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (hd i)

lemma diag_inv_eq {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]
      rw [inv_mul_cancel₀ (hd i)]
      simp
    · intro b _ hb
      simp [Matrix.diagonal_apply_ne _ hb.symm]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : i = k
    · subst k
      rw [Matrix.diagonal_apply_ne _ hij]
      simp
    · rw [Matrix.diagonal_apply_ne _ hki]
      simp

lemma opNorm_diag_inv_le {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, d i ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ |d i|) :
    ‖(diagonal d)⁻¹‖ ≤ c⁻¹ := by
  rw [diag_inv_eq hd, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hc.le)]
  intro i
  rw [Real.norm_eq_abs, abs_inv]
  exact inv_anti₀ hc (h i)
