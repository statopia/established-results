import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

lemma opNorm_one_matrix (r : ℕ) [NeZero r] : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ = 1 := by
  have h : (1 : Matrix (Fin r) (Fin r) ℝ) = diagonal (fun _ : Fin r => (1 : ℝ)) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; simp
  · haveI : Nonempty (Fin r) := ⟨⟨0, NeZero.pos r⟩⟩
    have := norm_le_pi_norm (fun _ : Fin r => (1 : ℝ)) ⟨0, NeZero.pos r⟩
    simpa using this

lemma opNorm_eq_one_of_orthonormal_cols {r : ℕ} [NeZero r] {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ = 1 := by
  have hstar : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hstar, hU] at h
  rw [opNorm_one_matrix r] at h
  nlinarith [norm_nonneg U]

lemma matrix_inv_neumann_bound {r : ℕ} [NeZero r]
    {H Q : Matrix (Fin r) (Fin r) ℝ}
    (hQleft : Qᵀ * Q = 1) (hQright : Q * Qᵀ = 1)
    (hclose : ‖H - Q‖ < 1) :
    IsUnit H ∧
    ‖H⁻¹ - Qᵀ‖ ≤ ‖H - Q‖ / (1 - ‖H - Q‖) ∧
    ‖H⁻¹‖ ≤ 1 / (1 - ‖H - Q‖) := by
  classical
  let Y : Matrix (Fin r) (Fin r) ℝ := Qᵀ * (H - Q)
  have hQtr_norm : ‖Qᵀ‖ = 1 := opNorm_eq_one_of_orthonormal_cols hQright
  have hQ_norm : ‖Q‖ = 1 := opNorm_eq_one_of_orthonormal_cols hQleft
  have hYnorm : ‖Y‖ ≤ ‖H - Q‖ := by
    calc
      ‖Y‖ = ‖Qᵀ * (H - Q)‖ := rfl
      _ ≤ ‖Qᵀ‖ * ‖H - Q‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖H - Q‖ := by rw [hQtr_norm, one_mul]
  have hYlt : ‖Y‖ < 1 := lt_of_le_of_lt hYnorm hclose
  let t : Matrix (Fin r) (Fin r) ℝ := -Y
  have ht : ‖t‖ < 1 := by simpa [t, norm_neg] using hYlt
  have h1Yunit : IsUnit (1 + Y) := by
    simpa [t, sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one ht
  let R : Matrix (Fin r) (Fin r) ℝ := Ring.inverse (1 + Y)
  have hR : R = ∑' n : ℕ, t ^ n := by
    have h1 : (1 + Y : Matrix (Fin r) (Fin r) ℝ) = 1 - t := by simp [t]
    calc
      R = Ring.inverse (1 + Y) := rfl
      _ = Ring.inverse (1 - t) := by rw [h1]
      _ = ∑' n : ℕ, t ^ n := (geom_series_eq_inverse t ht).symm
  have hRnorm : ‖R‖ ≤ 1 / (1 - ‖Y‖) := by
    have hsum := tsum_geometric_le_of_norm_lt_one t ht
    rw [opNorm_one_matrix r] at hsum
    rw [hR]
    have hbound : ‖∑' n : ℕ, t ^ n‖ ≤ (1 - ‖Y‖)⁻¹ := by
      have htY : ‖t‖ = ‖Y‖ := norm_neg Y
      have hsum' : ‖∑' n : ℕ, t ^ n‖ ≤ (1 : ℝ) - 1 + (1 - ‖Y‖)⁻¹ := by
        simpa [htY] using hsum
      simpa using hsum'
    simpa [one_div] using hbound
  have hH_eq : H = Q * (1 + Y) := by
    rw [mul_add, mul_one, show Q * Y = Q * (Qᵀ * (H - Q)) from rfl]
    rw [← mul_assoc, hQright, one_mul]
    abel
  have hRright : R * (1 + Y) = 1 := by
    simpa [R] using Ring.inverse_mul_cancel (1 + Y) h1Yunit
  have hRleft : (1 + Y) * R = 1 := by
    simpa [R] using Ring.mul_inverse_cancel (1 + Y) h1Yunit
  have hmul : H * (R * Qᵀ) = 1 := by
    rw [hH_eq]
    calc
      Q * (1 + Y) * (R * Qᵀ) = Q * ((1 + Y) * (R * Qᵀ)) := by rw [mul_assoc]
      _ = Q * (((1 + Y) * R) * Qᵀ) := by rw [mul_assoc]
      _ = Q * (1 * Qᵀ) := by rw [hRleft]
      _ = Q * Qᵀ := by rw [one_mul]
      _ = 1 := hQright
  have hcomm : (R * Qᵀ) * H = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin r))).mp hmul
  have hHunit : IsUnit H := ⟨⟨H, R * Qᵀ, hmul, hcomm⟩, rfl⟩
  have hInv : H⁻¹ = R * Qᵀ := Matrix.inv_eq_right_inv hmul
  have hRsub : R - 1 = -(R * Y) := by
    calc
      R - 1 = R * 1 - R * (1 + Y) := by rw [mul_one, hRright]
      _ = R * (1 - (1 + Y)) := by rw [mul_sub]
      _ = R * (-Y) := by
        congr 1
        abel
      _ = -(R * Y) := by rw [mul_neg]
  have hInv_sub : H⁻¹ - Qᵀ = -((R * Y) * Qᵀ) := by
    rw [hInv]
    calc
      R * Qᵀ - Qᵀ = (R - 1) * Qᵀ := by rw [sub_mul, one_mul]
      _ = (-(R * Y)) * Qᵀ := by rw [hRsub]
      _ = -((R * Y) * Qᵀ) := by rw [neg_mul]
  have hdiff_norm : ‖H⁻¹ - Qᵀ‖ ≤ ‖R‖ * ‖Y‖ := by
    rw [hInv_sub, norm_neg]
    calc
      ‖(R * Y) * Qᵀ‖ ≤ ‖R * Y‖ * ‖Qᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖R * Y‖ := by rw [hQtr_norm, mul_one]
      _ ≤ ‖R‖ * ‖Y‖ := Matrix.l2_opNorm_mul _ _
  have hxpos : 0 < 1 - ‖H - Q‖ := by linarith
  have hRnorm' : ‖R‖ ≤ 1 / (1 - ‖H - Q‖) := by
    have hden : 1 - ‖H - Q‖ ≤ 1 - ‖Y‖ := by linarith
    exact hRnorm.trans (one_div_le_one_div_of_le hxpos hden)
  have hdiff_bound : ‖H⁻¹ - Qᵀ‖ ≤ ‖H - Q‖ / (1 - ‖H - Q‖) := by
    calc
      ‖H⁻¹ - Qᵀ‖ ≤ ‖R‖ * ‖Y‖ := hdiff_norm
      _ ≤ (1 / (1 - ‖H - Q‖)) * ‖H - Q‖ := by
        exact mul_le_mul hRnorm' hYnorm (norm_nonneg _) (by positivity)
      _ = ‖H - Q‖ / (1 - ‖H - Q‖) := by rw [one_div, inv_mul_eq_div]
  have hinv_bound : ‖H⁻¹‖ ≤ 1 / (1 - ‖H - Q‖) := by
    calc
      ‖H⁻¹‖ = ‖(H⁻¹ - Qᵀ) + Qᵀ‖ := by abel_nf
      _ ≤ ‖H⁻¹ - Qᵀ‖ + ‖Qᵀ‖ := norm_add_le _ _
      _ ≤ ‖H - Q‖ / (1 - ‖H - Q‖) + 1 := by
        rw [hQtr_norm]
        gcongr
      _ = 1 / (1 - ‖H - Q‖) := by
        field_simp [hxpos.ne']
        ring
  exact ⟨hHunit, hdiff_bound, hinv_bound⟩
