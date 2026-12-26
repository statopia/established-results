import Mathlib
open Matrix Filter
open scoped BigOperators

section MatrixNorm
variable {p : ℕ}
noncomputable local instance : NormedRing (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedRing (n := Fin (p + 1)) (α := ℝ)
noncomputable local instance : NormedAlgebra ℝ (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedAlgebra (n := Fin (p + 1)) (R := ℝ) (α := ℝ)

lemma inverse_one_sub_norm_le_two {t : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (ht : ‖t‖ ≤ 1 / 2) :
    ‖Ring.inverse (1 - t)‖ ≤ 2 := by
  have ht_lt : ‖t‖ < 1 := by linarith
  have hsum : Summable (fun k : ℕ => t ^ k) := summable_geometric_of_norm_lt_one ht_lt
  have hgeom : ‖Ring.inverse (1 - t)‖ ≤ ∑' k : ℕ, ‖t ^ k‖ := by
    rw [← geom_series_eq_inverse t ht_lt]
    exact norm_tsum_le_tsum_norm hsum.norm
  have hnorm_le : (∑' k : ℕ, ‖t ^ k‖) ≤ ∑' k : ℕ, ‖t‖ ^ k := by
    exact hsum.norm.tsum_le_tsum (fun k => norm_pow_le t k)
      (by simpa using summable_geometric_of_lt_one (norm_nonneg t) ht_lt)
  have hreal : (∑' k : ℕ, ‖t‖ ^ k) = (1 - ‖t‖)⁻¹ := by
    simpa using tsum_geometric_of_lt_one (norm_nonneg t) ht_lt
  have hinv_le : (1 - ‖t‖)⁻¹ ≤ 2 := by
    have h1 : 1 - ‖t‖ ≥ 1 / 2 := by linarith
    have hpos : 0 < 1 - ‖t‖ := by linarith
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
    norm_num
    linarith
  calc
    ‖Ring.inverse (1 - t)‖ ≤ ∑' k : ℕ, ‖t ^ k‖ := hgeom
    _ ≤ ∑' k : ℕ, ‖t‖ ^ k := hnorm_le
    _ = (1 - ‖t‖)⁻¹ := hreal
    _ ≤ 2 := hinv_le

lemma matrix_inv_perturb_bound (A G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hA : IsUnit A)
    (ht : ‖A⁻¹ * (G - A)‖ ≤ 1 / 2) :
    IsUnit G ∧ ‖G⁻¹ - A⁻¹‖ ≤ 2 * ‖A⁻¹‖ ^ 2 * ‖G - A‖ ∧
      ‖G⁻¹‖ ≤ 2 * ‖A⁻¹‖ := by
  let B := A⁻¹
  let t := B * (G - A)
  have hAB : A * B = 1 := by
    simpa [B, Matrix.nonsing_inv_eq_ringInverse] using Ring.mul_inverse_cancel A hA
  have hBA : B * A = 1 := by
    simpa [B, Matrix.nonsing_inv_eq_ringInverse] using Ring.inverse_mul_cancel A hA
  have ht_lt : ‖t‖ < 1 := by linarith
  have hG_eq : G = A * (1 - (-t)) := by
    dsimp [t]
    rw [sub_neg_eq_add, mul_add, mul_one]
    change G = A + A * (B * (G - A))
    rw [← mul_assoc, hAB, one_mul]
    abel
  have ht_neg : ‖-t‖ < 1 := by simpa using ht_lt
  let U : (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)ˣ := Units.oneSub (-t) ht_neg
  let aUnit : (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)ˣ := hA.unit
  have haUnit : (aUnit : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = A := hA.unit_spec
  have hG_unit_spec : ((aUnit * U : (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)ˣ) :
      Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = G := by
    rw [Units.val_mul, haUnit, hG_eq]
    rfl
  have hG_unit : IsUnit G := by
    rw [← hG_unit_spec]
    exact (aUnit * U).isUnit
  have hU_norm : ‖Ring.inverse (1 - (-t))‖ ≤ 2 :=
    inverse_one_sub_norm_le_two (t := -t) (by simpa using ht)
  have hGinv_eq : G⁻¹ = Ring.inverse (1 - (-t)) * B := by
    calc
      G⁻¹ = Ring.inverse G := Matrix.nonsing_inv_eq_ringInverse G
      _ = Ring.inverse ↑(aUnit * U) := by rw [← hG_unit_spec]
      _ = ↑((aUnit * U)⁻¹) := Ring.inverse_unit _
      _ = ↑(U⁻¹ * aUnit⁻¹) := by rw [_root_.mul_inv_rev]
      _ = ↑U⁻¹ * ↑aUnit⁻¹ := rfl
      _ = Ring.inverse (1 - (-t)) * B := by
        have hUinv : (↑U⁻¹ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) =
            Ring.inverse (1 - (-t)) := by
          simpa [U] using (Ring.inverse_unit U).symm
        have hAinv : (↑aUnit⁻¹ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = B := by
          rw [← Ring.inverse_unit aUnit]
          simpa [B, haUnit] using (Matrix.nonsing_inv_eq_ringInverse A).symm
        rw [hUinv, hAinv]
  have hGinv_norm : ‖G⁻¹‖ ≤ 2 * ‖A⁻¹‖ := by
    rw [hGinv_eq]
    calc
      ‖Ring.inverse (1 - (-t)) * B‖ ≤ ‖Ring.inverse (1 - (-t))‖ * ‖B‖ :=
        norm_mul_le _ _
      _ ≤ 2 * ‖B‖ :=
        mul_le_mul_of_nonneg_right hU_norm (norm_nonneg B)
      _ = 2 * ‖A⁻¹‖ := by rfl
  have hdiff : G⁻¹ - A⁻¹ = G⁻¹ * (A - G) * A⁻¹ := by
    simpa [B] using (Matrix.inv_sub_inv (A := G) (B := A) (by simp [hG_unit, hA]))
  have hdiff_norm : ‖G⁻¹ - A⁻¹‖ ≤ 2 * ‖A⁻¹‖ ^ 2 * ‖G - A‖ := by
    calc
      ‖G⁻¹ - A⁻¹‖ = ‖G⁻¹ * (A - G) * A⁻¹‖ := by rw [hdiff]
      _ ≤ (‖G⁻¹‖ * ‖A - G‖) * ‖A⁻¹‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖G⁻¹‖ * ‖G - A‖) * ‖A⁻¹‖ := by rw [norm_sub_rev A G]
      _ ≤ (2 * ‖A⁻¹‖ * ‖G - A‖) * ‖A⁻¹‖ := by
            gcongr
      _ = 2 * ‖A⁻¹‖ ^ 2 * ‖G - A‖ := by ring
  exact ⟨hG_unit, hdiff_norm, hGinv_norm⟩

end MatrixNorm
