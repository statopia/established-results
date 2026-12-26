import Mathlib
open Matrix

example {n r : ℕ} (U Ustar : Matrix (Fin n) (Fin r) ℝ) (hUstar : Ustarᵀ * Ustar = 1) :
    U * (Uᵀ * Ustar) - Ustar = (U * Uᵀ - Ustar * Ustarᵀ) * Ustar := by
  rw [Matrix.sub_mul]
  simp only [Matrix.mul_assoc, hUstar, Matrix.mul_one]
  simp

example {n r : ℕ} (U Ustar : Matrix (Fin n) (Fin r) ℝ) (hUstar : Ustarᵀ * Ustar = 1) :
    U * (Uᵀ * Ustar) - Ustar = (U * Uᵀ - Ustar * Ustarᵀ) * Ustar := by
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  simp [hUstar]

example {n r : ℕ} (U Um Ustar : Matrix (Fin n) (Fin r) ℝ) :
    U * (Uᵀ * Ustar) - Um * (Umᵀ * Ustar) =
      (U * Uᵀ - Um * Umᵀ) * Ustar := by
  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
