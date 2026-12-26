import Mathlib
#check isUnit_pow_iff
#check IsUnit.pow
#check Matrix.isUnit_iff_isUnit_det
#check isUnit_det_of_left_inverse
#check Matrix.det_mul
#check Matrix.det_transpose
example {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) (hH : IsUnit H.det) :
    IsUnit (Hᵀ * H).det := by
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact hH.mul hH
example {r : ℕ} (S P : Matrix (Fin r) (Fin r) ℝ) (h : S * S = P)
    (hP : IsUnit P.det) : IsUnit S.det := by
  have hp : IsUnit (S.det ^ 2) := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, sq] at this
    rw [← this]
    exact hP
  exact (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp hp
