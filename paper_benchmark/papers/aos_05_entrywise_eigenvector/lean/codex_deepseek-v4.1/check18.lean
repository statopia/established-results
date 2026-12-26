import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

#synth NormedRing (Matrix (Fin 3) (Fin 3) ℝ)
#check Ring.inverse
#check Matrix.isUnit_iff_isUnit_det
#check Matrix.mul_nonsing_inv
#check Matrix.nonsing_inv_mul

example (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A) : A⁻¹ * A = 1 := by
  exact Matrix.nonsing_inv_mul A (Matrix.isUnit_iff_isUnit_det.mp hA)
