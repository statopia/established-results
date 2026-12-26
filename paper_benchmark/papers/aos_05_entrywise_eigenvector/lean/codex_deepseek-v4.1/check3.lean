import Mathlib
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable def rowNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (M i)‖

#check rowNorm
#check EuclideanSpace.equiv
#check Matrix.l2_opNorm_mulVec
#check Matrix.mulVec
#check EuclideanSpace.norm_eq
#check Matrix.diagonal
#check Matrix.mul_diagonal
#check Matrix.diagonal_mul
#check Matrix.diagonal_mulVec
#check Matrix.one_mulVec
#check Matrix.mulVec_mulVec
#check Matrix.transpose_mul
#check Matrix.transpose_mulVec

example {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm M i = Real.sqrt (∑ j : Fin r, (M i j)^2) := by
  simp [rowNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
