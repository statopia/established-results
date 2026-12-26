import Mathlib
open Matrix
open scoped Matrix.Norms.L2Operator
#check Finset.inf'_le
#check Finset.le_inf'
#check Finset.sup'_le
#check Finset.le_sup'
#check Matrix.l2_opNorm_conjTranspose_mul_self
#check Matrix.l2_opNorm_diagonal
#check Matrix.l2_opNorm_conjTranspose
example {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  have h : Mᴴ = Mᵀ := Matrix.conjTranspose_eq_transpose_of_trivial M
  rw [← h]
  exact Matrix.l2_opNorm_conjTranspose M
