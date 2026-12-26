import Mathlib
open Matrix
open scoped Matrix.Norms.L2Operator
example {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U.1)ᵀ * U.1 = 1 := by
  have h : star U.1 * U.1 = 1 := Unitary.coe_star_mul_self U
  rwa [show star U.1 = U.1ᵀ by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; rfl] at h
example {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U.1)ᵀ * U.1 = 1 := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self U
example {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    U.1 * U.1ᵀ = 1 := by
  have h : U.1 * star U.1 = 1 := Unitary.coe_mul_star_self U
  rwa [show star U.1 = U.1ᵀ by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; rfl] at h
