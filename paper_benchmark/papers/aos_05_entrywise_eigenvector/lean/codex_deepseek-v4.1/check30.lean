import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

structure SVDSignData (r : ℕ) (H : Matrix (Fin r) (Fin r) ℝ) where
  U : Matrix (Fin r) (Fin r) ℝ
  V : Matrix (Fin r) (Fin r) ℝ
  D : Fin r → ℝ
  hU : Uᵀ * U = 1
  hV : Vᵀ * V = 1
  hD : ∀ i, 0 ≤ D i
  hdecomp : H = U * diagonal D * Vᵀ

axiom svd_exists {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) : Nonempty (SVDSignData r H)

noncomputable def svdSignData {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) : SVDSignData r H :=
  Classical.choice (svd_exists H)

noncomputable def matrixSign {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (svdSignData H).U * (svdSignData H).Vᵀ

lemma transpose_mul_eq_one_of_mul_transpose_eq_one {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (h : Uᵀ * U = 1) : U * Uᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin r))).mp h

lemma matrixSign_transpose_mul_self {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) :
    (matrixSign H)ᵀ * matrixSign H = 1 := by
  classical
  let d := svdSignData H
  have hU' : d.U * d.Uᵀ = 1 := transpose_mul_eq_one_of_mul_transpose_eq_one d.hU
  have hV' : d.V * d.Vᵀ = 1 := transpose_mul_eq_one_of_mul_transpose_eq_one d.hV
  have htrans : (matrixSign H)ᵀ = d.V * d.Uᵀ := by
    simp [matrixSign, d, Matrix.transpose_mul]
  rw [htrans]
  calc
    d.V * d.Uᵀ * (d.U * d.Vᵀ) = d.V * (d.Uᵀ * d.U) * d.Vᵀ := by simp [Matrix.mul_assoc]
    _ = d.V * 1 * d.Vᵀ := by rw [d.hU]
    _ = d.V * d.Vᵀ := by rw [mul_one]
    _ = 1 := hV'

lemma matrixSign_mul_transpose_self {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) :
    matrixSign H * (matrixSign H)ᵀ = 1 := by
  classical
  let d := svdSignData H
  have hU' : d.U * d.Uᵀ = 1 := transpose_mul_eq_one_of_mul_transpose_eq_one d.hU
  have hV' : d.V * d.Vᵀ = 1 := transpose_mul_eq_one_of_mul_transpose_eq_one d.hV
  have htrans : (matrixSign H)ᵀ = d.V * d.Uᵀ := by
    simp [matrixSign, d, Matrix.transpose_mul]
  rw [htrans]
  calc
    d.U * d.Vᵀ * (d.V * d.Uᵀ) = d.U * (d.Vᵀ * d.V) * d.Uᵀ := by simp [Matrix.mul_assoc]
    _ = d.U * 1 * d.Uᵀ := by rw [d.hV]
    _ = d.U * d.Uᵀ := by rw [mul_one]
    _ = 1 := hU'
