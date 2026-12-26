import Mathlib

open Matrix

variable {n : ℕ}

noncomputable def orderedEigenvalues (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    Fin n → ℝ :=
  (Matrix.isHermitian_iff_isSymmetric.1 hM).eigenvalues (n := n)
    (by rw [finrank_euclideanSpace]; simp)

example (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (i : Fin n) :
    hM.eigenvalues i = orderedEigenvalues M hM i := by
  rfl
