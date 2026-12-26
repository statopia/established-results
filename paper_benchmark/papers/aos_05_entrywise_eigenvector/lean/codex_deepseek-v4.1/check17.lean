import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

variable {n : ℕ}

noncomputable def testEig (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (i : Fin n) : ℝ :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).eigenvalues (n := n)
    (by rw [finrank_euclideanSpace]; simp) i

noncomputable def testBasis (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).eigenvectorBasis (n := n)
    (by rw [finrank_euclideanSpace]; simp)

lemma testEig_eq (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (i : Fin n) :
    testEig A hA i = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  rfl

lemma testEig_apply (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (i : Fin n) :
    A *ᵥ ⇑(testBasis A hA i) = testEig A hA i • ⇑(testBasis A hA i) := by
  simpa [testBasis, testEig, Matrix.toEuclideanLin_apply] using
    (Matrix.isHermitian_iff_isSymmetric.1 hA).apply_eigenvectorBasis (n := n)
      (by rw [finrank_euclideanSpace]; simp) i

lemma testEig_antitone (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    Antitone (testEig A hA) := by
  intro i j hij
  rw [testEig_eq, testEig_eq]
  have h := hA.eigenvalues₀_antitone (Fin.cast_le (Fintype.card_fin n).symm |>.mpr hij)
  exact h
