import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable def Hmat {n r : ℕ} (U Ustar : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Uᵀ * Ustar

lemma U_mul_Hmat {n r : ℕ} (U Ustar : Matrix (Fin n) (Fin r) ℝ) :
    U * Hmat U Ustar = (U * Uᵀ) * Ustar := by
  simp [Hmat, Matrix.mul_assoc]

lemma projector_sub_mul_eq_H_sub {n r : ℕ} (U Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hUstar : Ustarᵀ * Ustar = 1) :
    U * Hmat U Ustar - Ustar = (U * Uᵀ - Ustar * Ustarᵀ) * Ustar := by
  simp [Hmat, Matrix.mul_assoc, hUstar]

lemma projector_sub_mul_eq_Vmat {n r : ℕ} (Um Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hUstar : Ustarᵀ * Ustar = 1) :
    Um * Hmat Um Ustar - Ustar = (Um * Umᵀ - Ustar * Ustarᵀ) * Ustar := by
  simp [Hmat, Matrix.mul_assoc, hUstar]

lemma Hmat_sub_Hmat_eq {n r : ℕ} (U Um Ustar : Matrix (Fin n) (Fin r) ℝ) :
    U * Hmat U Ustar - Um * Hmat Um Ustar =
      (U * Uᵀ - Um * Umᵀ) * Ustar := by
  simp [Hmat, Matrix.mul_assoc]

-- Test rowNorm orthogonal lemmas
noncomputable def rowNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin r, (M i j) ^ 2)

lemma rowNorm_eq_euclidean {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm M i = ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (M i)‖ := by
  simp [rowNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

lemma rowNorm_mul_orthogonal {n r : ℕ} [NeZero r] (U : Matrix (Fin n) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQleft : Qᵀ * Q = 1) (hQright : Q * Qᵀ = 1)
    (i : Fin n) :
    rowNorm (U * Q) i = rowNorm U i := by
  let v : EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm (U i)
  have hv : ‖v‖ = rowNorm U i := (rowNorm_eq_euclidean U i).symm
  have hvec : (EuclideanSpace.equiv (Fin r) ℝ).symm ((U * Q) i) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm (Qᵀ *ᵥ (U i)) := by
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    ext j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hQnorm : ‖Q‖ = 1 := by
    rw [← Matrix.l2_opNorm_one_iff_orthonormal] at * <;> sorry
  sorry
