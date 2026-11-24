import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_237706061_c892bce4 : ∀ (m n r : ℕ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (hUorth : Matrix.transpose U * U = 1)
    (hVorth : Matrix.transpose V * V = 1)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (hXU : Matrix.transpose X * U = 0)
    (hXV : X * V = 0)
    (s : Statlib.HighDim.Vocabulary.SVD X)
    (hrankcomp : ∀ t : Fin (min m n), (t : ℕ) < Matrix.rank X →
      s.sigma (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t) ≠ 0)
    (h1 : Matrix.rank X ≤ m) (h2 : Matrix.rank X ≤ n),
    Statlib.HighDim.MatrixAnalysis.opNorm
      (U * Matrix.transpose V +
        Statlib.HighDim.MatrixAnalysis.topCols s.U h1 *
          Matrix.transpose (Statlib.HighDim.MatrixAnalysis.topCols s.V h2)) ≤ 1 := by
  /- @proof-region region.target-node.session.2ba57d274077ee6a begin -/
  intro m n r U V hUorth hVorth X hXU hXV s hrankcomp h1 h2
  set U' : Matrix (Fin m) (Fin (Matrix.rank X)) ℝ :=
    Statlib.HighDim.MatrixAnalysis.topCols s.U h1 with hU'def
  set V' : Matrix (Fin n) (Fin (Matrix.rank X)) ℝ :=
    Statlib.HighDim.MatrixAnalysis.topCols s.V h2 with hV'def
  have hU'orth : Matrix.transpose U' * U' = 1 := by
    rw [hU'def]
    exact Statlib.HighDim.MatrixAnalysis.topCols_orth s.U s.hU_orth h1
  have hV'orth : Matrix.transpose V' * V' = 1 := by
    rw [hV'def]
    exact Statlib.HighDim.MatrixAnalysis.topCols_orth s.V s.hV_orth h2
  have keyV : s.sigma * (Matrix.transpose s.V * V) = 0 := by
    have hXV' : X * V = s.U * (s.sigma * (Matrix.transpose s.V * V)) := by
      conv_lhs => rw [s.h_eq]
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
    have h : (Matrix.transpose s.U * s.U) *
        (s.sigma * (Matrix.transpose s.V * V)) = 0 := by
      rw [Matrix.mul_assoc, ← hXV', hXV, Matrix.mul_zero]
    simpa [s.hU_orth, one_mul] using h
  have hVside : ∀ (i : Fin (min m n)), (i : ℕ) < Matrix.rank X →
      ∀ k : Fin r, (Matrix.transpose s.V * V) (Fin.castLE (min_le_right m n) i) k = 0 := by
    intro i hi k
    have h := congrFun (congrFun keyV (Fin.castLE (min_le_left m n) i)) k
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h
    rw [Finset.sum_eq_single (Fin.castLE (min_le_right m n) i)] at h
    · exact (mul_eq_zero.mp h).resolve_left (hrankcomp i hi)
    · intro j _ hjne
      have hne : (j : ℕ) ≠ ((Fin.castLE (min_le_right m n) i : Fin n) : ℕ) :=
        fun hc => hjne (Fin.ext hc)
      have hne' : ((Fin.castLE (min_le_left m n) i : Fin m) : ℕ) ≠ (j : ℕ) := by
        simpa using Ne.symm hne
      rw [s.hsigma_diag _ _ hne', zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hV'V : Matrix.transpose V' * V = 0 := by
    ext k l
    have hi : ((Fin.castLE (le_min h1 h2) k : Fin (min m n)) : ℕ) < Matrix.rank X := by
      simpa using k.isLt
    have hk := hVside (Fin.castLE (le_min h1 h2) k) hi l
    have hidx : Fin.castLE (min_le_right m n) (Fin.castLE (le_min h1 h2) k) = Fin.castLE h2 k :=
      Fin.ext (by simp)
    rw [hidx] at hk
    simpa [hV'def, Statlib.HighDim.MatrixAnalysis.topCols, Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using hk
  have keyU : Matrix.transpose s.sigma * (Matrix.transpose s.U * U) = 0 := by
    have hXU' : Matrix.transpose X * U =
        s.V * (Matrix.transpose s.sigma * (Matrix.transpose s.U * U)) := by
      conv_lhs => rw [s.h_eq]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h : (Matrix.transpose s.V * s.V) *
        (Matrix.transpose s.sigma * (Matrix.transpose s.U * U)) = 0 := by
      rw [Matrix.mul_assoc, ← hXU', hXU, Matrix.mul_zero]
    simpa [s.hV_orth, one_mul] using h

  have hUside : ∀ (i : Fin (min m n)), (i : ℕ) < Matrix.rank X →
      ∀ l : Fin r, (Matrix.transpose s.U * U) (Fin.castLE (min_le_left m n) i) l = 0 := by
    intro i hi l
    have h := congrFun (congrFun keyU (Fin.castLE (min_le_right m n) i)) l
    simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.transpose_apply] at h
    rw [Finset.sum_eq_single (Fin.castLE (min_le_left m n) i)] at h
    · exact (mul_eq_zero.mp h).resolve_left (hrankcomp i hi)
    · intro j _ hjne
      have hne : (j : ℕ) ≠ ((Fin.castLE (min_le_left m n) i : Fin m) : ℕ) :=
        fun hc => hjne (Fin.ext hc)
      rw [s.hsigma_diag j _ hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hU'U : Matrix.transpose U' * U = 0 := by
    ext k l
    have hi : ((Fin.castLE (le_min h1 h2) k : Fin (min m n)) : ℕ) < Matrix.rank X := by
      simpa using k.isLt
    have hk := hUside (Fin.castLE (le_min h1 h2) k) hi l
    have hidx : Fin.castLE (min_le_left m n) (Fin.castLE (le_min h1 h2) k) = Fin.castLE h1 k :=
      Fin.ext (by simp)
    rw [hidx] at hk
    simpa [hU'def, Statlib.HighDim.MatrixAnalysis.topCols, Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using hk
  letI hNormInst : ∀ (a b : ℕ), Norm (Matrix (Fin a) (Fin b) ℝ) :=
    fun a b => ⟨fun A => ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A‖⟩
  rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
  set H : Matrix (Fin m) (Fin n) ℝ := U * Matrix.transpose V + U' * Matrix.transpose V' with hH
  have hUtU' : Matrix.transpose U * U' = 0 := by
    have h := congrArg Matrix.transpose hU'U
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hVtV' : Matrix.transpose V * V' = 0 := by
    have h := congrArg Matrix.transpose hV'V
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  let P : Matrix (Fin n) (Fin n) ℝ := V * Matrix.transpose V + V' * Matrix.transpose V'
  have hPdef : P = V * Matrix.transpose V + V' * Matrix.transpose V' := rfl
  have hHtH : Matrix.transpose H * H = P := by
    rw [hPdef]
    rw [hH]
    have hT : Matrix.transpose (U * Matrix.transpose V + U' * Matrix.transpose V') =
        V * Matrix.transpose U + V' * Matrix.transpose U' := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
    rw [hT]
    have i11 : Matrix.transpose U * (U * Matrix.transpose V) = Matrix.transpose V := by
      rw [← Matrix.mul_assoc, hUorth, Matrix.one_mul]
    have i12 : Matrix.transpose U * (U' * Matrix.transpose V') = 0 := by
      rw [← Matrix.mul_assoc, hUtU']
      ext i j
      simp [Matrix.mul_apply]
    have i21 : Matrix.transpose U' * (U * Matrix.transpose V) = 0 := by
      rw [← Matrix.mul_assoc, hU'U]
      ext i j
      simp [Matrix.mul_apply]
    have i22 : Matrix.transpose U' * (U' * Matrix.transpose V') = Matrix.transpose V' := by
      rw [← Matrix.mul_assoc, hU'orth, Matrix.one_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, i11, i12, i21, i22,
      Matrix.mul_zero, add_zero, zero_add]
  have hconjH : Matrix.conjTranspose H = Matrix.transpose H := by
    ext i j
    simp
  have hsqH : ‖Matrix.transpose H * H‖ = ‖H‖ * ‖H‖ := by
    rw [← hconjH, Matrix.l2_opNorm_conjTranspose_mul_self]
  have hHsq : ‖H‖ * ‖H‖ = ‖P‖ := by
    rw [← hsqH, hHtH]
  have hPtr : Matrix.transpose P = P := by
    rw [hPdef]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hPsq : P * P = P := by
    rw [hPdef]
    have i11 : Matrix.transpose V * (V * Matrix.transpose V) = Matrix.transpose V := by
      rw [← Matrix.mul_assoc, hVorth, Matrix.one_mul]
    have i12 : Matrix.transpose V * (V' * Matrix.transpose V') = 0 := by
      rw [← Matrix.mul_assoc, hVtV']
      ext i j
      simp [Matrix.mul_apply]
    have i21 : Matrix.transpose V' * (V * Matrix.transpose V) = 0 := by
      rw [← Matrix.mul_assoc, hV'V]
      ext i j
      simp [Matrix.mul_apply]
    have i22 : Matrix.transpose V' * (V' * Matrix.transpose V') = Matrix.transpose V' := by
      rw [← Matrix.mul_assoc, hV'orth, Matrix.one_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, i11, i12, i21, i22,
      Matrix.mul_zero, add_zero, zero_add]
  have hPsq' : Matrix.transpose P * P = P := by
    rw [hPtr]
    exact hPsq
  have hconjP : Matrix.conjTranspose P = Matrix.transpose P := by
    ext i j
    simp
  have hsqP : ‖Matrix.transpose P * P‖ = ‖P‖ * ‖P‖ := by
    rw [← hconjP, Matrix.l2_opNorm_conjTranspose_mul_self]
  have hmulP : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← hsqP, hPsq']
  have hleP : ‖P‖ ≤ 1 := by
    have hfac : ‖P‖ * (‖P‖ - 1) = 0 := by
      rw [mul_sub, mul_one, hmulP, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  have hHle : ‖H‖ * ‖H‖ ≤ 1 := by
    rw [hHsq]
    exact hleP
  nlinarith [hHle]
  /- @proof-region region.target-node.session.2ba57d274077ee6a end -/

end Statlib.Imported
