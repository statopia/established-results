import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3486385664_94894a90_6db5c159
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3652286582_c38ffb49_52633c0a


open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_764646020_95fbd08a : ∀ (m n r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (Sig : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) (Delta : Matrix (Fin m) (Fin n) ℝ)
    (h1 : A = U * Sig * Matrix.transpose V)
    (h2 : Matrix.transpose U * U = (1 : Matrix (Fin r) (Fin r) ℝ))
    (h3 : Matrix.transpose V * V = (1 : Matrix (Fin r) (Fin r) ℝ))
    (h4 : ∀ i j : Fin r, i ≠ j → Sig i j = 0)
    (h5 : ∀ i : Fin r, 0 ≤ Sig i i)
    (h6 : ((1 : Matrix (Fin m) (Fin m) ℝ) - U * Matrix.transpose U) * W *
        ((1 : Matrix (Fin n) (Fin n) ℝ) - V * Matrix.transpose V) = W)
    (h7 : Statlib.HighDim.MatrixAnalysis.opNorm W ≤ 1),
    Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V + W) Delta
      ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + Delta) -
          Statlib.HighDim.Vocabulary.nuclearNorm A := by
  /- @proof-region region.target-node.session.577b0cdfd1f01467 begin -/
  intro m n r A U Sig V W Delta h1 h2 h3 h4 h5 h6 h7
  have htr : ∀ (S : Matrix (Fin r) (Fin r) ℝ), S.trace = ∑ i, S i i := by
    intro S
    simp [Matrix.trace, Matrix.diag]
  have hpair : ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner X Y = ∑ i, ∑ j, X i j * Y i j := by
    intro X Y
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hsymm : ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner X Y =
        Statlib.HighDim.MatrixAnalysis.traceInner Y X := by
    intro X Y
    rw [hpair, hpair]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hadd1 : ∀ X Y Z : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner (X + Y) Z =
        Statlib.HighDim.MatrixAnalysis.traceInner X Z +
          Statlib.HighDim.MatrixAnalysis.traceInner Y Z := by
    intro X Y Z
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.transpose_add, Matrix.add_mul,
      Matrix.trace_add]
  have hlinAdd : ∀ X Y Z : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner X (Y + Z) =
        Statlib.HighDim.MatrixAnalysis.traceInner X Y +
          Statlib.HighDim.MatrixAnalysis.traceInner X Z := by
    intro X Y Z
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.mul_add, Matrix.trace_add]
  have hUt : ((1 : Matrix (Fin m) (Fin m) ℝ) - U * U.transpose).transpose =
      (1 - U * U.transpose) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hVt : ((1 : Matrix (Fin n) (Fin n) ℝ) - V * V.transpose).transpose =
      (1 - V * V.transpose) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hPperpU : ((1 : Matrix (Fin m) (Fin m) ℝ) - U * U.transpose) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one, sub_self]
  have hPperpU2 : ((1 : Matrix (Fin m) (Fin m) ℝ) - U * U.transpose) *
      (U * (Sig * V.transpose)) = 0 := by
    rw [← Matrix.mul_assoc, hPperpU, Matrix.zero_mul]
  have hWzero : W.transpose * (U * Sig * V.transpose) = 0 := by
    rw [← h6, Matrix.transpose_mul, Matrix.transpose_mul, hUt, hVt]
    simp only [Matrix.mul_assoc]
    rw [hPperpU2, Matrix.mul_zero, Matrix.mul_zero]
  have hUid : U.transpose * (U * (Sig * V.transpose)) = Sig * V.transpose := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hVid : V.transpose * (V * Sig) = Sig := by
    rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  have hstepB1 : Statlib.HighDim.MatrixAnalysis.traceInner W A = 0 := by
    rw [h1]
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner]
    rw [hWzero]
    simp
  have hstepB2 : Statlib.HighDim.MatrixAnalysis.traceInner (U * V.transpose) A =
      ∑ i, Sig i i := by
    rw [h1]
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [hUid, Matrix.trace_mul_cycle', hVid, htr]
  have hUtPerp : U.transpose * ((1 : Matrix (Fin m) (Fin m) ℝ) - U * U.transpose) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul, sub_self]
  have hUW : U.transpose * W = 0 := by
    rw [← h6]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, hUtPerp, Matrix.zero_mul]
  have hPperpV : ((1 : Matrix (Fin n) (Fin n) ℝ) - V * V.transpose) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one, sub_self]
  have hWV : W * V = 0 := by
    rw [← h6]
    simp only [Matrix.mul_assoc]
    rw [hPperpV, Matrix.mul_zero, Matrix.mul_zero]
  have hH : Statlib.HighDim.MatrixAnalysis.opNorm (U * V.transpose + W) ≤ 1 :=
    statopia_math_node_3652286582_c38ffb49 m n r U V W h2 h3 hUW hWV h7
  have hiii : Statlib.HighDim.Vocabulary.nuclearNorm A = ∑ i, Sig i i :=
    statopia_math_node_3486385664_94894a90 m n r A U Sig V h1 h2 h3 h4 h5
  have hHA : Statlib.HighDim.MatrixAnalysis.traceInner (U * V.transpose + W) A =
      Statlib.HighDim.Vocabulary.nuclearNorm A := by
    rw [hadd1, hstepB2, hstepB1, hiii]
    ring
  have hC : Statlib.HighDim.MatrixAnalysis.traceInner (A + Delta) (U * V.transpose + W) ≤
      Statlib.HighDim.Vocabulary.nuclearNorm (A + Delta) := by
    have h := Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op (A + Delta)
      (U * V.transpose + W)
    have h' := mul_le_mul_of_nonneg_left hH
      (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg (A + Delta)).1
    linarith
  have hlin := hlinAdd (U * V.transpose + W) A Delta
  have hsym := hsymm (U * V.transpose + W) (A + Delta)
  linarith
  /- @proof-region region.target-node.session.577b0cdfd1f01467 end -/

end Statlib.Imported
