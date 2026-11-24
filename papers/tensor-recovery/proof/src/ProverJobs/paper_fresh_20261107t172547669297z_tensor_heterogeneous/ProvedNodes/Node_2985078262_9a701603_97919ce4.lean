import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3486385664_94894a90_6db5c159
open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2985078262_9a701603 : ∀ (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (Sigma : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ)
    (hArank : Matrix.rank A = r)
    (hAfact : A = U * Sigma * Matrix.transpose V)
    (hUorth : Matrix.transpose U * U = 1)
    (hVorth : Matrix.transpose V * V = 1)
    (hSigmaDiag : ∀ i j : Fin r, i ≠ j → Sigma i j = 0)
    (hSigmaNonneg : ∀ i : Fin r, 0 ≤ Sigma i i)
    (hUtW : Matrix.transpose U * W = 0),
    Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V + W) A =
      Statlib.HighDim.Vocabulary.nuclearNorm A := by
  /- @proof-region region.target-node.session.857dd815bf2ebb94 begin -/
  intro m n r A U Sigma V W hArank hAfact hUorth hVorth hSigmaDiag hSigmaNonneg hUtW
  have hlhs : Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V + W) A = ∑ i : Fin r, Sigma i i := by
    rw [hAfact]
    unfold Statlib.HighDim.MatrixAnalysis.traceInner
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hWU : Matrix.transpose W * U = 0 := by
      have h := congrArg Matrix.transpose hUtW
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h
    have h2 : Matrix.transpose W * (U * Sigma * Matrix.transpose V) = 0 := by
      calc Matrix.transpose W * (U * Sigma * Matrix.transpose V)
          = (Matrix.transpose W * U) * Sigma * Matrix.transpose V := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hWU]; simp
    have h1 : (V * Matrix.transpose U) * (U * Sigma * Matrix.transpose V)
        = V * Sigma * Matrix.transpose V := by
      calc (V * Matrix.transpose U) * (U * Sigma * Matrix.transpose V)
          = V * (Matrix.transpose U * U) * Sigma * Matrix.transpose V := by
            simp only [Matrix.mul_assoc]
        _ = V * Sigma * Matrix.transpose V := by rw [hUorth]; simp
    rw [Matrix.add_mul, Matrix.trace_add, h1, h2]
    rw [Matrix.trace_mul_comm (V * Sigma) (Matrix.transpose V),
      ← Matrix.mul_assoc, hVorth, Matrix.one_mul]
    simp [Matrix.trace]
  have hrhs : Statlib.HighDim.Vocabulary.nuclearNorm A = ∑ i : Fin r, Sigma i i :=
    statopia_math_node_3486385664_94894a90 m n r A U Sigma V hAfact hUorth hVorth hSigmaDiag hSigmaNonneg
  rw [hlhs, hrhs]
  /- @proof-region region.target-node.session.857dd815bf2ebb94 end -/

end Statlib.Imported
