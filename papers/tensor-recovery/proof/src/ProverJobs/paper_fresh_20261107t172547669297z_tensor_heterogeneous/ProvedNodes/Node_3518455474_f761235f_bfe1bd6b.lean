import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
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
theorem statopia_math_node_3518455474_f761235f : ∀ (m n : ℕ) (H A : Matrix (Fin m) (Fin n) ℝ)
    (hHop : Statlib.HighDim.MatrixAnalysis.opNorm H ≤ 1)
    (hHA : Statlib.HighDim.MatrixAnalysis.traceInner H A
      = Statlib.HighDim.Vocabulary.nuclearNorm A),
    ∀ B : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner H B
        ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + B)
            - Statlib.HighDim.Vocabulary.nuclearNorm A := by
  /- @proof-region region.target-node.session.391f3d8e721b743f begin -/
  intro m n H A hHop hHA B
  have hsym : Statlib.HighDim.MatrixAnalysis.traceInner H (A + B)
      = Statlib.HighDim.MatrixAnalysis.traceInner (A + B) H := by
    simp [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.mul_apply,
      mul_comm]
  have hsplit : Statlib.HighDim.MatrixAnalysis.traceInner H (A + B)
      = Statlib.HighDim.MatrixAnalysis.traceInner H A
        + Statlib.HighDim.MatrixAnalysis.traceInner H B := by
    simp [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.mul_add, Matrix.trace_add,
      Finset.sum_add_distrib]
  have hnn : (0 : ℝ) ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + B) :=
    (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg (A + B)).1
  have hdual := Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op (A + B) H
  have hprod : Statlib.HighDim.Vocabulary.nuclearNorm (A + B)
        * Statlib.HighDim.MatrixAnalysis.opNorm H
      ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + B) :=
    mul_le_of_le_one_right hnn hHop
  have hkey : Statlib.HighDim.MatrixAnalysis.traceInner (A + B) H
      ≤ Statlib.HighDim.Vocabulary.nuclearNorm (A + B) := le_trans hdual hprod
  rw [← hsym, hsplit, hHA] at hkey
  linarith
  /- @proof-region region.target-node.session.391f3d8e721b743f end -/

end Statlib.Imported
