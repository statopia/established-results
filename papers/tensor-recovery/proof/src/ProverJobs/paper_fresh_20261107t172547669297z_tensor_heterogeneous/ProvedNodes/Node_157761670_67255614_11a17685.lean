import Statlib.HighDim.MatrixAnalysis.FenchelDualNuclearNormProx
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.SVDFoundation
import Statlib.HighDim.MatrixAnalysis.SvSoftThreshold
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_1489213375_e7e91ae1_a906c2db
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_2985078262_9a701603_97919ce4
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3252733567_2ad20fcd_ea8773dd
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3652286582_c38ffb49_52633c0a




open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_157761670_67255614 : ∀ (m n r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (Sigma : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (hArank : Matrix.rank A = r)
    (hAfact : A = U * Sigma * Matrix.transpose V)
    (hUorth : Matrix.transpose U * U = 1)
    (hVorth : Matrix.transpose V * V = 1)
    (hSigmaDiag : ∀ i j : Fin r, i ≠ j → Sigma i j = 0)
    (hSigmaNonneg : ∀ i : Fin r, 0 ≤ Sigma i i)
    (Delta : Matrix (Fin m) (Fin n) ℝ),
    ∃ H : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.opNorm H ≤ 1 ∧
      Statlib.HighDim.MatrixAnalysis.traceInner H A =
        Statlib.HighDim.Vocabulary.nuclearNorm A ∧
      Statlib.HighDim.MatrixAnalysis.traceInner H Delta ≥
        -Real.sqrt (r : ℝ) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta +
          Statlib.HighDim.Vocabulary.nuclearNorm
            ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V)) := by
  /- @proof-region region.target-node.session.26c230fea0c64ba7 begin -/
  intro m n r A U Sigma V hArank hAfact hUorth hVorth hSigmaDiag hSigmaNonneg Delta
  let N : Matrix (Fin m) (Fin n) ℝ :=
    (1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V)
  let svdN : Statlib.HighDim.Vocabulary.SVD N :=
    Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists N)
  let W : Matrix (Fin m) (Fin n) ℝ :=
    Statlib.HighDim.MatrixAnalysis.svdPosU svdN *
      (Statlib.HighDim.MatrixAnalysis.svdPosV svdN).transpose
  have h1 : Matrix.transpose U * (1 - U * Matrix.transpose U) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUorth, Matrix.one_mul, sub_self]
  have h2 : (1 - V * Matrix.transpose V) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVorth, Matrix.mul_one, sub_self]
  have hUtN : Matrix.transpose U * N = 0 := by
    change Matrix.transpose U *
      ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V)) = 0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul, Matrix.zero_mul]
  have hNV : N * V = 0 := by
    change ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V)) * V = 0
    rw [Matrix.mul_assoc, h2, Matrix.mul_zero]
  obtain ⟨hWop, hWtr, hWU, hWV⟩ :=
    statopia_math_node_1489213375_e7e91ae1 m n N
  have hUtW : Matrix.transpose U * W = 0 := hWU r U hUtN
  have hWV' : W * V = 0 := hWV r V hNV
  refine ⟨U * Matrix.transpose V + W, ?_, ?_, ?_⟩
  · exact statopia_math_node_3652286582_c38ffb49 m n r U V W hUorth hVorth hUtW hWV' hWop
  · exact statopia_math_node_2985078262_9a701603 m n r A U Sigma V W
      hArank hAfact hUorth hVorth hSigmaDiag hSigmaNonneg hUtW
  · exact statopia_math_node_3252733567_2ad20fcd m n r U V W Delta
      hUorth hVorth hUtW hWV' hWtr
  /- @proof-region region.target-node.session.26c230fea0c64ba7 end -/

end Statlib.Imported
