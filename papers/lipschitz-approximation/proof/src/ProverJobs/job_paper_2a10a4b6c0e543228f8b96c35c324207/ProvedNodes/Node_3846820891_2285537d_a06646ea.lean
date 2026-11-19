import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Main
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroUnivariate then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroUnivariate))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroUnivariate
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3846820891_2285537d : ∀ (j k : ℕ) (hk : k < Kj j) (a : ℝ),
    ∃ (V1 : Matrix (Fin 5) (Fin 4) ℝ) (b1 : Fin 5 → ℝ)
      (R1 : Matrix (Fin 6) (Fin 5) ℝ) (c1 : Fin 6 → ℝ)
      (V2 : Matrix (Fin 10) (Fin 6) ℝ) (b2 : Fin 10 → ℝ)
      (W2 : Matrix (Fin 4) (Fin 10) ℝ) (b3 : Fin 4 → ℝ),
      blockRho V1 b1 R1 c1 V2 b2 W2 ≤ Real.sqrt (1 + a ^ 2) ∧
        ∀ (Ibar P N x : ℝ), 0 ≤ P → 0 ≤ N → 0 ≤ Ibar → x ∈ Set.Icc (0 : ℝ) 1 →
          blockMap V1 b1 R1 c1 V2 b2 W2 b3 (vec4 Ibar P N x) =
            vec4 Ibar (max P (qplus j k a x)) (max N (qminus j k a x)) x := by
  /- @proof-region region.target-node.session.c24308c143b85a71 begin -/
  exact PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported.paper_1bc45251575e4383b5ee278a9443401b
  /- @proof-region region.target-node.session.c24308c143b85a71 end -/

end

end Statlib.Imported

