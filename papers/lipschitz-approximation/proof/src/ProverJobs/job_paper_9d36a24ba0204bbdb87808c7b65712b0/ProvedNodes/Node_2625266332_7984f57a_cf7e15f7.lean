import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1934135322_0d71b4a5_c36d167f
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_3897af8a9bb44618b9dd

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_2625266332_7984f57a : ∀ (k B : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B)
    (g : (Fin k → ℝ) → ℝ)
    (hg : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN
      (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k * B)
      (10 * k) k
      ((3 * Real.sqrt (2 * Real.exp 1)) ^
        (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k))
      g),
    g ∈ Paper9d36.SSNN k (Nat.ceil (Real.logb 2 (k : ℝ)) * B) (10 * k)
      ((3 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 (k : ℝ)))) := by
  /- @proof-region region.target-node.session.4f2111f58d09dce2 begin -/
  intro k B hk hB g hg
  have hmOf :
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k
        = Nat.ceil (Real.logb 2 (k : ℝ)) := by rfl
  have hmem := statopia_math_node_1934135322_0d71b4a5 k
    (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k * B)
    (10 * k)
    ((3 * Real.sqrt (2 * Real.exp 1)) ^
      (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k))
    g hg
  rw [hmOf] at hmem
  exact hmem
  /- @proof-region region.target-node.session.4f2111f58d09dce2 end -/

end Statlib.Imported

