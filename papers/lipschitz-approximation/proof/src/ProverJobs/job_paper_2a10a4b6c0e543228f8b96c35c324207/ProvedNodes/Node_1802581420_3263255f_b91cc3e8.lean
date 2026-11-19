import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1029845881_837ad235_759ea5f0
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2215434006_9dafdcc3_26f690d9
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207



open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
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
theorem statopia_math_node_1802581420_3263255f : ∀ (D : ℕ) (p : ℕ → ℕ) (d : ℕ)
    (R : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)
    (hD : 1 ≤ D) (hout : p (D + 1) = 1),
    (∀ v : Fin (p 0) → ℝ,
        (⟨R.W, R.b⟩ : ReluNet d D p).eval hout v
          = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun R v
              ⟨0, by rw [hout]; exact Nat.one_pos⟩) ∧
      (∀ k : Fin (D + 1),
        (⟨R.W, R.b⟩ : ReluNet d D p).ssnpFactor k
          = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp R k) := by
  /- @proof-region region.target-node.session.78012c900b785843 begin -/
  intro D p d R hD hout
  exact ⟨fun v => statopia_math_node_2215434006_9dafdcc3 D p d R hout v,
    fun k => statopia_math_node_1029845881_837ad235 D p d R hout k⟩
  /- @proof-region region.target-node.session.78012c900b785843 end -/

end

end Statlib.Imported

