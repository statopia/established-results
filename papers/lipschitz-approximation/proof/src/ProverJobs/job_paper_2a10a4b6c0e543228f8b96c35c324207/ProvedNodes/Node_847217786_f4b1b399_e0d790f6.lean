import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_847217786_f4b1b399 : ∀ {α β : Type} (f : α → ℝ) (g : β → ℝ)
    (hf_nonneg : ∀ a, 0 ≤ f a) (hg_nonneg : ∀ b, 0 ≤ g b)
    (hf_summable : Summable f) (hg_summable : Summable g),
    Summable (fun p : α × β => f p.1 * g p.2) := by
  /- @proof-region region.target-node.session.1198dc3c1c79d2d8 begin -/
  intro α β f g hf_nonneg hg_nonneg hf_summable hg_summable
  exact Summable.mul_of_nonneg hf_summable hg_summable hf_nonneg hg_nonneg
  /- @proof-region region.target-node.session.1198dc3c1c79d2d8 end -/

end

end Statlib.Imported

