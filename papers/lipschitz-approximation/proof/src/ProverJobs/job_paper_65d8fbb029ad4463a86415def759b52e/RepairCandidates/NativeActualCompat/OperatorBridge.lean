import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.LipschitzIntermediateRepair
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem intermediate_sourcePartial_eq : ∀ {d : ℕ} (f : (Fin d → ℝ) → ℝ) (α : Fin d → ℕ),
    IntermediateSource.sourcePartial f α=partialDeriv f α := by
  /- @proof-region region.native.OperatorBridge begin -/
  intro d f α

  have hi (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ) : IntermediateSource.sourceIterDirDeriv l g=iterDirDeriv l g := by
    induction l generalizing g with
    | nil=>rfl
    | cons j l ih=>simpa only [IntermediateSource.sourceIterDirDeriv,iterDirDeriv,dirDeriv,unitCube,dirVec] using ih (dirDeriv j g)
  exact hi _ _
  /- @proof-region region.native.OperatorBridge end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_sourcePartial_eq

