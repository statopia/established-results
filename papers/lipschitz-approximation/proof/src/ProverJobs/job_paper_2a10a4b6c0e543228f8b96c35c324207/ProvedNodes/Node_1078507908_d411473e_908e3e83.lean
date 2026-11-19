import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Topology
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
theorem statopia_math_node_1078507908_d411473e : ∀ (d : ℕ),
    LNN.cube d=unitCube d := by
  /- @proof-region region.target-node.session.d9c7f08dcba2d600 begin -/
  classical
  intro d
  ext x;simp [LNN.cube,unitCube,Set.mem_Icc,Pi.le_def,Set.mem_pi]
  /- @proof-region region.target-node.session.d9c7f08dcba2d600 end -/

end

end Statlib.Imported

