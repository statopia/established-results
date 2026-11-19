import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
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
theorem statopia_math_node_3458149039_64512f7d : ∀ (d J : ℕ) (v : Fin d → Option (Fin J)),
    (∏k∈Finset.univ.filter (fun k=>v k≠none),(2:ℝ)^((v k).elim 0 Fin.val))=
      ∏k : Fin d,(v k).elim (1:ℝ) (fun l=>(2:ℝ)^(l:ℕ)) := by
  /- @proof-region region.target-node.session.1787d76df5c24e4d begin -/
  classical
  intro d J v
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro k hk
  cases hv : v k <;> simp [hv]
  /- @proof-region region.target-node.session.1787d76df5c24e4d end -/

end

end Statlib.Imported

