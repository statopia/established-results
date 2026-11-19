import Lean
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Vocabulary
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Base

namespace PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b

open scoped BigOperators
open Classical Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b.Statlib.Imported

open scoped BigOperators
open Classical Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2881537169_41e2b1b1 : ∀ (u v : ℝ),
    (u + v + |u - v|) / 2 = max u v ∧ (u + v - |u - v|) / 2 = min u v := by
  /- @proof-region region.target-node.session.4ae7a4887b2ce5fc begin -/
  intro u v
  rcases le_total u v with h | h
  · have h1 : |u - v| = v - u := by
      rw [abs_of_nonpos (by linarith)]
      ring
    refine ⟨?_, ?_⟩
    · rw [h1, max_eq_right h]
      ring
    · rw [h1, min_eq_left h]
      ring
  · have h1 : |u - v| = u - v := abs_of_nonneg (by linarith)
    refine ⟨?_, ?_⟩
    · rw [h1, max_eq_left h]
      ring
    · rw [h1, min_eq_right h]
      ring
  /- @proof-region region.target-node.session.4ae7a4887b2ce5fc end -/

end Statlib.Imported

