import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1686142488_06135b24 : ∀ (S T : Set ℝ) (hST : S ⊆ T)
    (hbdd : BddAbove T) (hnonneg : ∀ x ∈ T, 0 ≤ x), sSup S ≤ sSup T := by
  /- @proof-region region.target-node.session.14f19a2330ef9ee7 begin -/
  intro S T hST hbdd hnonneg
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    rw [Real.sSup_empty]
    rcases T.eq_empty_or_nonempty with hT | hT
    · subst hT
      rw [Real.sSup_empty]
    · obtain ⟨y, hy⟩ := hT
      exact le_trans (hnonneg y hy) (le_csSup hbdd hy)
  · exact csSup_le hS fun x hx => le_csSup hbdd (hST hx)
  /- @proof-region region.target-node.session.14f19a2330ef9ee7 end -/

end Statlib.Imported

