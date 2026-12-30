import Lean
import ProverJobs.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Vocabulary
import ProverJobs.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Base

namespace PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PermutationSymmetrization then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PermutationSymmetrization))
open _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization
open PermutationSymmetrization

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PermutationSymmetrization then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PermutationSymmetrization))
open _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization

set_option autoImplicit false in
theorem equal_counts_coordinate_permutation_c938e73b : ∀ {X : Type*} [Finite X] {n : ℕ} (x y : Fin n → X)
    (hcounts : categoryCounts x = categoryCounts y),
    ∃ perm : Equiv.Perm (Fin n), ∀ i : Fin n, y i = x (perm i) := by
  /- @proof-region region.target-node.session.ea0cf742c0cd61c6 begin -/
  classical
  intro X _ n x y hcounts
  let e (a : X) : {i // y i = a} ≃ {i // x i = a} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun hcounts.symm a)
  refine ⟨((Equiv.sigmaFiberEquiv y).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv x), fun i => ?_⟩
  exact (e (y i) ⟨i, rfl⟩).property.symm
  /- @proof-region region.target-node.session.ea0cf742c0cd61c6 end -/

end

end Statlib.Imported

