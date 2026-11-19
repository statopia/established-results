import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem source_active_order (d q : ℕ) (hqd : q ≤ d) (a : Fin d→ℕ)
    (hzero : ∀i:Fin d,q ≤ i.val→a i=0) :
    (∑i:Fin q,a ⟨i,lt_of_lt_of_le i.isLt hqd⟩)=midxNorm a := by
  classical
  let e : (Fin q⊕Fin (d-q))≃Fin d := finSumFinEquiv.trans (finCongr (by omega))
  have hl (i:Fin q) : e (Sum.inl i)=⟨i,lt_of_lt_of_le i.isLt hqd⟩ := by apply Fin.ext;rfl
  have hr (i:Fin (d-q)) : a (e (Sum.inr i))=0 := hzero _ (by simp [e,finSumFinEquiv_apply_right])
  have hs := e.sum_comp a
  rw [Fintype.sum_sum_type] at hs
  simpa only [hl,hr,Finset.sum_const_zero,add_zero] using hs
#print axioms source_active_order
end
end Statlib.Imported

