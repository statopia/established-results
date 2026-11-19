import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
noncomputable section

theorem scanner_embedding_complement (n d : ℕ) (idx : Fin n↪Fin d) :
    ∃Eroot : Fin d≃Fin n⊕Fin (d-n),∀i : Fin n,Eroot.symm (Sum.inl i)=idx i := by
  classical
  let S : Set (Fin d):=Set.range idx
  let er : Fin n≃S:=Equiv.ofInjective idx idx.injective
  have hr : Fintype.card S=n := by simpa using (Fintype.card_congr er).symm
  have hc : Fintype.card (Sᶜ : Set (Fin d))=d-n := by
    have hh:=Fintype.card_congr (Equiv.Set.sumCompl S)
    simp only [Fintype.card_sum,Fintype.card_fin,hr] at hh
    omega
  let ec : (Sᶜ : Set (Fin d))≃Fin (d-n):=Fintype.equivFinOfCardEq hc
  let Eroot : Fin d≃Fin n⊕Fin (d-n):=
    (Equiv.Set.sumCompl S).symm.trans (Equiv.sumCongr er.symm ec)
  refine ⟨Eroot,?_⟩
  intro i
  change (Equiv.Set.sumCompl S) (Sum.inl (er i))=idx i
  rfl
end
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.scanner_embedding_complement

