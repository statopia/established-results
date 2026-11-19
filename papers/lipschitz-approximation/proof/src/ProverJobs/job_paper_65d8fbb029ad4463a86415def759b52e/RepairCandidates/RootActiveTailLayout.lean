import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

def rootTailEquiv (d:ℕ) : {i:Fin (d+1)//i≠0}≃Fin d where
  toFun i:=⟨i.val.val-1,by
    have hi:=i.val.isLt
    have hne:(i.val:ℕ)≠0:=by intro h;apply i.property;exact Fin.ext h
    omega⟩
  invFun i:=⟨i.succ,by simp⟩
  left_inv i:=by
    apply Subtype.ext
    apply Fin.ext
    have hne:(i.val:ℕ)≠0:=by intro h;apply i.property;exact Fin.ext h
    simp only[Fin.val_succ]
    omega
  right_inv i:=by apply Fin.ext; simp only[Fin.val_succ];omega

def rootActiveTailSplit (d q:ℕ) (hq:q ≤ d) :
    {i:Fin (d+1)//i≠0}≃Fin q⊕Fin (d-q):=
  (rootTailEquiv d).trans ((finCongr (by omega:d=q+(d-q))).trans finSumFinEquiv.symm)

theorem rootActiveTailSplit_selected (d q:ℕ) (hq:q ≤ d) (i:Fin q) :
    (rootActiveTailSplit d q hq).symm (Sum.inl i)=⟨(Fin.castLE hq i).succ,by simp⟩:=by
  apply Subtype.ext
  apply Fin.ext
  simp only[rootActiveTailSplit,Equiv.symm_trans_apply,Equiv.symm_symm,finSumFinEquiv_apply_left]
  rfl

theorem dummy_root_coord (d:ℕ) (i:Fin d) :
    ((finSumFinEquiv.trans (finCongr (by omega:1+d=d+1))): (Fin 1⊕Fin d)≃Fin (d+1)).symm i.succ=Sum.inr i := by
  apply (finSumFinEquiv.trans (finCongr (by omega:1+d=d+1))).injective
  simp only[Equiv.apply_symm_apply,Equiv.trans_apply,finSumFinEquiv_apply_right,finCongr_apply]
  apply Fin.ext
  simp only[Fin.val_succ,Fin.val_cast,Fin.val_natAdd]
  omega
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.rootActiveTailSplit_selected
#print axioms LipschitzIntermediateRepair.dummy_root_coord

