import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.AmbientCoefficientLift
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.AmbientStateWiring

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
set_option maxHeartbeats 1000000

theorem common_coefficient_state (P Y:Type) [Fintype P] [Fintype Y]
    (n d S B W:ℕ) (hnd:n ≤ d) (hB:B=S+n+1) (hW:W=B+(d-n))
    (T0:CrossNet) (hin0:T0.dim 0=n) (hout0:T0.dim (T0.depth+1)=S)
    (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (Eold:Fin S≃P⊕(Y⊕Fin n)) (Eroot:Fin d≃Fin n⊕Fin (d-n)) :
    ∃(T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (E:Fin W≃(P⊕(Y⊕Fin n))⊕(Fin 1⊕Fin d)),
      T.depth=T0.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ W) ∧
      crossRho T ≤ max 1 (crossRho T0) ∧
      ∀x:Fin d→ℝ,(∀i,0 ≤ x i)→
        (∀p:P,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inl p))))=
          T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inl p)))) ∧
        (∀y:Y,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inr (Sum.inl y)))))=
          T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inl y)))) ) ∧
        (∀j:Fin n,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inr (Sum.inr j)))))=0) ∧
        (∀u:Fin 1,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inl u))))=0) ∧
        (∀i:Fin d,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inr i))))=
          match Eroot i with
          | Sum.inr v=>x i
          | Sum.inl a=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inr a))))) := by
  classical
  have hS: S=Fintype.card P+(Fintype.card Y+n):=by simpa using Fintype.card_congr Eold
  have hnS:n ≤ S:=by omega
  have hSB:S ≤ B:=by omega
  have hbn:B-S=n+1:=by omega
  have hwb:W-B=d-n:=by omega
  let Ep:Fin W≃Fin B⊕Fin (W-B):=(finCongr (by omega:W=B+(W-B))).trans finSumFinEquiv.symm
  let Eout:Fin B≃Fin S⊕Fin (B-S):=(finCongr (by omega:B=S+(B-S))).trans finSumFinEquiv.symm
  let Er:Fin B≃Fin n⊕Fin (B-n):=(finCongr (by omega:B=n+(B-n))).trans finSumFinEquiv.symm
  let Epad:Fin (B-S)≃Fin n⊕Fin 1:=(finCongr hbn).trans finSumFinEquiv.symm
  let Ev:Fin (W-B)≃Fin (d-n):=finCongr hwb
  let Eroot':Fin d≃Fin n⊕Fin (W-B):=Eroot.trans (Equiv.sumCongr (Equiv.refl _) Ev.symm)
  let E:Fin W≃(P⊕(Y⊕Fin n))⊕(Fin 1⊕Fin d):=
    (Ep.trans (Equiv.sumCongr (Eout.trans (Equiv.sumCongr Eold Epad)) Ev)).trans
      ((ambientStateWiring P Y (Fin n) (Fin n) (Fin 1) (Fin (d-n))).trans
        (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) Eroot.symm)))
  obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=ambient_coefficient_lift n d S B W hnd hnS hSB hW T0 hin0 hout0 hw0 Eroot' Eout Er Ep
  have harg:∀t:Fin (T0.dim 0),Eroot'.symm (Sum.inl (Fin.cast hin0 t))=Eroot.symm (Sum.inl (Fin.cast hin0 t)):=by intro t;rfl
  refine ⟨T,hin,hout,E,hTd,hTw,hTr,?_⟩
  intro x hx
  have he:=hTe x hx
  constructor
  · intro p
    rw[he]
    simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
      Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply]
    dsimp[ambientStateWiring]
    simp only[Equiv.apply_symm_apply,harg]
  constructor
  · intro y
    rw[he]
    simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
      Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply]
    dsimp[ambientStateWiring]
    simp only[Equiv.apply_symm_apply,harg]
  constructor
  · intro j
    rw[he]
    simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
      Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply]
    dsimp[ambientStateWiring]
    simp only[Equiv.apply_symm_apply]
  constructor
  · intro u
    rw[he]
    simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
      Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply]
    dsimp[ambientStateWiring]
    simp only[Equiv.apply_symm_apply]
  · intro i
    rw[he]
    cases hi:Eroot i with
    | inl a=>
      simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
        Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.symm_symm,hi,Equiv.apply_symm_apply]
      dsimp[ambientStateWiring]
      simp only[hi,Sum.map_inl,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Sum.map_inr,Equiv.apply_symm_apply,harg]
    | inr v=>
      simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
        Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.symm_symm,hi,Equiv.apply_symm_apply]
      dsimp[ambientStateWiring]
      simp only[hi,Sum.map_inr,Eroot',Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
        Equiv.refl_symm,Equiv.refl_apply,Sum.map_inr,Equiv.symm_symm,Equiv.apply_symm_apply]
      exact congrArg x (by simpa only[Equiv.symm_apply_apply] using (congrArg Eroot.symm hi).symm)
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.common_coefficient_state

