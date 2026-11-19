import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OutputZeroPadding
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.RectangularPassiveLift

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
set_option maxHeartbeats 1000000

theorem ambient_coefficient_lift (n d S B W:ℕ) (hnd:n ≤ d) (hnS:n ≤ S) (hSB:S ≤ B) (hW:W=B+(d-n))
    (T0:CrossNet) (hin0:T0.dim 0=n) (hout0:T0.dim (T0.depth+1)=S)
    (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (Eroot:Fin d≃Fin n⊕Fin (W-B))
    (Eout:Fin B≃Fin S⊕Fin (B-S))
    (Er:Fin B≃Fin n⊕Fin (B-n))
    (Ep:Fin (W)≃Fin B⊕Fin (W-B)) :
    ∃(T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W),
      T.depth=T0.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ W) ∧
      crossRho T ≤ max 1 (crossRho T0) ∧
      ∀(x:Fin d→ℝ),(∀i,0 ≤ x i)→∀j:Fin (W),
        T.eval (fun i=>x (Fin.cast hin i)) (Fin.cast hout.symm j)=
          match Ep j with
          | Sum.inr p=>x (Eroot.symm (Sum.inr p))
          | Sum.inl b=>match Eout b with
            | Sum.inr _=>0
            | Sum.inl a=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm a) := by
  classical
  have hnB:n ≤ B:=hnS.trans hSB
  have hdW:d ≤ W:=by omega
  have hBW:B ≤ W:=by omega
  have hsp:W-d=B-n:=by omega
  let shuffle:((Fin n⊕Fin (B-n))⊕Fin (W-B))≃((Fin n⊕Fin (W-B))⊕Fin (B-n)):=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  let Ein:Fin W≃Fin d⊕Fin (W-d):=
    (Ep.trans (Equiv.sumCongr Er (Equiv.refl _))).trans
      (shuffle.trans (Equiv.sumCongr Eroot.symm (finCongr hsp.symm)))
  obtain ⟨P,hPd,hPin,hPout,hPw,hPrho,hPeval⟩:=cross_zero_embedding_allreal d W hdW Ein
  obtain ⟨Q,hQin,hQout,hQd,hQw,hQrho,hQeval⟩:=cross_output_zero_pad S B hSB T0 hout0 hw0 Eout
  have hQinN:Q.dim 0=n:=hQin.trans hin0
  obtain ⟨R,hRin,hRout,hRd,hRw,hRrho,hReval⟩:=
    Statlib.Imported.zero_rectangular_passive_lift n B W B hnB hBW hBW Q hQinN hQout hQw Er Ep
  have hPR:P.dim (P.depth+1)=R.dim 0:=hPout.trans hRin.symm
  obtain ⟨T,hTd,hTin,hTmid,hTout,hTlo,hThi,hTw,hTrho,hTeval⟩:=
    Statlib.Imported.input_cross_statopia_math_node_3599193743_cde832a2 P R hPR
  have hRwidth:∀j,j ≤ R.depth+1→R.dim j ≤ W:=by
    intro j hj
    have he:=hRw j hj
    simpa only[max_self,Nat.add_sub_of_le hBW] using he
  have hrR:0 ≤ crossRho R:=by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
    apply Finset.prod_nonneg
    intro j hj
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    apply Real.sSup_nonneg
    rintro a ⟨I,J,hI,hJ,rfl⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  refine ⟨T,hTin.trans hPin,hTout.trans hRout,by omega,?_,?_,?_⟩
  · intro j hj
    apply (hTw j hj).trans
    apply max_le
    · exact Finset.sup_le (fun t ht=>hPw t (by have :=Finset.mem_range.mp ht;omega))
    · exact Finset.sup_le (fun t ht=>hRwidth t (by have :=Finset.mem_range.mp ht;omega))
  · have hpr:=mul_le_mul_of_nonneg_right hPrho hrR
    simp only[one_mul] at hpr
    exact hTrho.trans (hpr.trans (hRrho.trans (max_le_max_left 1 hQrho)))
  · intro x hx j
    let u:Fin W→ℝ:=fun t=>P.eval (fun k=>x (Fin.cast hPin k)) (Fin.cast hPout.symm t)
    have huA:∀a:Fin n,u (Ep.symm (Sum.inl (Er.symm (Sum.inl a))))=x (Eroot.symm (Sum.inl a)) := by
      intro a
      dsimp only[u]
      rw[hPeval]
      dsimp only[Ein,Equiv.trans_apply]
      rw[Equiv.apply_symm_apply]
      dsimp only[Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
      try rw[Equiv.apply_symm_apply]
      rfl
    have huV:∀p:Fin (W-B),u (Ep.symm (Sum.inr p))=x (Eroot.symm (Sum.inr p)) := by
      intro p
      dsimp only[u]
      rw[hPeval]
      dsimp only[Ein,Equiv.trans_apply]
      rw[Equiv.apply_symm_apply]
      dsimp only[Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
      try rw[Equiv.apply_symm_apply]
      rfl
    have hr:=hReval u (fun a=>by rw[huA];exact hx _) (fun p=>by rw[huV];exact hx _) j
    have ht:=hTeval (fun i=>x (Fin.cast hPin i)) (Fin.cast hRout.symm j)
    have harg:(fun a:Fin (R.dim 0)=>P.eval (fun k=>x (Fin.cast hPin k)) (Fin.cast hPR.symm a))=
        fun a:Fin (R.dim 0)=>u (Fin.cast hRin a) := by
      funext a
      dsimp only[u]
      congr 1
    rw[harg] at ht
    have hleft:T.eval (fun i=>x (Fin.cast (hTin.trans hPin) i)) (Fin.cast (hTout.trans hRout).symm j)=
        R.eval (fun a=>u (Fin.cast hRin a)) (Fin.cast hRout.symm j):=by simpa only[Fin.cast_cast] using ht
    rw[hleft,hr]
    cases he:Ep j with
    | inr p=>exact huV p
    | inl b=>
      have hqin:(fun t:Fin (Q.dim 0)=>u (Ep.symm (Sum.inl (Er.symm (Sum.inl (Fin.cast hQinN t))))))=
          fun t:Fin (Q.dim 0)=>x (Eroot.symm (Sum.inl (Fin.cast hQinN t))) := by funext t;exact huA _
      rw[hqin]
      have hq:=hQeval (fun t:Fin (T0.dim 0)=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) b
      cases heout:Eout b <;> simpa only[heout,Fin.cast_cast] using hq
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.ambient_coefficient_lift

