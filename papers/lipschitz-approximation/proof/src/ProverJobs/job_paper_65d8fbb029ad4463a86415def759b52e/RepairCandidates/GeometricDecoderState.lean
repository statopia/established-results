import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.PairSumNetwork
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.MaxDecoderNetwork

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
set_option maxHeartbeats 1000000

theorem geometric_decoder_state (A J:Type) [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    (q W Q B:ℕ) (hQ:Q ≤ B) (S:CrossNet) (houtS:S.dim (S.depth+1)=W)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Ein:Fin W≃A⊕((Fin q×Fin 2)⊕J)) (Eout:Fin Q≃A⊕Fin q)
    (bc:Fin q→ℝ) :
    ∃(T:CrossNet) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=Q+2*q)
      (E:Fin (Q+2*q)≃(A⊕Fin q)⊕(Fin q⊕Fin q)),
      T.depth=S.depth+1 ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ max B (Q+2*q)) ∧
      crossRho T ≤ crossRho S*Real.sqrt 2*((Q+2*q:ℕ):ℝ)^2 ∧
      ∀(x:Fin (S.dim 0)→ℝ),
        let sv:Fin q→ℝ:=fun i=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,0)))))+
          S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,1)))))
        (∀a:A,0 ≤ S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a))))→
        (∀i:Fin q,sv i∈Set.Icc 0 (bc i))→
        ∀j:Fin (Q+2*q),
          T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
            match E j with
            | Sum.inl (Sum.inl a)=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a)))
            | Sum.inl (Sum.inr i)=>sv i
            | Sum.inr (Sum.inl i)=>bc i-sv i
            | Sum.inr (Sum.inr i)=>max (bc i-sv i) (sv i) := by
  classical
  obtain ⟨R,hRin,hRout,hRd,hRw,hRr,hRe⟩:=pair_sum_network A (Fin q) J W Q B hQ S houtS hwS Ein Eout
  obtain ⟨T,hin,hout,E,hTd,hTw,hTr,hTe⟩:=max_decoder_network Q q B (fun i=>Eout.symm (Sum.inr i)) bc R hRout hRw
  let ET:Fin (Q+2*q)≃(A⊕Fin q)⊕(Fin q⊕Fin q):=E.trans (Equiv.sumCongr Eout (Equiv.refl _))
  have hfac:0 ≤ ((Q+2*q:ℕ):ℝ)^2:=sq_nonneg _
  refine ⟨T,hin.trans hRin,hout,ET,by omega,hTw,hTr.trans (mul_le_mul_of_nonneg_right hRr hfac),?_⟩
  intro x
  dsimp only
  intro hA hsum j
  have hRnonneg:∀i:Fin Q,0 ≤ R.eval (fun t=>x (Fin.cast hRin t)) (Fin.cast hRout.symm i):=by
    intro i
    rw[hRe]
    cases hi:Eout i with
    | inl a=>exact hA a
    | inr i=>exact (hsum i).1
  have he:=hTe (fun t=>x (Fin.cast hRin t)) hRnonneg j
  have hRp:∀i:Fin q,R.eval (fun t=>x (Fin.cast hRin t)) (Fin.cast hRout.symm (Eout.symm (Sum.inr i)))=
      S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,0)))))+
      S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,1))))):=by
    intro i
    rw[hRe]
    simp only[Equiv.apply_symm_apply]
  simp only[hRp] at he
  cases hj:E j with
  | inl a=>
    have hEa:=hRe x a
    have hmain:T.eval (fun t=>x (Fin.cast (hin.trans hRin) t)) (Fin.cast hout.symm j)=
        match Eout a with
        | Sum.inl a=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a)))
        | Sum.inr i=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,0)))))+
            S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,1))))) := by
      have he':T.eval (fun t=>x (Fin.cast (hin.trans hRin) t)) (Fin.cast hout.symm j)=
          R.eval (fun t=>x (Fin.cast hRin t)) (Fin.cast hRout.symm a):=by simpa only[hj,Fin.cast_cast] using he
      rw[he']
      cases hqa:Eout a <;> simpa only[hqa] using hEa
    cases hqa:Eout a <;> simpa only[ET,Equiv.trans_apply,hj,Equiv.sumCongr_apply,Sum.map_inl,hqa] using hmain
  | inr a=>
    cases a with
    | inl i=>simpa only[ET,Equiv.trans_apply,hj,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inr,Fin.cast_cast] using he
    | inr i=>simpa only[ET,Equiv.trans_apply,hj,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inr,Fin.cast_cast] using he
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.geometric_decoder_state

