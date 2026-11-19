import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.GeometricDecoderState
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.CrossNodalDecoderClosed

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (tent mesh levK)
set_option maxHeartbeats 1000000

theorem nodal_decoder_network (A J:Type) [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    (q W Q B dg:ℕ) (hQ:Q ≤ B) (S:CrossNet) (houtS:S.dim (S.depth+1)=W)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Ein:Fin W≃A⊕((Fin q×Fin 2)⊕J)) (Eout:Fin Q≃A⊕Fin q)
    (ell:Fin dg→ℕ) (pick:Fin q→Fin dg)
    (Omega:Set (Fin (S.dim 0)→ℝ)) (z:Fin q→(Fin (S.dim 0)→ℝ)→ℝ)
    (hz:∀i,∀x∈Omega,z i x∈Set.Icc (0:ℝ) 1)
    (hA:∀x∈Omega,∀a:A,0 ≤ S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a))))
    (hy:∀x∈Omega,∀i:Fin q,∀g:Fin 2,
      S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,g)))))=
        (mesh ell (pick i))^(1/2:ℝ)*∑a:Fin (levK ell (pick i)),
          if (a:ℕ)%2=(g:ℕ) then tent ell (pick i) a (z i x) else 0) :
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),
      if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let bc:Fin q→ℝ:=fun i=>(mesh ell (pick i))^(3/2:ℝ)/2
    ∃(T:CrossNet) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=Q+2*q)
      (E:Fin (Q+2*q)≃(A⊕Fin q)⊕(Fin q⊕Fin q)),
      T.depth=S.depth+1 ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ max B (Q+2*q)) ∧
      crossRho T ≤ crossRho S*Real.sqrt 2*((Q+2*q:ℕ):ℝ)^2 ∧
      (∀x∈Omega,∀a:A,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inl a))))=
        S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a)))) ∧
      (∀x∈Omega,∀i:Fin q,
        let r1:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inr i))))
        let r0:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inl i))))
        let rm:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inr i))))
        0 < bc i ∧ r1∈Set.Icc 0 (bc i) ∧ r0∈Set.Icc 0 (bc i) ∧ rm∈Set.Icc 0 (bc i) ∧
          r1/bc i=R (2*levK ell (pick i)) 1 (z i x) ∧
          r0/bc i=R (2*levK ell (pick i)) 0 (z i x) ∧
          rm/bc i=max (R (2*levK ell (pick i)) 0 (z i x)) (R (2*levK ell (pick i)) 1 (z i x))) := by
  classical
  intro R bc
  let vals:(Fin (S.dim 0)→ℝ)→Fin q→Fin 2→ℝ:=fun x i g=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,g)))))
  have hinfo:∀x∈Omega,∀i:Fin q,
      0 < bc i ∧ (vals x i 0+vals x i 1)∈Set.Icc 0 (bc i) ∧
      R (2*levK ell (pick i)) 1 (z i x)=(vals x i 0+vals x i 1)/bc i ∧
      R (2*levK ell (pick i)) 0 (z i x)=(bc i-(vals x i 0+vals x i 1))/bc i ∧
      max (R (2*levK ell (pick i)) 0 (z i x)) (R (2*levK ell (pick i)) 1 (z i x))=
        max (bc i-(vals x i 0+vals x i 1)) (vals x i 0+vals x i 1)/bc i := by
    intro x hx i
    exact safe_cross_nodal_state_decoder_closed dg ell (pick i) (z i x) (hz i x hx) (vals x i) (hy x hx i)
  obtain ⟨T,hin,hout,E,hTd,hTw,hTr,hTe⟩:=geometric_decoder_state A J q W Q B hQ S houtS hwS Ein Eout bc
  refine ⟨T,hin,hout,E,hTd,hTw,hTr,?_,?_⟩
  · intro x hx a
    have he:=hTe x (hA x hx) (fun i=>(hinfo x hx i).2.1) (E.symm (Sum.inl (Sum.inl a)))
    simpa only[Equiv.apply_symm_apply] using he
  · intro x hx i
    dsimp only
    have hp:=hinfo x hx i
    have he:=hTe x (hA x hx) (fun i=>(hinfo x hx i).2.1)
    have h1:=he (E.symm (Sum.inl (Sum.inr i)))
    have h0:=he (E.symm (Sum.inr (Sum.inl i)))
    have hm:=he (E.symm (Sum.inr (Sum.inr i)))
    simp only[Equiv.apply_symm_apply] at h1 h0 hm
    rw[h1,h0,hm]
    have hr0:bc i-(vals x i 0+vals x i 1)∈Set.Icc 0 (bc i):=by constructor <;> linarith[hp.2.1.1,hp.2.1.2]
    have hrm:max (bc i-(vals x i 0+vals x i 1)) (vals x i 0+vals x i 1)∈Set.Icc 0 (bc i):=by
      exact ⟨(hp.2.1.1.trans (le_max_right _ _)),max_le hr0.2 hp.2.1.2⟩
    exact ⟨hp.1,hp.2.1,hr0,hrm,hp.2.2.1.symm,hp.2.2.2.1.symm,hp.2.2.2.2.symm⟩
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.nodal_decoder_network

