import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.CoupledCommonWitness
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NodalDecoderNetwork
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.GeometryPairLayout
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.RootActiveTailLayout
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ExtraFactorBudget20

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (tent mesh levK Dscan)
local notation "crossCube" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube
set_option maxHeartbeats 1000000

theorem array_decoder_witness (n d q:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d)
    (ell:Fin n→ℕ) (geo:Fin (d+1)→ℕ)
    (c:((i:Fin n)→Fin (levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C)
    (hc:∀a,|c a| ≤ A) (hSq:∀i:Fin n,A^2 ≤ C^2*(mesh ell i)^2*∏j:Fin n,mesh ell j)
    (hfirst:mesh ell ⟨0,by omega⟩ ≤ 1/2) (Eroot:Fin d≃Fin n⊕Fin (d-n)) :
    let TI:Type:={i:Fin n//i≠⟨0,by omega⟩}
    let Eta:Type:=TI→Fin 2
    let Carry:Type:=(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)
    let W0:ℕ:=(2^n+3*n-2)+n+1+(d-n)
    let Q:ℕ:=W0+q
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let sel:(Fin d→ℝ)→Fin n→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    let pick:Fin q→Fin (d+1):=fun i=>(Fin.castLE hqd i).succ
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let bc:Fin q→ℝ:=fun i=>(mesh geo (pick i))^(3/2:ℝ)/2
    ∃(Y:Fin n→Fin 2→(Fin n→ℝ)→ℝ) (P N:(Fin n→ℝ)→Eta→ℝ)
      (T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=Q+2*q)
      (e:Fin (Q+2*q)≃((Carry⊕Fin (d+1))⊕Fin q)⊕(Fin q⊕Fin q)),
      T.depth=Dscan n ell+2*(∑i:{i:Fin (d+1)//i≠0},levK geo i.val)+1 ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 2^d+7*d) ∧
      crossRho T ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*((Q+2*q:ℕ):ℝ)^2 ∧
      (∀x∈crossCube d,∀xi:Eta,P (sel x) xi∈Set.Icc 0 A ∧ N (sel x) xi∈Set.Icc 0 A) ∧
      (∀x∈crossCube d,∀i:TI,∀g:Fin 2,Y i.val g (sel x)∈Set.Icc 0 ((mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈crossCube d,
        (∑a:((i:Fin n)→Fin (levK ell i)),(((2:ℝ)^n/∏i:Fin n,mesh ell i)*c a)*∏i:Fin n,tent ell i (a i) (sel x i))=
          A*∑xi:Eta,(P (sel x) xi/A-N (sel x) xi/A)*∏i:TI,Y i.val (xi i) (sel x)/((mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈crossCube d,
        let st:((Carry⊕Fin (d+1))⊕Fin q)⊕(Fin q⊕Fin q)→ℝ:=fun j=>T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm j))
        (∀xi:Eta,∀g:Fin 2,st (Sum.inl (Sum.inl (Sum.inl (Sum.inl (xi,g)))))=if (g:ℕ)=0 then P (sel x) xi else N (sel x) xi) ∧
        (∀i:TI,∀g:Fin 2,st (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (i,g))))))=Y i.val g (sel x)) ∧
        (∀i:Fin d,st (Sum.inl (Sum.inl (Sum.inr (Ec (Sum.inr i)))))=x i) ∧
        (∀i:Fin q,
          let r1:=st (Sum.inl (Sum.inr i))
          let r0:=st (Sum.inr (Sum.inl i))
          let rm:=st (Sum.inr (Sum.inr i))
          0 < bc i ∧ r1∈Set.Icc 0 (bc i) ∧ r0∈Set.Icc 0 (bc i) ∧ rm∈Set.Icc 0 (bc i) ∧
          r1/bc i=R (2*levK geo (pick i)) 1 (x (Fin.castLE hqd i)) ∧
          r0/bc i=R (2*levK geo (pick i)) 0 (x (Fin.castLE hqd i)) ∧
          rm/bc i=max (R (2*levK geo (pick i)) 0 (x (Fin.castLE hqd i))) (R (2*levK geo (pick i)) 1 (x (Fin.castLE hqd i))))) := by
  classical
  dsimp only
  let TI:Type:={i:Fin n//i≠⟨0,by omega⟩}
  let Eta:Type:=TI→Fin 2
  let Carry:Type:=(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)
  let AD:Type:=Carry⊕Fin (d+1)
  let S:ℕ:=2^n+3*n-2
  let B:ℕ:=S+n+1
  let W0:ℕ:=B+(d-n)
  let Wg:ℕ:=W0+2*d
  let Q:ℕ:=W0+q
  let Tail:Type:={i:Fin (d+1)//i≠0}
  let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
  let pick:Fin q→Fin (d+1):=fun i=>(Fin.castLE hqd i).succ
  obtain ⟨Y,P,N,G,hGin,hGout,eG,hGd,hGw,hGr,hPbound,hYbound,hTerm,hGval⟩:=
    coupled_common_witness n d hn hnd ell geo c A C hA hC hc hSq hfirst Eroot
  let ep:Fin Wg≃AD⊕((Fin q×Fin 2)⊕(Fin (d-q)×Fin 2)):=
    eG.trans (geometryPairLayout Carry Tail (Fin (d+1)) (Fin q) (Fin (d-q)) (rootActiveTailSplit d q hqd))
  have hTail:Fintype.card Tail=d:=by rw[Fintype.card_subtype_compl (fun i:Fin (d+1)=>i=0)];simp
  have hAD:Fintype.card AD=W0:=by
    have hh:Wg=Fintype.card Carry+(Fintype.card Tail*2+(d+1)):=by
      simpa only[Wg,W0,B,S,Carry,Eta,TI,Tail,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod] using Fintype.card_congr eG
    rw[hTail] at hh
    dsimp only[AD]
    simp only[Fintype.card_sum,Fintype.card_fin]
    dsimp only[Wg] at hh
    omega
  let eo:Fin Q≃AD⊕Fin q:=Fintype.equivOfCardEq (by simp only[Fintype.card_fin,Fintype.card_sum,hAD];rfl)
  let ro:(Fin (G.dim 0)→ℝ)→Fin d→ℝ:=fun x i=>x (Fin.cast hGin.symm i)
  let Omega:Set (Fin (G.dim 0)→ℝ):={x|ro x∈crossCube d}
  let z:Fin q→(Fin (G.dim 0)→ℝ)→ℝ:=fun i x=>ro x (Fin.castLE hqd i)
  have hz:∀i,∀x∈Omega,z i x∈Set.Icc (0:ℝ) 1:=fun i x hx=>hx _
  have hgarg:∀x:Fin (G.dim 0)→ℝ,(fun t=>ro x (Fin.cast hGin t))=x:=by intro x;funext t;simp only[ro,Fin.cast_cast,Fin.cast_refl,id_eq]
  have hga:∀x∈Omega,∀a:AD,0 ≤ G.eval x (Fin.cast hGout.symm (ep.symm (Sum.inl a))):=by
    intro x hx a
    rw[←hgarg x]
    cases a with
    | inl ca=>
      have he:=hGval (ro x) hx (eG.symm (Sum.inl ca))
      simp only[Equiv.apply_symm_apply] at he
      change 0 ≤ G.eval (fun t=>ro x (Fin.cast hGin t)) (Fin.cast hGout.symm (eG.symm (Sum.inl ca)))
      rw[he]
      rcases ca with pn|ig|junk
      · rcases pn with ⟨xi,gam⟩
        dsimp only
        split_ifs
        · exact (hPbound (ro x) hx xi).1.1
        · exact (hPbound (ro x) hx xi).2.1
      · exact (hYbound (ro x) hx ig.1 ig.2).1
      · exact le_rfl
    | inr coord=>
      have he:=hGval (ro x) hx (eG.symm (Sum.inr (Sum.inr coord)))
      simp only[Equiv.apply_symm_apply] at he
      change 0 ≤ G.eval (fun t=>ro x (Fin.cast hGin t)) (Fin.cast hGout.symm (eG.symm (Sum.inr (Sum.inr coord))))
      rw[he]
      cases hi:Ec.symm coord with
      | inl _=>exact le_rfl
      | inr i=>exact (hx i).1
  have hgy:∀x∈Omega,∀i:Fin q,∀gam:Fin 2,
      G.eval x (Fin.cast hGout.symm (ep.symm (Sum.inr (Sum.inl (i,gam)))))=
        (mesh geo (pick i))^(1/2:ℝ)*∑a:Fin (levK geo (pick i)),if (a:ℕ)%2=(gam:ℕ) then tent geo (pick i) a (z i x) else 0:=by
    intro x hx i gam
    conv_lhs=>rw[←hgarg x]
    have hcol:ep.symm (Sum.inr (Sum.inl (i,gam)))=
        eG.symm (Sum.inr (Sum.inl ((rootActiveTailSplit d q hqd).symm (Sum.inl i),gam))):=by
      dsimp only[ep,Equiv.symm_trans_apply]
      rw[geometryPairLayout_pair]
    rw[hcol]
    have he:=hGval (ro x) hx (eG.symm (Sum.inr (Sum.inl ((rootActiveTailSplit d q hqd).symm (Sum.inl i),gam))))
    simp only[Equiv.apply_symm_apply] at he
    simp only[rootActiveTailSplit_selected] at he ⊢
    simp only[dummy_root_coord] at he
    simpa only[pick,z] using he
  obtain ⟨T,hin,hout,e,hTd,hTw,hTr,hRet,hNodes⟩:=nodal_decoder_network AD (Fin (d-q)×Fin 2) q Wg Q (Wg+3) (d+1) (by dsimp only[Q,Wg];omega)
    G hGout hGw ep eo geo pick Omega z hz hga hgy
  have hpoint:∀x:Fin d→ℝ,ro (fun t=>x (Fin.cast hGin t))=x:=by intro x;funext i;simp only[ro,Fin.cast_cast,Fin.cast_refl,id_eq]
  have hprod:∏i:Tail,(Real.sqrt (1+mesh geo i.val))^(levK geo i.val) ≤ Real.exp ((d:ℝ)/2):=by
    have ht:=geometric_scan_product_bound (fun i:Tail=>levK geo i.val) (fun i:Tail=>mesh geo i.val)
      (fun i=>by unfold mesh levK;positivity) (fun i=>by unfold mesh;exact mul_inv_cancel₀ (by unfold levK;positivity))
    simpa only[hTail] using ht
  have hGr':crossRho G ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2):=
    hGr.trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
  have hwFinal:max (Wg+3) (Q+2*q) ≤ 2^d+7*d:=concrete_decoder_width_budget n q d S B W0 Wg Q (by omega) hn hnd hqd rfl rfl rfl rfl rfl
  refine ⟨Y,P,N,T,hin.trans hGin,hout,e,by omega,fun j hj=>(hTw j hj).trans hwFinal,
    hTr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGr' (Real.sqrt_nonneg _)) (sq_nonneg _)),hPbound,hYbound,hTerm,?_⟩
  intro x hx
  let xg:Fin (G.dim 0)→ℝ:=fun t=>x (Fin.cast hGin t)
  have hxg:xg∈Omega:=by change ro xg∈crossCube d;simpa only[hpoint] using hx
  have hR:=hRet xg hxg
  have hN:=hNodes xg hxg
  constructor
  · intro xi gam
    have he:=hR (Sum.inl (Sum.inl (xi,gam)))
    have hg:=hGval x hx (eG.symm (Sum.inl (Sum.inl (xi,gam))))
    simp only[Equiv.apply_symm_apply] at hg
    simp only[xg,Fin.cast_cast] at he
    change T.eval (fun t=>x (Fin.cast (hin.trans hGin) t)) (Fin.cast hout.symm (e.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (xi,gam)))))))=_
    rw[he]
    exact hg
  constructor
  · intro i gam
    have he:=hR (Sum.inl (Sum.inr (Sum.inl (i,gam))))
    have hg:=hGval x hx (eG.symm (Sum.inl (Sum.inr (Sum.inl (i,gam)))))
    simp only[Equiv.apply_symm_apply] at hg
    simp only[xg,Fin.cast_cast] at he
    rw[he]
    exact hg
  constructor
  · intro i
    have he:=hR (Sum.inr (Ec (Sum.inr i)))
    have hg:=hGval x hx (eG.symm (Sum.inr (Sum.inr (Ec (Sum.inr i)))))
    simp only[Equiv.apply_symm_apply] at hg
    simp only[xg,Fin.cast_cast] at he
    rw[he]
    simpa only[Ec,Equiv.symm_apply_apply] using hg
  · intro i
    simpa only[xg,Fin.cast_cast,z,hpoint] using hN i
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.array_decoder_witness

