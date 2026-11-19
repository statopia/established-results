import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SingleAxisComponent.CommonGeometry
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ArrayDecoderWitness

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.OneDimIntermediateManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.OneDimIntermediateManual))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.OneDimIntermediateManual
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (tent mesh levK)
local notation "crossCube" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem single_axis_decoder_witness (d J:ℕ) (hd:2≤d) (geo:Fin (d+1)→ℕ)
    (c:ℕ→ℝ) (A C:ℝ) (hA:0<A) (hC:1≤C)
    (hc:∀k∈Finset.range (Kj J),|c k|≤A) (hSq:A^2≤C^2*(hj J)^3)
    (Eroot:Fin d≃Fin 1⊕Fin (d-1)) :
    let Carry:=Fin 2⊕(Fin 5⊕Fin 1)
    let Q:=d+10
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let sel:(Fin d→ℝ)→ℝ:=fun x=>x (Eroot.symm (Sum.inl 0))
    let pick:Fin 1→Fin (d+1):=fun i=>(Fin.castLE (by omega:1≤d) i).succ
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let bc:Fin 1→ℝ:=fun i=>(mesh geo (pick i))^(3/2:ℝ)/2
    ∃(P N:ℝ→ℝ) (T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=Q+2)
      (e:Fin (Q+2)≃((Carry⊕Fin (d+1))⊕Fin 1)⊕(Fin 1⊕Fin 1)),
      T.depth=2*Kj J+2*(∑i:{i:Fin (d+1)//i≠0},levK geo i.val)+1 ∧
      (∀j,j≤T.depth+1→T.dim j≤2^d+7*d) ∧
      crossRho T≤Real.exp (2*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*((Q+2:ℕ):ℝ)^2 ∧
      (∀x∈crossCube d,P (sel x)∈Set.Icc 0 A ∧ N (sel x)∈Set.Icc 0 A) ∧
      (∀x∈crossCube d,P (sel x)-N (sel x)=(2/hj J)*(∑k∈Finset.range (Kj J),c k*vTent (hj J) k (sel x))) ∧
      (∀x∈crossCube d,
        let st:((Carry⊕Fin (d+1))⊕Fin 1)⊕(Fin 1⊕Fin 1)→ℝ:=fun j=>T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm j))
        (∀g:Fin 2,st (Sum.inl (Sum.inl (Sum.inl (Sum.inl g))))=if (g:ℕ)=0 then P (sel x) else N (sel x)) ∧
        (∀i:Fin d,st (Sum.inl (Sum.inl (Sum.inr (Ec (Sum.inr i)))))=x i) ∧
        (∀i:Fin 1,
          let r1:=st (Sum.inl (Sum.inr i))
          let r0:=st (Sum.inr (Sum.inl i))
          let rm:=st (Sum.inr (Sum.inr i))
          0<bc i ∧ r1∈Set.Icc 0 (bc i) ∧ r0∈Set.Icc 0 (bc i) ∧ rm∈Set.Icc 0 (bc i) ∧
          r1/bc i=R (2*levK geo (pick i)) 1 (x (Fin.castLE (by omega:1≤d) i)) ∧
          r0/bc i=R (2*levK geo (pick i)) 0 (x (Fin.castLE (by omega:1≤d) i)) ∧
          rm/bc i=max (R (2*levK geo (pick i)) 0 (x (Fin.castLE (by omega:1≤d) i))) (R (2*levK geo (pick i)) 1 (x (Fin.castLE (by omega:1≤d) i))))) := by
  classical
  dsimp only
  let n:ℕ:=1
  let q:ℕ:=1
  have hqd:q≤d:=by dsimp only[q];omega
  let Carry:=Fin 2⊕(Fin 5⊕Fin 1)
  let AD:=Carry⊕Fin (d+1)
  let S:ℕ:=8
  let B:ℕ:=10
  let W0:ℕ:=d+9
  let Wg:ℕ:=W0+2*d
  let Q:ℕ:=W0+q
  let Tail:Type:={i:Fin (d+1)//i≠0}
  let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
  let pick:Fin q→Fin (d+1):=fun i=>(Fin.castLE hqd i).succ
  obtain ⟨P,N,G,hGin,hGout,eG,hGd,hGw,hGr,hPbound,hTerm,hGval⟩:=
    single_axis_common_geometry d J hd geo c A C hA hC hc hSq Eroot
  let ep:Fin Wg≃AD⊕((Fin q×Fin 2)⊕(Fin (d-q)×Fin 2)):=
    eG.trans (geometryPairLayout Carry Tail (Fin (d+1)) (Fin q) (Fin (d-q)) (rootActiveTailSplit d q hqd))
  have hTail:Fintype.card Tail=d:=by rw[Fintype.card_subtype_compl (fun i:Fin (d+1)=>i=0)];simp
  have hAD:Fintype.card AD=W0:=by
    have hh:Wg=Fintype.card Carry+(Fintype.card Tail*2+(d+1)):=by
      simpa only[Wg,W0,B,S,Carry,Tail,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod] using Fintype.card_congr eG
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
      cases ca with
      | inl gam=>
        dsimp only
        split_ifs
        · exact (hPbound (ro x) hx).1.1
        · exact (hPbound (ro x) hx).2.1
      | inr junk=>cases junk <;> exact le_rfl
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
  have hGr':crossRho G ≤ Real.exp (2*C^2)*Real.exp ((d:ℝ)/2):=
    hGr.trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
  have hPow:4≤2^d:=(by norm_num:4≤2^2).trans (Nat.pow_le_pow_right (by norm_num) hd)
  have hwFinal:max (Wg+3) (Q+2*q)≤2^d+7*d:=by dsimp only[Wg,W0,Q,q];omega
  refine ⟨P,N,T,hin.trans hGin,hout,e,by dsimp only[Q,q,W0] at *;omega,fun j hj=>(hTw j hj).trans hwFinal,
    hTr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGr' (Real.sqrt_nonneg _)) (sq_nonneg _)),hPbound,hTerm,?_⟩
  intro x hx
  let xg:Fin (G.dim 0)→ℝ:=fun t=>x (Fin.cast hGin t)
  have hxg:xg∈Omega:=by change ro xg∈crossCube d;simpa only[hpoint] using hx
  have hR:=hRet xg hxg
  have hN:=hNodes xg hxg
  constructor
  · intro gam
    have he:=hR (Sum.inl (Sum.inl gam))
    have hg:=hGval x hx (eG.symm (Sum.inl (Sum.inl gam)))
    simp only[Equiv.apply_symm_apply] at hg
    simp only[xg,Fin.cast_cast] at he
    change T.eval (fun t=>x (Fin.cast (hin.trans hGin) t)) (Fin.cast hout.symm (e.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl gam))))))=_
    rw[he]
    exact hg
  constructor
  · intro i
    have he:=hR (Sum.inr (Ec (Sum.inr i)))
    have hg:=hGval x hx (eG.symm (Sum.inr (Sum.inr (Ec (Sum.inr i)))))
    simp only[Equiv.apply_symm_apply] at hg
    simp only[xg,Fin.cast_cast] at he
    change T.eval (fun t=>x (Fin.cast (hin.trans hGin) t))
      (Fin.cast hout.symm (e.symm (Sum.inl (Sum.inl (Sum.inr (Ec (Sum.inr i)))))))=x i
    rw[he]
    simpa only[Ec,Equiv.symm_apply_apply] using hg
  · intro i
    simpa only[xg,Fin.cast_cast,z,hpoint] using hN i
end
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.single_axis_decoder_witness

