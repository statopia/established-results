import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SingleAxisComponent.DecoderWitness
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceNormalizedBounded

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.OneDimIntermediateManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.OneDimIntermediateManual))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.OneDimIntermediateManual
open Statlib.Imported (vTent Gd)
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (mesh levK md Dd)
local notation "crossCube" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem single_axis_component_network (d J r M:ℕ) (hd:2≤d) (hr:1≤r) (hrd:r≤d) (hM:1≤M)
    (geo:Fin (d+1)→ℕ) (al:Fin 1→ℕ) (hal:∀i,1≤al i) (hsum:∑i,al i=r) (eta:Fin 1→Fin 2)
    (c:ℕ→ℝ) (A C:ℝ) (hA:0<A) (hC:1≤C) (hAC:A≤C)
    (hc:∀k∈Finset.range (Kj J),|c k|≤A) (hSq:A^2≤C^2*(hj J)^3)
    (Eroot:Fin d≃Fin 1⊕Fin (d-1)) (nu:Fin (d-1)→Fin 2)
    (hCapCoarse:∀i:Fin 1,A/((mesh geo (Fin.castLE (by omega:1≤d) i).succ)^(3/2:ℝ)/2)≤2*C)
    (hRead:C≤(2:ℝ)^(d-r)) (hCap:C≤(2:ℝ)^(d-2))
    (hPrecision:9*((2.1:ℝ)^(md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ)))≤1) :
    let sel:(Fin d→ℝ)→ℝ:=fun x=>x (Eroot.symm (Sum.inl 0))
    let pick:Fin 1→Fin (d+1):=fun i=>(Fin.castLE (by omega:1≤d) i).succ
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let F:(Fin d→ℝ)→ℝ:=fun x=>(2/hj J)*(∑k∈Finset.range (Kj J),c k*vTent (hj J) k (sel x))
    let Theta:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin 1,
      max (R (2*levK geo (pick i)) 0 (x (Fin.castLE (by omega:1≤d) i))) (R (2*levK geo (pick i)) 1 (x (Fin.castLE (by omega:1≤d) i)))*
        ((R (2*levK geo (pick i)) 1 (x (Fin.castLE (by omega:1≤d) i)))^(al i-1)+
          (-1:ℝ)^(al i+(eta i:ℕ))*(R (2*levK geo (pick i)) 0 (x (Fin.castLE (by omega:1≤d) i)))^(al i-1))/2
    let End:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin (d-1),if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i))
    ∃(T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=2*Kj J+2*(∑i:{i:Fin (d+1)//i≠0},levK geo i.val)+1+md (d+r)*Dd (d+r) M ∧
      (∀j,j≤T.depth+1→T.dim j≤20*d*4^d) ∧ crossRho T≤Gd d ∧
      (∀x∈crossCube d,|T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)|≤(4:ℝ)^d) ∧
      ∀x∈crossCube d,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-F x*Theta x*End x|≤
          (2*A)*(9*((2.1:ℝ)^(md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
  classical
  dsimp only
  have hqd:1≤d:=by omega
  let Carry:=Fin 2⊕(Fin 5⊕Fin 1)
  let Q:ℕ:=d+10
  let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
  let pick:Fin 1→Fin (d+1):=fun i=>(Fin.castLE hqd i).succ
  let bc:Fin 1→ℝ:=fun i=>(mesh geo (pick i))^(3/2:ℝ)/2
  let sel:(Fin d→ℝ)→ℝ:=fun x=>x (Eroot.symm (Sum.inl 0))
  let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
  obtain ⟨P,N,D,hDin,hDout,eD,hDd,hDw,hDr,hPN,hF,hRows⟩:=single_axis_decoder_witness d J hd geo c A C hA hC hc hSq Eroot
  let bf:Fin 0→ℝ:=Fin.elim0
  let ix:(Fin 0→Fin 2)→Fin 2→Fin (D.dim (D.depth+1)):=fun _ b=>
    Fin.cast hDout.symm (eD.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl b)))))
  let iy:Fin 0→Fin 2→Fin (D.dim (D.depth+1)):=fun i=>Fin.elim0 i
  let ir:Fin 1→Fin (D.dim (D.depth+1)):=fun i=>Fin.cast hDout.symm (eD.symm (Sum.inr (Sum.inr i)))
  let ih:Fin 1→Fin 2→Fin (D.dim (D.depth+1)):=fun i b=>
    if (b:ℕ)=0 then Fin.cast hDout.symm (eD.symm (Sum.inr (Sum.inl i)))
    else Fin.cast hDout.symm (eD.symm (Sum.inl (Sum.inr i)))
  let ie:Fin (d-1)→Fin (D.dim (D.depth+1)):=fun i=>
    Fin.cast hDout.symm (eD.symm (Sum.inl (Sum.inl (Sum.inr (Ec (Sum.inr (Eroot.symm (Sum.inr i))))))))
  have hbf:∀i,0<bf i:=fun i=>Fin.elim0 i
  have hbc:∀i,0<bc i:=by intro i;dsimp only[bc];unfold mesh levK;positivity
  have hXR:∀i b,∀x∈crossCube d,D.eval (fun t=>x (Fin.cast hDin t)) (ix i b)∈Set.Icc 0 A:=by
    intro i b x hx
    have hh:=hRows x hx
    dsimp only at hh
    dsimp only[ix]
    rw[hh.1]
    split_ifs
    · exact (hPN x hx).1
    · exact (hPN x hx).2
  have hYR:∀i b,∀x∈crossCube d,D.eval (fun t=>x (Fin.cast hDin t)) (iy i b)∈Set.Icc 0 (bf i):=fun i=>Fin.elim0 i
  have hRR:∀i,∀x∈crossCube d,D.eval (fun t=>x (Fin.cast hDin t)) (ir i)∈Set.Icc 0 (bc i):=by
    intro i x hx
    exact (hRows x hx).2.2 i |>.2.2.2.1
  have hHR:∀i b,∀x∈crossCube d,D.eval (fun t=>x (Fin.cast hDin t)) (ih i b)∈Set.Icc 0 (bc i):=by
    intro i b x hx
    have hh:=(hRows x hx).2.2 i
    dsimp only[ih]
    split_ifs
    · exact hh.2.2.1
    · exact hh.2.1
  have hER:∀i,∀x∈crossCube d,D.eval (fun t=>x (Fin.cast hDin t)) (ie i)∈Set.Icc (0:ℝ) 1:=by
    intro i x hx
    have hh:=hRows x hx
    dsimp only at hh
    dsimp only[ie]
    rw[hh.2.1]
    exact hx _
  have hNN:Q+2≤2^d+7*d:=by have hh:=hDw (D.depth+1) le_rfl;simpa only[hDout] using hh
  have hDr':crossRho D≤Real.exp (((((1:ℕ):ℝ))-1)/2+((((1:ℕ):ℝ))+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*((Q+2:ℕ):ℝ)^2:=by convert hDr using 1 <;> norm_num [Q]
  obtain ⟨T,hin,hout,hTd,hTw,hTr,hTb,hTe⟩:=source_normalized_component_bounded d 1 1 r (2^d+7*d) M (by omega) hqd hqd hr hrd hM al hal hsum eta
    D hDin hDw (crossCube d) A C hA hC hAC bf bc hbf hbc (fun i=>Fin.elim0 i) hCapCoarse
    ix iy ir ih ie nu hXR hYR hRR hHR hER hd le_rfl hRead hCap ((Q+2:ℕ):ℝ) (by positivity) (by exact_mod_cast hNN) hDr' hPrecision
  refine ⟨T,hin,hout,by omega,hTw,hTr,hTb,?_⟩
  intro x hx
  have hh:=hRows x hx
  dsimp only at hh
  have hXV:∀xi b,D.eval (fun t=>x (Fin.cast hDin t)) (ix xi b)=if (b:ℕ)=0 then P (sel x) else N (sel x):=by
    intro xi b;exact hh.1 b
  have hEV:∀i,D.eval (fun t=>x (Fin.cast hDin t)) (ie i)=x (Eroot.symm (Sum.inr i)):=by intro i;exact hh.2.1 _
  have hRV:∀i,D.eval (fun t=>x (Fin.cast hDin t)) (ir i)/bc i=
      max (R (2*levK geo (pick i)) 0 (x (Fin.castLE hqd i))) (R (2*levK geo (pick i)) 1 (x (Fin.castLE hqd i))):=by
    intro i;exact (hh.2.2 i).2.2.2.2.2.2
  have hH0:∀i,D.eval (fun t=>x (Fin.cast hDin t)) (ih i 0)/bc i=R (2*levK geo (pick i)) 0 (x (Fin.castLE hqd i)):=by
    intro i;dsimp only[ih];simp only[Fin.val_zero,ite_true];exact (hh.2.2 i).2.2.2.2.2.1
  have hH1:∀i,D.eval (fun t=>x (Fin.cast hDin t)) (ih i 1)/bc i=R (2*levK geo (pick i)) 1 (x (Fin.castLE hqd i)):=by
    intro i;dsimp only[ih];simp only[Fin.val_one,Nat.one_ne_zero,ite_false];exact (hh.2.2 i).2.2.2.2.1
  have hTensor:A*(∑xi:Fin 0→Fin 2,(P (sel x)/A-N (sel x)/A)*∏i:Fin 0,(D.eval (fun t=>x (Fin.cast hDin t)) (iy i (xi i))/bf i))=
      (2/hj J)*(∑k∈Finset.range (Kj J),c k*vTent (hj J) k (sel x)):=by
    simp only[Fintype.prod_empty,mul_one,Fintype.sum_unique]
    calc
      A*(P (sel x)/A-N (sel x)/A)=P (sel x)-N (sel x):=by field_simp
      _=_:=hF x hx
  have he:=hTe x hx
  simp only[hXV,hEV,hRV,hH0,hH1,Fin.val_zero,Fin.val_one,Nat.one_ne_zero,ite_true,ite_false] at he
  rw[hTensor] at he
  simpa only[pow_one] using he
end
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.single_axis_component_network

