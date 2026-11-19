import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeArrayComponent.GroupB
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeArrayComponent.GroupC

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem native_array_group_d : ((∀ (n d q r M:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (ell:Fin n→ℕ) (geo:Fin (d+1)→ℕ) (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (c:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (hc:∀a,|c a| ≤ A) (hSq:∀i:Fin n,A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^2*∏j:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell j)
    (hfirst:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell ⟨0,by omega⟩ ≤ 1/2) (Eroot:Fin d≃Fin n⊕Fin (d-n)) (nu:Fin (d-n)→Fin 2)
    (hCapFine:∀i:Fin n,A/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^(3/2:ℝ)/2) ≤ 2*C)
    (hCapCoarse:∀i:Fin q,A/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo (Fin.castLE hqd i).succ)^(3/2:ℝ)/2) ≤ 2*C)
    (hRead:C ≤ (2:ℝ)^(d-r)) (hCap:C ≤ (2:ℝ)^(d-2))
    (hPrecision:9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))) ≤ 1),
    let sel:(Fin d→ℝ)→Fin n→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    let pick:Fin q→Fin (d+1):=fun i=>(Fin.castLE hqd i).succ
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let F:(Fin d→ℝ)→ℝ:=fun x=>∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),
      (((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (sel x i)
    let Theta:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin q,
      max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i))) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i)))*
        ((R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i)))^(al i-1)+
          (-1:ℝ)^(al i+(eta i:ℕ))*(R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i)))^(al i-1))/2
    let End:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin (d-n),if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i))
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan n ell+2*(∑i:{i:Fin (d+1)//i≠0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val)+1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 20*d*4^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Statlib.Imported.Gd d ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,|T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)| ≤ (4:ℝ)^d) ∧
      ∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-F x*Theta x*End x| ≤
          ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ)))))) := by
  /- @proof-region region.native.ArrayNetwork.D begin -/
  have array_decoder_witness : (∀ (n d q:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d)
    (ell:Fin n→ℕ) (geo:Fin (d+1)→ℕ)
    (c:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C)
    (hc:∀a,|c a| ≤ A) (hSq:∀i:Fin n,A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^2*∏j:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell j)
    (hfirst:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell ⟨0,by omega⟩ ≤ 1/2) (Eroot:Fin d≃Fin n⊕Fin (d-n)),
    let TI:Type:={i:Fin n//i≠⟨0,by omega⟩}
    let Eta:Type:=TI→Fin 2
    let Carry:Type:=(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)
    let W0:ℕ:=(2^n+3*n-2)+n+1+(d-n)
    let Q:ℕ:=W0+q
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let sel:(Fin d→ℝ)→Fin n→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    let pick:Fin q→Fin (d+1):=fun i=>(Fin.castLE hqd i).succ
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let bc:Fin q→ℝ:=fun i=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo (pick i))^(3/2:ℝ)/2
    ∃(Y:Fin n→Fin 2→(Fin n→ℝ)→ℝ) (P N:(Fin n→ℝ)→Eta→ℝ)
      (T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=Q+2*q)
      (e:Fin (Q+2*q)≃((Carry⊕Fin (d+1))⊕Fin q)⊕(Fin q⊕Fin q)),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan n ell+2*(∑i:{i:Fin (d+1)//i≠0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val)+1 ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 2^d+7*d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*((Q+2*q:ℕ):ℝ)^2 ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀xi:Eta,P (sel x) xi∈Set.Icc 0 A ∧ N (sel x) xi∈Set.Icc 0 A) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀i:TI,∀g:Fin 2,Y i.val g (sel x)∈Set.Icc 0 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,
        (∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),(((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (sel x i))=
          A*∑xi:Eta,(P (sel x) xi/A-N (sel x) xi/A)*∏i:TI,Y i.val (xi i) (sel x)/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,
        let st:((Carry⊕Fin (d+1))⊕Fin q)⊕(Fin q⊕Fin q)→ℝ:=fun j=>T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm j))
        (∀xi:Eta,∀g:Fin 2,st (Sum.inl (Sum.inl (Sum.inl (Sum.inl (xi,g)))))=if (g:ℕ)=0 then P (sel x) xi else N (sel x) xi) ∧
        (∀i:TI,∀g:Fin 2,st (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (i,g))))))=Y i.val g (sel x)) ∧
        (∀i:Fin d,st (Sum.inl (Sum.inl (Sum.inr (Ec (Sum.inr i)))))=x i) ∧
        (∀i:Fin q,
          let r1:=st (Sum.inl (Sum.inr i))
          let r0:=st (Sum.inr (Sum.inl i))
          let rm:=st (Sum.inr (Sum.inr i))
          0 < bc i ∧ r1∈Set.Icc 0 (bc i) ∧ r0∈Set.Icc 0 (bc i) ∧ rm∈Set.Icc 0 (bc i) ∧
          r1/bc i=R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i)) ∧
          r0/bc i=R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i)) ∧
          rm/bc i=max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i))) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i)))))) := by
    exact native_array_group_b.1
  have source_normalized_component_bounded : (∀ (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (bf:Fin (n-1)→ℝ) (bc:Fin q→ℝ) (hbf:∀i,0 < bf i) (hbc:∀i,0 < bc i)
    (hcapf:∀i,A/bf i ≤ 2*C) (hcapc:∀i,A/bc i ≤ 2*C)
    (ix:(Fin (n-1)→Fin 2)→Fin 2→Fin (S.dim (S.depth+1)))
    (iy:Fin (n-1)→Fin 2→Fin (S.dim (S.depth+1)))
    (ir:Fin q→Fin (S.dim (S.depth+1))) (ih:Fin q→Fin 2→Fin (S.dim (S.depth+1)))
    (ie:Fin (d-n)→Fin (S.dim (S.depth+1))) (nu:Fin (d-n)→Fin 2)
    (hxr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)∈Set.Icc 0 A)
    (hyr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)∈Set.Icc 0 (bf i))
    (hrr:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ir i)∈Set.Icc 0 (bc i))
    (hhr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)∈Set.Icc 0 (bc i))
    (her:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ie i)∈Set.Icc (0:ℝ) 1)
    (hd2:2 ≤ d) (hSize:B ≤ 2^d+7*d) (hRead:C ≤ (2:ℝ)^(d-r)) (hCap:C ≤ (2:ℝ)^(d-2))
    (N:ℝ) (hN:0 ≤ N) (hNB:N ≤ (2:ℝ)^d+7*d)
    (hRho:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2)
    (hPrecision:9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))) ≤ 1),
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let X:=fun i b x=>sv x (ix i b)/A
    let Y:=fun i b x=>sv x (iy i b)/bf i
    let R:=fun i x=>sv x (ir i)/bc i
    let H:=fun i b x=>sv x (ih i b)/bc i
    let E:=fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 20*d*4^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Statlib.Imported.Gd d ∧
      (∀x∈Omega,|T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)| ≤ (4:ℝ)^d) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))))) := by
    exact native_array_group_c.1
  have parity_tail_reindex : (∀ (I J:Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e:I≃J)
    (P N:(J→Fin 2)→ℝ) (Y:J→Fin 2→ℝ),
    (∑xi:I→Fin 2,(P (fun j=>xi (e.symm j))-N (fun j=>xi (e.symm j)))*∏i:I,Y (e i) (xi i))=
      ∑xi:J→Fin 2,(P xi-N xi)*∏j:J,Y j (xi j)) := by
    intro I J _ _ _ _ e P N Y
    classical
    let E:(I→Fin 2)≃(J→Fin 2):=Equiv.arrowCongr e (Equiv.refl _)
    rw[←E.sum_comp (fun xi=>(P xi-N xi)*∏j:J,Y j (xi j))]
    apply Finset.sum_congr rfl
    intro xi hxi
    have hEf:(E xi)=(fun j=>xi (e.symm j)):=rfl
    rw[hEf]
    congr 1
    rw[←e.prod_comp (fun j=>Y j (xi (e.symm j)))]
    simp only[Equiv.symm_apply_apply]
  have array_component_network : (∀ (n d q r M:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (ell:Fin n→ℕ) (geo:Fin (d+1)→ℕ) (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (c:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (hc:∀a,|c a| ≤ A) (hSq:∀i:Fin n,A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^2*∏j:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell j)
    (hfirst:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell ⟨0,by omega⟩ ≤ 1/2) (Eroot:Fin d≃Fin n⊕Fin (d-n)) (nu:Fin (d-n)→Fin 2)
    (hCapFine:∀i:Fin n,A/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^(3/2:ℝ)/2) ≤ 2*C)
    (hCapCoarse:∀i:Fin q,A/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo (Fin.castLE hqd i).succ)^(3/2:ℝ)/2) ≤ 2*C)
    (hRead:C ≤ (2:ℝ)^(d-r)) (hCap:C ≤ (2:ℝ)^(d-2))
    (hPrecision:9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))) ≤ 1),
    let sel:(Fin d→ℝ)→Fin n→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    let pick:Fin q→Fin (d+1):=fun i=>(Fin.castLE hqd i).succ
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let F:(Fin d→ℝ)→ℝ:=fun x=>∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),
      (((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (sel x i)
    let Theta:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin q,
      max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i))) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i)))*
        ((R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i)))^(al i-1)+
          (-1:ℝ)^(al i+(eta i:ℕ))*(R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i)))^(al i-1))/2
    let End:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin (d-n),if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i))
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan n ell+2*(∑i:{i:Fin (d+1)//i≠0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val)+1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 20*d*4^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Statlib.Imported.Gd d ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,|T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)| ≤ (4:ℝ)^d) ∧
      ∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-F x*Theta x*End x| ≤
          ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))))) := by
    intro n d q r M hn hnd hqd hr hrd hM ell geo al hal hsum eta c A C hA hC hAC hc hSq hfirst Eroot nu hCapFine hCapCoarse hRead hCap hPrecision
    classical
    dsimp only
    let TI:Type:={i:Fin n//i≠⟨0,by omega⟩}
    let Eta:Type:=TI→Fin 2
    let Carry:Type:=(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)
    let W0:ℕ:=(2^n+3*n-2)+n+1+(d-n)
    let Q:ℕ:=W0+q
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let pick:Fin q→Fin (d+1):=fun i=>(Fin.castLE hqd i).succ
    let bc:Fin q→ℝ:=fun i=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo (pick i))^(3/2:ℝ)/2
    let sel:(Fin d→ℝ)→Fin n→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    obtain ⟨Y,P,N,D,hDin,hDout,eD,hDd,hDw,hDr,hPN,hY,hF,hRows⟩:=array_decoder_witness n d q hn hnd hqd ell geo c A C hA hC hc hSq hfirst Eroot
    have hct:Fintype.card TI=n-1:=by rw[Fintype.card_subtype_compl (fun i:Fin n=>i=⟨0,by omega⟩)];simp
    let et:Fin (n-1)≃TI:=Fintype.equivOfCardEq (by simpa only[Fintype.card_fin] using hct.symm)
    let xiT:(Fin (n-1)→Fin 2)→Eta:=fun xi i=>xi (et.symm i)
    let bf:Fin (n-1)→ℝ:=fun i=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (et i).val)^(3/2:ℝ)/2
    let ix:(Fin (n-1)→Fin 2)→Fin 2→Fin (D.dim (D.depth+1)):=fun xi b=>
      Fin.cast hDout.symm (eD.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (xiT xi,b))))))
    let iy:Fin (n-1)→Fin 2→Fin (D.dim (D.depth+1)):=fun i b=>
      Fin.cast hDout.symm (eD.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (et i,b)))))))
    let ir:Fin q→Fin (D.dim (D.depth+1)):=fun i=>Fin.cast hDout.symm (eD.symm (Sum.inr (Sum.inr i)))
    let ih:Fin q→Fin 2→Fin (D.dim (D.depth+1)):=fun i b=>
      if (b:ℕ)=0 then Fin.cast hDout.symm (eD.symm (Sum.inr (Sum.inl i)))
      else Fin.cast hDout.symm (eD.symm (Sum.inl (Sum.inr i)))
    let ie:Fin (d-n)→Fin (D.dim (D.depth+1)):=fun i=>
      Fin.cast hDout.symm (eD.symm (Sum.inl (Sum.inl (Sum.inr (Ec (Sum.inr (Eroot.symm (Sum.inr i))))))))
    have hbf:∀i,0 < bf i:=by intro i;dsimp only[bf];unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity
    have hbc:∀i,0 < bc i:=by intro i;dsimp only[bc];unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity
    have hXR:∀i b,∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,D.eval (fun t=>x (Fin.cast hDin t)) (ix i b)∈Set.Icc 0 A:=by
      intro i b x hx
      have hh:=hRows x hx
      dsimp only at hh
      dsimp only[ix]
      rw[hh.1]
      split_ifs
      · exact (hPN x hx (xiT i)).1
      · exact (hPN x hx (xiT i)).2
    have hYR:∀i b,∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,D.eval (fun t=>x (Fin.cast hDin t)) (iy i b)∈Set.Icc 0 (bf i):=by
      intro i b x hx
      have hh:=hRows x hx
      dsimp only at hh
      dsimp only[iy]
      rw[hh.2.1]
      exact hY x hx (et i) b
    have hRR:∀i,∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,D.eval (fun t=>x (Fin.cast hDin t)) (ir i)∈Set.Icc 0 (bc i):=by
      intro i x hx
      exact (hRows x hx).2.2.2 i |>.2.2.2.1
    have hHR:∀i b,∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,D.eval (fun t=>x (Fin.cast hDin t)) (ih i b)∈Set.Icc 0 (bc i):=by
      intro i b x hx
      have hh:=(hRows x hx).2.2.2 i
      dsimp only[ih]
      split_ifs
      · exact hh.2.2.1
      · exact hh.2.1
    have hER:∀i,∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,D.eval (fun t=>x (Fin.cast hDin t)) (ie i)∈Set.Icc (0:ℝ) 1:=by
      intro i x hx
      have hh:=hRows x hx
      dsimp only at hh
      dsimp only[ie]
      rw[hh.2.2.1]
      exact hx _
    have hNN:Q+2*q ≤ 2^d+7*d:=by have hh:=hDw (D.depth+1) le_rfl;simpa only[hDout] using hh
    obtain ⟨T,hin,hout,hTd,hTw,hTr,hTb,hTe⟩:=source_normalized_component_bounded d n q r (2^d+7*d) M (by omega) hnd hqd hr hrd hM al hal hsum eta
      D hDin hDw (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d) A C hA hC hAC bf bc hbf hbc (fun i=>hCapFine (et i).val) hCapCoarse
      ix iy ir ih ie nu hXR hYR hRR hHR hER (by omega) le_rfl hRead hCap ((Q+2*q:ℕ):ℝ) (by positivity) (by exact_mod_cast hNN) hDr hPrecision
    refine ⟨T,hin,hout,by omega,hTw,hTr,hTb,?_⟩
    intro x hx
    have hh:=hRows x hx
    dsimp only at hh
    have hXV:∀xi b,D.eval (fun t=>x (Fin.cast hDin t)) (ix xi b)=if (b:ℕ)=0 then P (sel x) (xiT xi) else N (sel x) (xiT xi):=by
      intro xi b;exact hh.1 (xiT xi) b
    have hYV:∀i b,D.eval (fun t=>x (Fin.cast hDin t)) (iy i b)=Y (et i).val b (sel x):=by intro i b;exact hh.2.1 (et i) b
    have hEV:∀i,D.eval (fun t=>x (Fin.cast hDin t)) (ie i)=x (Eroot.symm (Sum.inr i)):=by intro i;exact hh.2.2.1 _
    have hRV:∀i,D.eval (fun t=>x (Fin.cast hDin t)) (ir i)/bc i=
        max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i))) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i))):=by
      intro i;exact (hh.2.2.2 i).2.2.2.2.2.2
    have hH0:∀i,D.eval (fun t=>x (Fin.cast hDin t)) (ih i 0)/bc i=R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i)):=by
      intro i;dsimp only[ih];simp only[Fin.val_zero,ite_true];exact (hh.2.2.2 i).2.2.2.2.2.1
    have hH1:∀i,D.eval (fun t=>x (Fin.cast hDin t)) (ih i 1)/bc i=R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i)):=by
      intro i;dsimp only[ih];simp only[Fin.val_one,Nat.one_ne_zero,ite_false];exact (hh.2.2.2 i).2.2.2.2.1
    have hTensor:
        A*(∑xi:Fin (n-1)→Fin 2,(P (sel x) (xiT xi)/A-N (sel x) (xiT xi)/A)*
          ∏i:Fin (n-1),Y (et i).val (xi i) (sel x)/bf i)=
        ∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),(((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (sel x i):=by
      rw[parity_tail_reindex (Fin (n-1)) TI et (fun xi=>P (sel x) xi/A) (fun xi=>N (sel x) xi/A)
        (fun i b=>Y i.val b (sel x)/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2))]
      exact (hF x hx).symm
    have he:=hTe x hx
    simp only[hXV,hYV,hEV,hRV,hH0,hH1,Fin.val_zero,Fin.val_one,Nat.one_ne_zero,ite_true,ite_false] at he
    rw[hTensor] at he
    exact he
  exact array_component_network
  /- @proof-region region.native.ArrayNetwork.D end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.native_array_group_d

