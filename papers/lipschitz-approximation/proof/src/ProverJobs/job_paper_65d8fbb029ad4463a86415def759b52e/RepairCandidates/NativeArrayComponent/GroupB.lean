import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_3599193743_cde832a2_92aa4ca6
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeArrayComponent.GroupA
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle1
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle2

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
theorem native_array_group_b : ((∀ (n d q:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d)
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
          rm/bc i=max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 0 (x (Fin.castLE hqd i))) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)) 1 (x (Fin.castLE hqd i)))))) ∧
(∀ (A J:Type) [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    (q W Q B dg:ℕ) (hQ:Q ≤ B) (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (houtS:S.dim (S.depth+1)=W)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Ein:Fin W≃A⊕((Fin q×Fin 2)⊕J)) (Eout:Fin Q≃A⊕Fin q)
    (ell:Fin dg→ℕ) (pick:Fin q→Fin dg)
    (Omega:Set (Fin (S.dim 0)→ℝ)) (z:Fin q→(Fin (S.dim 0)→ℝ)→ℝ)
    (hz:∀i,∀x∈Omega,z i x∈Set.Icc (0:ℝ) 1)
    (hA:∀x∈Omega,∀a:A,0 ≤ S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a))))
    (hy:∀x∈Omega,∀i:Fin q,∀g:Fin 2,
      S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,g)))))=
        (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (pick i))^(1/2:ℝ)*∑a:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)),
          if (a:ℕ)%2=(g:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell (pick i) a (z i x) else 0),
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),
      if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let bc:Fin q→ℝ:=fun i=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (pick i))^(3/2:ℝ)/2
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=Q+2*q)
      (E:Fin (Q+2*q)≃(A⊕Fin q)⊕(Fin q⊕Fin q)),
      T.depth=S.depth+1 ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ max B (Q+2*q)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*Real.sqrt 2*((Q+2*q:ℕ):ℝ)^2 ∧
      (∀x∈Omega,∀a:A,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inl a))))=
        S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a)))) ∧
      (∀x∈Omega,∀i:Fin q,
        let r1:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inr i))))
        let r0:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inl i))))
        let rm:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inr i))))
        0 < bc i ∧ r1∈Set.Icc 0 (bc i) ∧ r0∈Set.Icc 0 (bc i) ∧ rm∈Set.Icc 0 (bc i) ∧
          r1/bc i=R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 1 (z i x) ∧
          r0/bc i=R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 0 (z i x) ∧
          rm/bc i=max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 0 (z i x)) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 1 (z i x)))) ∧
(∀ {I:Type} [Fintype I] (K:I→ℕ) (h:I→ℝ)
    (hh:∀i,0 < h i) (hKh:∀i,(K i:ℝ)*h i=1),
    (∏i:I,(Real.sqrt (1+h i))^(K i)) ≤ Real.exp ((Fintype.card I:ℝ)/2))) := by
  /- @proof-region region.native.ArrayNetwork.B begin -/
  have input_cross_statopia_math_node_3599193743_cde832a2 : (∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
      (hin : Theta.dim 0 = Theta1.dim 0)
      (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
      (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
      (∀ t : ℕ, t ≤ Theta2.depth →
        Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 →
        Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
          ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
      (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm i) =
          Theta2.eval (fun q : Fin (Theta2.dim 0) =>
            Theta1.eval x (Fin.cast h12.symm q)) i)) := by
    exact native_cross_bundle_1.2.2.2.2.2.2.2
  have coupled_common_witness : (∀ (n d:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (ell:Fin n→ℕ) (geo:Fin (d+1)→ℕ)
    (c:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C)
    (hc:∀a,|c a| ≤ A) (hSq:∀i:Fin n,A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^2*∏j:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell j)
    (hfirst:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell ⟨0,by omega⟩ ≤ 1/2) (Eroot:Fin d≃Fin n⊕Fin (d-n)),
    let TI:Type:={i:Fin n//i≠⟨0,by omega⟩}
    let Eta:Type:=TI→Fin 2
    let Carry:Type:=(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)
    let S:ℕ:=2^n+3*n-2
    let B:ℕ:=S+n+1
    let W0:ℕ:=B+(d-n)
    let W:ℕ:=W0+2*d
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let cv:(Fin d→ℝ)→Fin (d+1)→ℝ:=fun x i=>match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a
    let sel:(Fin d→ℝ)→Fin n→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    ∃(Y:Fin n→Fin 2→(Fin n→ℝ)→ℝ) (P N:(Fin n→ℝ)→Eta→ℝ)
      (T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠0})×Fin 2)⊕Fin (d+1))),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan n ell+2*∑i:{i:Fin (d+1)//i≠0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ W+3) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*
        ∏i:{i:Fin (d+1)//i≠0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀xi:Eta,P (sel x) xi∈Set.Icc 0 A ∧ N (sel x) xi∈Set.Icc 0 A) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀i:TI,∀g:Fin 2,Y i.val g (sel x)∈Set.Icc 0 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,
        (∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),(((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (sel x i))=
          A*∑xi:Eta,(P (sel x) xi/A-N (sel x) xi/A)*∏i:TI,Y i.val (xi i) (sel x)/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀j:Fin W,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
          match e j with
          | Sum.inl (Sum.inl (xi,b))=>if (b:ℕ)=0 then P (sel x) xi else N (sel x) xi
          | Sum.inl (Sum.inr (Sum.inl (i,g)))=>Y i.val g (sel x)
          | Sum.inl (Sum.inr (Sum.inr _))=>0
          | Sum.inr (Sum.inr i)=>cv x i
          | Sum.inr (Sum.inl (i,gam))=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val)^(1/2:ℝ)*∑b:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val),
            if (b:ℕ)%2=(gam:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent geo i.val b (cv x i.val) else 0)) := by
    exact native_array_group_a.2.2.2
  let pairSumMatrix {A I J:Type} [DecidableEq A] [DecidableEq I] :
    Matrix (A⊕I) (A⊕((I×Fin 2)⊕J)) ℝ  := fun r c=>
    match r,c with
    | Sum.inl a,Sum.inl b=>if b=a then 1 else 0
    | Sum.inr i,Sum.inr (Sum.inl (j,_))=>if j=i then 1 else 0
    | _,_=>0
  let nodalHat (t : ℝ) : ℝ  := max (1-|t|) 0
  let nodalParity (K : ℕ) (e : Fin 2) (x : ℝ) : ℝ  := ∑ j : Fin (K+1), if (j : ℕ)%2 = (e : ℕ) then nodalHat ((K:ℝ)*x-(j:ℝ)) else 0
  let geometryPairLayout (Carry Tail Coord I J:Type) (Etail:Tail≃I⊕J) :
    (Carry⊕((Tail×Fin 2)⊕Coord))≃(Carry⊕Coord)⊕((I×Fin 2)⊕(J×Fin 2)) := ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm).trans
      (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.prodCongr Etail (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)))
  let rootTailEquiv (d:ℕ) : {i:Fin (d+1)//i≠0}≃Fin d  := {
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
  }
  let rootActiveTailSplit (d q:ℕ) (hq:q ≤ d) :
    {i:Fin (d+1)//i≠0}≃Fin q⊕Fin (d-q) := (rootTailEquiv d).trans ((finCongr (by omega:d=q+(d-q))).trans finSumFinEquiv.symm)
  have pairSumMatrix_apply : (∀ {A I J:Type} [Fintype A] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq I]
    (x:A⊕((I×Fin 2)⊕J)→ℝ),
    (pairSumMatrix (A:=A) (I:=I) (J:=J)).mulVec x=
      Sum.elim (fun a=>x (Sum.inl a)) (fun i=>x (Sum.inr (Sum.inl (i,0)))+x (Sum.inr (Sum.inl (i,1))))) := by
    intro A I J _ _ _ _ _ x
    classical
    funext r
    unfold Matrix.mulVec dotProduct
    rw[Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
    cases r <;> simp[pairSumMatrix,Fin.sum_univ_two]
  have pairSumMatrix_norm : (∀ {A I J:Type} [Fintype A] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq I] [DecidableEq J],
    ‖(Matrix.toEuclideanLin (pairSumMatrix (A:=A) (I:=I) (J:=J))).toContinuousLinearMap‖ ≤ Real.sqrt 2) := by
    intro A I J _ _ _ _ _ _
    classical
    apply (Matrix.toEuclideanLin (pairSumMatrix (A:=A) (I:=I) (J:=J))).toContinuousLinearMap.opNorm_le_bound (Real.sqrt_nonneg 2)
    intro v
    change ‖(Matrix.toEuclideanLin (pairSumMatrix (A:=A) (I:=I) (J:=J))) v‖ ≤ Real.sqrt 2*‖v‖
    rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp only[Matrix.ofLp_toEuclideanLin_apply,Real.norm_eq_abs,sq_abs]
    rw[pairSumMatrix_apply]
    rw[Fintype.sum_sum_type]
    simp only[Sum.elim_inl,Sum.elim_inr]
    have hs : (∑i:I,(v.ofLp (Sum.inr (Sum.inl (i,0)))+v.ofLp (Sum.inr (Sum.inl (i,1))))^2) ≤
        2*∑i:I,((v.ofLp (Sum.inr (Sum.inl (i,0))))^2+(v.ofLp (Sum.inr (Sum.inl (i,1))))^2) := by
      rw[Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      nlinarith[sq_nonneg (v.ofLp (Sum.inr (Sum.inl (i,0)))-v.ofLp (Sum.inr (Sum.inl (i,1))))]
    have hC:0 ≤ ∑a:A,(v.ofLp (Sum.inl a))^2:=Finset.sum_nonneg (fun a _=>sq_nonneg _)
    have hJ:0 ≤ ∑j:J,(v.ofLp (Sum.inr (Sum.inr j)))^2:=Finset.sum_nonneg (fun j _=>sq_nonneg _)
    have htotal : (∑a:A,(v.ofLp (Sum.inl a))^2)+
        (∑i:I,(v.ofLp (Sum.inr (Sum.inl (i,0)))+v.ofLp (Sum.inr (Sum.inl (i,1))))^2) ≤
        2*(∑c:A⊕((I×Fin 2)⊕J),(v.ofLp c)^2) := by
      rw[Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp only[Fin.sum_univ_two]
      nlinarith[hs]
    calc
      _ ≤ Real.sqrt (2*(∑c:A⊕((I×Fin 2)⊕J),(v.ofLp c)^2)):=Real.sqrt_le_sqrt htotal
      _=Real.sqrt 2*Real.sqrt (∑c:A⊕((I×Fin 2)⊕J),(v.ofLp c)^2):=Real.sqrt_mul (by norm_num) _
  have pair_sum_network : (∀ (A I J:Type) [Fintype A] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq I] [DecidableEq J]
    (W Q B:ℕ) (hQ:Q ≤ B) (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (houtS:S.dim (S.depth+1)=W)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Ein:Fin W≃A⊕((I×Fin 2)⊕J)) (Eout:Fin Q≃A⊕I),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=Q),
      T.depth=S.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ B) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*Real.sqrt 2 ∧
      ∀(x:Fin (S.dim 0)→ℝ),∀q:Fin Q,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm q)=
          match Eout q with
          | Sum.inl a=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a)))
          | Sum.inr i=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,0)))))+
            S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,1)))))) := by
    intro A I J _ _ _ _ _ _ W Q B hQ S houtS hwS Ein Eout
    classical
    let Ei:(A⊕((I×Fin 2)⊕J))≃Fin (S.dim (S.depth+1)):=Ein.symm.trans (finCongr houtS.symm)
    let M:Matrix (Fin Q) (Fin (S.dim (S.depth+1))) ℝ:=
      fun r c=>pairSumMatrix (Eout r) (Ei.symm c)
    have hM:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M ≤ Real.sqrt 2:=by
      have he:=Statlib.Imported.native_cross_bundle_0.1 _ _ _ _ Eout.symm Ei (pairSumMatrix (A:=A) (I:=I) (J:=J))
      have hn:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (pairSumMatrix (A:=A) (I:=I) (J:=J)) ≤ Real.sqrt 2:=pairSumMatrix_norm
      exact (le_of_eq he).trans hn
    obtain ⟨T,hTd,hin,hmid,hout,hlast,hTe,hTr⟩:=Statlib.Imported.native_cross_bundle_2.2.2.2.2.2.2.1 S Q M 0
    have hSr:0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S:=by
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
    refine ⟨T,hin,hout,hTd,?_,hTr.trans (mul_le_mul_of_nonneg_left hM hSr),?_⟩
    · intro j hj
      by_cases hj0:j=0
      · subst j;rw[hin];exact hwS 0 (by omega)
      by_cases hjD:j=T.depth+1
      · rw[hjD,hout];exact hQ
      · rw[hmid j (by omega) (by omega)];exact hwS j (by omega)
    · intro x q
      rw[hTe]
      simp only[Pi.zero_apply,add_zero]
      have he:(∑c:Fin (S.dim (S.depth+1)),M q c*S.eval x c)=
          (pairSumMatrix (A:=A) (I:=I) (J:=J)).mulVec (fun t=>S.eval x (Ei t)) (Eout q):=by
        rw[←Ei.sum_comp]
        simp only[M,Equiv.symm_apply_apply]
        rfl
      rw[he,pairSumMatrix_apply]
      cases hq:Eout q <;> rfl
  have native_max_preprocessing : (∀ (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ),
    ∃ (T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth:T.depth=1) (hin:T.dim 0=W) (hout:T.dim (T.depth+1)=W+2*q)
      (E:Fin (W+2*q) ≃ Fin W⊕(Fin q⊕Fin q)),
      (∀j,j ≤ T.depth+1→T.dim j ≤ W+2*q) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ ((W+2*q:ℕ):ℝ)^2 ∧
      ∀(x:Fin W→ℝ),(∀j,0 ≤ x j)→∀i:Fin (W+2*q),
        T.eval (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)=
          match E i with
          | Sum.inl a=>x a
          | Sum.inr (Sum.inl a)=>B a-x (p a)
          | Sum.inr (Sum.inr a)=>max (B a-x (p a)) (x (p a))) := by
    have matrix_entries_unit_norm (m n:Type) [Fintype m] [Fintype n] [DecidableEq n] (M:Matrix m n ℝ)
        (hM:∀i j,|M i j| ≤ 1) :
        ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ max (Fintype.card m:ℝ) (Fintype.card n:ℝ) := by
      classical
      let C:ℝ:=max (Fintype.card m:ℝ) (Fintype.card n:ℝ)
      have hC:0 ≤ C:=le_trans (Nat.cast_nonneg (Fintype.card m)) (le_max_left _ _)
      apply (Matrix.toEuclideanLin M).toContinuousLinearMap.opNorm_le_bound hC
      intro v
      change ‖(Matrix.toEuclideanLin M) v‖ ≤ C*‖v‖
      rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      simp only[Matrix.ofLp_toEuclideanLin_apply,Real.norm_eq_abs,sq_abs]
      have hrow (i:m) : ∑j:n,(M i j)^2 ≤ (Fintype.card n:ℝ) := by
        calc
          _ ≤ ∑j:n,(1:ℝ):=Finset.sum_le_sum (fun j _=>by exact (sq_le_one_iff_abs_le_one (M i j)).mpr (hM i j))
          _=_:=by simp
      have hV:0 ≤ ∑j:n,(v.ofLp j)^2:=Finset.sum_nonneg (fun j _=>sq_nonneg _)
      have hstep:∀i:m,(∑j:n,M i j*v.ofLp j)^2 ≤ (Fintype.card n:ℝ)*∑j:n,(v.ofLp j)^2 := by
        intro i
        exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v.ofLp).trans
          (mul_le_mul_of_nonneg_right (hrow i) hV)
      have hmn:(Fintype.card m:ℝ)*(Fintype.card n:ℝ) ≤ C^2 := by
        have hm:(Fintype.card m:ℝ) ≤ C:=le_max_left _ _
        have hn:(Fintype.card n:ℝ) ≤ C:=le_max_right _ _
        exact (mul_le_mul hm hn (Nat.cast_nonneg _) hC).trans_eq (pow_two C).symm
      have hs : (∑i:m,(∑j:n,M i j*v.ofLp j)^2) ≤ C^2*(∑j:n,(v.ofLp j)^2) := by
        calc
          _ ≤ ∑i:m,(Fintype.card n:ℝ)*∑j:n,(v.ofLp j)^2:=Finset.sum_le_sum (fun i _=>hstep i)
          _=((Fintype.card m:ℝ)*(Fintype.card n:ℝ))*(∑j:n,(v.ofLp j)^2):=by simp;ring
          _ ≤ _:=mul_le_mul_of_nonneg_right hmn hV
      calc
        _ ≤ Real.sqrt (C^2*(∑j:n,(v.ofLp j)^2)):=Real.sqrt_le_sqrt hs
        _=C*Real.sqrt (∑j:n,(v.ofLp j)^2):=by rw[Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC]
    
    let maxPrepEquiv (W q:ℕ) :
        Fin (W+2*q) ≃ Fin W⊕(Fin q⊕Fin q) :=
      (finCongr (by omega:W+2*q=W+(q+q))).trans
        (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
    
    let maxPrepFirst (W q:ℕ) (p:Fin q→Fin W) :
        Matrix (Fin (W+2*q)) (Fin W) ℝ := fun i j=>
      match maxPrepEquiv W q i with
      | Sum.inl a=>if j=a then 1 else 0
      | Sum.inr (Sum.inl a)=>if j=p a then 1 else 0
      | Sum.inr (Sum.inr a)=>if j=p a then -1 else 0
    let maxPrepBiasFirst (W q:ℕ) (B:Fin q→ℝ) : Fin (W+2*q)→ℝ := fun i=>
      match maxPrepEquiv W q i with
      | Sum.inl _=>0
      | Sum.inr (Sum.inl a)=>-B a/2
      | Sum.inr (Sum.inr a)=>B a/2
    let maxPrepLast (W q:ℕ) (p:Fin q→Fin W) :
        Matrix (Fin (W+2*q)) (Fin (W+2*q)) ℝ := fun i j=>
      match maxPrepEquiv W q i with
      | Sum.inl a=>if maxPrepEquiv W q j=Sum.inl a then 1 else 0
      | Sum.inr (Sum.inl a)=>if maxPrepEquiv W q j=Sum.inl (p a) then -1 else 0
      | Sum.inr (Sum.inr a)=>
        if maxPrepEquiv W q j=Sum.inr (Sum.inl a) ∨ maxPrepEquiv W q j=Sum.inr (Sum.inr a) then 1 else 0
    let maxPrepBiasLast (W q:ℕ) (B:Fin q→ℝ) : Fin (W+2*q)→ℝ := fun i=>
      match maxPrepEquiv W q i with
      | Sum.inl _=>0
      | Sum.inr (Sum.inl a)=>B a
      | Sum.inr (Sum.inr a)=>B a/2
    let maxPrepNet (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ) : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := {
      depth:=1
      dim:=fun j=>match j with | 0=>W | _=>W+2*q
      weight:=fun j=>match j with | 0=>maxPrepFirst W q p | 1=>maxPrepLast W q p | _=>0
      bias:=fun j=>match j with | 0=>maxPrepBiasFirst W q B | 1=>maxPrepBiasLast W q B | _=>0 }
    
    have maxPrepFirst_apply (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ) (x:Fin W→ℝ) (i:Fin (W+2*q)) :
        (maxPrepFirst W q p).mulVec x i+maxPrepBiasFirst W q B i=
          match maxPrepEquiv W q i with
          | Sum.inl a=>x a
          | Sum.inr (Sum.inl a)=>x (p a)-B a/2
          | Sum.inr (Sum.inr a)=>B a/2-x (p a) := by
      classical
      unfold Matrix.mulVec dotProduct
      cases he:maxPrepEquiv W q i with
      | inl a=>simp[maxPrepFirst,maxPrepBiasFirst,he]
      | inr t=>cases t with
        | inl a=>simp[maxPrepFirst,maxPrepBiasFirst,he,sub_eq_add_neg] <;> ring
        | inr a=>simp[maxPrepFirst,maxPrepBiasFirst,he];ring
    
    have maxPrepLast_apply (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ)
        (v:Fin (W+2*q)→ℝ) (i:Fin (W+2*q)) :
        (maxPrepLast W q p).mulVec v i+maxPrepBiasLast W q B i=
          match maxPrepEquiv W q i with
          | Sum.inl a=>v ((maxPrepEquiv W q).symm (Sum.inl a))
          | Sum.inr (Sum.inl a)=>B a-v ((maxPrepEquiv W q).symm (Sum.inl (p a)))
          | Sum.inr (Sum.inr a)=>B a/2+
            v ((maxPrepEquiv W q).symm (Sum.inr (Sum.inl a)))+
            v ((maxPrepEquiv W q).symm (Sum.inr (Sum.inr a))) := by
      classical
      unfold Matrix.mulVec dotProduct
      have hsum : (∑j:Fin (W+2*q),maxPrepLast W q p i j*v j)=
          ∑j:Fin W⊕(Fin q⊕Fin q),maxPrepLast W q p i ((maxPrepEquiv W q).symm j)*v ((maxPrepEquiv W q).symm j) :=
        (Fintype.sum_equiv (maxPrepEquiv W q).symm _ _ (fun j=>rfl)).symm
      rw[hsum,Fintype.sum_sum_type,Fintype.sum_sum_type]
      cases he:maxPrepEquiv W q i with
      | inl a=>simp[maxPrepLast,maxPrepBiasLast,he]
      | inr t=>cases t with
        | inl a=>simp[maxPrepLast,maxPrepBiasLast,he];ring
        | inr a=>simp[maxPrepLast,maxPrepBiasLast,he];ring
    
    have maxPrep_eval (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ) (x:Fin W→ℝ)
        (hx:∀j,0 ≤ x j) (i:Fin (W+2*q)) :
        (maxPrepNet W q p B).eval x i=
          match maxPrepEquiv W q i with
          | Sum.inl a=>x a
          | Sum.inr (Sum.inl a)=>B a-x (p a)
          | Sum.inr (Sum.inr a)=>max (B a-x (p a)) (x (p a)) := by
      classical
      have habs (t b:ℝ) : b/2+max (t-b/2) 0+max (b/2-t) 0=max (b-t) t := by
        by_cases h:t ≤ b/2
        · rw[max_eq_right (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
          ring
        · rw[max_eq_left (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
          ring
      let v:Fin (W+2*q)→ℝ:=fun j=>max ((maxPrepFirst W q p).mulVec x j+maxPrepBiasFirst W q B j) 0
      have hev:(maxPrepNet W q p B).eval x i=(maxPrepLast W q p).mulVec v i+maxPrepBiasLast W q B i := by
        simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval,
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,maxPrepNet]
        rfl
      rw[hev,maxPrepLast_apply]
      have hv:∀j:Fin W⊕(Fin q⊕Fin q),v ((maxPrepEquiv W q).symm j)=
          match j with
          | Sum.inl a=>x a
          | Sum.inr (Sum.inl a)=>max (x (p a)-B a/2) 0
          | Sum.inr (Sum.inr a)=>max (B a/2-x (p a)) 0 := by
        intro j
        dsimp only[v]
        rw[maxPrepFirst_apply,Equiv.apply_symm_apply]
        cases j with
        | inl a=>exact max_eq_left (hx a)
        | inr t=>cases t <;> rfl
      cases he:maxPrepEquiv W q i with
      | inl a=>exact hv (Sum.inl a)
      | inr t=>cases t with
        | inl a=>simpa only[hv]
        | inr a=>simpa only[hv] using habs (x (p a)) (B a)
    
    have maxPrep_matrix_entries (W q:ℕ) (p:Fin q→Fin W) :
        (∀i j,|maxPrepFirst W q p i j| ≤ 1) ∧ (∀i j,|maxPrepLast W q p i j| ≤ 1) := by
      constructor
      · intro i j
        unfold maxPrepFirst
        split <;> split_ifs <;> norm_num
      · intro i j
        unfold maxPrepLast
        split <;> split_ifs <;> norm_num
    
    have submatrix_entries_unit_bound (m n:ℕ) (M:Matrix (Fin m) (Fin n) ℝ)
        (hM:∀i j,|M i j| ≤ 1) (I:Finset (Fin m)) (J:Finset (Fin n)) :
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J ≤ max (m:ℝ) (n:ℝ) := by
      classical
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · have h:=matrix_entries_unit_norm I J (M.submatrix (fun i:I=>(i:Fin m)) (fun j:J=>(j:Fin n))) (fun i j=>hM i j)
        apply h.trans
        apply max_le_max
        · exact_mod_cast (show Fintype.card I ≤ m from by simpa using I.card_le_univ)
        · exact_mod_cast (show Fintype.card J ≤ n from by simpa using J.card_le_univ)
      · exact le_trans (Nat.cast_nonneg m) (le_max_left _ _)
    
    have maxPrep_norm (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ) :
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (maxPrepNet W q p B) ≤ ((W+2*q:ℕ):ℝ)^2 := by
      classical
      let T:=maxPrepNet W q p B
      let N:ℝ:=(W+2*q:ℕ)
      have hN:0 ≤ N:=Nat.cast_nonneg _
      have hfirst:= (maxPrep_matrix_entries W q p).1
      have hlast:= (maxPrep_matrix_entries W q p).2
      have hfac : ∀j:ℕ,j ≤ 1→PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T j ≤ N := by
        intro j hj
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_le _ hN
        rintro t ⟨I,J,hI,hJ,rfl⟩
        rcases (by omega:j=0 ∨ j=1) with rfl|rfl
        · have h:=submatrix_entries_unit_bound (W+2*q) W (maxPrepFirst W q p) hfirst I J
          exact h.trans (max_le le_rfl (by dsimp[N];exact_mod_cast (show W ≤ W+2*q by omega)))
        · exact submatrix_entries_unit_bound (W+2*q) (W+2*q) (maxPrepLast W q p) hlast I J |>.trans_eq (max_self _)
      have hnonneg:0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T 1 := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro t ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl
      have heq:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T 0*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T 1 := by
        simp[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct,T,maxPrepNet,Finset.prod_range_succ]
      change PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ N^2
      rw[heq,pow_two]
      exact mul_le_mul (hfac 0 (by omega)) (hfac 1 le_rfl) hnonneg hN
    intro W q p B
    refine ⟨maxPrepNet W q p B,rfl,rfl,rfl,maxPrepEquiv W q,?_,maxPrep_norm W q p B,?_⟩
    · intro j hj
      cases j with
      | zero=>exact Nat.le_add_right _ _
      | succ j=>exact le_rfl
    · intro x hx i
      exact maxPrep_eval W q p B x hx i
  have max_decoder_network : (∀ (W q B:ℕ) (p:Fin q→Fin W) (a:Fin q→ℝ)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (houtS:S.dim (S.depth+1)=W) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=W+2*q)
      (E:Fin (W+2*q)≃Fin W⊕(Fin q⊕Fin q)),
      T.depth=S.depth+1 ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ max B (W+2*q)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*((W+2*q:ℕ):ℝ)^2 ∧
      ∀x:Fin (S.dim 0)→ℝ,
        (∀j:Fin W,0 ≤ S.eval x (Fin.cast houtS.symm j))→∀i:Fin (W+2*q),
          T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm i)=
            match E i with
            | Sum.inl j=>S.eval x (Fin.cast houtS.symm j)
            | Sum.inr (Sum.inl k)=>a k-S.eval x (Fin.cast houtS.symm (p k))
            | Sum.inr (Sum.inr k)=>max (a k-S.eval x (Fin.cast houtS.symm (p k))) (S.eval x (Fin.cast houtS.symm (p k)))) := by
    intro W q B p a S houtS hwS
    classical
    obtain ⟨R,hRd,hRin,hRout,E,hRw,hRr,hRe⟩:=native_max_preprocessing W q p a
    have hSR:S.dim (S.depth+1)=R.dim 0:=houtS.trans hRin.symm
    obtain ⟨T,hTd,hTin,hTmid,hTout,hTlo,hThi,hTw,hTr,hTe⟩:=
      input_cross_statopia_math_node_3599193743_cde832a2 S R hSR
    have hSr:0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S:=by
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
    refine ⟨T,hTin,hTout.trans hRout,E,by omega,?_,hTr.trans (mul_le_mul_of_nonneg_left hRr hSr),?_⟩
    · intro j hj
      apply (hTw j hj).trans
      exact max_le_max
        (Finset.sup_le (fun t ht=>hwS t (by have :=Finset.mem_range.mp ht;omega)))
        (Finset.sup_le (fun t ht=>hRw t (by have :=Finset.mem_range.mp ht;omega)))
    · intro x hx i
      have he:=hTe x (Fin.cast hRout.symm i)
      have hr:=hRe (fun t:Fin W=>S.eval x (Fin.cast houtS.symm t)) hx i
      have harg:(fun t:Fin (R.dim 0)=>S.eval x (Fin.cast hSR.symm t))=
          fun t:Fin (R.dim 0)=>S.eval x (Fin.cast houtS.symm (Fin.cast hRin t)):=by funext t;congr 1
      rw[harg] at he
      simpa only[Fin.cast_cast] using he.trans hr
  have geometric_decoder_state : (∀ (A J:Type) [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    (q W Q B:ℕ) (hQ:Q ≤ B) (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (houtS:S.dim (S.depth+1)=W)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Ein:Fin W≃A⊕((Fin q×Fin 2)⊕J)) (Eout:Fin Q≃A⊕Fin q)
    (bc:Fin q→ℝ),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=Q+2*q)
      (E:Fin (Q+2*q)≃(A⊕Fin q)⊕(Fin q⊕Fin q)),
      T.depth=S.depth+1 ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ max B (Q+2*q)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*Real.sqrt 2*((Q+2*q:ℕ):ℝ)^2 ∧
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
            | Sum.inr (Sum.inr i)=>max (bc i-sv i) (sv i)) := by
    intro A J _ _ _ _ q W Q B hQ S houtS hwS Ein Eout bc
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
  have safe_cross_tent_eq_vTentLvl : (∀ (d : ℕ) (ℓ : Fin d→ℕ) (k : Fin d)
    (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x=vTentLvl (ℓ k) (a:ℕ) x) := by
    intro d ℓ k a x
    have hpos : (0:ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity
    have htent : ∀ c : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), ∀ x : ℝ,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k c x = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) := by
      intro c x
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord]
      have hz : ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by ring
      have hp : ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by ring
      by_cases h1 : x ∈ Set.Icc (((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
      · rw [if_pos h1]
        obtain ⟨hx1, hx2⟩ := h1
        have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - x := by
          rw [abs_of_nonpos (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ≤ 0)]; ring
        rw [habs, max_eq_right (by linarith [hz] : (0:ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k - x))]
        linarith [hz]
      · by_cases h2 : x ∈ Set.Icc ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
        · rw [if_neg h1, if_pos h2]
          obtain ⟨hx1, hx2⟩ := h2
          have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := by
            rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))]
          rw [habs, max_eq_right (by linarith [hp] : (0:ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - (x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)))]
          linarith [hp]
        · rw [if_neg h1, if_neg h2]
          have h1' : x < ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            simpa only [Set.mem_Icc, not_and_or, not_le] using h1
          have h2' : x < ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ∨ ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            simpa only [Set.mem_Icc, not_and_or, not_le] using h2
          have hoff : x < ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            rcases h1' with hh | hh
            · exact Or.inl hh
            · rcases h2' with hh2 | hh2
              · exact absurd hh2 (by linarith)
              · exact Or.inr hh2
          have hle : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| ≤ 0 := by
            rcases hoff with hlt | hgt
            · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - x := by
                rw [abs_of_neg (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < 0)]; ring
              rw [habs]; linarith [hz]
            · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := by
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))]
              rw [habs]; linarith [hp]
          rw [max_eq_left hle]
    rw [htent a x,vTentLvl,vTent,zpow_neg,zpow_natCast]
    have hmesh : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k=((2:ℝ)^(ℓ k))⁻¹ := by simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,Nat.cast_pow,Nat.cast_ofNat]
    rw [hmesh]
    simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord,hmesh]
    exact max_comm _ _
  have nodalParity_on_cell : (∀ (K k : ℕ) (hk : k < K) (e : Fin 2)
    (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : (K:ℝ)*x = (k:ℝ)+t),
    nodalParity K e x = if k%2=(e:ℕ) then 1-t else t) := by
    intro K k hk e x t ht0 ht1 hx
    classical
    let a : Fin (K+1) := ⟨k,by omega⟩
    let b : Fin (K+1) := ⟨k+1,by omega⟩
    have hab : a ≠ b := by intro he; have := congrArg Fin.val he; dsimp [a,b] at this; omega
    have hpsi0 : nodalHat ((K:ℝ)*x-(a:ℝ)) = 1-t := by
      dsimp only [a]
      rw [hx]
      simp only [add_sub_cancel_left, nodalHat, abs_of_nonneg ht0]
      exact max_eq_left (by linarith)
    have hpsi1 : nodalHat ((K:ℝ)*x-(b:ℝ)) = t := by
      dsimp only [b]
      rw [hx]
      have he : (k:ℝ)+t-((k+1:ℕ):ℝ)=t-1 := by push_cast;ring
      rw [he]
      simp only [nodalHat, abs_of_nonpos (by linarith : t-1≤0)]
      rw [show 1 - -(t-1) = t by ring, max_eq_left ht0]
    have hoff : ∀ j : Fin (K+1), j ≠ a → j ≠ b → nodalHat ((K:ℝ)*x-(j:ℝ)) = 0 := by
      intro j hja hjb
      have h0 : (j:ℕ) ≠ k := by intro he; apply hja; exact Fin.ext he
      have h1 : (j:ℕ) ≠ k+1 := by intro he; apply hjb; exact Fin.ext he
      have hj : (j:ℕ) < k ∨ k+1 < (j:ℕ) := by omega
      rw [hx]
      have hg : 1 ≤ |(k:ℝ)+t-(j:ℝ)| := by
        rcases hj with hj|hj
        · have he : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hj
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have he : (k:ℝ)+2 ≤ (j:ℝ) := by exact_mod_cast hj
          rw [abs_of_nonpos (by linarith)]
          linarith
      exact max_eq_right (by linarith)
    let f : Fin (K+1) → ℝ := fun j => if (j:ℕ)%2=(e:ℕ) then nodalHat ((K:ℝ)*x-(j:ℝ)) else 0
    have hsum : (∑ j, f j) = f a + f b := by
      calc _ = ∑ j ∈ ({a,b} : Finset (Fin (K+1))), f j := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro j _ hj
              have hja : j ≠ a := by intro he; apply hj; simp [he]
              have hjb : j ≠ b := by intro he; apply hj; simp [he]
              simp only [f, hoff j hja hjb, ite_self]
        _ = _ := Finset.sum_pair hab
    change (∑ j, f j) = _
    rw [hsum]
    dsimp only [f]
    rw [hpsi0,hpsi1]
    change (if k%2=(e:ℕ) then 1-t else 0) + (if (k+1)%2=(e:ℕ) then t else 0) = _
    by_cases he : k%2=(e:ℕ)
    · have he1 : (k+1)%2 ≠ (e:ℕ) := by have := e.isLt; omega
      rw [if_pos he, if_neg he1, if_pos he, add_zero]
    · have he1 : (k+1)%2=(e:ℕ) := by have := e.isLt; omega
      rw [if_neg he, if_pos he1, if_neg he, zero_add]
  have endpoint_pairing : (∀ (m : ℕ) (hm : 1 ≤ m) (nu : Fin 2) (t : ℝ),
    (if (nu:ℕ)=0 then 1-t else t) * (t-(nu:ℝ))^m =
      (t*(1-t)/2) * ∑ eta : Fin 2, (-1:ℝ)^((eta:ℕ)*(nu:ℕ)) *
        (t^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(1-t)^(m-1))) := by
    intro m hm nu t
    have hm1 : m = (m-1)+1 := by omega
    have hpowt : t^m = t^(m-1)*t := by conv_lhs => rw [hm1,pow_add,pow_one]
    fin_cases nu <;> rw [Fin.sum_univ_two] <;> simp only [Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.mul_one,pow_zero,one_mul,Nat.add_zero,Nat.cast_zero,Nat.cast_one,ite_true,Nat.one_ne_zero,ite_false,sub_zero]
    · rw [pow_add, pow_one]
      rw [hpowt]
      ring
    · have hminus : (t-1)^m = (-1:ℝ)^m * (1-t)^m := by rw [show t-1 = (-1:ℝ)*(1-t) by ring, mul_pow]
      rw [hminus]
      rw [show m+1 = m+1 by rfl, pow_add, pow_one]
      have hpow : (1-t)^m = (1-t)^(m-1)*(1-t) := by conv_lhs => rw [hm1,pow_add,pow_one]
      rw [hpow]
      ring
  have nodal_parity_conversion : (∀ (K k : ℕ) (hk : k < K) (eta : Fin 2)
    (m : ℕ) (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : (K:ℝ)*x=(k:ℝ)+t),
    (t^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(1-t)^(m-1))/2 =
      (-1:ℝ)^((m+(eta:ℕ))*k) *
        ((nodalParity K 1 x)^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(nodalParity K 0 x)^(m-1))/2) := by
    intro K k hk eta m x t ht0 ht1 hx
    rw [nodalParity_on_cell K k hk 1 x t ht0 ht1 hx,
        nodalParity_on_cell K k hk 0 x t ht0 ht1 hx]
    have hpow : (-1:ℝ)^((m+(eta:ℕ))*k) = ((-1:ℝ)^k)^(m+(eta:ℕ)) := by rw [Nat.mul_comm,pow_mul]
    rw [hpow,neg_one_pow_eq_pow_mod_two (R:=ℝ) k]
    have hs : ((-1:ℝ)^(m+(eta:ℕ)))^2=1 := by
      rw [←pow_mul]
      rw [Nat.mul_comm, pow_mul]
      norm_num
    rcases Nat.mod_two_eq_zero_or_one k with he|he
    · simp only [he,Fin.val_zero,Fin.val_one,zero_ne_one,if_false,ite_true,pow_zero,one_pow,one_mul]
    · simp only [he,Fin.val_zero,Fin.val_one,one_ne_zero,if_false,ite_true,pow_one]
      linear_combination -(t^(m-1)/2)*hs
  have nodalParity_continuous : (∀ (K : ℕ) (e : Fin 2), Continuous (nodalParity K e)) := by
    intro K e
    unfold nodalParity
    apply continuous_finset_sum
    intro j _
    split_ifs
    · unfold nodalHat
      fun_prop
    · fun_prop
  have exists_closed_cell : (∀ (K : ℕ) (hK : 0 < K) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1),
    ∃ k : ℕ, k<K ∧ ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (K:ℝ)*x=(k:ℝ)+t) := by
    intro K hK x hx
    have hKR : (0:ℝ)<K := by exact_mod_cast hK
    by_cases hx1 : x=1
    · refine ⟨K-1,by omega,1,by norm_num,by norm_num,?_⟩
      have hsum : K-1+1=K := by omega
      have hc : ((K-1:ℕ):ℝ)+1=(K:ℝ) := by exact_mod_cast hsum
      rw [hx1,mul_one,hc]
    · have hxlt : x<1 := lt_of_le_of_ne hx.2 hx1
      let k : ℕ := ⌊(K:ℝ)*x⌋₊
      have hk : k<K := (Nat.floor_lt (mul_nonneg hKR.le hx.1)).mpr (by nlinarith)
      refine ⟨k,hk,(K:ℝ)*x-(k:ℝ),?_,?_,?_⟩
      · exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg hKR.le hx.1))
      · have hh := Nat.lt_floor_add_one ((K:ℝ)*x)
        dsimp only [k]
        linarith
      · ring
  have nodalParity_bounds : (∀ (K : ℕ) (hK : 0<K) (e : Fin 2) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1),
    0 ≤ nodalParity K e x ∧ nodalParity K e x ≤ 1) := by
    intro K hK e x hx
    obtain ⟨k,hk,t,ht0,ht1,he⟩ := exists_closed_cell K hK x hx
    rw [nodalParity_on_cell K k hk e x t ht0 ht1 he]
    split_ifs <;> constructor <;> linarith
  have nodalParity_odd_reindex : (∀ (N:ℕ) (x:ℝ),
    nodalParity (2*N) 1 x=∑a:Fin N,nodalHat ((2*(N:ℝ))*x-(2*(a:ℝ)+1))) := by
    intro N x
    classical
    unfold nodalParity
    rw[←Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun (a:Fin N) _=>(⟨2*(a:ℕ)+1,by omega⟩:Fin (2*N+1)))
    · intro a ha
      simp only[Finset.mem_filter,Finset.mem_univ,true_and]
      norm_num
    · intro a ha b hb hab
      apply Fin.ext
      have he:=congrArg Fin.val hab
      dsimp at he
      omega
    · intro j hj
      have ho : (j:ℕ)%2=1 := (Finset.mem_filter.mp hj).2
      have hjj:=j.isLt
      have hjN : (j:ℕ)/2 < N := by omega
      refine ⟨⟨(j:ℕ)/2,hjN⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext
      simp only[Fin.val_mk]
      omega
    · intro a ha
      congr 1
      push_cast
      all_goals ring
  have nodalHat_eq_coarse_tent : (∀ (N:ℕ) (hN:0 < N) (a:Fin N) (x:ℝ),
    nodalHat ((2*(N:ℝ))*x-(2*(a:ℝ)+1))=
      (2*(N:ℝ))*max (((N:ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)|) 0) := by
    intro N hN a x
    have hn:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
    have he : (2*(N:ℝ))*x-(2*(a:ℝ)+1)=
        (2*(N:ℝ))*(x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)) := by field_simp
    unfold nodalHat
    rw[he,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*(N:ℝ))]
    rw[mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2*(N:ℝ))]
    rw[mul_zero]
    congr 1
    field_simp
  have nodalParity_coarse_tent_sum : (∀ (N:ℕ) (hN:0 < N) (x:ℝ),
    nodalParity (2*N) 1 x=(2*(N:ℝ))*
      ∑a:Fin N,max (((N:ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)|) 0) := by
    intro N hN x
    rw[nodalParity_odd_reindex,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    exact nodalHat_eq_coarse_tent N hN a x
  have nodalParity_complement : (∀ (K:ℕ) (hK:0 < K) (x:ℝ) (hx:x∈Set.Icc (0:ℝ) 1),
    nodalParity K 0 x=1-nodalParity K 1 x) := by
    intro K hK x hx
    obtain ⟨k,hk,t,ht0,ht1,he⟩:=exists_closed_cell K hK x hx
    rw[nodalParity_on_cell K k hk 0 x t ht0 ht1 he,nodalParity_on_cell K k hk 1 x t ht0 ht1 he]
    by_cases h:k%2=0
    · have hn:k%2≠1:=by omega
      simp[Fin.val_zero,Fin.val_one,h,hn]
    · have hn:k%2=1:=by omega
      simp[Fin.val_zero,Fin.val_one,h,hn]
      all_goals ring
  have nodal_state_decoder : (∀ (N:ℕ) (hN:0 < N) (x:ℝ) (hx:x∈Set.Icc (0:ℝ) 1)
    (Y:Fin 2→ℝ)
    (hY:∀gam:Fin 2,Y gam=((N:ℝ)⁻¹)^(1/2:ℝ)*
      ∑a:Fin N,if (a:ℕ)%2=(gam:ℕ) then
        max (((N:ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)|) 0 else 0),
    let B:=((N:ℝ)⁻¹)^(1/2:ℝ)*((N:ℝ)⁻¹)/2
    let S:=Y 0+Y 1
    0 < B ∧ 0 ≤ S ∧ S ≤ B ∧
    nodalParity (2*N) 1 x=S/B ∧
    nodalParity (2*N) 0 x=(B-S)/B ∧
    max (nodalParity (2*N) 0 x) (nodalParity (2*N) 1 x)=max (B-S) S/B) := by
    intro N hN x hx Y hY
    classical
    intro B S
    have hn:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
    have hH:0 < (N:ℝ)⁻¹:=inv_pos.mpr hn
    have hw:0 < ((N:ℝ)⁻¹)^(1/2:ℝ):=Real.rpow_pos_of_pos hH _
    have hB:0 < B:=by dsimp[B];positivity
    have hsum : S=((N:ℝ)⁻¹)^(1/2:ℝ)*
        ∑a:Fin N,max (((N:ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)|) 0 := by
      dsimp only[S]
      rw[hY 0,hY 1,←mul_add,←Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      have hm:(a:ℕ)%2=0 ∨ (a:ℕ)%2=1:=by omega
      rcases hm with hm|hm <;> simp[hm]
    have hR1:nodalParity (2*N) 1 x=S/B := by
      rw[nodalParity_coarse_tent_sum N hN,hsum]
      dsimp only[B]
      field_simp
    have hb:=nodalParity_bounds (2*N) (by omega) 1 x hx
    have hS:0 ≤ S:=by
      have heq:S=(S/B)*B:=by field_simp
      rw[heq]
      exact mul_nonneg (hR1 ▸ hb.1) hB.le
    have hSB:S ≤ B:=(div_le_one hB).mp (hR1 ▸ hb.2)
    have hR0:nodalParity (2*N) 0 x=(B-S)/B := by
      rw[nodalParity_complement (2*N) (by omega) x hx,hR1]
      field_simp
    refine ⟨hB,hS,hSB,hR1,hR0,?_⟩
    rw[hR0,hR1,max_div_div_right hB.le _ _]
  have safe_cross_nodal_state_decoder_closed : (∀ (d:ℕ) (ell:Fin d→ℕ) (i:Fin d) (x:ℝ)
    (hx:x∈Set.Icc (0:ℝ) 1) (Y:Fin 2→ℝ)
    (hY:∀g:Fin 2,Y g=(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^(1/2:ℝ)*∑a:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i),
      if (a:ℕ)%2=(g:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i a x else 0),
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),
      if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let B:ℝ:=(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^(3/2:ℝ)/2
    let S:ℝ:=Y 0+Y 1
    0 < B ∧ S∈Set.Icc 0 B ∧
    R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i) 1 x=S/B ∧
    R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i) 0 x=(B-S)/B ∧
    max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i) 0 x) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i) 1 x)=max (B-S) S/B) := by
    intro d ell i x hx Y hY
    intro R B S
    have hh:0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i:=by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity
    have hN:0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i:=by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity
    have hB:B=((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^(1/2:ℝ))*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)/2:=by
      dsimp only[B]
      rw[show (3/2:ℝ)=(1/2:ℝ)+1 by norm_num,Real.rpow_add hh,Real.rpow_one]
    have hy:∀gam:Fin 2,Y gam=(((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i:ℕ):ℝ)⁻¹)^(1/2:ℝ)*
        ∑a:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i),if (a:ℕ)%2=(gam:ℕ) then
          max ((((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i:ℕ):ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*(((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i:ℕ):ℝ)⁻¹)|) 0 else 0:=by
      intro gam
      rw[hY gam]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs
      · rw[safe_cross_tent_eq_vTentLvl]
        unfold Statlib.Imported.vTentLvl Statlib.Imported.vTent
        rw[zpow_neg,zpow_natCast]
        simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,Nat.cast_pow,Nat.cast_ofNat]
      · rfl
    have hd:=nodal_state_decoder (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i) hN x hx Y hy
    dsimp only at hd
    have hB':B=(((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i:ℕ):ℝ)⁻¹)^(1/2:ℝ)*(((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i:ℕ):ℝ)⁻¹)/2:=by simpa only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh] using hB
    rw[←hB'] at hd
    change 0 < B ∧ 0 ≤ S ∧ S ≤ B ∧ _ at hd
    exact ⟨hd.1,⟨hd.2.1,hd.2.2.1⟩,hd.2.2.2⟩
  have nodal_decoder_network : (∀ (A J:Type) [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    (q W Q B dg:ℕ) (hQ:Q ≤ B) (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (houtS:S.dim (S.depth+1)=W)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Ein:Fin W≃A⊕((Fin q×Fin 2)⊕J)) (Eout:Fin Q≃A⊕Fin q)
    (ell:Fin dg→ℕ) (pick:Fin q→Fin dg)
    (Omega:Set (Fin (S.dim 0)→ℝ)) (z:Fin q→(Fin (S.dim 0)→ℝ)→ℝ)
    (hz:∀i,∀x∈Omega,z i x∈Set.Icc (0:ℝ) 1)
    (hA:∀x∈Omega,∀a:A,0 ≤ S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a))))
    (hy:∀x∈Omega,∀i:Fin q,∀g:Fin 2,
      S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,g)))))=
        (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (pick i))^(1/2:ℝ)*∑a:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)),
          if (a:ℕ)%2=(g:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell (pick i) a (z i x) else 0),
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),
      if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let bc:Fin q→ℝ:=fun i=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell (pick i))^(3/2:ℝ)/2
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=Q+2*q)
      (E:Fin (Q+2*q)≃(A⊕Fin q)⊕(Fin q⊕Fin q)),
      T.depth=S.depth+1 ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ max B (Q+2*q)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*Real.sqrt 2*((Q+2*q:ℕ):ℝ)^2 ∧
      (∀x∈Omega,∀a:A,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inl a))))=
        S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a)))) ∧
      (∀x∈Omega,∀i:Fin q,
        let r1:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inr i))))
        let r0:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inl i))))
        let rm:ℝ:=T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inr i))))
        0 < bc i ∧ r1∈Set.Icc 0 (bc i) ∧ r0∈Set.Icc 0 (bc i) ∧ rm∈Set.Icc 0 (bc i) ∧
          r1/bc i=R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 1 (z i x) ∧
          r0/bc i=R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 0 (z i x) ∧
          rm/bc i=max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 0 (z i x)) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 1 (z i x)))) := by
    intro A J _ _ _ _ q W Q B dg hQ S houtS hwS Ein Eout ell pick Omega z hz hA hy
    classical
    intro R bc
    let vals:(Fin (S.dim 0)→ℝ)→Fin q→Fin 2→ℝ:=fun x i g=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,g)))))
    have hinfo:∀x∈Omega,∀i:Fin q,
        0 < bc i ∧ (vals x i 0+vals x i 1)∈Set.Icc 0 (bc i) ∧
        R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 1 (z i x)=(vals x i 0+vals x i 1)/bc i ∧
        R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 0 (z i x)=(bc i-(vals x i 0+vals x i 1))/bc i ∧
        max (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 0 (z i x)) (R (2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell (pick i)) 1 (z i x))=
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
  have geometryPairLayout_carry : (∀ (Carry Tail Coord I J:Type) (Etail:Tail≃I⊕J) (c:Carry),
    (geometryPairLayout Carry Tail Coord I J Etail).symm (Sum.inl (Sum.inl c))=Sum.inl c) := by
    intro Carry Tail Coord I J Etail c
    exact rfl
  have geometryPairLayout_coord : (∀ (Carry Tail Coord I J:Type) (Etail:Tail≃I⊕J) (c:Coord),
    (geometryPairLayout Carry Tail Coord I J Etail).symm (Sum.inl (Sum.inr c))=Sum.inr (Sum.inr c)) := by
    intro Carry Tail Coord I J Etail c
    exact rfl
  have geometryPairLayout_pair : (∀ (Carry Tail Coord I J:Type) (Etail:Tail≃I⊕J) (i:I) (g:Fin 2),
    (geometryPairLayout Carry Tail Coord I J Etail).symm (Sum.inr (Sum.inl (i,g)))=
      Sum.inr (Sum.inl (Etail.symm (Sum.inl i),g))) := by
    intro Carry Tail Coord I J Etail i g
    exact rfl
  have concrete_decoder_width_budget : (∀ (n q d S B W0 Wgeo Q:ℕ) (hd:2 ≤ d) (hn:2 ≤ n) (hnd:n ≤ d) (hq:q ≤ d)
    (hS:S=2^n+3*n-2) (hB:B=S+n+1) (hW0:W0=B+(d-n)) (hWgeo:Wgeo=W0+2*d) (hQ:Q=W0+q),
    max (Wgeo+3) (Q+2*q) ≤ 2^d+7*d) := by
    intro n q d S B W0 Wgeo Q hd hn hnd hq hS hB hW0 hWgeo hQ
    have hp:2^n ≤ 2^d:=Nat.pow_le_pow_right (by omega) hnd
    have hmul:2 ≤ 3*n:=(by norm_num:2 ≤ 3*2).trans (Nat.mul_le_mul_left 3 hn)
    have ht:2 ≤ 2^n+3*n:=hmul.trans (Nat.le_add_left _ _)
    have hs:S+2=2^n+3*n:=by rw[hS,Nat.sub_add_cancel ht]
    have hw:W0+1=2^n+3*n+d:=by omega
    have hgeo:Wgeo+1=2^n+3*n+3*d:=by omega
    have hqq:Q+1=2^n+3*n+d+q:=by omega
    apply max_le <;> omega
  have rootActiveTailSplit_selected : (∀ (d q:ℕ) (hq:q ≤ d) (i:Fin q),
    (rootActiveTailSplit d q hq).symm (Sum.inl i)=⟨(Fin.castLE hq i).succ,by simp⟩) := by
    intro d q hq i
    apply Subtype.ext
    apply Fin.ext
    simp only[rootActiveTailSplit,Equiv.symm_trans_apply,Equiv.symm_symm,finSumFinEquiv_apply_left]
    rfl
  have dummy_root_coord : (∀ (d:ℕ) (i:Fin d),
    ((finSumFinEquiv.trans (finCongr (by omega:1+d=d+1))): (Fin 1⊕Fin d)≃Fin (d+1)).symm i.succ=Sum.inr i) := by
    intro d i
    apply (finSumFinEquiv.trans (finCongr (by omega:1+d=d+1))).injective
    simp only[Equiv.apply_symm_apply,Equiv.trans_apply,finSumFinEquiv_apply_right,finCongr_apply]
    apply Fin.ext
    simp only[Fin.val_succ,Fin.val_cast,Fin.val_natAdd]
    omega
  have geometric_scan_product_bound : (∀ {I:Type} [Fintype I] (K:I→ℕ) (h:I→ℝ)
    (hh:∀i,0 < h i) (hKh:∀i,(K i:ℝ)*h i=1),
    (∏i:I,(Real.sqrt (1+h i))^(K i)) ≤ Real.exp ((Fintype.card I:ℝ)/2)) := by
    intro I _ K h hh hKh
    classical
    have hi:∀i,(Real.sqrt (1+h i))^(K i) ≤ Real.exp (1/2) := by
      intro i
      have hs:Real.sqrt (1+h i) ≤ Real.exp (h i/2) := by
        have hle:1+h i ≤ Real.exp (h i):=by linarith[Real.add_one_le_exp (h i)]
        exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.exp_half (h i)).symm)
      calc
        _ ≤ (Real.exp (h i/2))^(K i):=pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _
        _=Real.exp ((K i:ℝ)*(h i/2)):=by rw[Real.exp_nat_mul]
        _=Real.exp (1/2):=by congr 1;nlinarith[hKh i]
    calc
      _ ≤ ∏i:I,Real.exp (1/2):=Finset.prod_le_prod (fun i _=>by positivity) (fun i _=>hi i)
      _=Real.exp ((Fintype.card I:ℝ)/2):=by
        rw[Finset.prod_const,Finset.card_univ,←Real.exp_nat_mul]
        congr 1
        ring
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
    intro n d q hn hnd hqd ell geo c A C hA hC hc hSq hfirst Eroot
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
    let Omega:Set (Fin (G.dim 0)→ℝ):={x|ro x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d}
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
          (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo (pick i))^(1/2:ℝ)*∑a:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo (pick i)),if (a:ℕ)%2=(gam:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent geo (pick i) a (z i x) else 0:=by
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
    have hprod:∏i:Tail,(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val) ≤ Real.exp ((d:ℝ)/2):=by
      have ht:=geometric_scan_product_bound (fun i:Tail=>PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val) (fun i:Tail=>PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val)
        (fun i=>by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity) (fun i=>by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh;exact mul_inv_cancel₀ (by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity))
      simpa only[hTail] using ht
    have hGr':PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2):=
      hGr.trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
    have hwFinal:max (Wg+3) (Q+2*q) ≤ 2^d+7*d:=concrete_decoder_width_budget n q d S B W0 Wg Q (by omega) hn hnd hqd rfl rfl rfl rfl rfl
    refine ⟨Y,P,N,T,hin.trans hGin,hout,e,by omega,fun j hj=>(hTw j hj).trans hwFinal,
      hTr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGr' (Real.sqrt_nonneg _)) (sq_nonneg _)),hPbound,hYbound,hTerm,?_⟩
    intro x hx
    let xg:Fin (G.dim 0)→ℝ:=fun t=>x (Fin.cast hGin t)
    have hxg:xg∈Omega:=by change ro xg∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d;simpa only[hpoint] using hx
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
  exact ⟨array_decoder_witness,nodal_decoder_network,geometric_scan_product_bound⟩
  /- @proof-region region.native.ArrayNetwork.B end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.native_array_group_b

