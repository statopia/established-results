import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.StateProductCertificateFin
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.StateFactorNetwork

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
local notation "md" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md
local notation "Dd" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd
set_option maxHeartbeats 1000000

theorem state_product_readout
    (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:CrossNet) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:0 ≤ C)
    (Atom:Type) (atom:Atom→(Fin d→ℝ)→ℝ)
    (hRep:∀a:Atom,∃(col:Fin (S.dim (S.depth+1))) (a0 b:ℝ),
      |a0| ≤ 2*C/A ∧ ∀x∈Omega,atom a x=a0*S.eval (fun t=>x (Fin.cast hinS t)) col+b)
    (hRange:∀a:Atom,∀x∈Omega,atom a x∈Set.Icc (0:ℝ) 1)
    (X:(Fin (n-1)→Fin 2)→Fin 2→(Fin d→ℝ)→ℝ)
    (Y:Fin (n-1)→Fin 2→(Fin d→ℝ)→ℝ)
    (R:Fin q→(Fin d→ℝ)→ℝ) (H:Fin q→Fin 2→(Fin d→ℝ)→ℝ)
    (E:Fin (d-n)→(Fin d→ℝ)→ℝ)
    (hX:∀i b,∃a,X i b=atom a) (hY:∀i b,∃a,Y i b=atom a)
    (hR:∀i,∃a,R i=atom a) (hH:∀i b,∃a,H i b=atom a) (hE:∀i,∃a,E i=atom a) :
    ∃(T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+md (d+r)*Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ max B (2^(n+q)*(10*(d+r)))) ∧
      crossRho T ≤ crossRho S*
        (Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
        (6*Real.sqrt (2*Real.exp 1))^(md (d+r))*
        (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
  classical
  let PropAtom:((Fin d→ℝ)→ℝ)→Prop:=fun f=>∃a:Atom,f=atom a
  obtain ⟨Sig,inst,hcard,hcardle,eps,F,hFl,hFk,hFP,hEq,heps,hsumeps⟩:=
    state_product_certificate_strong d n q r hn hnd hqd hrd al hal hsum eta A hA.le X Y R H E
      PropAtom hX hY hR hH hE
  letI:Fintype Sig:=inst
  let Fs:Sig→Fin (d+r)→(Fin d→ℝ)→ℝ:=fun i t=>(F i).get (Fin.cast (hFl i).symm t)
  have hget:∀i t,PropAtom (Fs i t):=by intro i t;exact hFP i _ (List.get_mem _ _)
  have hrep:∀i t,∃(col:Fin (S.dim (S.depth+1))) (a0 b:ℝ),
      |a0| ≤ 2*C/A ∧ ∀x∈Omega,Fs i t x=a0*S.eval (fun t=>x (Fin.cast hinS t)) col+b:=by
    intro i t
    obtain ⟨a,ha⟩:=hget i t
    rw[ha]
    exact hRep a
  have hrange:∀i t,∀x∈Omega,Fs i t x∈Set.Icc (0:ℝ) 1:=by
    intro i t x hx
    obtain ⟨a,ha⟩:=hget i t
    rw[ha]
    exact hRange a x hx
  have hsig:1 ≤ Fintype.card Sig:=by rw[hcard];exact Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=state_factor_network d (d+r) q B M (by omega) hM Sig hsig S hinS hwS Omega A C hA hC
    Fs eps (fun i=>(heps i).le) hrep hrange
  have hprod:∀i x,((F i).map (fun f=>f x)).prod=∏t:Fin (d+r),Fs i t x:=by
    intro i x
    calc
      _ = (List.ofFn (fun t:Fin (F i).length=>(F i).get t x)).prod:=by
        congr 1
        calc (F i).map (fun f=>f x) = (List.ofFn (List.get (F i))).map (fun f=>f x):=
              congrArg (List.map (fun f=>f x)) (List.ofFn_get (F i)).symm
          _ = _:=by rw[List.map_ofFn];rfl
      _ = ∏t:Fin (F i).length,(F i).get t x:=List.prod_ofFn
      _ = _:=((finCongr (hFl i).symm).prod_comp (fun t:Fin (F i).length=>(F i).get t x)).symm
  have htarget:∀x,
      A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
        (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
        (∏j,E j x)=∑i:Sig,eps i*∏t:Fin (d+r),Fs i t x:=by
    intro x
    rw[hEq x]
    simp only[hprod]
  have hmass:(Fintype.card Sig:ℝ)*(A*(1/2:ℝ)^q)=(2:ℝ)^n*A:=by
    rw[←hsumeps]
    simp only[heps,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine ⟨T,hin,hout,hTd,by simpa only[hcard] using hTw,by simpa only[hcard] using hTr,?_⟩
  intro x hx
  rw[htarget]
  simpa only[hmass] using hTe x hx
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.state_product_readout

