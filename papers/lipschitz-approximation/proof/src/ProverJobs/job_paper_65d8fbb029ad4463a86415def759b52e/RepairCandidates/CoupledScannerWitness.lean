import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.GeometryFunctionsExist
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.SharpCoupledScanner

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

theorem coupled_scanner_witness (n:ℕ) (hn:2 ≤ n) (ell:Fin n→ℕ)
    (c:((i:Fin n)→Fin (levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C)
    (hc:∀a,|c a| ≤ A)
    (hSq:∀i:Fin n,A^2 ≤ C^2*(mesh ell i)^2*∏j:Fin n,mesh ell j)
    (hfirst:mesh ell ⟨0,by omega⟩ ≤ 1/2) :
    let i0:Fin n:=⟨0,by omega⟩
    let TI:Type:={i:Fin n//i≠i0}
    let Eta:Type:=TI→Fin 2
    let Bf:Fin n→ℝ:=fun i=>(mesh ell i)^(3/2:ℝ)/2
    let F:(Fin n→ℝ)→ℝ:=fun x=>∑a:((i:Fin n)→Fin (levK ell i)),
      (((2:ℝ)^n/∏i:Fin n,mesh ell i)*c a)*∏i:Fin n,tent ell i (a i) (x i)
    ∃(Y:Fin n→Fin 2→(Fin n→ℝ)→ℝ) (P N:(Fin n→ℝ)→Eta→ℝ)
      (T:CrossNet) (hin:T.dim 0=n) (hout:T.dim (T.depth+1)=2^n+3*n-2)
      (e:Fin (2^n+3*n-2)≃(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)),
      T.depth=Dscan n ell ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 2^n+4*n-1) ∧
      crossRho T ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2) ∧
      (∀x∈crossCube n,∀xi:Eta,∀b:Fin 2,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm (Sum.inl (xi,b))))=
          if (b:ℕ)=0 then P x xi else N x xi) ∧
      (∀x∈crossCube n,∀i:TI,∀gam:Fin 2,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (i,gam)))))=Y i.val gam x) ∧
      (∀x∈crossCube n,∀i:Fin n,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr i))))=x i) ∧
      (∀x∈crossCube n,∀xi:Eta, P x xi∈Set.Icc 0 A ∧ N x xi∈Set.Icc 0 A) ∧
      (∀x∈crossCube n,∀i:TI,∀gam:Fin 2,Y i.val gam x∈Set.Icc 0 (Bf i.val)) ∧
      (∀i:TI,A/Bf i.val ≤ 2*C) ∧
      (∀x∈crossCube n,F x=A*∑xi:Eta,(P x xi/A-N x xi/A)*∏i:TI,Y i.val (xi i) x/Bf i.val) := by
  classical
  dsimp only
  obtain ⟨Y,hy1,hy2,hy3⟩:=Statlib.Imported.source_geometry_functions_exist n hn ell
  obtain ⟨P,N,T,hTd,hin,hout,e,hTw,hTr,hPN,hY,hcoord,hPbound,hCap,hMatrices,hTerminal⟩:=
    Statlib.Imported.source_sharp_coupled_scanner n hn ell c A C hC hc hSq hfirst Y hy1 hy2 hy3 hA
  refine ⟨Y,P,N,T,hin,hout,e,hTd,hTw,hTr,hPN,hY,hcoord,?_,?_,hCap,?_⟩
  · intro x hx xi
    have hp:=hPbound x hx xi
    exact ⟨⟨hp.1,hp.2.1⟩,⟨hp.2.2.1,hp.2.2.2⟩⟩
  · intro x hx i gam
    have hneq:(i.val:ℕ)≠0:=by
      intro hi
      apply i.property
      exact Fin.ext hi
    have htail:i.val∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail n:=by
      simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail,Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    exact hy1 i.val htail gam x hx
  · intro x hx
    simpa only[sub_mul] using hTerminal x hx
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.coupled_scanner_witness

