import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.CoupledScannerWitness
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.CommonScannerGeometry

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

theorem coupled_common_witness (n d:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (ell:Fin n→ℕ) (geo:Fin (d+1)→ℕ)
    (c:((i:Fin n)→Fin (levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C)
    (hc:∀a,|c a| ≤ A) (hSq:∀i:Fin n,A^2 ≤ C^2*(mesh ell i)^2*∏j:Fin n,mesh ell j)
    (hfirst:mesh ell ⟨0,by omega⟩ ≤ 1/2) (Eroot:Fin d≃Fin n⊕Fin (d-n)) :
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
      (T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠0})×Fin 2)⊕Fin (d+1))),
      T.depth=Dscan n ell+2*∑i:{i:Fin (d+1)//i≠0},levK geo i.val ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ W+3) ∧
      crossRho T ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*
        ∏i:{i:Fin (d+1)//i≠0},(Real.sqrt (1+mesh geo i.val))^(levK geo i.val) ∧
      (∀x∈crossCube d,∀xi:Eta,P (sel x) xi∈Set.Icc 0 A ∧ N (sel x) xi∈Set.Icc 0 A) ∧
      (∀x∈crossCube d,∀i:TI,∀g:Fin 2,Y i.val g (sel x)∈Set.Icc 0 ((mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈crossCube d,
        (∑a:((i:Fin n)→Fin (levK ell i)),(((2:ℝ)^n/∏i:Fin n,mesh ell i)*c a)*∏i:Fin n,tent ell i (a i) (sel x i))=
          A*∑xi:Eta,(P (sel x) xi/A-N (sel x) xi/A)*∏i:TI,Y i.val (xi i) (sel x)/((mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈crossCube d,∀j:Fin W,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
          match e j with
          | Sum.inl (Sum.inl (xi,b))=>if (b:ℕ)=0 then P (sel x) xi else N (sel x) xi
          | Sum.inl (Sum.inr (Sum.inl (i,g)))=>Y i.val g (sel x)
          | Sum.inl (Sum.inr (Sum.inr _))=>0
          | Sum.inr (Sum.inr i)=>cv x i
          | Sum.inr (Sum.inl (i,gam))=>(mesh geo i.val)^(1/2:ℝ)*∑b:Fin (levK geo i.val),
            if (b:ℕ)%2=(gam:ℕ) then tent geo i.val b (cv x i.val) else 0) := by
  classical
  dsimp only
  obtain ⟨Y,P,N,T0,h0in,h0out,E0,h0d,h0w,h0r,hPN,hY,hCoord,hPNbound,hYbound,hCaps,hTerm⟩:=
    coupled_scanner_witness n hn ell c A C hA hC hc hSq hfirst
  let S:ℕ:=2^n+3*n-2
  let B:ℕ:=S+n+1
  let W0:ℕ:=B+(d-n)
  let W:ℕ:=W0+2*d
  have h2:2 ≤ 2^n+3*n:=(by norm_num:2 ≤ 3*2).trans ((Nat.mul_le_mul_left 3 hn).trans (Nat.le_add_left _ _))
  have hS:S+2=2^n+3*n:=by dsimp[S];rw[Nat.sub_add_cancel h2]
  have hB0:2^n+4*n-1 ≤ B:=by dsimp only[B];omega
  have hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B:=fun j hj=>(h0w j hj).trans hB0
  have hpos:∀(u:Fin n→ℝ),(∀i,u i∈Set.Icc (0:ℝ) 1)→∀a:Fin S,
      0 ≤ T0.eval (fun t=>u (Fin.cast h0in t)) (Fin.cast h0out.symm a):=by
    intro u hu a
    have hu':u∈crossCube n:=hu
    cases he:E0 a with
    | inl p=>
      have ha:a=E0.symm (Sum.inl p):=by simpa only[Equiv.symm_apply_apply] using congrArg E0.symm he
      rw[ha,hPN u hu']
      split_ifs
      · exact (hPNbound u hu' p.1).1.1
      · exact (hPNbound u hu' p.1).2.1
    | inr t=>
      cases t with
      | inl ig=>
        have ha:a=E0.symm (Sum.inr (Sum.inl ig)):=by simpa only[Equiv.symm_apply_apply] using congrArg E0.symm he
        rw[ha,hY u hu']
        exact (hYbound u hu' ig.1 ig.2).1
      | inr i=>
        have ha:a=E0.symm (Sum.inr (Sum.inr i)):=by simpa only[Equiv.symm_apply_apply] using congrArg E0.symm he
        rw[ha,hCoord u hu']
        exact (hu i).1
  obtain ⟨T,hin,hout,e,hTd,hTw,hTr,hTe⟩:=common_scanner_geometry _ _ n d S B W0 W (W+3) (by omega) hnd rfl rfl rfl (by dsimp[W,W0,B,S];omega) (by omega)
    geo T0 h0in h0out hw0 E0 Eroot hpos (fun u hu i=>hCoord u hu i)
  have hEn:0 ≤ ((n:ℝ)-1)/2+((n:ℝ)+1)*C^2:=by
    have hnR:(2:ℝ) ≤ n:=by exact_mod_cast hn
    have hcNN:0 ≤ ((n:ℝ)+1)*C^2:=by positivity
    linarith
  have hMr:max 1 (crossRho T0) ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2):=
    max_le (Real.one_le_exp hEn) h0r
  have hProd:0 ≤ ∏i:{i:Fin (d+1)//i≠0},(Real.sqrt (1+mesh geo i.val))^(levK geo i.val):=by positivity
  refine ⟨Y,P,N,T,hin,hout,e,?_,hTw,hTr.trans (mul_le_mul_of_nonneg_right hMr hProd),?_,?_,?_,?_⟩
  · simpa only[h0d] using hTd
  · intro x hx xi;exact hPNbound _ (fun i=>hx _) xi
  · intro x hx i gam;exact hYbound _ (fun i=>hx _) i gam
  · intro x hx;exact hTerm _ (fun i=>hx _)
  · intro x hx j
    have he:=hTe x hx j
    cases hj:e j with
    | inl c=>
      cases c with
      | inl p=>
        have hT:=hPN (fun i=>x (Eroot.symm (Sum.inl i))) (fun i=>hx _) p.1 p.2
        simp only[hj] at he
        exact he.trans hT
      | inr y=>
        cases y with
        | inl ig=>
          have hT:=hY (fun i=>x (Eroot.symm (Sum.inl i))) (fun i=>hx _) ig.1 ig.2
          simp only[hj] at he
          exact he.trans hT
        | inr _=>simpa only[hj] using he
    | inr a=>cases a <;> simpa only[hj] using he
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.coupled_common_witness

