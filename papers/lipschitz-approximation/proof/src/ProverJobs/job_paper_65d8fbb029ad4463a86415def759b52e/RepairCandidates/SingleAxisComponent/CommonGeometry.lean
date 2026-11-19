import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SingleAxisComponent.PhysicalScan
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.CommonScannerGeometry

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

theorem single_axis_common_geometry (d J:ℕ) (hd:2≤d) (geo:Fin (d+1)→ℕ)
    (c:ℕ→ℝ) (A C:ℝ) (hA:0<A) (hC:1≤C)
    (hc:∀k∈Finset.range (Kj J),|c k|≤A) (hSq:A^2≤C^2*(hj J)^3)
    (Eroot:Fin d≃Fin 1⊕Fin (d-1)) :
    let Carry:=Fin 2⊕(Fin 5⊕Fin 1)
    let W0:=d+9
    let W:=W0+2*d
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let cv:(Fin d→ℝ)→Fin (d+1)→ℝ:=fun x i=>match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a
    let sel:(Fin d→ℝ)→ℝ:=fun x=>x (Eroot.symm (Sum.inl 0))
    ∃(P N:ℝ→ℝ) (T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠0})×Fin 2)⊕Fin (d+1))),
      T.depth=2*Kj J+2*(∑i:{i:Fin (d+1)//i≠0},levK geo i.val) ∧
      (∀j,j≤T.depth+1→T.dim j≤W+3) ∧
      crossRho T≤Real.exp (2*C^2)*∏i:{i:Fin (d+1)//i≠0},(Real.sqrt (1+mesh geo i.val))^(levK geo i.val) ∧
      (∀x∈crossCube d,P (sel x)∈Set.Icc 0 A ∧ N (sel x)∈Set.Icc 0 A) ∧
      (∀x∈crossCube d,P (sel x)-N (sel x)=(2/hj J)*(∑k∈Finset.range (Kj J),c k*vTent (hj J) k (sel x))) ∧
      (∀x∈crossCube d,∀j:Fin W,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
          match e j with
          | Sum.inl (Sum.inl b)=>if (b:ℕ)=0 then P (sel x) else N (sel x)
          | Sum.inl (Sum.inr _)=>0
          | Sum.inr (Sum.inr i)=>cv x i
          | Sum.inr (Sum.inl (i,gam))=>(mesh geo i.val)^(1/2:ℝ)*∑b:Fin (levK geo i.val),
            if (b:ℕ)%2=(gam:ℕ) then tent geo i.val b (cv x i.val) else 0) := by
  classical
  dsimp only
  obtain ⟨T0,h0in,h0out,h0d,h0w,h0r,h0v⟩:=single_axis_physical_scan J C A hC hA c hc hSq
  dsimp only at h0v
  let Carry:=Fin 2⊕(Fin 5⊕Fin 1)
  let E0:Fin 8≃Carry:=
    (finSumFinEquiv : Fin 2⊕Fin 6≃Fin 8).symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin 2)) (finSumFinEquiv : Fin 5⊕Fin 1≃Fin 6).symm)
  let P:ℝ→ℝ:=fun x=>T0.eval (fun _=>x) (Fin.cast h0out.symm 0)
  let N:ℝ→ℝ:=fun x=>T0.eval (fun _=>x) (Fin.cast h0out.symm 1)
  have hp:∀u:Fin 1→ℝ,(∀i,u i∈Set.Icc (0:ℝ) 1)→∀a:Fin 8,
      0≤T0.eval (fun t=>u (Fin.cast h0in t)) (Fin.cast h0out.symm a):=by
    intro u hu a
    have harg:(fun t=>u (Fin.cast h0in t))=(fun _=>u 0):=by funext t;congr 1;exact Subsingleton.elim _ _
    rw[harg]
    obtain ⟨hp,hn,hx,hz,_⟩:=h0v (u 0) (hu 0)
    by_cases ha0:a=0
    · simpa only[ha0] using hp.1
    by_cases ha1:a=1
    · simpa only[ha1] using hn.1
    by_cases ha7:a=7
    · simpa only[ha7,hx] using (hu 0).1
    rw[hz a ha0 ha1 ha7]
  have hcoords:∀u:Fin 1→ℝ,(∀i,u i∈Set.Icc (0:ℝ) 1)→∀i:Fin 1,
      T0.eval (fun t=>u (Fin.cast h0in t)) (Fin.cast h0out.symm (E0.symm (Sum.inr (Sum.inr i))))=u i:=by
    intro u hu i
    have hi:i=0:=Subsingleton.elim _ _
    subst i
    have harg:(fun t=>u (Fin.cast h0in t))=(fun _=>u 0):=by funext t;congr 1;exact Subsingleton.elim _ _
    rw[harg]
    exact (h0v (u 0) (hu 0)).2.2.1
  obtain ⟨T,hin,hout,e,hTd,hTw,hTr,hTe⟩:=common_scanner_geometry (Fin 2) (Fin 5) 1 d 8 10 (d+9) (d+9+2*d) (d+9+2*d+3)
    (by omega) (by omega) rfl (by omega) rfl (by omega) (by omega)
    geo T0 h0in h0out h0w E0 Eroot hp hcoords
  have hMr:max 1 (crossRho T0)≤Real.exp (2*C^2):=max_le (Real.one_le_exp (by positivity)) h0r
  have hProd:0≤∏i:{i:Fin (d+1)//i≠0},(Real.sqrt (1+mesh geo i.val))^(levK geo i.val):=by positivity
  refine ⟨P,N,T,hin,hout,e,by omega,hTw,hTr.trans (mul_le_mul_of_nonneg_right hMr hProd),?_,?_,?_⟩
  · intro x hx
    exact ⟨(h0v _ (hx _)).1,(h0v _ (hx _)).2.1⟩
  · intro x hx
    exact (h0v _ (hx _)).2.2.2.2
  · intro x hx j
    have he:=hTe x hx j
    have harg:(fun t=>x (Eroot.symm (Sum.inl (Fin.cast h0in t))))=(fun _=>x (Eroot.symm (Sum.inl 0))):=by
      funext t
      exact congrArg (fun i:Fin 1=>x (Eroot.symm (Sum.inl i))) (Subsingleton.elim _ _)
    cases hj:e j with
    | inl ca=>
      cases ca with
      | inl b=>
        simp only[hj] at he
        fin_cases b
        · simpa [E0,P,harg] using he
        · simpa [E0,N,harg] using he
      | inr y=>
        cases y with
        | inr i=>simpa only[hj] using he
        | inl i=>
          simp only[hj] at he
          rw[he]
          have hx':(fun t=>x (Eroot.symm (Sum.inl (Fin.cast h0in t))))=(fun _=>x (Eroot.symm (Sum.inl 0))):=by
            exact harg
          rw[hx']
          apply (h0v _ (hx _)).2.2.2.1
          all_goals fin_cases i <;> decide
    | inr a=>cases a <;> simpa only[hj] using he
end
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.single_axis_common_geometry

