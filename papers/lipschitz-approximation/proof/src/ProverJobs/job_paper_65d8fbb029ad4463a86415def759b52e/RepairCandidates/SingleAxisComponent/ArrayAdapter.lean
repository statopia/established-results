import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SingleAxisComponent.ComponentNetwork
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceNormalizedBounded
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeCrossTentGeometry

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
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (mesh levK md Dd tent)
local notation "crossCube" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem single_axis_array_component_network (d J r M:ℕ) (hd:2≤d) (hr:1≤r) (hrd:r≤d) (hM:1≤M)
    (geo:Fin (d+1)→ℕ) (al:Fin 1→ℕ) (hal:∀i,1≤al i) (hsum:∑i,al i=r) (eta:Fin 1→Fin 2)
    (ell:Fin 1→ℕ) (hell:ell 0=J) (c:((i:Fin 1)→Fin (levK ell i))→ℝ) (A C:ℝ) (hA:0<A) (hC:1≤C) (hAC:A≤C)
    (hc:∀a,|c a|≤A) (hSq:∀i:Fin 1,A^2≤C^2*(mesh ell i)^2*∏j:Fin 1,mesh ell j)
    (Eroot:Fin d≃Fin 1⊕Fin (d-1)) (nu:Fin (d-1)→Fin 2)
    (hCapCoarse:∀i:Fin 1,A/((mesh geo (Fin.castLE (by omega:1≤d) i).succ)^(3/2:ℝ)/2)≤2*C)
    (hRead:C≤(2:ℝ)^(d-r)) (hCap:C≤(2:ℝ)^(d-2))
    (hPrecision:9*((2.1:ℝ)^(md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ)))≤1) :
    let sel:(Fin d→ℝ)→Fin 1→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    let pick:Fin 1→Fin (d+1):=fun i=>(Fin.castLE (by omega:1≤d) i).succ
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let F:(Fin d→ℝ)→ℝ:=fun x=>∑a:((i:Fin 1)→Fin (levK ell i)),
      (((2:ℝ)^1/∏i:Fin 1,mesh ell i)*c a)*∏i:Fin 1,tent ell i (a i) (sel x i)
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
  have heq:ell=(fun _=>J):=by funext i;simpa only [Subsingleton.elim i 0] using hell
  subst ell
  dsimp only
  let cNat:ℕ→ℝ:=fun k=>if hk:k<2^J then c (fun _=>⟨k,hk⟩) else 0
  have hcNat:∀k∈Finset.range (Kj J),|cNat k|≤A:=by
    intro k hk
    have hk':k<2^J:=Finset.mem_range.mp hk
    simpa only[cNat,dif_pos hk'] using hc (fun _=>⟨k,hk'⟩)
  have hsquare:A^2≤C^2*(hj J)^3:=by
    have hh:=hSq 0
    simpa [hj,Kj,mesh,levK,Fin.prod_univ_one,Nat.cast_pow,pow_succ,mul_assoc] using hh
  obtain ⟨T,hin,hout,hTd,hTw,hTr,hTb,hTe⟩:=single_axis_component_network d J r M hd hr hrd hM geo al hal hsum eta cNat A C hA hC hAC hcNat hsquare Eroot nu hCapCoarse hRead hCap hPrecision
  refine ⟨T,hin,hout,hTd,hTw,hTr,hTb,?_⟩
  intro x hx
  have he:=hTe x hx
  have hconst (a:Fin 1→Fin (2^J)) : (fun _ : Fin 1=>a 0)=a:=by
    funext i
    exact congrArg a (Subsingleton.elim _ _)
  let e:(Fin 1→Fin (2^J))≃Fin (2^J):=
    {toFun:=fun a=>a 0,invFun:=fun k _=>k,left_inv:=hconst,right_inv:=by intro k;rfl}
  have hfinite:
      (∑a:Fin 1→Fin (2^J),((2/hj J)*c a)*vTent (hj J) (a 0).val (x (Eroot.symm (Sum.inl 0))))=
        (2/hj J)*(∑k∈Finset.range (Kj J),cNat k*vTent (hj J) k (x (Eroot.symm (Sum.inl 0)))):=by
    calc
      _=∑k:Fin (2^J),((2/hj J)*c (fun _=>k))*vTent (hj J) k.val (x (Eroot.symm (Sum.inl 0))):=by
        have hh:=e.sum_comp (fun k=>((2/hj J)*c (fun _=>k))*vTent (hj J) k.val (x (Eroot.symm (Sum.inl 0))))
        change (∑a : Fin 1→Fin (2^J),((2/hj J)*c (fun _=>a 0))*vTent (hj J) (a 0).val (x (Eroot.symm (Sum.inl 0))))=_ at hh
        simpa only[hconst] using hh
      _=(2/hj J)*∑k:Fin (2^J),cNat k.val*vTent (hj J) k.val (x (Eroot.symm (Sum.inl 0))):=by
        rw[Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only[cNat,dif_pos k.isLt]
        have hk: (⟨k.val,k.isLt⟩:Fin (2^J))=k:=Fin.ext rfl
        simp only[hk]
        ring
      _=_:=by
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun k=>cNat k*vTent (hj J) k (x (Eroot.symm (Sum.inl 0)))) (2^J)
  have hTensor:
      (∑a:((i:Fin 1)→Fin (levK (fun _ : Fin 1=>J) i)),
        (((2:ℝ)^1/∏i:Fin 1,mesh (fun _=>J) i)*c a)*
          ∏i:Fin 1,tent (fun _=>J) i (a i) (x (Eroot.symm (Sum.inl i))))=
        (2/hj J)*(∑k∈Finset.range (Kj J),cNat k*vTent (hj J) k (x (Eroot.symm (Sum.inl 0)))):=by
    simp only[Fin.prod_univ_one,pow_one]
    simp_rw[safe_cross_tent_eq_vTentLvl]
    simpa [levK,mesh,hj,Kj,Statlib.Imported.vTentLvl,Nat.cast_pow] using hfinite
  rw[hTensor]
  exact he
end
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.single_axis_array_component_network

