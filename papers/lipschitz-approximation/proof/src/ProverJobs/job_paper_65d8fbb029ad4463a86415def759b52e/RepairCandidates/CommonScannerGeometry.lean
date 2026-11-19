import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.CommonCoefficientState
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.CarryGeometryExtension

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
local notation "mesh" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh
local notation "levK" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
local notation "tent" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent
set_option maxHeartbeats 1000000

theorem common_scanner_geometry (P Y:Type) [Fintype P] [Fintype Y] [DecidableEq P] [DecidableEq Y]
    (n d S B W0 W M:ℕ) (hd:1 ≤ d) (hnd:n ≤ d) (hB:B=S+n+1)
    (hW0:W0=B+(d-n)) (hW:W=W0+2*d) (hWlo:5 ≤ W) (hM:W+3 ≤ M)
    (ell:Fin (d+1)→ℕ) (T0:CrossNet) (hin0:T0.dim 0=n) (hout0:T0.dim (T0.depth+1)=S)
    (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (Eold:Fin S≃P⊕(Y⊕Fin n)) (Eroot:Fin d≃Fin n⊕Fin (d-n))
    (hpos:∀(u:Fin n→ℝ),(∀i,u i∈Set.Icc (0:ℝ) 1)→∀a:Fin S,
      0 ≤ T0.eval (fun t=>u (Fin.cast hin0 t)) (Fin.cast hout0.symm a))
    (hcoords:∀(u:Fin n→ℝ),(∀i,u i∈Set.Icc (0:ℝ) 1)→∀i:Fin n,
      T0.eval (fun t=>u (Fin.cast hin0 t)) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inr i))))=u i) :
    let Carry:=P⊕(Y⊕Fin n)
    let i0:Fin (d+1):=0
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let cv:(Fin d→ℝ)→Fin (d+1)→ℝ:=fun x i=>match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a
    let ps:(Fin d→ℝ)→Carry→ℝ:=fun x c=>match c with
      | Sum.inl p=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inl p)))
      | Sum.inr (Sum.inl y)=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inl y))))
      | Sum.inr (Sum.inr _)=>0
    ∃(T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠i0})×Fin 2)⊕Fin (d+1))),
      T.depth=T0.depth+2*(∑i:{i:Fin (d+1)//i≠i0},levK ell i.val) ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ M) ∧
      crossRho T ≤ max 1 (crossRho T0)*∏i:{i:Fin (d+1)//i≠i0},(Real.sqrt (1+mesh ell i.val))^(levK ell i.val) ∧
      ∀(x:Fin d→ℝ),(∀i,x i∈Set.Icc (0:ℝ) 1)→∀j:Fin W,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
          match e j with
          | Sum.inl c=>ps x c
          | Sum.inr (Sum.inr i)=>cv x i
          | Sum.inr (Sum.inl (i,gam))=>(mesh ell i.val)^(1/2:ℝ)*∑b:Fin (levK ell i.val),
            if (b:ℕ)%2=(gam:ℕ) then tent ell i.val b (cv x i.val) else 0 := by
  classical
  dsimp only
  let Carry:=P⊕(Y⊕Fin n)
  let i0:Fin (d+1):=0
  let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨Q,hQin,hQout,E,hQd,hQw,hQr,hQeval⟩:=common_coefficient_state P Y n d S B W0 hnd hB hW0 T0 hin0 hout0 hw0 Eold Eroot
  let e0:Fin W0≃Carry⊕Fin (d+1):=E.trans (Equiv.sumCongr (Equiv.refl _) Ec)
  have hc0:W0=Fintype.card Carry+(d+1):=by simpa using Fintype.card_congr e0
  have hcTail:Fintype.card {i:Fin (d+1)//i≠i0}=d:=by
    rw[Fintype.card_subtype_compl (fun i:Fin (d+1)=>i=i0)]
    simp
  have hcW:Fintype.card (Carry⊕((({i:Fin (d+1)//i≠i0})×Fin 2)⊕Fin (d+1)))=W:=by
    simp only[Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hcTail]
    omega
  let e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠i0})×Fin 2)⊕Fin (d+1)):=Fintype.equivOfCardEq (by simpa using hcW.symm)
  have hQwidth:∀j,j ≤ Q.depth+1→Q.dim j ≤ M:=by intro j hj;exact (hQw j hj).trans (by omega)
  obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=carry_geometry_extension Carry (d+1) W0 W M (by omega) hWlo hM ell i0 rfl e0 e Q hQout hQwidth
  have hp:0 ≤ ∏i:{i:Fin (d+1)//i≠i0},(Real.sqrt (1+mesh ell i.val))^(levK ell i.val):=by positivity
  refine ⟨T,hin.trans hQin,hout,e,by simpa only[hQd,i0] using hTd,hTw,hTr.trans (mul_le_mul_of_nonneg_right hQr hp),?_⟩
  intro x hx j
  let u:Fin n→ℝ:=fun i=>x (Eroot.symm (Sum.inl i))
  have hu:∀i,u i∈Set.Icc (0:ℝ) 1:=fun i=>hx _
  have hs:=hQeval x (fun i=>(hx i).1)
  have hcarry:∀c:Carry,Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQout.symm (e0.symm (Sum.inl c)))=
      match c with
      | Sum.inl p=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inl p)))
      | Sum.inr (Sum.inl y)=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inl y))))
      | Sum.inr (Sum.inr _)=>0:=by
    intro c
    dsimp only[e0,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl]
    rcases c with p|y|z
    · exact hs.1 p
    · exact hs.2.1 y
    · exact hs.2.2.1 z
  have hcoord:∀i:Fin (d+1),Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQout.symm (e0.symm (Sum.inr i)))=
      match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a:=by
    intro i
    dsimp only[e0,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Sum.map_inr]
    cases he:Ec.symm i with
    | inl a=>exact hs.2.2.2.1 a
    | inr a=>
      rw[hs.2.2.2.2]
      cases ha:Eroot a with
      | inr v=>rfl
      | inl b=>
        have hc:=hcoords u hu b
        dsimp only[u] at hc
        dsimp only
        rw[hc]
        exact congrArg x (by simpa only[Equiv.symm_apply_apply] using (congrArg Eroot.symm ha).symm)
  have hnn:∀c:Carry,0 ≤ Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQout.symm (e0.symm (Sum.inl c))):=by
    intro c
    rw[hcarry]
    rcases c with p|y|z
    · exact hpos u hu _
    · exact hpos u hu _
    · exact le_rfl
  have hci:∀i:Fin (d+1),Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQout.symm (e0.symm (Sum.inr i)))∈Set.Icc (0:ℝ) 1:=by
    intro i
    rw[hcoord]
    cases Ec.symm i with
    | inl _=>norm_num
    | inr a=>exact hx a
  have he:=hTe (fun t=>x (Fin.cast hQin t)) hnn hci j
  simp only[Fin.cast_cast,hcarry,hcoord,Ec] at he
  convert he using 1
  cases heq:e j with
  | inl c=>rfl
  | inr a=>
    cases a with
    | inr i=>rfl
    | inl ig=>
      congr 1
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.common_scanner_geometry

