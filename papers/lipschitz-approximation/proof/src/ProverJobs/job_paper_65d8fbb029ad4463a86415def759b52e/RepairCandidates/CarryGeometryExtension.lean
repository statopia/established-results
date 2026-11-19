import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OutputZeroPadding
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.GenericCarryGeometryStage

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

theorem carry_geometry_extension
    (Carry:Type) [Fintype Carry] [DecidableEq Carry]
    (dg W0 W M:ℕ) (hdg:2 ≤ dg) (hW:5 ≤ W) (hM:W+3 ≤ M)
    (ell:Fin dg→ℕ) (i0:Fin dg) (hi0:(i0:ℕ)=0)
    (e0:Fin W0≃Carry⊕Fin dg)
    (e:Fin W≃Carry⊕((({i:Fin dg//i≠i0})×Fin 2)⊕Fin dg))
    (S:CrossNet) (houtS:S.dim (S.depth+1)=W0)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ M) :
    ∃(T:CrossNet) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=W),
      T.depth=S.depth+2*(∑i:{i:Fin dg//i≠i0},levK ell i.val) ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ M) ∧
      crossRho T ≤ crossRho S*∏i:{i:Fin dg//i≠i0},(Real.sqrt (1+mesh ell i.val))^(levK ell i.val) ∧
      ∀x:Fin (S.dim 0)→ℝ,
        (∀c:Carry,0 ≤ S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inl c))))→
        (∀i:Fin dg,S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inr i)))∈Set.Icc (0:ℝ) 1)→
        ∀j:Fin W,
          T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
            match e j with
            | Sum.inl c=>S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inl c)))
            | Sum.inr (Sum.inr i)=>S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inr i)))
            | Sum.inr (Sum.inl (i,gam))=>
              (mesh ell i.val)^(1/2:ℝ)*∑b:Fin (levK ell i.val),
                if (b:ℕ)%2=(gam:ℕ) then tent ell i.val b (S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inr i.val)))) else 0 := by
  classical
  let Tail:=({i:Fin dg//i≠i0})×Fin 2
  have hc0:W0=Fintype.card Carry+dg:=by simpa using Fintype.card_congr e0
  have hc:W=Fintype.card Carry+(Fintype.card Tail+dg):=by simpa only[Fintype.card_fin,Fintype.card_sum] using Fintype.card_congr e
  have hW0:W0 ≤ W:=by omega
  have ht:Fintype.card Tail=W-W0:=by omega
  let shuffle:(Carry⊕(Tail⊕Fin dg))≃((Carry⊕Fin dg)⊕Tail):=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm
  let et:Tail≃Fin (W-W0):=(Fintype.equivFin Tail).trans (finCongr ht)
  let E:Fin W≃Fin W0⊕Fin (W-W0):=e.trans (shuffle.trans (Equiv.sumCongr e0.symm et))
  have hwS':∀j,j ≤ S.depth+1→S.dim j ≤ max M W:=by intro j hj;exact (hwS j hj).trans (le_max_left _ _)
  -- The affine zero embedding preserves all real-valued carry states.
  obtain ⟨P,hPd,hPin,hPout,hPw,hPrho,hPeval⟩:=cross_zero_embedding_allreal W0 W hW0 E
  have hSP:S.dim (S.depth+1)=P.dim 0:=houtS.trans hPin.symm
  obtain ⟨Q,hQd,hQin,hQmid,hQout,hQlo,hQhi,hQw,hQrho,hQeval⟩:=
    Statlib.Imported.input_cross_statopia_math_node_3599193743_cde832a2 S P hSP
  have hQoutW:Q.dim (Q.depth+1)=W:=hQout.trans hPout
  have hQwidth:∀j,j ≤ Q.depth+1→Q.dim j ≤ M:=by
    intro j hj
    apply (hQw j hj).trans
    apply max_le
    · exact Finset.sup_le (fun t ht=>hwS t (by have :=Finset.mem_range.mp ht;omega))
    · exact Finset.sup_le (fun t ht=>(hPw t (by have :=Finset.mem_range.mp ht;omega)).trans (by omega))
  have hRhoS:0 ≤ crossRho S:=by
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
  have hQr:crossRho Q ≤ crossRho S:=hQrho.trans (by simpa using mul_le_mul_of_nonneg_left hPrho hRhoS)
  have hQvalues:∀x:Fin (S.dim 0)→ℝ,∀j:Fin W,
      Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm j)=
        match E j with | Sum.inl a=>S.eval x (Fin.cast houtS.symm a) | Sum.inr _=>0:=by
    intro x j
    have ht:=hQeval x (Fin.cast hPout.symm j)
    have hp:=hPeval (fun t:Fin W0=>S.eval x (Fin.cast houtS.symm t)) j
    have ha:(fun t:Fin (P.dim 0)=>S.eval x (Fin.cast hSP.symm t))=
        fun t:Fin (P.dim 0)=>S.eval x (Fin.cast houtS.symm (Fin.cast hPin t)):=by funext t;congr 1
    rw[ha] at ht
    simpa only[Fin.cast_cast] using ht.trans hp
  obtain ⟨T,hin,hout,hTd,hTw,hTr,hTeval⟩:=
    Statlib.Imported.source_carry_geometry_stage Carry dg hdg ell i0 hi0 W M hW hM e Q hQoutW hQwidth
  have hprod:0 ≤ ∏i:{i:Fin dg//i≠i0},(Real.sqrt (1+mesh ell i.val))^(levK ell i.val):=by positivity
  refine ⟨T,hin.trans hQin,hout,by omega,hTw,hTr.trans (mul_le_mul_of_nonneg_right hQr hprod),?_⟩
  intro x hcarry hcoord j
  have hvc:∀c:Carry,Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm (e.symm (Sum.inl c)))=
      S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inl c))):=by
    intro c
    rw[hQvalues]
    simp only[E,Equiv.trans_apply,Equiv.apply_symm_apply,shuffle,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
    rfl
  have hvi:∀i:Fin dg,Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm (e.symm (Sum.inr (Sum.inr i))))=
      S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inr i))):=by
    intro i
    rw[hQvalues]
    simp only[E,Equiv.trans_apply,Equiv.apply_symm_apply,shuffle,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
    rfl
  have hvg:∀(i:{i:Fin dg//i≠i0})(gam:Fin 2),Q.eval (fun t=>x (Fin.cast hQin t))
      (Fin.cast hQoutW.symm (e.symm (Sum.inr (Sum.inl (i,gam)))))=0:=by
    intro i gam
    rw[hQvalues]
    simp only[E,Equiv.trans_apply,Equiv.apply_symm_apply,shuffle,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
    rfl
  have he:=hTeval (fun t=>x (Fin.cast hQin t)) (fun c=>by change 0 ≤ Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm (e.symm (Sum.inl c)));rw[hvc];exact hcarry c)
    (fun i=>by change Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm (e.symm (Sum.inr (Sum.inr i))))∈Set.Icc (0:ℝ) 1;rw[hvi];exact hcoord i) hvg j
  cases heq:e j with
  | inl c=>
    have hj:=congrArg e.symm heq
    simp only[Equiv.symm_apply_apply] at hj
    simpa only[heq,hj,Equiv.apply_symm_apply,hvc,Fin.cast_cast] using he
  | inr a=>
    cases a with
    | inr i=>
      have hj:=congrArg e.symm heq
      simp only[Equiv.symm_apply_apply] at hj
      simpa only[heq,hj,Equiv.apply_symm_apply,hvi,Fin.cast_cast] using he
    | inl ig=>
      simpa only[heq,hvi,Fin.cast_cast] using he
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.carry_geometry_extension

