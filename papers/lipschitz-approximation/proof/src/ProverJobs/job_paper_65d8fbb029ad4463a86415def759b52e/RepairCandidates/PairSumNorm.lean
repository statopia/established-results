import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
noncomputable def pairSumMatrix {A I J:Type} [DecidableEq A] [DecidableEq I] :
    Matrix (A⊕I) (A⊕((I×Fin 2)⊕J)) ℝ := fun r c=>
  match r,c with
  | Sum.inl a,Sum.inl b=>if b=a then 1 else 0
  | Sum.inr i,Sum.inr (Sum.inl (j,_))=>if j=i then 1 else 0
  | _,_=>0

theorem pairSumMatrix_apply {A I J:Type} [Fintype A] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq I]
    (x:A⊕((I×Fin 2)⊕J)→ℝ) :
    (pairSumMatrix (A:=A) (I:=I) (J:=J)).mulVec x=
      Sum.elim (fun a=>x (Sum.inl a)) (fun i=>x (Sum.inr (Sum.inl (i,0)))+x (Sum.inr (Sum.inl (i,1)))) := by
  classical
  funext r
  unfold Matrix.mulVec dotProduct
  rw[Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  cases r <;> simp[pairSumMatrix,Fin.sum_univ_two]

theorem pairSumMatrix_norm {A I J:Type} [Fintype A] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq I] [DecidableEq J] :
    ‖(Matrix.toEuclideanLin (pairSumMatrix (A:=A) (I:=I) (J:=J))).toContinuousLinearMap‖ ≤ Real.sqrt 2 := by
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
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.pairSumMatrix_norm

