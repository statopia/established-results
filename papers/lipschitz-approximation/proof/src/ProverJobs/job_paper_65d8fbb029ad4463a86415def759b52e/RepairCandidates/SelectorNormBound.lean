import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

theorem selector_matrix_norm {R C:Type} [Fintype R] [Fintype C] [DecidableEq C]
    (e:R→C) (a:R→ℝ) (B:ℝ) (hB:0 ≤ B) (ha:∀r,|a r| ≤ B) :
    ‖(Matrix.toEuclideanLin (fun (r:R) (c:C)=>if c=e r then a r else 0)).toContinuousLinearMap‖
      ≤ Real.sqrt (Fintype.card R)*B := by
  classical
  let M:Matrix R C ℝ:=fun r c=>if c=e r then a r else 0
  let K:ℝ:=Real.sqrt (Fintype.card R)*B
  have hK:0 ≤ K:=mul_nonneg (Real.sqrt_nonneg _) hB
  change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ K
  apply (Matrix.toEuclideanLin M).toContinuousLinearMap.opNorm_le_bound hK
  intro v
  change ‖(Matrix.toEuclideanLin M) v‖ ≤ K*‖v‖
  rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp only[Matrix.ofLp_toEuclideanLin_apply,Real.norm_eq_abs,sq_abs]
  have hrow:∀r:R,(∑c:C,M r c*v.ofLp c)=a r*v.ofLp (e r):=by intro r;simp[M]
  simp only[Matrix.mulVec,dotProduct] at *
  simp only[hrow]
  have hV:0 ≤ ∑c:C,(v.ofLp c)^2:=Finset.sum_nonneg (fun c _=>sq_nonneg _)
  have hstep:∀r:R,(a r*v.ofLp (e r))^2 ≤ B^2*∑c:C,(v.ofLp c)^2 := by
    intro r
    have har:(a r)^2 ≤ B^2:=by nlinarith[ha r,abs_nonneg (a r),sq_abs (a r)]
    have hvr:(v.ofLp (e r))^2 ≤ ∑c:C,(v.ofLp c)^2:=
      Finset.single_le_sum (fun c _=>sq_nonneg _) (Finset.mem_univ (e r))
    rw[mul_pow]
    exact mul_le_mul har hvr (sq_nonneg _) (sq_nonneg B)
  have hsq:K^2=(Fintype.card R:ℝ)*B^2:=by
    dsimp[K]
    rw[mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs:(∑r:R,(a r*v.ofLp (e r))^2) ≤ K^2*(∑c:C,(v.ofLp c)^2) := by
    calc
      _ ≤ ∑r:R,B^2*∑c:C,(v.ofLp c)^2:=Finset.sum_le_sum (fun r _=>hstep r)
      _=_:=by rw[hsq];simp;ring
  calc
    _ ≤ Real.sqrt (K^2*(∑c:C,(v.ofLp c)^2)):=Real.sqrt_le_sqrt hs
    _=K*Real.sqrt (∑c:C,(v.ofLp c)^2):=by rw[Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK]
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.selector_matrix_norm

