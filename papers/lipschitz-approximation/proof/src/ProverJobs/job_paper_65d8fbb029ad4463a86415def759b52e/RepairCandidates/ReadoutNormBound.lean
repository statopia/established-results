import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

theorem readout_matrix_norm {C:Type} [Fintype C] [DecidableEq C]
    (a:C→ℝ) (B:ℝ) (hB:0 ≤ B) (ha:∀c,|a c| ≤ B) :
    ‖(Matrix.toEuclideanLin (fun (_:Fin 1) (c:C)=>a c)).toContinuousLinearMap‖
      ≤ Real.sqrt (Fintype.card C)*B := by
  classical
  let M:Matrix (Fin 1) C ℝ:=fun _ c=>a c
  let K:ℝ:=Real.sqrt (Fintype.card C)*B
  have hK:0 ≤ K:=mul_nonneg (Real.sqrt_nonneg _) hB
  change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ K
  apply (Matrix.toEuclideanLin M).toContinuousLinearMap.opNorm_le_bound hK
  intro v
  change ‖(Matrix.toEuclideanLin M) v‖ ≤ K*‖v‖
  rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp only[Matrix.ofLp_toEuclideanLin_apply,Real.norm_eq_abs,sq_abs,Fin.sum_univ_one]
  have hV:0 ≤ ∑c:C,(v.ofLp c)^2:=Finset.sum_nonneg (fun c _=>sq_nonneg _)
  have ha2:(∑c:C,(a c)^2) ≤ (Fintype.card C:ℝ)*B^2 := by
    calc
      _ ≤ ∑c:C,B^2:=Finset.sum_le_sum (fun c _=>by nlinarith[ha c,abs_nonneg (a c),sq_abs (a c)])
      _=_:=by simp
  have hsq:K^2=(Fintype.card C:ℝ)*B^2:=by dsimp[K];rw[mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs:(∑c:C,a c*v.ofLp c)^2 ≤ K^2*(∑c:C,(v.ofLp c)^2) := by
    rw[hsq]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a v.ofLp).trans (mul_le_mul_of_nonneg_right ha2 hV)
  change Real.sqrt ((∑c:C,a c*v.ofLp c)^2) ≤ K*Real.sqrt (∑c:C,(v.ofLp c)^2)
  calc
    _ ≤ Real.sqrt (K^2*(∑c:C,(v.ofLp c)^2)):=Real.sqrt_le_sqrt hs
    _=K*Real.sqrt (∑c:C,(v.ofLp c)^2):=by rw[Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK]
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.readout_matrix_norm

