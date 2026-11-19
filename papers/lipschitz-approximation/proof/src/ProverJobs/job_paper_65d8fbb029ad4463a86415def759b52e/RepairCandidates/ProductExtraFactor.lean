import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

theorem product_gamma_extra_factor :
    (6*Real.sqrt (2*Real.exp 1))*Real.sqrt 2 ≤ (20:ℝ) := by
  have he:Real.exp 1 ≤ (25/9:ℝ):=by linarith[Real.exp_one_lt_d9]
  have hp:0 ≤ Real.exp 1:=(Real.exp_pos _).le
  have hs:Real.sqrt (Real.exp 1) ≤ (5/3:ℝ) := by
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith⟩
  have hmul:Real.sqrt (2*Real.exp 1)*Real.sqrt 2=2*Real.sqrt (Real.exp 1) := by
    rw[←Real.sqrt_mul (by positivity)]
    have heq:(2*Real.exp 1)*2=4*Real.exp 1:=by ring
    rw[heq,Real.sqrt_mul (by norm_num),show Real.sqrt (4:ℝ)=2 by norm_num]
  nlinarith
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.product_gamma_extra_factor

