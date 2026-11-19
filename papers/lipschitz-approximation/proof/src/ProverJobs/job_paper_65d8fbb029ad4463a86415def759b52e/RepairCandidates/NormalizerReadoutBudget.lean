import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

theorem normalizer_readout_source_budget (d q r n m:ℕ) (hd:1 ≤ d) (hr:1 ≤ r) (hrd:r ≤ d)
    (hn:n ≤ d) (hm:m ≤ 2*d) (C:ℝ) (hC:0 ≤ C) (hCbound:C ≤ (2:ℝ)^(d-r)) :
    (((2:ℝ)^q)⁻¹*(2:ℝ)^(n+q)*(2*C))*Real.sqrt m ≤ (4:ℝ)^d*Real.sqrt (2*d:ℕ) := by
  have hs:(((2:ℝ)^q)⁻¹*(2:ℝ)^(n+q)*(2*C))=(2:ℝ)^(n+1)*C := by
    rw[pow_add,pow_succ]
    field_simp
  rw[hs]
  have hp:(2:ℝ)^(n+1)*(2:ℝ)^(d-r) ≤ (4:ℝ)^d := by
    rw[←pow_add]
    have he:n+1+(d-r) ≤ 2*d:=by omega
    have h: (2:ℝ)^(n+1+(d-r)) ≤ (2:ℝ)^(2*d):=pow_le_pow_right₀ (by norm_num) he
    simpa only[pow_mul,show (2:ℝ)^2=4 by norm_num] using h
  calc
    _ ≤ ((2:ℝ)^(n+1)*(2:ℝ)^(d-r))*Real.sqrt m:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCbound (by positivity)) (Real.sqrt_nonneg _)
    _ ≤ (4:ℝ)^d*Real.sqrt m:=mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)
    _ ≤ _:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) (by positivity)
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.normalizer_readout_source_budget

