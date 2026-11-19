import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

theorem source_component_width_budget (d n q r B:ℕ) (hd:1 ≤ d) (hn:n ≤ d) (hq:q ≤ d) (hr:r ≤ d)
    (hB:B ≤ 2^d+7*d) : max B (2^(n+q)*(10*(d+r))) ≤ 20*d*4^d := by
  have hpow:2^(n+q) ≤ 4^d:=by
    rw[show (4:ℕ)^d=2^(2*d) by rw[pow_mul];norm_num]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hprod:2^(n+q)*(10*(d+r)) ≤ 4^d*(20*d):=
    Nat.mul_le_mul hpow (by omega)
  apply max_le
  · have hp2:2^d ≤ 4^d:=Nat.pow_le_pow_left (by omega) d
    have hp1:1 ≤ 4^d:=Nat.one_le_pow _ _ (by omega)
    nlinarith
  · nlinarith
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.source_component_width_budget

