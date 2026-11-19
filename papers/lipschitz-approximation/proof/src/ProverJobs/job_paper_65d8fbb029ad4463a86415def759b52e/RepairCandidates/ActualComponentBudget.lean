import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
set_option maxHeartbeats 1000000

theorem actual_component_weighted_scale (d n q r:ℕ) (hnd:n≤d) (h D c:ℝ)
    (hh:0≤h) (hD:0≤D) (hDb:D≤(2:ℝ)^d) (hc:0<c) :
    c*((2:ℝ)^n*(((2:ℝ)^q)⁻¹*h^r/c*D)) ≤ h^r*(4:ℝ)^d := by
  have hn:(2:ℝ)^n≤(2:ℝ)^d:=pow_le_pow_right₀ (by norm_num) hnd
  have hq:((2:ℝ)^q)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  calc
    _ = (2:ℝ)^n*((2:ℝ)^q)⁻¹*h^r*D:=by field_simp <;> ring
    _ ≤ (2:ℝ)^d*1*h^r*(2:ℝ)^d:=by gcongr
    _ = h^r*(4:ℝ)^d:=by rw[show (4:ℝ)=2*2 by norm_num,mul_pow];ring

theorem actual_component_weighted_error (d n q r:ℕ) (hnd:n≤d) (h D c eps v U F:ℝ)
    (hh:0≤h) (hD:0≤D) (hDb:D≤(2:ℝ)^d) (hc:0<c) (heps:0≤eps)
    (hUF:U/c=F) (he:|v-F|≤((2:ℝ)^n*(((2:ℝ)^q)⁻¹*h^r/c*D))*eps) :
    |c*v-U|≤h^r*(4:ℝ)^d*eps := by
  have hid:c*v-U=c*(v-F):=by rw[←hUF];field_simp <;> ring
  rw[hid,abs_mul,abs_of_pos hc]
  calc
    c*|v-F| ≤ c*(((2:ℝ)^n*(((2:ℝ)^q)⁻¹*h^r/c*D))*eps):=mul_le_mul_of_nonneg_left he hc.le
    _ = (c*((2:ℝ)^n*(((2:ℝ)^q)⁻¹*h^r/c*D)))*eps:=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (actual_component_weighted_scale d n q r hnd h D c hh hD hDb hc) heps
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.actual_component_weighted_error

