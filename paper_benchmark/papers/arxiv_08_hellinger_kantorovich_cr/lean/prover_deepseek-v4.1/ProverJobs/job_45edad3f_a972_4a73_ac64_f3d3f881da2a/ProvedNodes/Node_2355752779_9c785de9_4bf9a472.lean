import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2265741221_e2fc1232_9d0add67

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem normalized_interval_primitive_image_null_9c785de9 : ∀ (s t L : ℝ) (q : ℝ → ℝ)
    (hst : s ≤ t) (hL : L ≠ 0)
    (hq : IntervalIntegrable q volume s t)
    (N : Set ℝ) (hN : volume N = 0),
    volume ((fun u : ℝ => (∫ v in s..u, q v) / L) '' (N ∩ Set.Icc s t)) = 0 := by
  /- @proof-region region.target-node.session.f8bafbe2e99ea64c begin -/
  intro s t L q hst hL hq N hN
  have hAC : AbsolutelyContinuousOnInterval (fun u : ℝ => ∫ v in s..u, q v) s t := by
    exact hq.absolutelyContinuousOnInterval_intervalIntegral (by simp [Set.mem_uIcc, hst])
  have hM : volume (N ∩ Set.Icc s t) = 0 := measure_mono_null Set.inter_subset_left hN
  have hACG : AbsolutelyContinuousOnInterval
      (fun u : ℝ => (∫ v in s..u, q v) / L) s t := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hAC.const_smul (L⁻¹)
  exact absolutely_continuous_on_interval_image_null_e2fc1232
    (fun u : ℝ => (∫ v in s..u, q v) / L) s t hst hACG N hN
  /- @proof-region region.target-node.session.f8bafbe2e99ea64c end -/

end Statlib.Imported

