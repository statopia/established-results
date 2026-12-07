import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1755520958_44b5abda : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → ι → ℝ) (u : Ω → ι → ℝ)
    (ha_meas : ∀ p : ι, Measurable (fun ω => a ω p))
    (hu_meas : ∀ p : ι, Measurable (fun ω => u ω p))
    (ha_int : ∀ p : ι, Integrable (fun ω => a ω p) μ)
    (ha_mean : ∀ p : ι, ∫ ω, a ω p ∂μ = 0),
    ∀ᵐ ω ∂μ,
      |∑ p : ι, a ω p * u ω p|
        ≤ ∫ ω', |∑ p : ι, (a ω p - a ω' p) * u ω p| ∂μ := by
  /- @proof-region region.target-node.session.b9ce59dd615e51f4 begin -/
  intro ι _ Ω _ μ _ a u ha_meas hu_meas ha_int ha_mean
  filter_upwards with ω
  have h_p_int : ∀ p : ι, Integrable (fun ω' : Ω => (a ω p - a ω' p) * u ω p) μ := by
    intro p
    exact ((integrable_const (a ω p)).sub (ha_int p)).mul_const (u ω p)
  have hsub : ∀ p : ι, ∫ ω', (a ω p - a ω' p) ∂μ = a ω p := by
    intro p
    rw [integral_sub (integrable_const (a ω p)) (ha_int p), ha_mean p, sub_zero]
    simp
  have h_p_val : ∀ p : ι, ∫ ω', (a ω p - a ω' p) * u ω p ∂μ = a ω p * u ω p := by
    intro p
    rw [integral_mul_const, hsub p]
  have h_sum_int : Integrable (fun ω' : Ω => ∑ p : ι, (a ω p - a ω' p) * u ω p) μ :=
    integrable_finset_sum Finset.univ (fun p _ => h_p_int p)
  have h_sum_val :
      ∫ ω', ∑ p : ι, (a ω p - a ω' p) * u ω p ∂μ = ∑ p : ι, a ω p * u ω p := by
    rw [integral_finset_sum Finset.univ (fun p _ => h_p_int p)]
    exact Finset.sum_congr rfl (fun p _ => h_p_val p)
  calc |∑ p : ι, a ω p * u ω p|
      = |∫ ω', ∑ p : ι, (a ω p - a ω' p) * u ω p ∂μ| := by rw [h_sum_val]
    _ ≤ ∫ ω', |∑ p : ι, (a ω p - a ω' p) * u ω p| ∂μ :=
        abs_integral_le_integral_abs
  /- @proof-region region.target-node.session.b9ce59dd615e51f4 end -/

end
end Statlib.Imported

