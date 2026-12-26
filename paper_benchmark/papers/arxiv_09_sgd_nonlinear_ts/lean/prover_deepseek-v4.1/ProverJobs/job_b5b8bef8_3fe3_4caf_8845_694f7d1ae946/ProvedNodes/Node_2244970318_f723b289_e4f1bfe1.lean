import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem e_lp_norm_tendsto_integral_bounded_continuous_f723b289 : ∀ {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (p : ℝ) (hp : 0 < p)
    (Y : ℕ → Ω → Vec d) (Ylim : Ω → Vec d)
    (hY_meas : ∀ n : ℕ, AEMeasurable (Y n) μΩ)
    (hYlim_meas : AEMeasurable Ylim μΩ)
    (hconv : Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => Y n ω - Ylim ω) (ENNReal.ofReal p) μΩ) atTop (𝓝 0)),
    ∀ f : BoundedContinuousFunction (Vec d) ℝ,
      Tendsto (fun n : ℕ => ∫ ω, f (Y n ω) ∂μΩ) atTop
        (𝓝 (∫ ω, f (Ylim ω) ∂μΩ)) := by
  /- @proof-region region.target-node.session.8f6e50fa277db517 begin -/
  intro d hd Ω hΩ μΩ hprob p hp Y Ylim hY_meas hYlim_meas hconv f
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hY_as : ∀ n : ℕ, AEStronglyMeasurable (Y n) μΩ := fun n =>
    (hY_meas n).aestronglyMeasurable
  have hYlim_as : AEStronglyMeasurable Ylim μΩ := hYlim_meas.aestronglyMeasurable
  have hTi : TendstoInMeasure μΩ Y atTop Ylim := by
    exact tendstoInMeasure_of_tendsto_eLpNorm hp0 hY_as hYlim_as hconv
  have hf_meas : Measurable f := f.continuous.measurable
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hconv_ns : Tendsto (fun k : ℕ =>
      eLpNorm (fun ω => Y (ns k) ω - Ylim ω) (ENNReal.ofReal p) μΩ) atTop (𝓝 0) :=
    hconv.comp hns
  have hYns_as : ∀ k : ℕ, AEStronglyMeasurable (Y (ns k)) μΩ := fun k =>
    hY_as (ns k)
  have hTi_ns : TendstoInMeasure μΩ (fun k : ℕ => Y (ns k)) atTop Ylim := by
    exact tendstoInMeasure_of_tendsto_eLpNorm hp0 hYns_as hYlim_as hconv_ns
  obtain ⟨ms, _hms_mono, hms_ae⟩ := hTi_ns.exists_seq_tendsto_ae
  have hF_as : ∀ i : ℕ,
      AEStronglyMeasurable (fun ω => f (Y (ns (ms i)) ω)) μΩ := fun i =>
    (hf_meas.comp_aemeasurable (hY_meas (ns (ms i)))).aestronglyMeasurable
  have hbound_int : Integrable (fun _ : Ω => ‖f‖) μΩ := integrable_const ‖f‖
  have hF_bound : ∀ i : ℕ,
      ∀ᵐ ω ∂μΩ, ‖(fun ω => f (Y (ns (ms i)) ω)) ω‖ ≤ ‖f‖ := by
    intro i
    filter_upwards with ω
    exact BoundedContinuousFunction.norm_coe_le_norm f _
  have hF_ae : ∀ᵐ ω ∂μΩ,
      Tendsto (fun i : ℕ => f (Y (ns (ms i)) ω)) atTop (𝓝 (f (Ylim ω))) :=
    hms_ae.mono (fun ω hω =>
      (f.continuous.tendsto (Ylim ω)).comp hω)
  have hinter : Tendsto (fun i : ℕ => ∫ ω, f (Y (ns (ms i)) ω) ∂μΩ) atTop
      (𝓝 (∫ ω, f (Ylim ω) ∂μΩ)) :=
    tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖f‖)
      hF_as hbound_int hF_bound hF_ae
  exact ⟨ms, hinter⟩
  /- @proof-region region.target-node.session.8f6e50fa277db517 end -/

end Statlib.Imported

