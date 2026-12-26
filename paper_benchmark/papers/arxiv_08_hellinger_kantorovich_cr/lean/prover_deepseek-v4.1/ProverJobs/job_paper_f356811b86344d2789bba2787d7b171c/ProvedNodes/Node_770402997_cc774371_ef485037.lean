import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_4163176650_a2395d2c_3c48ddfa

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem transport_source_weak_time_measurability_cc774371 : ∀ {m : ℕ}
    (lam : ℝ)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1, μ r ≪ (volume : Measure (DataSpace m)))
    (hsol : SolvesTransportSource lam μ ξ v),
    ∀ φ : DataSpace m → ℝ,
      Measurable φ →
      (∃ M : ℝ, ∀ x : DataSpace m, |φ x| ≤ M) →
      Measurable (fun r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1} =>
        ∫ x : DataSpace m, φ x ∂(μ (r : ℝ))) := by
  /- @proof-region region.target-node.session.b732e7d2dbc88538 begin -/
  intro m lam μ ξ v hprob hmu_ac hsol φ hφ hbd
  rcases hbd with ⟨M, hM⟩
  rcases smooth_compact_ae_approx_bounded_measurable_a2395d2c m φ hφ M hM with
    ⟨ψ, hψ_smooth, hψ_bound, hψ_ae⟩
  have hmeas_smooth :
      ∀ n : ℕ, Measurable (fun r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1} =>
        ∫ x : DataSpace m, ψ n x ∂(μ (r : ℝ))) := by
    intro n
    have hac : AbsolutelyContinuousOnInterval
        (fun t : ℝ => ∫ x : DataSpace m, ψ n x ∂(μ t)) 0 1 :=
      (hsol.2 (ψ n) (hψ_smooth n)).1
    have hcont : ContinuousOn (fun t : ℝ => ∫ x : DataSpace m, ψ n x ∂(μ t))
        (Set.Icc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hac.continuousOn
    exact (continuousOn_iff_continuous_restrict.mp hcont).measurable
  have hconv : ∀ r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1},
      Tendsto (fun n : ℕ => ∫ x : DataSpace m, ψ n x ∂(μ (r : ℝ)))
        atTop (𝓝 (∫ x : DataSpace m, φ x ∂(μ (r : ℝ)))) := by
    intro r
    haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
    have hae_mu : ∀ᵐ x : DataSpace m ∂(μ (r : ℝ)),
        Tendsto (fun n : ℕ => ψ n x) atTop (𝓝 (φ x)) :=
      (hmu_ac (r : ℝ) r.2).ae_le hψ_ae
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n x => ψ n x) (f := φ) (bound := fun _ => M + 1) ?_ ?_ ?_ hae_mu
    · intro n
      exact ((hψ_smooth n).1.continuous.aestronglyMeasurable)
    · exact MeasureTheory.integrable_const (M + 1)
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact hψ_bound n x
  exact measurable_of_tendsto_metrizable hmeas_smooth (tendsto_pi_nhds.mpr hconv)
  /- @proof-region region.target-node.session.b732e7d2dbc88538 end -/

end Statlib.Imported

