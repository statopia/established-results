import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1391939989_608a7316_4272ee61
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2199592628_2cf2236f_05748449
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2332563088_37a3893d_adf0a728
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3242490913_e38292b1_8f461785

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379


open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem fixed_tau_bayes_risk_lower_bound_3e816161 : ∀ (d : ℕ) (H Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hH_sym : H.transpose = H)
    (hH_psd : H.PosSemidef)
    (hSigma_sym : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef)
    (tau eps : ℝ) (htau : 0 < tau) (heps : 0 < eps),
    ∀ᶠ M : ℝ in atTop,
      (tau ^ 2 / (1 + tau ^ 2)) * Matrix.trace (Sigma * H) - eps ≤
        BayesRisk M Sigma H := by
  /- @proof-region region.target-node.session.636252709be66a59 begin -/
  classical
  intro d H Sigma hH_sym hH_psd hSigma_sym hSigma_pd tau eps htau heps
  set nu : Measure (Vec d) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      (0 : Vec d) ((tau ^ 2) • Sigma) with hnu_def
  have hnu := gaussian_vector_ball_positive_and_square_608a7316
    d Sigma hSigma_sym hSigma_pd (tau ^ 2) (pow_pos htau 2) nu hnu_def
  have hnu_prob : IsProbabilityMeasure nu := hnu.1
  have hnu_int : Integrable (fun t : Vec d => (eucNorm t) ^ 2) nu := hnu.2.1
  have hball_pos : ∀ M : ℝ, 0 < M → 0 < nu (localBall M) := hnu.2.2.1
  have hnuZ := gaussian_vector_ball_positive_and_square_608a7316
    d Sigma hSigma_sym hSigma_pd (1 : ℝ) one_pos
    (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      (0 : Vec d) Sigma) (by simp)
  have hnuZ_prob :
      IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := hnuZ.1
  obtain ⟨C_H, hC_H_nonneg, hC_H_bound, hcompare⟩ :=
    truncated_bayes_risk_comparison_with_tail_37a3893d d H hH_sym hH_psd
  let tail : ℝ → ℝ := fun M => 4 * C_H *
    ∫ t : Vec d, (if M < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ)) ∂nu
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    haveI : IsProbabilityMeasure nu := hnu_prob
    have hcont : Continuous (fun t : Vec d => eucNorm t) := by
      unfold eucNorm eucDot
      fun_prop
    have hmeasSet : ∀ r : ℝ,
        MeasurableSet {t : Vec d | r < eucNorm t} := by
      intro r
      exact measurableSet_lt measurable_const hcont.measurable
    have hint : ∀ r : ℝ,
        Integrable (fun t : Vec d =>
          if r < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ)) nu := by
      intro r
      have h := hnu_int.indicator (hmeasSet r)
      simpa [Set.indicator] using h
    have hzero : Integrable (fun _ : Vec d => (0 : ℝ)) nu :=
      integrable_zero (Vec d) ℝ nu
    have hlim : ∀ᵐ t ∂nu,
        Tendsto (fun r : ℝ =>
          if r < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ))
          atTop (𝓝 0) := by
      filter_upwards with t
      have hfg : (fun _ : ℝ => (0 : ℝ)) =ᶠ[atTop]
          (fun r : ℝ => if r < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (eucNorm t)] with r hr
        have hnr : ¬ r < eucNorm t := not_lt.mpr (le_of_lt hr)
        simp [hnr]
      exact tendsto_const_nhds.congr' hfg
    have hdom : ∃ G : Vec d → ℝ, Integrable G nu ∧ (∀ t, 0 ≤ G t) ∧
        (∀ r : ℝ, ∀ᵐ t ∂nu,
          |if r < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ)| ≤ G t) := by
      refine ⟨fun t : Vec d => (eucNorm t) ^ 2, hnu_int, ?_, ?_⟩
      · intro t
        exact sq_nonneg _
      · intro r
        filter_upwards with t
        by_cases hr : r < eucNorm t
        · simp [hr, abs_of_nonneg (sq_nonneg (eucNorm t))]
        · simp [hr, sq_nonneg (eucNorm t)]
    have hDCT := (statopia_math_node_2199592628_2cf2236f (μ := nu)).2
    have hlim_int : Tendsto
        (fun r : ℝ => ∫ t : Vec d,
          (if r < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ)) ∂nu)
        atTop (𝓝 0) := by
      have h := hDCT
        (fun r : ℝ => fun t : Vec d =>
          if r < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ))
        (fun _ : Vec d => (0 : ℝ))
        hint hzero hlim hdom
      simpa using h
    have hconst : Tendsto (fun _ : ℝ => 4 * C_H) atTop (𝓝 (4 * C_H)) :=
      tendsto_const_nhds
    have hmul := hconst.mul hlim_int
    simpa [tail] using hmul
  have hev_tail : ∀ᶠ M : ℝ in atTop, |tail M| < eps := by
    have h := (Metric.tendsto_nhds.mp htail_tendsto) eps heps
    filter_upwards [h] with M hM
    simpa [Real.dist_eq] using hM
  filter_upwards [hev_tail, eventually_gt_atTop (0 : ℝ)] with M htail hM
  have hM_comp := (hcompare Sigma hnuZ_prob nu hnu_prob hnu_int M hM (hball_pos M hM)).2
  have hpost : posteriorRisk Sigma H nu =
      (tau ^ 2 / (1 + tau ^ 2)) * Matrix.trace (Sigma * H) := by
    rw [hnu_def]
    exact gaussian_prior_posterior_risk_e38292b1
      d H Sigma hH_sym hH_psd hSigma_sym hSigma_pd tau htau
  have htail_lt : tail M < eps := (abs_lt.mp htail).2
  linarith
  /- @proof-region region.target-node.session.636252709be66a59 end -/

end Statlib.Imported

