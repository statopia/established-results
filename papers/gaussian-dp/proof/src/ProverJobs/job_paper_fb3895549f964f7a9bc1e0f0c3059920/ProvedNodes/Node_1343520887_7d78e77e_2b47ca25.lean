import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_1972840812_e9dd1907_b10fc4cc
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_2015244519_f3cf5934_a10892e4

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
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
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem gaussian_tradeoff_closed_form_7d78e77e : ∀ (μ : ℝ) (hμ : 0 ≤ μ),
    (∀ α : ℝ, 0 < α → α < 1 →
      tradeOff (ProbabilityTheory.gaussianReal 0 (1 : NNReal))
          (ProbabilityTheory.gaussianReal μ (1 : NNReal)) α
        = Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
            (Function.invFun
                Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
                (1 - α) - μ)) ∧
    tradeOff (ProbabilityTheory.gaussianReal 0 (1 : NNReal))
        (ProbabilityTheory.gaussianReal μ (1 : NNReal)) 0 = 1 ∧
    tradeOff (ProbabilityTheory.gaussianReal 0 (1 : NNReal))
        (ProbabilityTheory.gaussianReal μ (1 : NNReal)) 1 = 0 := by
  /- @proof-region region.target-node.session.edac5c6aa10afde6 begin -/
  intro μ hμ
  refine ⟨?_, ?_, ?_⟩
  · intro α hα0 hα1
    have hz :
        Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
          (Function.invFun
            Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
            (1 - α)) = 1 - α := by
      let μ0 : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
      haveI : IsProbabilityMeasure μ0 := by infer_instance
      have hcdf_eq :
          (ProbabilityTheory.cdf μ0 : ℝ → ℝ) =
            Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF := by
        funext x
        have hlim0 := ProbabilityTheory.tendsto_cdf_atBot μ0
        have hmeasure :
            μ0 (Set.Iic x) =
              ENNReal.ofReal ((ProbabilityTheory.cdf μ0 : ℝ → ℝ) x) := by
          have h0 :
              (ProbabilityTheory.cdf μ0).measure (Set.Iic x) =
                ENNReal.ofReal ((ProbabilityTheory.cdf μ0 : ℝ → ℝ) x - 0) :=
            StieltjesFunction.measure_Iic (ProbabilityTheory.cdf μ0) hlim0 x
          rw [ProbabilityTheory.measure_cdf μ0] at h0
          simpa using h0
        have hto := congrArg ENNReal.toReal hmeasure
        have hnonneg : 0 ≤ (ProbabilityTheory.cdf μ0 : ℝ → ℝ) x :=
          ProbabilityTheory.cdf_nonneg μ0 x
        simpa [Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF,
          hnonneg] using hto.symm
      have hcont :
          Continuous
            Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF := by
        have hc : Continuous (fun x => (ProbabilityTheory.cdf μ0 : ℝ → ℝ) x) :=
          Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms μ0
            (by infer_instance)
            (ProbabilityTheory.noAtoms_gaussianReal (v := (1 : NNReal)) one_ne_zero)
        rw [hcdf_eq] at hc
        exact hc
      have hatTop :
          Tendsto
            Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
            atTop (𝓝 1) := by
        have hμtop :
            Tendsto
              (fun x => (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
                (Set.Iic x))
              atTop (𝓝 (1 : ENNReal)) := by
          simpa using MeasureTheory.tendsto_measure_Iic_atTop
            (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
        have hto :
            Tendsto (ENNReal.toReal : ENNReal → ℝ) (𝓝 (1 : ENNReal)) (𝓝 1) := by
          simpa using ENNReal.tendsto_toReal (a := (1 : ENNReal)) (by simp)
        simpa [Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF]
          using hto.comp hμtop
      have hatBot :
          Tendsto
            Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
            atBot (𝓝 0) := by
        have hbot := ProbabilityTheory.tendsto_cdf_atBot μ0
        rw [hcdf_eq] at hbot
        exact hbot
      have hmem :
          1 - α ∈ Set.range
            Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF := by
        have hlt : 1 - α < 1 := by linarith
        have hpos : 0 < 1 - α := by linarith
        obtain ⟨b, hb⟩ := (hatTop.eventually (Ioi_mem_nhds hlt)).exists
        obtain ⟨a, ha⟩ := (hatBot.eventually (Iio_mem_nhds hpos)).exists
        exact intermediate_value_univ a b hcont ⟨by linarith, by linarith⟩
      exact Function.invFun_eq hmem
    exact gaussian_trade_off_interior_identity_e9dd1907 μ α hμ hα0 hα1
      (Function.invFun
        Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
        (1 - α)) hz
  · exact (gaussian_trade_off_endpoint_values_f3cf5934 μ hμ).1
  · exact (gaussian_trade_off_endpoint_values_f3cf5934 μ hμ).2
  /- @proof-region region.target-node.session.edac5c6aa10afde6 end -/

end Statlib.Imported

