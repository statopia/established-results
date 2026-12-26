import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3006505871_cb58aa0e_aa67f540
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3034886395_cda789f1_dcdb42bc
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3597993359_30857a27_f78aa77d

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
theorem gaussian_sample_sufficiency_posterior_factor_10b0b6f4 : ∀ (d : ℕ) (n : ℕ) (hn : 0 < n) (mu : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hSigma : Sigma.transpose = Sigma)
    (M : ℝ) (hM : 0 < M) (tau : Measure (Vec d)) (htau : Prior M tau),
    ∃ g : Vec d → Vec d, Measurable g ∧
      (∀ᵐ p : Vec d × Vec d ∂(jointMeasure Sigma tau),
        condExp (posteriorSigma d) (jointMeasure Sigma tau)
          (fun q : Vec d × Vec d => q.1) p = g (p.1 + p.2)) ∧
      (∀ (phi : (Fin n → Vec d) → ℝ), Measurable phi →
        (∃ C : ℝ, ∀ x : Fin n → Vec d, |phi x| ≤ C) →
        ∀ j : Fin d,
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              phi x * t j
              ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau) =
          (∫ t : Vec d,
            ∫ x : Fin n → Vec d,
              phi x *
                (g ((Real.sqrt (n : ℝ)) •
                  (sampleMean n x - mu))) j
              ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau)) ∧
      (∀ (h : Vec d → ℝ), Measurable h →
        (∃ C : ℝ, ∀ y : Vec d, |h y| ≤ C) →
        (∫ t : Vec d,
          ∫ x : Fin n → Vec d,
            h ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))
            ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau) =
        ∫ p : Vec d × Vec d,
          h (p.1 + p.2) ∂(jointMeasure Sigma tau)) ∧
      (∀ j : Fin d,
        (∫⁻ t : Vec d,
          ∫⁻ x : Fin n → Vec d,
            ENNReal.ofReal
              |(g ((Real.sqrt (n : ℝ)) •
                (sampleMean n x - mu))) j|
            ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau) < ⊤) := by
  /- @proof-region region.target-node.session.99187c21a99e94e6 begin -/
  intro d n hn mu Sigma hSigma M hM tau htau
  obtain ⟨g, hg_meas, hpost, hg_bound⟩ :=
    posterior_cond_exp_measurable_bounded_factor_30857a27 d M hM Sigma hSigma tau htau
  refine ⟨g, hg_meas, ?_, ?_, ?_, ?_⟩
  · simpa [Filter.EventuallyEq] using hpost
  · intro phi hphi_meas hphi_bdd j
    rcases hphi_bdd with ⟨C, hC⟩
    exact (sample_sufficiency_against_posterior_mean_factor_cda789f1
      d n hn mu Sigma hSigma M hM tau htau g hg_meas hg_bound hpost
      phi hphi_meas C hC j).1
  · intro h hh_meas hh_bdd
    exact sample_y_pushforward_eq_joint_sum_law_cb58aa0e
      d n hn mu Sigma hSigma M hM tau htau h hh_meas hh_bdd
  · intro j
    haveI : IsProbabilityMeasure tau := htau.1
    have h_inner_le : ∀ t : Vec d,
        (∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal
            |(g ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))) j|
          ∂(sampleMeasure n (localMean n mu t) Sigma))
        ≤ ENNReal.ofReal M := by
      intro t
      have hvol : (sampleMeasure n (localMean n mu t) Sigma) Set.univ = 0 ∨
          (sampleMeasure n (localMean n mu t) Sigma) Set.univ = 1 := by
        classical
        by_cases hPS : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef
        · right
          have hfm : Measurable (fun y : Vec d =>
              localMean n mu t + hPS.sqrt *ᵥ y) := by fun_prop
          have hmap_prob : IsProbabilityMeasure
              (Measure.map (fun y : Vec d =>
                localMean n mu t + hPS.sqrt *ᵥ y)
                (Measure.pi fun _ : Fin d => gaussianReal 0 1)) := by
            constructor
            rw [MeasureTheory.Measure.map_apply hfm MeasurableSet.univ]
            simp
          have hfactor_prob : ∀ _ : Fin n,
              IsProbabilityMeasure
                (if h : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef then
                  Measure.map (fun y : Vec d =>
                      localMean n mu t + h.sqrt *ᵥ y)
                    (Measure.pi fun _ : Fin d => gaussianReal 0 1)
                else 0) := by
            intro _
            rw [dif_pos hPS]
            exact hmap_prob
          haveI : ∀ i : Fin n, IsProbabilityMeasure
              (if h : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef then
                Measure.map (fun y : Vec d =>
                    localMean n mu t + h.sqrt *ᵥ y)
                  (Measure.pi fun _ : Fin d => gaussianReal 0 1)
              else 0) := hfactor_prob
          unfold sampleMeasure
          unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          rw [show (fun _ : Fin n =>
              if h : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef then
                Measure.map (fun y : Vec d =>
                    localMean n mu t + h.sqrt *ᵥ y)
                  (Measure.pi fun _ : Fin d => gaussianReal 0 1)
              else (0 : Measure (Vec d))) =
              (fun _ : Fin n =>
                Measure.map (fun y : Vec d =>
                    localMean n mu t + hPS.sqrt *ᵥ y)
                  (Measure.pi fun _ : Fin d => gaussianReal 0 1)) by
            funext _
            exact dif_pos hPS]
          rw [MeasureTheory.Measure.pi_univ]
          simp
        · left
          unfold sampleMeasure
          unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          rw [show (fun _ : Fin n =>
              if h : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef then
                Measure.map (fun y : Vec d =>
                    localMean n mu t + h.sqrt *ᵥ y)
                  (Measure.pi fun _ : Fin d => gaussianReal 0 1)
              else (0 : Measure (Vec d))) =
              (fun _ : Fin n => (0 : Measure (Vec d))) by
            funext _
            exact dif_neg hPS]
          rw [MeasureTheory.Measure.pi_univ]
          exact Finset.prod_eq_zero
            (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by simp)
      calc
        (∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal
            |(g ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))) j|
          ∂(sampleMeasure n (localMean n mu t) Sigma))
            ≤ ∫⁻ _x : Fin n → Vec d, ENNReal.ofReal M
              ∂(sampleMeasure n (localMean n mu t) Sigma) := by
                apply MeasureTheory.lintegral_mono
                intro x
                exact ENNReal.ofReal_le_ofReal (hg_bound _ j)
        _ = ENNReal.ofReal M *
              (sampleMeasure n (localMean n mu t) Sigma) Set.univ := by
                rw [MeasureTheory.lintegral_const]
        _ ≤ ENNReal.ofReal M := by
              rcases hvol with hvol0 | hvol1
              · simp [hvol0]
              · simp [hvol1]
    calc
      (∫⁻ t : Vec d,
        ∫⁻ x : Fin n → Vec d,
          ENNReal.ofReal
            |(g ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))) j|
          ∂(sampleMeasure n (localMean n mu t) Sigma) ∂tau)
          ≤ ∫⁻ _t : Vec d, ENNReal.ofReal M ∂tau := by
            apply MeasureTheory.lintegral_mono
            intro t
            exact h_inner_le t
      _ = ENNReal.ofReal M * tau Set.univ := by
            rw [MeasureTheory.lintegral_const]
      _ = ENNReal.ofReal M := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  /- @proof-region region.target-node.session.99187c21a99e94e6 end -/

end Statlib.Imported

