import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1419294298_1229dc31_9589f0d5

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
theorem sample_y_pushforward_eq_joint_sum_law_cb58aa0e : ∀ (d : ℕ) (n : ℕ) (hn : 0 < n)
    (mu : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_sym : Sigma.transpose = Sigma)
    (M : ℝ) (hM : 0 < M)
    (tau : Measure (Vec d)) (htau : Prior M tau)
    (h : Vec d → ℝ) (hh_meas : Measurable h)
    (hh_bdd : ∃ C : ℝ, ∀ y : Vec d, |h y| ≤ C),
    (∫ t : Vec d,
      (∫ x : Fin n → Vec d,
        h ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))
        ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau)
      = ∫ p : Vec d × Vec d, h (p.1 + p.2) ∂(jointMeasure Sigma tau) := by
  /- @proof-region region.target-node.session.66d9e017e541f32f begin -/
  intro d n hn mu Sigma hSigma_sym M hM tau htau h hh_meas hh_bdd
  let Y : (Fin n → Vec d) → Vec d := fun x =>
    (Real.sqrt (n : ℝ)) • (sampleMean n x - mu)
  let G : Measure (Vec d) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma
  have hY_meas : Measurable Y := by
    have hsum_cont : Continuous (fun x : Fin n → Vec d => ∑ i : Fin n, x i) :=
      continuous_finset_sum _ (fun i _ => continuous_apply i)
    have hsm_cont : Continuous (fun x : Fin n → Vec d => sampleMean n x) := by
      unfold sampleMean
      exact continuous_const.smul hsum_cont
    have hY_cont : Continuous Y := by
      unfold Y
      exact continuous_const.smul (hsm_cont.sub continuous_const)
    exact hY_cont.measurable
  have h_push : ∀ t : Vec d,
      Measure.map Y (sampleMeasure n (localMean n mu t) Sigma) =
        Measure.map (fun z : Vec d => t + z) G := by
    intro t
    exact sample_mean_pushforward_eq_gaussian_translate_1229dc31 d n hn mu t Sigma hSigma_sym
  have h_inner : ∀ t : Vec d,
      (∫ x : Fin n → Vec d, h (Y x) ∂(sampleMeasure n (localMean n mu t) Sigma)) =
        ∫ z : Vec d, h (t + z) ∂G := by
    intro t
    have hshift_meas : Measurable (fun z : Vec d => t + z) :=
      (continuous_const.add continuous_id).measurable
    calc
      (∫ x : Fin n → Vec d, h (Y x) ∂(sampleMeasure n (localMean n mu t) Sigma))
          = ∫ y : Vec d, h y ∂(Measure.map Y (sampleMeasure n (localMean n mu t) Sigma)) :=
              (MeasureTheory.integral_map hY_meas.aemeasurable hh_meas.aestronglyMeasurable).symm
      _ = ∫ y : Vec d, h y ∂(Measure.map (fun z : Vec d => t + z) G) := by
            rw [h_push t]
      _ = ∫ z : Vec d, h (t + z) ∂G :=
            MeasureTheory.integral_map hshift_meas.aemeasurable hh_meas.aestronglyMeasurable
  haveI htau_prob : IsProbabilityMeasure tau := htau.1
  have h_iter :
      (∫ t : Vec d,
        (∫ x : Fin n → Vec d,
          h ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))
          ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau)
        = ∫ t : Vec d, (∫ z : Vec d, h (t + z) ∂G) ∂tau := by
    apply integral_congr_ae
    filter_upwards with t
    simpa [Y] using h_inner t
  by_cases hPSD : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef
  · haveI hG_prob : IsProbabilityMeasure G := by
      dsimp only [G]
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hPSD]
      apply MeasureTheory.Measure.isProbabilityMeasure_map
      have hmul_cont : Continuous (fun y : Vec d => hPSD.sqrt *ᵥ y) :=
        Continuous.matrix_mulVec continuous_const continuous_id
      exact (continuous_const.add hmul_cont).measurable.aemeasurable
    have h_prod : Integrable (fun p : Vec d × Vec d => h (p.1 + p.2))
        (jointMeasure Sigma tau) := by
      rcases hh_bdd with ⟨C, hC⟩
      change Integrable (fun p : Vec d × Vec d => h (p.1 + p.2)) (Measure.prod tau G)
      have hmeas_add : Measurable (fun p : Vec d × Vec d => p.1 + p.2) :=
        (continuous_fst.add continuous_snd).measurable
      have hmeas_prod : AEStronglyMeasurable (fun p : Vec d × Vec d => h (p.1 + p.2))
          (Measure.prod tau G) :=
        (hh_meas.comp hmeas_add).aestronglyMeasurable
      refine Integrable.of_bound hmeas_prod C ?_
      filter_upwards with p
      simpa [Real.norm_eq_abs] using hC (p.1 + p.2)
    calc
      (∫ t : Vec d,
        (∫ x : Fin n → Vec d,
          h ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))
          ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau)
          = ∫ t : Vec d, (∫ z : Vec d, h (t + z) ∂G) ∂tau := h_iter
      _ = ∫ p : Vec d × Vec d, h (p.1 + p.2) ∂(jointMeasure Sigma tau) := by
            change (∫ t : Vec d, (∫ z : Vec d, h (t + z) ∂G) ∂tau) =
              ∫ p : Vec d × Vec d, h (p.1 + p.2) ∂(Measure.prod tau G)
            exact (MeasureTheory.integral_prod (fun p : Vec d × Vec d => h (p.1 + p.2))
              (by simpa [G, jointMeasure] using h_prod)).symm
  · have hG0 : G = 0 := by
      dsimp only [G]
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      exact dif_neg hPSD
    calc
      (∫ t : Vec d,
        (∫ x : Fin n → Vec d,
          h ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))
          ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau)
          = ∫ t : Vec d, (∫ z : Vec d, h (t + z) ∂G) ∂tau := h_iter
      _ = 0 := by
            rw [hG0]
            simp
      _ = ∫ p : Vec d × Vec d, h (p.1 + p.2) ∂(jointMeasure Sigma tau) := by
            change 0 = ∫ p : Vec d × Vec d, h (p.1 + p.2) ∂(Measure.prod tau G)
            rw [hG0, MeasureTheory.Measure.prod_zero, MeasureTheory.integral_zero_measure]
  /- @proof-region region.target-node.session.66d9e017e541f32f end -/

end Statlib.Imported

