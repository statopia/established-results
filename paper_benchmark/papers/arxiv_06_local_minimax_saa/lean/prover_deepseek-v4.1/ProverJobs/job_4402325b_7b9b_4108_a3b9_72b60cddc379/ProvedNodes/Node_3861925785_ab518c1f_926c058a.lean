import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1224882038_a41f4e19_c1890a1a
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2146384219_638f5b34_23cbd726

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
theorem sample_measure_uniform_total_variation_ab518c1f : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (mu : Vec d) (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_sym : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef),
    ∀ (eps : ℝ), 0 < eps → ∃ r : ℝ, 0 < r ∧
      ∀ u v : Vec d,
        (∃ t : Vec d, t ∈ localBall M ∧ u = localMean n mu t) →
        (∃ s : Vec d, s ∈ localBall M ∧ v = localMean n mu s) →
        eucNorm (u - v) < r →
        ∀ f : (Fin n → Vec d) → ℝ, Measurable f →
          (∀ x : Fin n → Vec d, |f x| ≤ 1) →
          |(∫ x : Fin n → Vec d, f x ∂(sampleMeasure n u Sigma)) -
            (∫ x : Fin n → Vec d, f x ∂(sampleMeasure n v Sigma))| < eps := by
  /- @proof-region region.target-node.session.d9e3140da530a9c3 begin -/
  intro d n hn mu M hM Sigma hSigma_sym hSigma_pd eps heps
  by_cases hd : d = 0
  · subst d
    refine ⟨1, one_pos, ?_⟩
    intro u v _ _ _ f hf hfb
    haveI : Subsingleton (Fin n → Vec 0) := inferInstance
    let x0 : Fin n → Vec 0 := fun _ i => Fin.elim0 i
    have hfun : f = fun _ => f x0 := by
      funext x
      congr 1
      exact Subsingleton.elim x x0
    rw [hfun]
    have hmat : ((1 / 2 : ℝ) • (Sigma + Sigmaᵀ)) = Sigma := by
      ext i j
      exact Fin.elim0 i
    have hpsd : ((1 / 2 : ℝ) • (Sigma + Sigmaᵀ)).PosSemidef := by
      rw [hmat]
      exact hSigma_pd.posSemidef
    have hgu : ∀ m : Vec 0,
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) Set.univ = 1 := by
      intro m
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hpsd]
      simp
    have hsm : ∀ m : Vec 0, (sampleMeasure n m Sigma) Set.univ = 1 := by
      intro m
      haveI : IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) :=
        ⟨hgu m⟩
      unfold sampleMeasure
      rw [Measure.pi_univ]
      simp [hgu]
    have hmu : (sampleMeasure n u Sigma).real Set.univ = 1 := by
      rw [measureReal_def, hsm u]
      norm_num
    have hmv : (sampleMeasure n v Sigma).real Set.univ = 1 := by
      rw [measureReal_def, hsm v]
      norm_num
    simp [hmu, hmv, heps]
  · push_neg at hd
    have hmat : ((1 / 2 : ℝ) • (Sigma + Sigmaᵀ)) = Sigma := by
      rw [hSigma_sym]
      rw [← two_smul ℝ Sigma]
      rw [smul_smul]
      norm_num
    have hpsd : ((1 / 2 : ℝ) • (Sigma + Sigmaᵀ)).PosSemidef := by
      rw [hmat]
      exact hSigma_pd.posSemidef
    have hgprob : ∀ m : Vec d, IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := by
      intro m
      constructor
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hpsd]
      have hmeas : Measurable fun y : Vec d => m + hpsd.sqrt *ᵥ y := by
        apply Continuous.measurable
        exact continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id)
      rw [Measure.map_apply hmeas MeasurableSet.univ]
      rw [Set.preimage_univ]
      rw [Measure.pi_univ]
      simp
    have hcastn : 0 < (n : ℝ) := by exact_mod_cast hn
    let eta : ℝ := eps / (2 * (n : ℝ))
    have heta : 0 < eta := by
      dsimp [eta]
      exact div_pos heps (by positivity)
    obtain ⟨delta, hdelta_pos, hdelta⟩ :=
      gaussian_vector_measure_shift_integral_uniform_a41f4e19 d (Nat.pos_of_ne_zero hd)
        Sigma hSigma_sym hSigma_pd eta heta
    refine ⟨delta, hdelta_pos, ?_⟩
    intro u v _ _ huv f hf hfb
    have h_one : ∀ g : Vec d → ℝ, Measurable g →
        (∀ x : Vec d, |g x| ≤ 1) →
        |(∫ x : Vec d, g x
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure u Sigma)) -
          (∫ x : Vec d, g x
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure v Sigma))| < eta := by
      intro g hg hgb
      have htmp := hdelta v u huv g hg hgb
      rw [abs_sub_comm]
      exact htmp
    have hprod :=
      product_measure_integral_difference_bound_638f5b34 d n hn
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure u Sigma)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure v Sigma)
        (hgprob u) (hgprob v) eta heta h_one f hf hfb
    have hnet : (n : ℝ) * eta = eps / 2 := by
      dsimp [eta]
      field_simp [ne_of_gt hcastn]
    have hlt : (n : ℝ) * eta < eps := by
      rw [hnet]
      linarith
    simpa [sampleMeasure] using lt_trans hprod hlt
  /- @proof-region region.target-node.session.d9e3140da530a9c3 end -/

end Statlib.Imported

