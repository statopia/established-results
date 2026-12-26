import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3859693141_c45f49f2_983ff05a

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
theorem sample_sufficiency_against_posterior_mean_factor_cda789f1 : ∀ (d n : ℕ) (hn : 0 < n)
    (mu : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (M : ℝ) (hM : 0 < M)
    (tau : Measure (Vec d)) (htau : Prior M tau)
    (g : Vec d → Vec d)
    (hg_meas : Measurable g)
    (hg_bound : ∀ (y : Vec d) (k : Fin d), |g y k| ≤ M)
    (hpost : (fun p : Vec d × Vec d =>
        condExp (posteriorSigma d) (jointMeasure Sigma tau)
          (fun p : Vec d × Vec d => p.1) p) =ᵐ[jointMeasure Sigma tau]
      (fun p : Vec d × Vec d => g (p.1 + p.2)))
    (phi : (Fin n → Vec d) → ℝ) (hphi_meas : Measurable phi)
    (C : ℝ) (hphi_bound : ∀ x : Fin n → Vec d, |phi x| ≤ C)
    (j : Fin d),
    (∫ t : Vec d,
        (∫ x : Fin n → Vec d, phi x * t j
          ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau) =
      (∫ t : Vec d,
        (∫ x : Fin n → Vec d,
          phi x * (g ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))) j
          ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau) ∧
    Integrable (fun t : Vec d =>
        ∫ x : Fin n → Vec d, phi x * t j
          ∂(sampleMeasure n (localMean n mu t) Sigma)) tau ∧
    Integrable (fun t : Vec d =>
        ∫ x : Fin n → Vec d,
          phi x * (g ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu))) j
          ∂(sampleMeasure n (localMean n mu t) Sigma)) tau := by
  /- @proof-region region.target-node.session.a8a025c3a5c7648c begin -/
  intro d n hn mu Sigma hSigma_symm M hM tau htau g hg_meas hg_bound hpost
    phi hphi_meas C hphi_bound j
  have hres :=
    gaussian_sample_residual_averaging_c45f49f2 d n hn mu Sigma hSigma_symm
      phi hphi_meas C hphi_bound
  rcases hres with ⟨Psi, hPsi_meas, hPsi_bound, hPsi⟩
  let G : Measure (Vec d) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma
  haveI : IsProbabilityMeasure tau := htau.1
  haveI : IsFiniteMeasure G := by
    dsimp [G, Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure]
    split_ifs with h
    · infer_instance
    · infer_instance
  have hg_j_meas : Measurable (fun y : Vec d => g y j) :=
    (measurable_pi_apply j).comp hg_meas
  have hinner1 (t : Vec d) :
      (∫ x : Fin n → Vec d,
          phi x * t j
          ∂(sampleMeasure n (localMean n mu t) Sigma)) =
        (∫ z : Vec d, Psi (t + z) * t j ∂G) :=
    (hPsi t (fun _ : Vec d => t j) measurable_const ⟨|t j|, fun _ => le_rfl⟩).2.2
  have hinner2 (t : Vec d) :
      (∫ x : Fin n → Vec d,
          phi x * g ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu)) j
          ∂(sampleMeasure n (localMean n mu t) Sigma)) =
        (∫ z : Vec d, Psi (t + z) * g (t + z) j ∂G) :=
    (hPsi t (fun y : Vec d => g y j) hg_j_meas ⟨M, fun y => hg_bound y j⟩).2.2
  have heucNorm_meas : Measurable (fun t : Vec d => eucNorm t) := by
    apply Continuous.measurable
    unfold eucNorm eucDot
    fun_prop
  have hball_meas : MeasurableSet (localBall (d := d) M) := by
    exact measurableSet_le heucNorm_meas measurable_const
  have hcompl_ball : tau (localBall (d := d) M)ᶜ = 0 := by
    rw [measure_compl hball_meas (measure_ne_top tau (localBall (d := d) M))]
    simp [htau.2]
  have hae_ball_tau : ∀ᵐ t ∂tau, t ∈ localBall (d := d) M := by
    rw [MeasureTheory.ae_iff]
    simpa using hcompl_ball
  have hprod_ball : ∀ᵐ p ∂(tau.prod G), p.1 ∈ localBall M := by
    have hmeas_prod : MeasurableSet
        {p : Vec d × Vec d | p.1 ∈ localBall (d := d) M} :=
      hball_meas.preimage measurable_fst
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas_prod]
    filter_upwards [hae_ball_tau] with t ht
    exact Filter.Eventually.of_forall (fun _ => ht)
  have hcoord_bound {t : Vec d} (ht : t ∈ localBall (d := d) M) (k : Fin d) :
      |t k| ≤ M := by
    have hsq : (t k) ^ 2 ≤ eucDot t t := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ t i * t i :=
        fun i _ => mul_self_nonneg (t i)
      have hsingle := Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Fin d => t i * t i) (a := k) hnonneg (Finset.mem_univ k)
      simpa [pow_two, eucDot] using hsingle
    calc
      |t k| = Real.sqrt ((t k) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (eucDot t t) := Real.sqrt_le_sqrt hsq
      _ = eucNorm t := rfl
      _ ≤ M := ht
  have hsum_meas : Measurable (fun p : Vec d × Vec d => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hPsi_sum_meas : Measurable (fun p : Vec d × Vec d => Psi (p.1 + p.2)) :=
    hPsi_meas.comp hsum_meas
  have hg_sum_meas : Measurable (fun p : Vec d × Vec d => g (p.1 + p.2) j) :=
    hg_j_meas.comp hsum_meas
  have hP_meas : Measurable
      (fun p : Vec d × Vec d => Psi (p.1 + p.2) * p.1 j) :=
    hPsi_sum_meas.mul ((measurable_pi_apply j).comp measurable_fst)
  have hQ_meas : Measurable
      (fun p : Vec d × Vec d => Psi (p.1 + p.2) * g (p.1 + p.2) j) :=
    hPsi_sum_meas.mul hg_sum_meas
  have hPint : Integrable
      (fun p : Vec d × Vec d => Psi (p.1 + p.2) * p.1 j) (tau.prod G) := by
    apply MeasureTheory.Integrable.of_bound hP_meas.aestronglyMeasurable (|C| * M)
    filter_upwards [hprod_ball] with p hp
    have hPsi_abs : |Psi (p.1 + p.2)| ≤ |C| :=
      le_trans (hPsi_bound (p.1 + p.2)) (le_abs_self C)
    have hleft_abs : |p.1 j| ≤ M := hcoord_bound hp j
    have hmul := mul_le_mul hPsi_abs hleft_abs (abs_nonneg _) (abs_nonneg C)
    simpa [Real.norm_eq_abs, abs_mul] using hmul
  have hQint : Integrable
      (fun p : Vec d × Vec d => Psi (p.1 + p.2) * g (p.1 + p.2) j) (tau.prod G) := by
    apply MeasureTheory.Integrable.of_bound hQ_meas.aestronglyMeasurable (|C| * M)
    filter_upwards with p
    have hPsi_abs : |Psi (p.1 + p.2)| ≤ |C| :=
      le_trans (hPsi_bound (p.1 + p.2)) (le_abs_self C)
    have hg_abs : |g (p.1 + p.2) j| ≤ M := hg_bound (p.1 + p.2) j
    have hmul := mul_le_mul hPsi_abs hg_abs (abs_nonneg _) (abs_nonneg C)
    simpa [Real.norm_eq_abs, abs_mul] using hmul
  have hFub1 :
      (∫ t : Vec d, ∫ z : Vec d, Psi (t + z) * t j ∂G ∂tau) =
        ∫ p : Vec d × Vec d, Psi (p.1 + p.2) * p.1 j ∂(tau.prod G) := by
    exact (MeasureTheory.integral_prod (μ := tau) (ν := G)
      (fun p : Vec d × Vec d => Psi (p.1 + p.2) * p.1 j) hPint).symm
  have hFub2 :
      (∫ t : Vec d, ∫ z : Vec d, Psi (t + z) * g (t + z) j ∂G ∂tau) =
        ∫ p : Vec d × Vec d, Psi (p.1 + p.2) * g (p.1 + p.2) j ∂(tau.prod G) := by
    exact (MeasureTheory.integral_prod (μ := tau) (ν := G)
      (fun p : Vec d × Vec d => Psi (p.1 + p.2) * g (p.1 + p.2) j) hQint).symm
  have hIntCoordJ (k : Fin d) :
      Integrable (fun p : Vec d × Vec d => p.1 k) (tau.prod G) := by
    apply MeasureTheory.Integrable.of_bound
      (((measurable_pi_apply k).comp measurable_fst).aestronglyMeasurable) M
    filter_upwards [hprod_ball] with p hp
    simpa [Real.norm_eq_abs] using hcoord_bound hp k
  have hIntFstJ : Integrable (fun p : Vec d × Vec d => p.1) (tau.prod G) := by
    rw [MeasureTheory.integrable_pi_iff]
    exact hIntCoordJ
  have hm_le : posteriorSigma d ≤ (inferInstance : MeasurableSpace (Vec d × Vec d)) :=
    (measurable_fst.add measurable_snd).comap_le
  have hcomm := ContinuousLinearMap.comp_condExp_comm
    (μ := tau.prod G) (m := posteriorSigma d) hIntFstJ
    (ContinuousLinearMap.proj j)
  have hpostj :
      (fun p : Vec d × Vec d =>
        (condExp (posteriorSigma d) (tau.prod G) (fun p => p.1) p) j)
        =ᵐ[tau.prod G] fun p => g (p.1 + p.2) j := by
    have hpost' : (fun p : Vec d × Vec d =>
        condExp (posteriorSigma d) (tau.prod G) (fun p => p.1) p)
        =ᵐ[tau.prod G] fun p => g (p.1 + p.2) := by
      simpa [jointMeasure, G] using hpost
    filter_upwards [hpost'] with p hp
    exact congrFun hp j
  have hcondj :
      condExp (posteriorSigma d) (tau.prod G) (fun p : Vec d × Vec d => p.1 j)
        =ᵐ[tau.prod G] fun p => g (p.1 + p.2) j :=
    hcomm.symm.trans hpostj
  have hsum_post_meas : Measurable[posteriorSigma d]
      (fun p : Vec d × Vec d => p.1 + p.2) := by
    change Measurable[MeasurableSpace.comap (fun p : Vec d × Vec d => p.1 + p.2)
      (inferInstance : MeasurableSpace (Vec d))] (fun p : Vec d × Vec d => p.1 + p.2)
    rw [measurable_iff_comap_le]
  have hw_post_meas : Measurable[posteriorSigma d]
      (fun p : Vec d × Vec d => Psi (p.1 + p.2)) :=
    hPsi_meas.comp hsum_post_meas
  have hw_strong : @StronglyMeasurable (Vec d × Vec d) ℝ _ (posteriorSigma d)
      (fun p : Vec d × Vec d => Psi (p.1 + p.2)) :=
    hw_post_meas.stronglyMeasurable
  have hfg_int : Integrable
      ((fun p : Vec d × Vec d => p.1 j) *
        (fun p : Vec d × Vec d => Psi (p.1 + p.2))) (tau.prod G) := by
    apply hPint.congr
    filter_upwards with p
    simp [Pi.mul_apply, mul_comm]
  have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_right
    (m := posteriorSigma d) (mΩ := (inferInstance : MeasurableSpace (Vec d × Vec d)))
    (μ := tau.prod G)
    (f := fun p : Vec d × Vec d => p.1 j)
    (g := fun p : Vec d × Vec d => Psi (p.1 + p.2))
    hw_strong hfg_int (hIntCoordJ j)
  have hce :
      (∫ p : Vec d × Vec d, Psi (p.1 + p.2) * p.1 j ∂(tau.prod G)) =
        ∫ p : Vec d × Vec d, Psi (p.1 + p.2) * g (p.1 + p.2) j ∂(tau.prod G) := by
    calc
      (∫ p : Vec d × Vec d, Psi (p.1 + p.2) * p.1 j ∂(tau.prod G)) =
          ∫ p : Vec d × Vec d,
            ((fun p : Vec d × Vec d => p.1 j) *
              (fun p : Vec d × Vec d => Psi (p.1 + p.2))) p ∂(tau.prod G) := by
        apply integral_congr_ae
        filter_upwards with p
        simp [Pi.mul_apply, mul_comm]
      _ = ∫ p : Vec d × Vec d,
            condExp (posteriorSigma d) (tau.prod G)
              ((fun p : Vec d × Vec d => p.1 j) *
                (fun p : Vec d × Vec d => Psi (p.1 + p.2))) p ∂(tau.prod G) := by
        rw [MeasureTheory.integral_condExp hm_le]
      _ = ∫ p : Vec d × Vec d,
            (condExp (posteriorSigma d) (tau.prod G) (fun p : Vec d × Vec d => p.1 j) p) *
              Psi (p.1 + p.2) ∂(tau.prod G) := by
        apply integral_congr_ae
        exact hpull
      _ = ∫ p : Vec d × Vec d,
            g (p.1 + p.2) j * Psi (p.1 + p.2) ∂(tau.prod G) := by
        apply integral_congr_ae
        filter_upwards [hcondj] with p hp
        rw [hp]
      _ = ∫ p : Vec d × Vec d, Psi (p.1 + p.2) * g (p.1 + p.2) j ∂(tau.prod G) := by
        apply integral_congr_ae
        filter_upwards with p
        exact mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · calc
      (∫ t : Vec d,
          (∫ x : Fin n → Vec d, phi x * t j
            ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau) =
          ∫ t : Vec d, ∫ z : Vec d, Psi (t + z) * t j ∂G ∂tau := by
        apply integral_congr_ae
        filter_upwards with t
        exact hinner1 t
      _ = ∫ p : Vec d × Vec d, Psi (p.1 + p.2) * p.1 j ∂(tau.prod G) := hFub1
      _ = ∫ p : Vec d × Vec d,
            Psi (p.1 + p.2) * g (p.1 + p.2) j ∂(tau.prod G) := hce
      _ = ∫ t : Vec d, ∫ z : Vec d, Psi (t + z) * g (t + z) j ∂G ∂tau := hFub2.symm
      _ = ∫ t : Vec d,
            (∫ x : Fin n → Vec d,
              phi x * g ((Real.sqrt (n : ℝ)) • (sampleMean n x - mu)) j
              ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau := by
        apply integral_congr_ae
        filter_upwards with t
        exact (hinner2 t).symm
  · apply (hPint.integral_prod_left).congr
    filter_upwards with t
    exact (hinner1 t).symm
  · apply (hQint.integral_prod_left).congr
    filter_upwards with t
    exact (hinner2 t).symm
  /- @proof-region region.target-node.session.a8a025c3a5c7648c end -/

end Statlib.Imported

