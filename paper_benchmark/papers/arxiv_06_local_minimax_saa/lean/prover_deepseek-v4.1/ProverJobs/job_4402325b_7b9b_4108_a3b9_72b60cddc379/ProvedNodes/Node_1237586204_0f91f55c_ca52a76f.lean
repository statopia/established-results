import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3871931237_5b86be91_86b8f759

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
theorem truncated_prior_clipped_conditional_mean_0f91f55c : ∀ (d : ℕ)
    (H Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : H.transpose = H)
    (hH_psd : H.PosSemidef)
    (hSigma_prob :
      IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma))
    (C_H : ℝ)
    (hC_H_nonneg : 0 ≤ C_H)
    (hC_H_bound : ∀ v : Vec d, eucDot v (H.mulVec v) ≤ C_H * (eucNorm v) ^ 2)
    (nu : Measure (Vec d))
    (hnu_prob : IsProbabilityMeasure nu)
    (hnu_sq : Integrable (fun t : Vec d => (eucNorm t) ^ 2) nu)
    (M : ℝ)
    (hM_pos : 0 < M)
    (hball_pos : 0 < nu (localBall M))
    (piM : Measure (Vec d))
    (hpiM : piM = (nu (localBall M))⁻¹ • nu.restrict (localBall M))
    (m : Vec d × Vec d → Vec d)
    (hm_meas :
      @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
        (inferInstance : MeasurableSpace (Vec d)) m)
    (hm_cond : ∀ᵐ p ∂(jointMeasure Sigma piM),
      m p = condExp (posteriorSigma d) (jointMeasure Sigma piM)
        (fun q : Vec d × Vec d => q.1) p)
    (g : Vec d × Vec d → Vec d)
    (hg : ∀ p : Vec d × Vec d,
      g p = if eucNorm (m p) ≤ M then m p
        else (M / eucNorm (m p)) • m p),
    Prior M piM ∧
    Integrable (fun t : Vec d => (eucNorm t) ^ 2) piM ∧
    Integrable
      (fun p : Vec d × Vec d =>
        eucDot (p.1 - m p) (H.mulVec (p.1 - m p)))
      (jointMeasure Sigma piM) ∧
    0 ≤ posteriorRisk Sigma H piM ∧
    0 ≤ BayesRisk M Sigma H ∧
    posteriorRisk Sigma H piM ≤ BayesRisk M Sigma H ∧
    posteriorRisk Sigma H piM ≤ C_H * M ^ 2 ∧
    @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
      (inferInstance : MeasurableSpace (Vec d)) g ∧
    (∀ p : Vec d × Vec d, eucNorm (g p) ≤ M) ∧
    (∀ᵐ p ∂(jointMeasure Sigma piM), g p = m p) := by
  /- @proof-region region.target-node.session.30477fe2523f3ebf begin -/
  intro d H Sigma hH_symm hH_psd hSigma_prob C_H hC_H_nonneg hC_H_bound nu
    hnu_prob hnu_sq M hM_pos hball_pos piM hpiM m hm_meas hm_cond g hg
  have heucNorm_cont : Continuous (fun v : Vec d => eucNorm v) := by
    unfold eucNorm eucDot
    fun_prop
  have hball_meas : MeasurableSet (localBall (d := d) M) := by
    unfold localBall
    exact (isClosed_le heucNorm_cont continuous_const).measurableSet
  have hp_le_one : nu (localBall M) ≤ 1 := by
    calc
      nu (localBall M) ≤ nu Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hp_ne_top : nu (localBall M) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hp_le_one
  have hres_ball : (nu.restrict (localBall M)) (localBall M) = nu (localBall M) := by
    rw [Measure.restrict_apply hball_meas]
    simp
  have hres_univ : (nu.restrict (localBall M)) Set.univ = nu (localBall M) := by
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp
  have hpi_ball : piM (localBall M) = 1 := by
    rw [hpiM, Measure.smul_apply, hres_ball]
    rw [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt hball_pos) hp_ne_top
  have hpi_univ : piM Set.univ = 1 := by
    rw [hpiM, Measure.smul_apply, hres_univ]
    rw [smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt hball_pos) hp_ne_top
  have hpi_prob : IsProbabilityMeasure piM := ⟨hpi_univ⟩
  have hprior : Prior M piM := ⟨hpi_prob, hpi_ball⟩
  haveI : IsProbabilityMeasure piM := hpi_prob
  have hcompl_zero : piM (localBall M)ᶜ = 0 := by
    have h := measure_compl (μ := piM) hball_meas (measure_ne_top piM (localBall M))
    rw [hpi_ball, measure_univ] at h
    simpa using h
  have hpi_ae_ball : ∀ᵐ t ∂piM, t ∈ localBall M := by
    rw [ae_iff]
    simpa using hcompl_zero
  have hpi_sq : Integrable (fun t : Vec d => (eucNorm t) ^ 2) piM := by
    refine Integrable.of_bound (heucNorm_cont.pow 2).measurable.aestronglyMeasurable
      (M ^ 2) ?_
    filter_upwards [hpi_ae_ball] with t ht
    have ht_le : eucNorm t ≤ M := ht
    have ht_nonneg : 0 ≤ eucNorm t := Real.sqrt_nonneg _
    have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
    have hsq_le : (eucNorm t) ^ 2 ≤ M ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq_le
  have hnorm_smul : ∀ (c : ℝ) (v : Vec d), eucNorm (c • v) = |c| * eucNorm v := by
    intro c v
    have hsum : (∑ i : Fin d, (c • v) i * (c • v) i)
        = c ^ 2 * (∑ i : Fin d, v i * v i) := by
      calc
        ∑ i : Fin d, (c • v) i * (c • v) i
            = ∑ i : Fin d, c ^ 2 * (v i * v i) := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [Pi.smul_apply, smul_eq_mul]
              ring
        _ = c ^ 2 * (∑ i : Fin d, v i * v i) := by rw [Finset.mul_sum]
    unfold eucNorm eucDot
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hdep := cond_exp_minimizes_quadratic_risk_5b86be91
    d H Sigma hH_symm hH_psd hSigma_prob piM hpi_prob hpi_sq m hm_cond
  have hnorm_zero : eucNorm (0 : Vec d) = 0 := by simp [eucNorm, eucDot]
  have hzero := hdep.2.2.2 (fun _ : Vec d × Vec d => (0 : Vec d)) measurable_const
    ⟨0, le_rfl, by intro p; simp [hnorm_zero]⟩
  haveI : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma) := hSigma_prob
  haveI : IsProbabilityMeasure (jointMeasure Sigma piM) := by
    unfold jointMeasure
    infer_instance
  have hpre : MeasurableSet {p : Vec d × Vec d | p.1 ∈ localBall M} :=
    hball_meas.preimage measurable_fst
  have hjoint_ae_ball : ∀ᵐ p ∂(jointMeasure Sigma piM), p.1 ∈ localBall M := by
    unfold jointMeasure
    rw [Measure.ae_prod_iff_ae_ae hpre]
    filter_upwards [hpi_ae_ball] with x hx
    exact Filter.Eventually.of_forall (fun _ => hx)
  have hQ_bound_ae : ∀ᵐ p ∂(jointMeasure Sigma piM),
      eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d))) ≤ C_H * M ^ 2 := by
    filter_upwards [hjoint_ae_ball] with p hp
    simp only [sub_zero]
    have hp_le : eucNorm p.1 ≤ M := hp
    have hb := hC_H_bound p.1
    have hp_nonneg : 0 ≤ eucNorm p.1 := Real.sqrt_nonneg _
    have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
    have hsq_le : (eucNorm p.1) ^ 2 ≤ M ^ 2 := by nlinarith
    calc
      eucDot p.1 (H.mulVec p.1) ≤ C_H * (eucNorm p.1) ^ 2 := hb
      _ ≤ C_H * M ^ 2 := mul_le_mul_of_nonneg_left hsq_le hC_H_nonneg
  have hzero_int : Integrable
      (fun p : Vec d × Vec d =>
        eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d))))
      (jointMeasure Sigma piM) := hzero.1
  have hconst_int : Integrable (fun _ : Vec d × Vec d => C_H * M ^ 2)
      (jointMeasure Sigma piM) := integrable_const _
  have hint_le : ∫ p : Vec d × Vec d,
      eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d)))
      ∂(jointMeasure Sigma piM) ≤ C_H * M ^ 2 := by
    calc
      ∫ p : Vec d × Vec d,
          eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d)))
          ∂(jointMeasure Sigma piM)
          ≤ ∫ _ : Vec d × Vec d, C_H * M ^ 2 ∂(jointMeasure Sigma piM) :=
            integral_mono_ae hzero_int hconst_int hQ_bound_ae
      _ = C_H * M ^ 2 := by simp
  have hrisk_bound : posteriorRisk Sigma H piM ≤ C_H * M ^ 2 :=
    le_trans hzero.2 hint_le
  have hclip_meas : Measurable (fun v : Vec d =>
      if eucNorm v ≤ M then v else (M / eucNorm v) • v) := by
    apply Measurable.ite
    · exact (isClosed_le heucNorm_cont continuous_const).measurableSet
    · exact measurable_id
    · exact (measurable_const.div heucNorm_cont.measurable).smul measurable_id
  have hg_meas : @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
      (inferInstance : MeasurableSpace (Vec d)) g := by
    have hcomp : @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
        (inferInstance : MeasurableSpace (Vec d)) ((fun v : Vec d =>
          if eucNorm v ≤ M then v else (M / eucNorm v) • v) ∘ m) :=
      hclip_meas.comp hm_meas
    have hfun : g = (fun v : Vec d =>
        if eucNorm v ≤ M then v else (M / eucNorm v) • v) ∘ m := by
      funext p
      exact hg p
    rwa [hfun]
  have hg_bound : ∀ p : Vec d × Vec d, eucNorm (g p) ≤ M := by
    intro p
    rw [hg p]
    split_ifs with hm
    · exact hm
    · have hr_gt : M < eucNorm (m p) := lt_of_not_ge hm
      have hr_pos : 0 < eucNorm (m p) := lt_trans hM_pos hr_gt
      rw [hnorm_smul]
      have hcoeff : |M / eucNorm (m p)| = M / eucNorm (m p) := by
        rw [abs_of_nonneg]
        exact div_nonneg (le_of_lt hM_pos) (le_of_lt hr_pos)
      rw [hcoeff]
      have hmul : (M / eucNorm (m p)) * eucNorm (m p) = M := by
        field_simp [ne_of_gt hr_pos]
      rw [hmul]
  refine ⟨hprior, hpi_sq, hdep.2.1, hdep.2.2.1, ?_, ?_, hrisk_bound,
    hg_meas, hg_bound, ?_⟩
  · have risk_bounds_of_prior : ∀ (π : Measure (Vec d)),
        IsProbabilityMeasure π → π (localBall M) = 1 →
        0 ≤ posteriorRisk Sigma H π ∧ posteriorRisk Sigma H π ≤ C_H * M ^ 2 := by
      intro π hπ_prob hπ_ball
      haveI : IsProbabilityMeasure π := hπ_prob
      have hcompl0 : π (localBall M)ᶜ = 0 := by
        have h := measure_compl (μ := π) hball_meas (measure_ne_top π (localBall M))
        rw [hπ_ball, measure_univ] at h
        simpa using h
      have hπ_ae_ball : ∀ᵐ t ∂π, t ∈ localBall M := by
        rw [ae_iff]
        simpa using hcompl0
      have hπ_sq : Integrable (fun t : Vec d => (eucNorm t) ^ 2) π := by
        refine Integrable.of_bound (heucNorm_cont.pow 2).measurable.aestronglyMeasurable
          (M ^ 2) ?_
        filter_upwards [hπ_ae_ball] with t ht
        have ht_le : eucNorm t ≤ M := ht
        have ht_nonneg : 0 ≤ eucNorm t := Real.sqrt_nonneg _
        have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
        have hsq_le : (eucNorm t) ^ 2 ≤ M ^ 2 := by nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq_le
      have hcond_eq : ∀ᵐ p ∂(jointMeasure Sigma π),
          condExp (posteriorSigma d) (jointMeasure Sigma π)
              (fun q : Vec d × Vec d => q.1) p =
            condExp (posteriorSigma d) (jointMeasure Sigma π)
              (fun q : Vec d × Vec d => q.1) p :=
        Filter.Eventually.of_forall (fun _ => rfl)
      have hdepπ := cond_exp_minimizes_quadratic_risk_5b86be91
        d H Sigma hH_symm hH_psd hSigma_prob π hπ_prob hπ_sq _ hcond_eq
      have hzeroπ := hdepπ.2.2.2 (fun _ : Vec d × Vec d => (0 : Vec d)) measurable_const
        ⟨0, le_rfl, by intro p; simp [hnorm_zero]⟩
      haveI : IsProbabilityMeasure (jointMeasure Sigma π) := by
        unfold jointMeasure
        infer_instance
      have hjoint_ae_ballπ : ∀ᵐ p ∂(jointMeasure Sigma π), p.1 ∈ localBall M := by
        unfold jointMeasure
        rw [Measure.ae_prod_iff_ae_ae hpre]
        filter_upwards [hπ_ae_ball] with x hx
        exact Filter.Eventually.of_forall (fun _ => hx)
      have hQ_bound_aeπ : ∀ᵐ p ∂(jointMeasure Sigma π),
          eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d))) ≤
            C_H * M ^ 2 := by
        filter_upwards [hjoint_ae_ballπ] with p hp
        simp only [sub_zero]
        have hp_le : eucNorm p.1 ≤ M := hp
        have hb := hC_H_bound p.1
        have hp_nonneg : 0 ≤ eucNorm p.1 := Real.sqrt_nonneg _
        have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
        have hsq_le : (eucNorm p.1) ^ 2 ≤ M ^ 2 := by nlinarith
        calc
          eucDot p.1 (H.mulVec p.1) ≤ C_H * (eucNorm p.1) ^ 2 := hb
          _ ≤ C_H * M ^ 2 := mul_le_mul_of_nonneg_left hsq_le hC_H_nonneg
      have hconst_intπ : Integrable (fun _ : Vec d × Vec d => C_H * M ^ 2)
          (jointMeasure Sigma π) := integrable_const _
      have hint_leπ : ∫ p : Vec d × Vec d,
          eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d)))
          ∂(jointMeasure Sigma π) ≤ C_H * M ^ 2 := by
        calc
          ∫ p : Vec d × Vec d,
              eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d)))
              ∂(jointMeasure Sigma π)
              ≤ ∫ _ : Vec d × Vec d, C_H * M ^ 2 ∂(jointMeasure Sigma π) :=
                integral_mono_ae hzeroπ.1 hconst_intπ hQ_bound_aeπ
          _ = C_H * M ^ 2 := by simp
      exact ⟨hdepπ.2.2.1, le_trans hzeroπ.2 hint_leπ⟩
    let S : Set ℝ :=
      { r : ℝ | ∃ π : Measure (Vec d), Prior M π ∧ r = posteriorRisk Sigma H π }
    have hS_nonempty : S.Nonempty :=
      ⟨posteriorRisk Sigma H piM, piM, hprior, rfl⟩
    have hS_nonneg : ∀ r ∈ S, 0 ≤ r := by
      intro r hr
      rcases hr with ⟨π, hπprior, rfl⟩
      exact (risk_bounds_of_prior π hπprior.1 hπprior.2).1
    have hS_bdd : BddAbove S := by
      refine ⟨C_H * M ^ 2, ?_⟩
      intro r hr
      rcases hr with ⟨π, hπprior, rfl⟩
      exact (risk_bounds_of_prior π hπprior.1 hπprior.2).2
    have hBayes_eq : BayesRisk M Sigma H = sSup S := rfl
    have hBayes_nonneg : 0 ≤ BayesRisk M Sigma H := by
      rw [hBayes_eq]
      rcases hS_nonempty with ⟨r₀, hr₀⟩
      exact le_trans (hS_nonneg r₀ hr₀) (le_csSup hS_bdd hr₀)
    exact hBayes_nonneg
  · let S : Set ℝ :=
      { r : ℝ | ∃ π : Measure (Vec d), Prior M π ∧ r = posteriorRisk Sigma H π }
    have hS_nonempty : S.Nonempty :=
      ⟨posteriorRisk Sigma H piM, piM, hprior, rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨C_H * M ^ 2, ?_⟩
      intro r hr
      rcases hr with ⟨π, hπprior, rfl⟩
      haveI : IsProbabilityMeasure π := hπprior.1
      have hcompl0 : π (localBall M)ᶜ = 0 := by
        have h := measure_compl (μ := π) hball_meas (measure_ne_top π (localBall M))
        rw [hπprior.2, measure_univ] at h
        simpa using h
      have hπ_ae_ball : ∀ᵐ t ∂π, t ∈ localBall M := by
        rw [ae_iff]
        simpa using hcompl0
      have hπ_sq : Integrable (fun t : Vec d => (eucNorm t) ^ 2) π := by
        refine Integrable.of_bound (heucNorm_cont.pow 2).measurable.aestronglyMeasurable
          (M ^ 2) ?_
        filter_upwards [hπ_ae_ball] with t ht
        have ht_le : eucNorm t ≤ M := ht
        have ht_nonneg : 0 ≤ eucNorm t := Real.sqrt_nonneg _
        have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
        have hsq_le : (eucNorm t) ^ 2 ≤ M ^ 2 := by nlinarith
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq_le
      have hcond_eq : ∀ᵐ p ∂(jointMeasure Sigma π),
          condExp (posteriorSigma d) (jointMeasure Sigma π)
              (fun q : Vec d × Vec d => q.1) p =
            condExp (posteriorSigma d) (jointMeasure Sigma π)
              (fun q : Vec d × Vec d => q.1) p :=
        Filter.Eventually.of_forall (fun _ => rfl)
      have hdepπ := cond_exp_minimizes_quadratic_risk_5b86be91
        d H Sigma hH_symm hH_psd hSigma_prob π hπprior.1 hπ_sq _ hcond_eq
      have hzeroπ := hdepπ.2.2.2 (fun _ : Vec d × Vec d => (0 : Vec d)) measurable_const
        ⟨0, le_rfl, by intro p; simp [hnorm_zero]⟩
      haveI : IsProbabilityMeasure (jointMeasure Sigma π) := by
        unfold jointMeasure
        infer_instance
      have hjoint_ae_ballπ : ∀ᵐ p ∂(jointMeasure Sigma π), p.1 ∈ localBall M := by
        unfold jointMeasure
        rw [Measure.ae_prod_iff_ae_ae hpre]
        filter_upwards [hπ_ae_ball] with x hx
        exact Filter.Eventually.of_forall (fun _ => hx)
      have hQ_bound_aeπ : ∀ᵐ p ∂(jointMeasure Sigma π),
          eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d))) ≤
            C_H * M ^ 2 := by
        filter_upwards [hjoint_ae_ballπ] with p hp
        simp only [sub_zero]
        have hp_le : eucNorm p.1 ≤ M := hp
        have hb := hC_H_bound p.1
        have hp_nonneg : 0 ≤ eucNorm p.1 := Real.sqrt_nonneg _
        have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
        have hsq_le : (eucNorm p.1) ^ 2 ≤ M ^ 2 := by nlinarith
        calc
          eucDot p.1 (H.mulVec p.1) ≤ C_H * (eucNorm p.1) ^ 2 := hb
          _ ≤ C_H * M ^ 2 := mul_le_mul_of_nonneg_left hsq_le hC_H_nonneg
      have hconst_intπ : Integrable (fun _ : Vec d × Vec d => C_H * M ^ 2)
          (jointMeasure Sigma π) := integrable_const _
      have hint_leπ : ∫ p : Vec d × Vec d,
          eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d)))
          ∂(jointMeasure Sigma π) ≤ C_H * M ^ 2 := by
        calc
          ∫ p : Vec d × Vec d,
              eucDot (p.1 - (0 : Vec d)) (H.mulVec (p.1 - (0 : Vec d)))
              ∂(jointMeasure Sigma π)
              ≤ ∫ _ : Vec d × Vec d, C_H * M ^ 2 ∂(jointMeasure Sigma π) :=
                integral_mono_ae hzeroπ.1 hconst_intπ hQ_bound_aeπ
          _ = C_H * M ^ 2 := by simp
      exact le_trans hzeroπ.2 hint_leπ
    have hBayes_eq : BayesRisk M Sigma H = sSup S := rfl
    rw [hBayes_eq]
    exact le_csSup hS_bdd ⟨piM, hprior, rfl⟩
  · have habs_coord_le : ∀ (v : Vec d) (i : Fin d), |v i| ≤ eucNorm v := by
      intro v i
      have hterm : (v i) ^ 2 ≤ ∑ j : Fin d, v j * v j := by
        simpa [pow_two] using
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))
      calc
        |v i| = Real.sqrt ((v i) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (∑ j : Fin d, v j * v j) := Real.sqrt_le_sqrt hterm
        _ = eucNorm v := rfl
    have hpi_norm_le : ∀ v : Vec d, ‖v‖ ≤ eucNorm v := by
      intro v
      rw [Pi.norm_def]
      have hcoords : ∀ i ∈ Finset.univ, ‖v i‖₊ ≤
          (⟨eucNorm v, Real.sqrt_nonneg _⟩ : NNReal) := by
        intro i _
        rw [← NNReal.coe_le_coe]
        change ‖v i‖ ≤ eucNorm v
        rw [Real.norm_eq_abs]
        exact habs_coord_le v i
      have hsup : Finset.univ.sup (fun i => ‖v i‖₊) ≤
          (⟨eucNorm v, Real.sqrt_nonneg _⟩ : NNReal) :=
        Finset.sup_le hcoords
      exact_mod_cast hsup
    have heucDot_self : ∀ v : Vec d, eucDot v v = (eucNorm v) ^ 2 := by
      intro v
      unfold eucNorm
      have hsum : 0 ≤ eucDot v v := by
        unfold eucDot
        exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
      rw [Real.sq_sqrt hsum]
    have hcauchy : ∀ x y : Vec d,
        eucDot x y ≤ eucNorm x * eucNorm y := by
      intro x y
      have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin d => x i) (fun i : Fin d => y i)
      have hx : (∑ i : Fin d, x i ^ 2) = (eucNorm x) ^ 2 := by
        rw [← heucDot_self x]
        unfold eucDot
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hy : (∑ i : Fin d, y i ^ 2) = (eucNorm y) ^ 2 := by
        rw [← heucDot_self y]
        unfold eucDot
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hsq : (eucDot x y) ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
        have hc' : (eucDot x y) ^ 2 ≤ (eucNorm x) ^ 2 * (eucNorm y) ^ 2 := by
          simpa [eucDot, hx, hy] using hc
        calc
          (eucDot x y) ^ 2 ≤ (eucNorm x) ^ 2 * (eucNorm y) ^ 2 := hc'
          _ = (eucNorm x * eucNorm y) ^ 2 := by ring
      have hR : 0 ≤ eucNorm x * eucNorm y :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have habs : |eucDot x y| ≤ eucNorm x * eucNorm y := by
        have h := sq_le_sq.mp hsq
        simpa [abs_of_nonneg hR] using h
      exact le_trans (le_abs_self _) habs
    let u : Vec d × Vec d → Vec d := fun p =>
      if eucNorm (m p) ≤ M then (0 : Vec d) else (eucNorm (m p))⁻¹ • m p
    have hm_norm_meas : @Measurable (Vec d × Vec d) ℝ (posteriorSigma d)
        (inferInstance : MeasurableSpace ℝ) (fun p => eucNorm (m p)) :=
      heucNorm_cont.measurable.comp hm_meas
    have hset_m : @MeasurableSet (Vec d × Vec d) (posteriorSigma d)
        {p : Vec d × Vec d | eucNorm (m p) ≤ M} :=
      hm_norm_meas (isClosed_Iic.measurableSet)
    have hu_meas : @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
        (inferInstance : MeasurableSpace (Vec d)) u := by
      change @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
        (inferInstance : MeasurableSpace (Vec d)) (fun p =>
          if eucNorm (m p) ≤ M then (0 : Vec d) else (eucNorm (m p))⁻¹ • m p)
      exact Measurable.ite hset_m measurable_const (hm_norm_meas.inv.smul hm_meas)
    have hu_norm_le : ∀ p : Vec d × Vec d, eucNorm (u p) ≤ 1 := by
      intro p
      change eucNorm (if eucNorm (m p) ≤ M then (0 : Vec d)
        else (eucNorm (m p))⁻¹ • m p) ≤ 1
      split_ifs with hp
      · simp [hnorm_zero]
      · have hr_gt : M < eucNorm (m p) := lt_of_not_ge hp
        have hr_pos : 0 < eucNorm (m p) := lt_trans hM_pos hr_gt
        rw [hnorm_smul]
        have hcoeff : |(eucNorm (m p))⁻¹| = (eucNorm (m p))⁻¹ := by
          rw [abs_of_nonneg]
          exact inv_nonneg.mpr (le_of_lt hr_pos)
        rw [hcoeff]
        have hmul : (eucNorm (m p))⁻¹ * eucNorm (m p) = 1 := by
          field_simp [ne_of_gt hr_pos]
        rw [hmul]
    have hsig_le : posteriorSigma d ≤
        (inferInstance : MeasurableSpace (Vec d × Vec d)) := by
      rw [posteriorSigma]
      exact measurable_iff_comap_le.mp (measurable_fst.add measurable_snd)
    have hu_coord_meas : ∀ i : Fin d, Measurable (fun p : Vec d × Vec d => u p i) := by
      intro i
      have hpost : @Measurable (Vec d × Vec d) ℝ (posteriorSigma d)
          (inferInstance : MeasurableSpace ℝ) (fun p => u p i) :=
        (continuous_apply i).measurable.comp hu_meas
      exact hpost.mono hsig_le le_rfl
    have hu_coord_bounded : ∀ (i : Fin d) (p : Vec d × Vec d), |u p i| ≤ 1 := by
      intro i p
      exact le_trans (habs_coord_le (u p) i) (hu_norm_le p)
    have hT_int : Integrable (fun p : Vec d × Vec d => p.1)
        (jointMeasure Sigma piM) := by
      refine Integrable.of_bound ?_ M ?_
      · exact continuous_fst.measurable.aestronglyMeasurable
      · filter_upwards [hjoint_ae_ball] with p hp
        exact le_trans (hpi_norm_le p.1) hp
    have hT_coord_int : ∀ i : Fin d,
        Integrable (fun p : Vec d × Vec d => p.1 i) (jointMeasure Sigma piM) := by
      intro i
      refine Integrable.of_bound ?_ M ?_
      · exact ((continuous_apply i).comp continuous_fst).measurable.aestronglyMeasurable
      · filter_upwards [hjoint_ae_ball] with p hp
        have hp_le : eucNorm p.1 ≤ M := hp
        rw [Real.norm_eq_abs]
        exact le_trans (habs_coord_le p.1 i) hp_le
    have hprod_int : ∀ i : Fin d,
        Integrable (fun p : Vec d × Vec d => p.1 i * u p i)
          (jointMeasure Sigma piM) := by
      intro i
      refine Integrable.of_bound ?_ M ?_
      · have hmeas : Measurable (fun p : Vec d × Vec d => p.1 i * u p i) :=
          ((continuous_apply i).comp continuous_fst).measurable.mul (hu_coord_meas i)
        exact hmeas.aestronglyMeasurable
      · filter_upwards [hjoint_ae_ball] with p hp
        have hp_le : eucNorm p.1 ≤ M := hp
        have hcoordT : |p.1 i| ≤ M := le_trans (habs_coord_le p.1 i) hp_le
        have hcoordu : |u p i| ≤ 1 := hu_coord_bounded i p
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |p.1 i| * |u p i| ≤ M * 1 :=
            mul_le_mul hcoordT hcoordu (abs_nonneg _) (le_of_lt hM_pos)
          _ = M := mul_one M
    have hui_strong : ∀ i : Fin d,
        StronglyMeasurable[posteriorSigma d] (fun p : Vec d × Vec d => u p i) := by
      intro i
      exact ((continuous_apply i).measurable.comp hu_meas).stronglyMeasurable
    have hcond_coord : ∀ i : Fin d, ∀ᵐ p ∂(jointMeasure Sigma piM),
        (condExp (posteriorSigma d) (jointMeasure Sigma piM)
            (fun q : Vec d × Vec d => q.1) p) i =
          condExp (posteriorSigma d) (jointMeasure Sigma piM)
            (fun q : Vec d × Vec d => q.1 i) p := by
      intro i
      have hcomm := ContinuousLinearMap.comp_condExp_comm
        (m := posteriorSigma d) (μ := jointMeasure Sigma piM)
        (f := fun p : Vec d × Vec d => p.1) hT_int
        (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
      simpa using hcomm
    have hm_coord_cond : ∀ i : Fin d, ∀ᵐ p ∂(jointMeasure Sigma piM),
        condExp (posteriorSigma d) (jointMeasure Sigma piM)
            (fun q : Vec d × Vec d => q.1 i) p = (m p) i := by
      intro i
      filter_upwards [hm_cond, hcond_coord i] with p hmp hcp
      rw [← hcp, hmp]
    have hpull_cond : ∀ i : Fin d, ∀ᵐ p ∂(jointMeasure Sigma piM),
        condExp (posteriorSigma d) (jointMeasure Sigma piM)
            (fun q : Vec d × Vec d => q.1 i * u q i) p =
          condExp (posteriorSigma d) (jointMeasure Sigma piM)
            (fun q : Vec d × Vec d => q.1 i) p * u p i := by
      intro i
      exact MeasureTheory.condExp_mul_of_stronglyMeasurable_right
        (μ := jointMeasure Sigma piM) (m := posteriorSigma d)
        (f := fun p : Vec d × Vec d => p.1 i)
        (g := fun p : Vec d × Vec d => u p i)
        (hui_strong i) (hprod_int i) (hT_coord_int i)
    have hint_coord : ∀ i : Fin d,
        ∫ p : Vec d × Vec d, p.1 i * u p i ∂(jointMeasure Sigma piM) =
          ∫ p : Vec d × Vec d, (m p) i * u p i ∂(jointMeasure Sigma piM) := by
      intro i
      have hc1 : ∫ p : Vec d × Vec d,
          condExp (posteriorSigma d) (jointMeasure Sigma piM)
            (fun q : Vec d × Vec d => q.1 i * u q i) p
            ∂(jointMeasure Sigma piM) =
          ∫ p : Vec d × Vec d, p.1 i * u p i ∂(jointMeasure Sigma piM) :=
        MeasureTheory.integral_condExp (m := posteriorSigma d)
          (μ := jointMeasure Sigma piM)
          (f := fun q : Vec d × Vec d => q.1 i * u q i) hsig_le
      have hc2 : ∫ p : Vec d × Vec d,
          condExp (posteriorSigma d) (jointMeasure Sigma piM)
            (fun q : Vec d × Vec d => q.1 i * u q i) p
            ∂(jointMeasure Sigma piM) =
          ∫ p : Vec d × Vec d,
            condExp (posteriorSigma d) (jointMeasure Sigma piM)
              (fun q : Vec d × Vec d => q.1 i) p * u p i
            ∂(jointMeasure Sigma piM) :=
        integral_congr_ae (hpull_cond i)
      have hc3 : ∫ p : Vec d × Vec d,
            condExp (posteriorSigma d) (jointMeasure Sigma piM)
              (fun q : Vec d × Vec d => q.1 i) p * u p i
            ∂(jointMeasure Sigma piM) =
          ∫ p : Vec d × Vec d, (m p) i * u p i ∂(jointMeasure Sigma piM) := by
        apply integral_congr_ae
        filter_upwards [hm_coord_cond i] with p hp
        rw [hp]
      calc
        ∫ p : Vec d × Vec d, p.1 i * u p i ∂(jointMeasure Sigma piM)
            = ∫ p : Vec d × Vec d,
                condExp (posteriorSigma d) (jointMeasure Sigma piM)
                  (fun q : Vec d × Vec d => q.1 i * u q i) p
                ∂(jointMeasure Sigma piM) := hc1.symm
        _ = ∫ p : Vec d × Vec d,
              condExp (posteriorSigma d) (jointMeasure Sigma piM)
                (fun q : Vec d × Vec d => q.1 i) p * u p i
              ∂(jointMeasure Sigma piM) := hc2
        _ = ∫ p : Vec d × Vec d, (m p) i * u p i
              ∂(jointMeasure Sigma piM) := hc3
    have hm_coord_int : ∀ i : Fin d,
        Integrable (fun p : Vec d × Vec d => (m p) i)
          (jointMeasure Sigma piM) := by
      intro i
      have hci : Integrable (fun p : Vec d × Vec d =>
          condExp (posteriorSigma d) (jointMeasure Sigma piM)
            (fun q : Vec d × Vec d => q.1 i) p)
          (jointMeasure Sigma piM) := MeasureTheory.integrable_condExp
      exact MeasureTheory.Integrable.congr hci (hm_coord_cond i)
    have hprod_m_int : ∀ i : Fin d,
        Integrable (fun p : Vec d × Vec d => (m p) i * u p i)
          (jointMeasure Sigma piM) := by
      intro i
      refine (hm_coord_int i).mul_bdd (c := 1)
        (hu_coord_meas i).aestronglyMeasurable ?_
      filter_upwards with p
      simpa [Real.norm_eq_abs] using hu_coord_bounded i p
    have hdot_T_int : Integrable (fun p : Vec d × Vec d => eucDot p.1 (u p))
        (jointMeasure Sigma piM) := by
      change Integrable (fun p : Vec d × Vec d =>
        ∑ i : Fin d, p.1 i * u p i) (jointMeasure Sigma piM)
      exact integrable_finset_sum Finset.univ (fun i _ => hprod_int i)
    have hdot_m_int : Integrable (fun p : Vec d × Vec d => eucDot (m p) (u p))
        (jointMeasure Sigma piM) := by
      change Integrable (fun p : Vec d × Vec d =>
        ∑ i : Fin d, (m p) i * u p i) (jointMeasure Sigma piM)
      exact integrable_finset_sum Finset.univ (fun i _ => hprod_m_int i)
    have hint_dot_T : ∫ p : Vec d × Vec d, eucDot p.1 (u p)
        ∂(jointMeasure Sigma piM) =
        ∑ i : Fin d, ∫ p : Vec d × Vec d, p.1 i * u p i
          ∂(jointMeasure Sigma piM) := by
      change ∫ p : Vec d × Vec d,
          (∑ i : Fin d, p.1 i * u p i) ∂(jointMeasure Sigma piM) = _
      exact MeasureTheory.integral_finset_sum Finset.univ
        (fun i _ => hprod_int i)
    have hint_dot_m : ∫ p : Vec d × Vec d, eucDot (m p) (u p)
        ∂(jointMeasure Sigma piM) =
        ∑ i : Fin d, ∫ p : Vec d × Vec d, (m p) i * u p i
          ∂(jointMeasure Sigma piM) := by
      change ∫ p : Vec d × Vec d,
          (∑ i : Fin d, (m p) i * u p i) ∂(jointMeasure Sigma piM) = _
      exact MeasureTheory.integral_finset_sum Finset.univ
        (fun i _ => hprod_m_int i)
    have hint_dot_eq : ∫ p : Vec d × Vec d, eucDot p.1 (u p)
        ∂(jointMeasure Sigma piM) =
        ∫ p : Vec d × Vec d, eucDot (m p) (u p)
          ∂(jointMeasure Sigma piM) := by
      calc
        ∫ p : Vec d × Vec d, eucDot p.1 (u p) ∂(jointMeasure Sigma piM)
            = ∑ i : Fin d, ∫ p : Vec d × Vec d, p.1 i * u p i
                ∂(jointMeasure Sigma piM) := hint_dot_T
        _ = ∑ i : Fin d, ∫ p : Vec d × Vec d, (m p) i * u p i
                ∂(jointMeasure Sigma piM) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hint_coord i
        _ = ∫ p : Vec d × Vec d, eucDot (m p) (u p)
                ∂(jointMeasure Sigma piM) := hint_dot_m.symm
    have hm_bound : ∀ᵐ p ∂(jointMeasure Sigma piM), eucNorm (m p) ≤ M := by
      have hdot_smul_right : ∀ (c : ℝ) (x y : Vec d),
          eucDot x (c • y) = c * eucDot x y := by
        intro c x y
        unfold eucDot
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hu_of_le : ∀ p : Vec d × Vec d, eucNorm (m p) ≤ M → u p = 0 := by
        intro p hp
        change (if eucNorm (m p) ≤ M then (0 : Vec d)
          else (eucNorm (m p))⁻¹ • m p) = 0
        rw [if_pos hp]
      have hu_of_not_le : ∀ p : Vec d × Vec d, ¬ eucNorm (m p) ≤ M →
          u p = (eucNorm (m p))⁻¹ • m p := by
        intro p hp
        change (if eucNorm (m p) ≤ M then (0 : Vec d)
          else (eucNorm (m p))⁻¹ • m p) = _
        rw [if_neg hp]
      have hdot_m_on_A : ∀ p : Vec d × Vec d, ¬ eucNorm (m p) ≤ M →
          eucDot (m p) (u p) = eucNorm (m p) := by
        intro p hp
        rw [hu_of_not_le p hp, hdot_smul_right, heucDot_self]
        have hr_pos : 0 < eucNorm (m p) :=
          lt_trans hM_pos (lt_of_not_ge hp)
        field_simp [ne_of_gt hr_pos]
      rw [ae_iff]
      let A : Set (Vec d × Vec d) := {p : Vec d × Vec d | ¬ eucNorm (m p) ≤ M}
      let bound : Vec d × Vec d → ℝ := fun p => if p ∈ A then M else 0
      change (jointMeasure Sigma piM) A = 0
      by_contra hne
      have hApos : 0 < (jointMeasure Sigma piM) A := by
        exact lt_of_le_of_ne (zero_le _) (Ne.symm hne)
      have hm_norm_meas_amb : Measurable (fun p : Vec d × Vec d => eucNorm (m p)) :=
        hm_norm_meas.mono hsig_le le_rfl
      have hA_meas : MeasurableSet A := by
        have hIoi : MeasurableSet {p : Vec d × Vec d | M < eucNorm (m p)} :=
          hm_norm_meas_amb (isOpen_Ioi.measurableSet)
        simpa [A, not_le] using hIoi
      have hdot_m_ge : ∀ p : Vec d × Vec d,
          bound p ≤ eucDot (m p) (u p) := by
        intro p
        dsimp [bound]
        by_cases hp : eucNorm (m p) ≤ M
        · have hpA : p ∉ A := by simp [A, hp]
          rw [if_neg hpA, hu_of_le p hp]
          simp [eucDot]
        · have hpA : p ∈ A := hp
          rw [if_pos hpA, hdot_m_on_A p hp]
          exact le_of_lt (lt_of_not_ge hp)
      have hdot_m_gt_on_A : ∀ p ∈ A,
          bound p < eucDot (m p) (u p) := by
        intro p hpA
        dsimp [bound]
        rw [if_pos hpA, hdot_m_on_A p hpA]
        exact lt_of_not_ge hpA
      have hbound_meas : Measurable bound := by
        dsimp [bound]
        exact Measurable.ite hA_meas measurable_const measurable_const
      have hbound_int : Integrable bound (jointMeasure Sigma piM) := by
        refine Integrable.of_bound hbound_meas.aestronglyMeasurable |M| ?_
        filter_upwards with p
        dsimp [bound]
        by_cases hp : p ∈ A
        · rw [if_pos hp]
        · rw [if_neg hp]
          simp
      let diff : Vec d × Vec d → ℝ := fun p =>
        eucDot (m p) (u p) - bound p
      have hdiff_nonneg : 0 ≤ diff := by
        intro p
        exact sub_nonneg.mpr (hdot_m_ge p)
      have hdiff_int : Integrable diff (jointMeasure Sigma piM) :=
        hdot_m_int.sub hbound_int
      have hA_subset_support : A ⊆ Function.support diff := by
        intro p hpA
        have hpos : 0 < diff p := sub_pos.mpr (hdot_m_gt_on_A p hpA)
        exact ne_of_gt hpos
      have hsupport_pos : 0 < (jointMeasure Sigma piM) (Function.support diff) :=
        lt_of_lt_of_le hApos (measure_mono hA_subset_support)
      have hdiff_pos : 0 < ∫ p : Vec d × Vec d, diff p
          ∂(jointMeasure Sigma piM) :=
        (MeasureTheory.integral_pos_iff_support_of_nonneg hdiff_nonneg hdiff_int).2
          hsupport_pos
      have hint_h_lt_m : ∫ p : Vec d × Vec d, bound p
            ∂(jointMeasure Sigma piM) <
          ∫ p : Vec d × Vec d, eucDot (m p) (u p)
            ∂(jointMeasure Sigma piM) := by
        have hsub : 0 < ∫ p : Vec d × Vec d, eucDot (m p) (u p)
              ∂(jointMeasure Sigma piM) -
            ∫ p : Vec d × Vec d, bound p
              ∂(jointMeasure Sigma piM) := by
          rwa [integral_sub hdot_m_int hbound_int] at hdiff_pos
        exact sub_pos.mp hsub
      have hdot_T_le_h : ∀ᵐ p ∂(jointMeasure Sigma piM),
          eucDot p.1 (u p) ≤ bound p := by
        filter_upwards [hjoint_ae_ball] with p hp_ball
        dsimp [bound]
        by_cases hp : eucNorm (m p) ≤ M
        · have hpA : p ∉ A := by simp [A, hp]
          rw [hu_of_le p hp, if_neg hpA]
          simp [eucDot]
        · have hpA : p ∈ A := hp
          rw [if_pos hpA]
          have hc := hcauchy p.1 (u p)
          have hprod : eucNorm p.1 * eucNorm (u p) ≤ M * 1 :=
            mul_le_mul hp_ball (hu_norm_le p) (Real.sqrt_nonneg _)
              (le_of_lt hM_pos)
          calc
            eucDot p.1 (u p) ≤ eucNorm p.1 * eucNorm (u p) := hc
            _ ≤ M * 1 := hprod
            _ = M := mul_one M
      have hint_T_le_h : ∫ p : Vec d × Vec d, eucDot p.1 (u p)
            ∂(jointMeasure Sigma piM) ≤
          ∫ p : Vec d × Vec d, bound p
            ∂(jointMeasure Sigma piM) :=
        integral_mono_ae hdot_T_int hbound_int hdot_T_le_h
      have hint_m_le_h : ∫ p : Vec d × Vec d, eucDot (m p) (u p)
            ∂(jointMeasure Sigma piM) ≤
          ∫ p : Vec d × Vec d, bound p
            ∂(jointMeasure Sigma piM) := by
        simpa [hint_dot_eq] using hint_T_le_h
      exact (not_lt_of_ge hint_m_le_h) hint_h_lt_m
    filter_upwards [hm_bound] with p hp
    rw [hg p, if_pos hp]
  /- @proof-region region.target-node.session.30477fe2523f3ebf end -/

end Statlib.Imported

