import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1237586204_0f91f55c_ca52a76f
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
theorem full_prior_clipped_tail_comparison_0b289603 : ∀ (d : ℕ)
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
    (hm_cond : ∀ᵐ p ∂(jointMeasure Sigma piM),
      m p = condExp (posteriorSigma d) (jointMeasure Sigma piM)
        (fun q : Vec d × Vec d => q.1) p)
    (g : Vec d × Vec d → Vec d)
    (hg_meas :
      @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
        (inferInstance : MeasurableSpace (Vec d)) g)
    (hg_bound : ∀ p : Vec d × Vec d, eucNorm (g p) ≤ M)
    (hg_eq : ∀ᵐ p ∂(jointMeasure Sigma piM), g p = m p)
    (hpost_nonneg : 0 ≤ posteriorRisk Sigma H piM)
    (hpost_le_bayes : posteriorRisk Sigma H piM ≤ BayesRisk M Sigma H),
    posteriorRisk Sigma H nu ≤
      BayesRisk M Sigma H +
        4 * C_H *
          ∫ t in {t : Vec d | M < eucNorm t}, (eucNorm t) ^ 2 ∂nu := by
  /- @proof-region region.target-node.session.3515b926e137b710 begin -/
  intro d H Sigma hH_symm hH_psd hSigma_prob C_H hC_H_nonneg hC_H_bound
    nu hnu_prob hnu_sq M hM_pos hball_pos piM hpiM m hm_cond g hg_meas hg_bound
    hg_eq hpost_nonneg hpost_le_bayes
  let G : Measure (Vec d) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma
  let B : Set (Vec d) := localBall (d := d) M
  let E : Set (Vec d × Vec d) := B ×ˢ Set.univ
  haveI : IsProbabilityMeasure G := hSigma_prob
  haveI : IsProbabilityMeasure nu := hnu_prob
  let Q : Vec d → ℝ := fun v => eucDot v (H.mulVec v)
  let F : Vec d × Vec d → ℝ := fun p => Q (p.1 - g p)
  let hatNu : Vec d × Vec d → Vec d := fun p =>
    condExp (posteriorSigma d) (jointMeasure Sigma nu)
      (fun q : Vec d × Vec d => q.1) p
  have hmin_nu :=
    cond_exp_minimizes_quadratic_risk_5b86be91 d H Sigma hH_symm hH_psd
      hSigma_prob nu hnu_prob hnu_sq hatNu (by
        filter_upwards with p
        rfl)
  have hF_int : Integrable F (jointMeasure Sigma nu) :=
    (hmin_nu.2.2.2 g hg_meas ⟨M, le_of_lt hM_pos, hg_bound⟩).1
  have hrisk_le :
      posteriorRisk Sigma H nu ≤ ∫ p, F p ∂(jointMeasure Sigma nu) :=
    (hmin_nu.2.2.2 g hg_meas ⟨M, le_of_lt hM_pos, hg_bound⟩).2
  have hE_meas : MeasurableSet E := by
    apply MeasurableSet.prod
    · have hnorm_meas : Measurable (fun v : Vec d => eucNorm v) := by
        unfold eucNorm eucDot
        measurability
      dsimp [B]
      exact measurableSet_le hnorm_meas measurable_const
    · exact MeasurableSet.univ
  let hatM : Vec d × Vec d → Vec d := fun p =>
    condExp (posteriorSigma d) (jointMeasure Sigma piM)
      (fun q : Vec d × Vec d => q.1) p
  have hg_hat : ∀ᵐ p ∂(jointMeasure Sigma piM), g p = hatM p := by
    filter_upwards [hg_eq, hm_cond] with p hgp hmp
    rw [hgp, hmp]
  have hF_pi :
      ∫ p, F p ∂(jointMeasure Sigma piM) = posteriorRisk Sigma H piM := by
    rw [posteriorRisk]
    apply integral_congr_ae
    filter_upwards [hg_hat] with p hp
    dsimp [F, Q]
    rw [hp]
  let prob : ENNReal := nu B
  have hprob_pos' : 0 < prob := by
    simpa [prob, B] using hball_pos
  have hprob_ne_zero : prob ≠ 0 := ne_of_gt hprob_pos'
  have hprob_le_one : prob ≤ 1 := by
    have h := MeasureTheory.measure_mono (μ := nu) (Set.subset_univ B)
    simpa [prob] using h
  have hprob_ne_top : prob ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hprob_le_one
  have hμE : (jointMeasure Sigma nu).restrict E = (nu.restrict B).prod G := by
    simpa [jointMeasure, E] using
      (Measure.prod_restrict (μ := nu) (ν := G) B Set.univ).symm
  have hμp :
      jointMeasure Sigma piM = prob⁻¹ • (nu.restrict B).prod G := by
    dsimp [jointMeasure, prob, B]
    rw [hpiM]
    exact Measure.prod_smul_left prob⁻¹
  have hrest_pi :
      (nu.restrict B).prod G = prob • jointMeasure Sigma piM := by
    rw [hμp, smul_smul, ENNReal.mul_inv_cancel hprob_ne_zero hprob_ne_top,
      one_smul]
  have hμE_pi :
      (jointMeasure Sigma nu).restrict E = prob • jointMeasure Sigma piM :=
    hμE.trans hrest_pi
  have h_in_E :
      ∫ x in E, F x ∂(jointMeasure Sigma nu)
        = prob.toReal * ∫ x, F x ∂(jointMeasure Sigma piM) := by
    rw [hμE_pi, MeasureTheory.integral_smul_measure]
    simp [smul_eq_mul]
  have hbayes_nonneg : 0 ≤ BayesRisk M Sigma H :=
    le_trans hpost_nonneg hpost_le_bayes
  have hprob_toReal_nonneg : 0 ≤ prob.toReal := ENNReal.toReal_nonneg
  have hprob_toReal_le_one : prob.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono (a := prob) (b := 1) (by simp) hprob_le_one
    simpa using h
  have h_inside_le :
      ∫ x in E, F x ∂(jointMeasure Sigma nu) ≤ BayesRisk M Sigma H := by
    rw [h_in_E, hF_pi]
    calc
      prob.toReal * posteriorRisk Sigma H piM
          ≤ prob.toReal * BayesRisk M Sigma H :=
            mul_le_mul_of_nonneg_left hpost_le_bayes hprob_toReal_nonneg
      _ ≤ 1 * BayesRisk M Sigma H :=
            mul_le_mul_of_nonneg_right hprob_toReal_le_one hbayes_nonneg
      _ = BayesRisk M Sigma H := one_mul _
  have hdot_self_nonneg : ∀ x : Vec d, 0 ≤ eucDot x x := by
    intro x
    unfold eucDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have heuc_nonneg : ∀ x : Vec d, 0 ≤ eucNorm x := by
    intro x
    unfold eucNorm
    exact Real.sqrt_nonneg _
  have heuc_sq : ∀ x : Vec d, (eucNorm x) ^ 2 = eucDot x x := by
    intro x
    unfold eucNorm
    exact Real.sq_sqrt (hdot_self_nonneg x)
  have hcs : ∀ x y : Vec d,
      |eucDot x y| ≤ eucNorm x * eucNorm y := by
    intro x y
    have hsq : (eucDot x y) ^ 2 ≤ eucDot x x * eucDot y y := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
      simpa [eucDot, sq] using h
    have hsq' : (eucDot x y) ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
      rw [mul_pow, heuc_sq x, heuc_sq y]
      exact hsq
    apply abs_le_of_sq_le_sq hsq'
    exact mul_nonneg (heuc_nonneg _) (heuc_nonneg _)
  have hnorm_sub_le :
      ∀ x y : Vec d, eucNorm y ≤ M → M < eucNorm x →
        eucNorm (x - y) ≤ 2 * eucNorm x := by
    intro x y hy hMx
    have hexp :
        eucDot (x - y) (x - y) =
          eucDot x x - 2 * eucDot x y + eucDot y y := by
      have h1 :
          (∑ i : Fin d, (x i - y i) * (x i - y i)) =
            ∑ i : Fin d, (x i * x i - 2 * (x i * y i) + y i * y i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      calc
        eucDot (x - y) (x - y)
            = ∑ i : Fin d, (x i - y i) * (x i - y i) := by
                simp [eucDot, Pi.sub_apply]
        _ = ∑ i : Fin d,
              (x i * x i - 2 * (x i * y i) + y i * y i) := h1
        _ = eucDot x x - 2 * eucDot x y + eucDot y y := by
              simp only [eucDot]
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum]
    have hny_le : eucNorm y ≤ eucNorm x :=
      le_of_lt (lt_of_le_of_lt hy hMx)
    have hsum_le : eucNorm x + eucNorm y ≤ 2 * eucNorm x := by
      linarith
    have hsqle :
        (eucNorm x + eucNorm y) ^ 2 ≤ (2 * eucNorm x) ^ 2 := by
      rw [sq_le_sq,
        abs_of_nonneg (add_nonneg (heuc_nonneg _) (heuc_nonneg _)),
        abs_of_nonneg (mul_nonneg (by norm_num) (heuc_nonneg _))]
      exact hsum_le
    have hdot_ineq :
        eucDot (x - y) (x - y) ≤ (2 * eucNorm x) ^ 2 := by
      calc
        eucDot (x - y) (x - y) =
            eucDot x x - 2 * eucDot x y + eucDot y y := hexp
        _ ≤ eucDot x x + 2 * (eucNorm x * eucNorm y) + eucDot y y := by
              have hbounds := abs_le.mp (hcs x y)
              nlinarith [hbounds.1, hbounds.2]
        _ = (eucNorm x + eucNorm y) ^ 2 := by
              rw [← heuc_sq x, ← heuc_sq y]
              ring
        _ ≤ (2 * eucNorm x) ^ 2 := hsqle
    calc
      eucNorm (x - y) = Real.sqrt (eucDot (x - y) (x - y)) := rfl
      _ ≤ Real.sqrt ((2 * eucNorm x) ^ 2) := Real.sqrt_le_sqrt hdot_ineq
      _ = 2 * eucNorm x := by
            rw [Real.sqrt_sq_eq_abs]
            exact abs_of_nonneg
              (mul_nonneg (by norm_num) (heuc_nonneg _))
  have houtside_pointwise :
      ∀ p ∈ Eᶜ, F p ≤ 4 * C_H * (eucNorm p.1) ^ 2 := by
    intro p hp
    have hp_not : p.1 ∉ B := by
      intro hpB
      exact hp ⟨hpB, trivial⟩
    have hp_gt : M < eucNorm p.1 := by
      dsimp [B, localBall] at hp_not
      exact not_le.mp hp_not
    have hbound := hnorm_sub_le p.1 (g p) (hg_bound p) hp_gt
    have hsquare' :
        (eucNorm (p.1 - g p)) ^ 2 ≤ (2 * eucNorm p.1) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (heuc_nonneg _),
        abs_of_nonneg
          (mul_nonneg (by norm_num) (heuc_nonneg (p.1)))]
      exact hbound
    have hsquare :
        (eucNorm (p.1 - g p)) ^ 2 ≤ 4 * (eucNorm p.1) ^ 2 := by
      calc
        (eucNorm (p.1 - g p)) ^ 2 ≤ (2 * eucNorm p.1) ^ 2 := hsquare'
        _ = 4 * (eucNorm p.1) ^ 2 := by ring
    dsimp [F, Q]
    calc
      eucDot (p.1 - g p) (H.mulVec (p.1 - g p))
          ≤ C_H * (eucNorm (p.1 - g p)) ^ 2 := hC_H_bound _
      _ ≤ C_H * (4 * (eucNorm p.1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsquare hC_H_nonneg
      _ = 4 * C_H * (eucNorm p.1) ^ 2 := by ring
  let Rfun : Vec d × Vec d → ℝ :=
    fun p => 4 * C_H * (eucNorm p.1) ^ 2
  have hfst_int :
      Integrable (fun p : Vec d × Vec d => (eucNorm p.1) ^ 2)
        (jointMeasure Sigma nu) := by
    simpa [jointMeasure] using hnu_sq.comp_fst G
  have hR_int : Integrable Rfun (jointMeasure Sigma nu) := by
    dsimp [Rfun]
    exact hfst_int.const_mul (4 * C_H)
  have h_out_le :
      ∫ p in Eᶜ, F p ∂(jointMeasure Sigma nu)
        ≤ ∫ p in Eᶜ, Rfun p ∂(jointMeasure Sigma nu) :=
    MeasureTheory.setIntegral_mono_on hF_int.integrableOn hR_int.integrableOn
      hE_meas.compl houtside_pointwise
  have hBcomp : Bᶜ = {t : Vec d | M < eucNorm t} := by
    ext t
    simp [B, localBall, not_le]
  have hEcomp : Eᶜ = Bᶜ ×ˢ (Set.univ : Set (Vec d)) := by
    ext p
    simp [E]
  have hμout :
      (jointMeasure Sigma nu).restrict Eᶜ = (nu.restrict Bᶜ).prod G := by
    rw [hEcomp]
    simpa [jointMeasure] using
      (Measure.prod_restrict (μ := nu) (ν := G) Bᶜ Set.univ).symm
  have hR_prod_int : Integrable Rfun ((nu.restrict Bᶜ).prod G) := by
    have h := hR_int.integrableOn (s := Eᶜ)
    simpa [MeasureTheory.IntegrableOn, hμout] using h
  have hR_out_integral :
      ∫ p in Eᶜ, Rfun p ∂(jointMeasure Sigma nu)
        = 4 * C_H *
            ∫ t in {t : Vec d | M < eucNorm t}, (eucNorm t) ^ 2 ∂nu := by
    calc
      ∫ p in Eᶜ, Rfun p ∂(jointMeasure Sigma nu)
          = ∫ p, Rfun p ∂((jointMeasure Sigma nu).restrict Eᶜ) := rfl
      _ = ∫ p, Rfun p ∂((nu.restrict Bᶜ).prod G) := by rw [hμout]
      _ = ∫ t : Vec d,
            (∫ z : Vec d, Rfun (t, z) ∂G) ∂(nu.restrict Bᶜ) :=
            MeasureTheory.integral_prod Rfun hR_prod_int
      _ = ∫ t : Vec d,
            4 * C_H * (eucNorm t) ^ 2 ∂(nu.restrict Bᶜ) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with t
            dsimp [Rfun]
            rw [MeasureTheory.integral_const]
            simp [MeasureTheory.Measure.real]
      _ = 4 * C_H *
            ∫ t : Vec d, (eucNorm t) ^ 2 ∂(nu.restrict Bᶜ) := by
            rw [MeasureTheory.integral_const_mul]
      _ = 4 * C_H *
            ∫ t in {t : Vec d | M < eucNorm t}, (eucNorm t) ^ 2 ∂nu := by
            rw [hBcomp]
  calc
    posteriorRisk Sigma H nu
        ≤ ∫ p, F p ∂(jointMeasure Sigma nu) := hrisk_le
    _ = ∫ p in E, F p ∂(jointMeasure Sigma nu) +
          ∫ p in Eᶜ, F p ∂(jointMeasure Sigma nu) :=
          (MeasureTheory.integral_add_compl hE_meas hF_int).symm
    _ ≤ BayesRisk M Sigma H +
          ∫ p in Eᶜ, Rfun p ∂(jointMeasure Sigma nu) :=
          add_le_add h_inside_le h_out_le
    _ = BayesRisk M Sigma H +
          4 * C_H *
            ∫ t in {t : Vec d | M < eucNorm t}, (eucNorm t) ^ 2 ∂nu := by
          rw [hR_out_integral]
  /- @proof-region region.target-node.session.3515b926e137b710 end -/

end Statlib.Imported

