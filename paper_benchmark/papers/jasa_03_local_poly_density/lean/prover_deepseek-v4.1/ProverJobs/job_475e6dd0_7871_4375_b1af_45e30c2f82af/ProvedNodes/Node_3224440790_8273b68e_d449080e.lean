import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem cdf_residual_second_moment_fubini_8273b68e : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_law : ProbabilityTheory.HasLaw Y ν μ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (g : ℝ → ℝ) (M : ℝ)
    (hg_meas : Measurable g) (hg_bdd : ∀ y : ℝ, |g y| ≤ M),
    let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν;
    let I : Ω → ℝ := fun ω =>
      ∫ y, ((if Y ω ≤ y then (1 : ℝ) else 0) - F y) * g y ∂ν;
    Integrable (fun ω : Ω => (I ω) ^ 2) μ ∧
      (∫ ω, (I ω) ^ 2 ∂μ) =
        ∫ y, (∫ z, g y * g z * (F (min y z) - F y * F z) ∂ν) ∂ν := by
  /- @proof-region region.target-node.session.23fa445a34a3b6f9 begin -/
  intro Ω _ μ _ ν _ Y hY_meas hY_law hF_cont g M hg_meas hg_bdd
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let I : Ω → ℝ := fun ω =>
    ∫ y, ((if Y ω ≤ y then (1 : ℝ) else 0) - F y) * g y ∂ν
  have hF_eq : ∀ t : ℝ, F t = (ν (Set.Iic t)).toReal := by
    intro t
    rfl
  have hF_bounds : ∀ t : ℝ, 0 ≤ F t ∧ F t ≤ 1 := by
    intro t
    have hnonempty : (ν (Set.Iic t)) ≠ ⊤ := measure_ne_top _ _
    have hle : ν (Set.Iic t) ≤ 1 := by
      calc ν (Set.Iic t) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    constructor
    · rw [hF_eq]
      exact ENNReal.toReal_nonneg
    · rw [hF_eq]
      simpa using ENNReal.toReal_mono (by simp) hle
  let k : Ω → ℝ → ℝ := fun ω y =>
    ((if Y ω ≤ y then (1 : ℝ) else 0) - F y) * g y
  have hk_meas_uncurry : Measurable (Function.uncurry k) := by
    have hY_fst : Measurable (fun p : Ω × ℝ => Y p.1) := hY_meas.comp measurable_fst
    have hs : MeasurableSet {p : Ω × ℝ | Y p.1 ≤ p.2} :=
      measurableSet_le hY_fst measurable_snd
    have hind : Measurable (Set.indicator {p : Ω × ℝ | Y p.1 ≤ p.2}
        (fun _ => (1 : ℝ))) := measurable_const.indicator hs
    have hF_snd : Measurable (fun p : Ω × ℝ => F p.2) :=
      hF_cont.measurable.comp measurable_snd
    have hg_snd : Measurable (fun p : Ω × ℝ => g p.2) := hg_meas.comp measurable_snd
    simpa [Function.uncurry, k, Set.indicator] using (hind.sub hF_snd).mul hg_snd
  have hk_meas_y : ∀ ω, Measurable (k ω) := by
    intro ω
    have hs : MeasurableSet {y : ℝ | Y ω ≤ y} :=
      measurableSet_le measurable_const measurable_id
    have hb : Measurable (fun y : ℝ => if Y ω ≤ y then (1 : ℝ) else 0) := by
      have hind : Measurable (Set.indicator {y : ℝ | Y ω ≤ y} (fun _ : ℝ => (1 : ℝ))) :=
        (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).indicator hs
      simpa [Set.indicator] using hind
    exact (hb.sub hF_cont.measurable).mul hg_meas
  have hk_bound : ∀ ω y, |k ω y| ≤ M := by
    intro ω y
    have hb : |(if Y ω ≤ y then (1 : ℝ) else 0) - F y| ≤ 1 := by
      split_ifs
      · rw [abs_le]
        constructor <;> linarith [hF_bounds y]
      · rw [abs_le]
        constructor <;> linarith [hF_bounds y]
    have hk_g : |k ω y| ≤ |g y| := by
      dsimp only [k]
      rw [abs_mul]
      calc |(if Y ω ≤ y then (1 : ℝ) else 0) - F y| * |g y|
          ≤ 1 * |g y| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ = |g y| := one_mul _
    exact le_trans hk_g (hg_bdd y)
  have hk_int : ∀ ω, Integrable (k ω) ν := by
    intro ω
    apply Integrable.of_bound (hk_meas_y ω).aestronglyMeasurable M
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact hk_bound ω y
  have hI_bound : ∀ ω, |I ω| ≤ M := by
    intro ω
    calc |I ω| = ‖∫ y, k ω y ∂ν‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ y, ‖k ω y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, M ∂ν := by
        apply integral_mono_ae (hk_int ω).norm (integrable_const M)
        filter_upwards with y
        rw [Real.norm_eq_abs]
        exact hk_bound ω y
      _ = M := by simp
  have hI_strong : StronglyMeasurable I := by
    have h := hk_meas_uncurry.stronglyMeasurable.integral_prod_right (ν := ν)
    simpa [I, k] using h
  have hI2_int : Integrable (fun ω : Ω => (I ω) ^ 2) μ := by
    refine Integrable.of_bound (μ := μ) ?_ (M ^ 2) ?_
    · simpa [pow_two] using (hI_strong.mul hI_strong).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hI_bound ω) 2
  have hset_meas : ∀ t : ℝ, MeasurableSet {ω : Ω | Y ω ≤ t} :=
    fun t => measurableSet_le hY_meas measurable_const
  have hY_measure : ∀ t : ℝ, μ.real {ω : Ω | Y ω ≤ t} = F t := by
    intro t
    have hpre : Measure.map Y μ (Set.Iic t) = ν (Set.Iic t) := by
      simpa using congrArg (fun η : Measure ℝ => η (Set.Iic t)) hY_law.map_eq
    rw [Measure.map_apply hY_meas measurableSet_Iic] at hpre
    have hset : {ω : Ω | Y ω ≤ t} = Y ⁻¹' Set.Iic t := by
      ext ω
      simp [Set.Iic]
    rw [hF_eq]
    change (μ {ω : Ω | Y ω ≤ t}).toReal = (ν (Set.Iic t)).toReal
    rw [hset, hpre]
  let A : ℝ → Ω → ℝ := fun t ω => if Y ω ≤ t then (1 : ℝ) else 0
  have hA_indicator : ∀ t : ℝ,
      A t = Set.indicator {ω : Ω | Y ω ≤ t} (fun _ : Ω => (1 : ℝ)) := by
    intro t
    funext ω
    simp [A, Set.indicator]
  have hA_meas : ∀ t : ℝ, Measurable (A t) := by
    intro t
    rw [hA_indicator t]
    exact measurable_const.indicator (hset_meas t)
  have hA_integral : ∀ t : ℝ, ∫ ω, A t ω ∂μ = F t := by
    intro t
    rw [hA_indicator t]
    calc ∫ ω, {ω : Ω | Y ω ≤ t}.indicator (fun _ : Ω => (1 : ℝ)) ω ∂μ
        = μ.real {ω : Ω | Y ω ≤ t} := by
            simpa using integral_indicator_one (μ := μ) (hset_meas t)
      _ = F t := hY_measure t
  have hA_int : ∀ t : ℝ, Integrable (A t) μ := by
    intro t
    refine Integrable.of_bound (hA_meas t).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    dsimp [A]
    split_ifs <;> norm_num
  have hA_mul : ∀ y z : ℝ, A y * A z = A (min y z) := by
    intro y z
    funext ω
    dsimp [A]
    by_cases hmin : Y ω ≤ min y z
    · have hboth := le_min_iff.mp hmin
      simp [hmin, hboth.1, hboth.2]
    · have hnot : ¬ (Y ω ≤ y ∧ Y ω ≤ z) := fun h => hmin (le_min h.1 h.2)
      by_cases hy : Y ω ≤ y
      · have hz : ¬ Y ω ≤ z := fun hz => hnot ⟨hy, hz⟩
        simp [hmin, hy, hz]
      · simp [hmin, hy]
  have hA_prod_integral : ∀ y z : ℝ,
      ∫ ω, A y ω * A z ω ∂μ = F (min y z) := by
    intro y z
    change ∫ ω, (A y * A z) ω ∂μ = F (min y z)
    rw [hA_mul y z]
    exact hA_integral (min y z)
  have h_cov : ∀ y z : ℝ,
      ∫ ω, (A y ω - F y) * (A z ω - F z) ∂μ =
        F (min y z) - F y * F z := by
    intro y z
    let g1 : Ω → ℝ := fun ω => A y ω * A z ω
    let g2 : Ω → ℝ := fun ω => F z * A y ω
    let g3 : Ω → ℝ := fun ω => F y * A z ω
    let g4 : Ω → ℝ := fun _ => F y * F z
    have hg1 : Integrable g1 μ := by
      dsimp [g1]
      rw [show (fun ω : Ω => A y ω * A z ω) = A y * A z from rfl, hA_mul y z]
      exact hA_int (min y z)
    have hg2 : Integrable g2 μ := (hA_int y).const_mul (F z)
    have hg3 : Integrable g3 μ := (hA_int z).const_mul (F y)
    have hg4 : Integrable g4 μ := integrable_const _
    have h12 : Integrable (fun ω => g1 ω - g2 ω) μ := hg1.sub hg2
    have h123 : Integrable (fun ω => (g1 ω - g2 ω) - g3 ω) μ := h12.sub hg3
    have hg2_int : ∫ ω, g2 ω ∂μ = F z * F y := by
      dsimp [g2]
      rw [integral_const_mul, hA_integral y]
    have hg3_int : ∫ ω, g3 ω ∂μ = F y * F z := by
      dsimp [g3]
      rw [integral_const_mul, hA_integral z]
    have hg4_int : ∫ ω, g4 ω ∂μ = F y * F z := by
      simp [g4]
    have hexpand :
        ∫ ω, (A y ω - F y) * (A z ω - F z) ∂μ =
          ∫ ω, ((g1 ω - g2 ω) - g3 ω + g4 ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      dsimp [g1, g2, g3, g4]
      ring
    have hcalc :
        ∫ ω, ((g1 ω - g2 ω) - g3 ω + g4 ω) ∂μ =
          (F (min y z) - F z * F y - F y * F z) + F y * F z := by
      rw [integral_add h123 hg4, integral_sub h12 hg3, integral_sub hg1 hg2]
      dsimp [g1]
      rw [hA_prod_integral y z, hg2_int, hg3_int, hg4_int]
    rw [hexpand, hcalc]
    ring
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hg_bdd 0)
  let K : Ω × (ℝ × ℝ) → ℝ := fun p => k p.1 p.2.1 * k p.1 p.2.2
  have hk_first_meas : Measurable (fun p : Ω × (ℝ × ℝ) => k p.1 p.2.1) := by
    have hYfst : Measurable (fun p : Ω × (ℝ × ℝ) => Y p.1) := hY_meas.comp measurable_fst
    have hy : Measurable (fun p : Ω × (ℝ × ℝ) => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hs : MeasurableSet {p : Ω × (ℝ × ℝ) | Y p.1 ≤ p.2.1} :=
      measurableSet_le hYfst hy
    have hind : Measurable (Set.indicator {p : Ω × (ℝ × ℝ) | Y p.1 ≤ p.2.1}
        (fun _ : Ω × (ℝ × ℝ) => (1 : ℝ))) := measurable_const.indicator hs
    have hFy : Measurable (fun p : Ω × (ℝ × ℝ) => F p.2.1) :=
      hF_cont.measurable.comp hy
    have hgy : Measurable (fun p : Ω × (ℝ × ℝ) => g p.2.1) := hg_meas.comp hy
    simpa [k, Set.indicator] using (hind.sub hFy).mul hgy
  have hk_second_meas : Measurable (fun p : Ω × (ℝ × ℝ) => k p.1 p.2.2) := by
    have hYfst : Measurable (fun p : Ω × (ℝ × ℝ) => Y p.1) := hY_meas.comp measurable_fst
    have hz : Measurable (fun p : Ω × (ℝ × ℝ) => p.2.2) :=
      measurable_snd.comp measurable_snd
    have hs : MeasurableSet {p : Ω × (ℝ × ℝ) | Y p.1 ≤ p.2.2} :=
      measurableSet_le hYfst hz
    have hind : Measurable (Set.indicator {p : Ω × (ℝ × ℝ) | Y p.1 ≤ p.2.2}
        (fun _ : Ω × (ℝ × ℝ) => (1 : ℝ))) := measurable_const.indicator hs
    have hFz : Measurable (fun p : Ω × (ℝ × ℝ) => F p.2.2) :=
      hF_cont.measurable.comp hz
    have hgz : Measurable (fun p : Ω × (ℝ × ℝ) => g p.2.2) := hg_meas.comp hz
    simpa [k, Set.indicator] using (hind.sub hFz).mul hgz
  have hK_meas : Measurable K := by
    simpa [K] using hk_first_meas.mul hk_second_meas
  have hK_bound : ∀ p : Ω × (ℝ × ℝ), |K p| ≤ M ^ 2 := by
    intro p
    dsimp [K]
    rw [abs_mul]
    have hb := mul_le_mul (hk_bound p.1 p.2.1) (hk_bound p.1 p.2.2)
      (abs_nonneg _) hM_nonneg
    simpa [pow_two] using hb
  have hK_int : Integrable K (μ.prod (ν.prod ν)) := by
    refine Integrable.of_bound (μ := μ.prod (ν.prod ν)) ?_ (M ^ 2) ?_
    · exact hK_meas.aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs]
      exact hK_bound p
  have hinner_int : ∀ ω : Ω,
      Integrable (fun q : ℝ × ℝ => k ω q.1 * k ω q.2) (ν.prod ν) := by
    intro ω
    have hq1 : Measurable (fun q : ℝ × ℝ => k ω q.1) :=
      (hk_meas_y ω).comp measurable_fst
    have hq2 : Measurable (fun q : ℝ × ℝ => k ω q.2) :=
      (hk_meas_y ω).comp measurable_snd
    refine Integrable.of_bound (μ := ν.prod ν) ?_ (M ^ 2) ?_
    · exact (hq1.mul hq2).aestronglyMeasurable
    · filter_upwards with q
      rw [Real.norm_eq_abs, abs_mul]
      have hb := mul_le_mul (hk_bound ω q.1) (hk_bound ω q.2)
        (abs_nonneg _) hM_nonneg
      simpa [pow_two] using hb
  have hsq : ∀ ω : Ω,
      (I ω) ^ 2 = ∫ y, (∫ z, k ω y * k ω z ∂ν) ∂ν := by
    intro ω
    have hinner : ∀ y : ℝ, (∫ z, k ω y * k ω z ∂ν) = k ω y * I ω := by
      intro y
      rw [integral_const_mul]
    have h1 : (I ω) ^ 2 = ∫ y, k ω y * I ω ∂ν := by
      rw [pow_two, integral_mul_const]
    have h2 : (∫ y, k ω y * I ω ∂ν) =
        ∫ y, (∫ z, k ω y * k ω z ∂ν) ∂ν := by
      apply integral_congr_ae
      filter_upwards with y
      exact (hinner y).symm
    exact h1.trans h2
  have hcovK : ∀ y z : ℝ,
      ∫ ω, K (ω, (y, z)) ∂μ =
        g y * g z * (F (min y z) - F y * F z) := by
    intro y z
    have hfun : (fun ω : Ω => K (ω, (y, z))) =
        fun ω => (g y * g z) * ((A y ω - F y) * (A z ω - F z)) := by
      funext ω
      dsimp [K, k, A]
      ring
    rw [hfun, integral_const_mul, h_cov y z]
  have hinner_prod : ∀ ω : Ω,
      ∫ q : ℝ × ℝ, K (ω, q) ∂(ν.prod ν) =
        ∫ y, (∫ z, k ω y * k ω z ∂ν) ∂ν := by
    intro ω
    simpa [K] using
      integral_prod (fun q : ℝ × ℝ => k ω q.1 * k ω q.2) (hinner_int ω)
  have hI_viaK : (∫ ω, (I ω) ^ 2 ∂μ) =
      ∫ ω, ∫ q : ℝ × ℝ, K (ω, q) ∂(ν.prod ν) ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    exact (hsq ω).trans (hinner_prod ω).symm
  have hprod_int_eq :
      (∫ p : Ω × (ℝ × ℝ), K p ∂(μ.prod (ν.prod ν))) =
        ∫ ω, ∫ q : ℝ × ℝ, K (ω, q) ∂(ν.prod ν) ∂μ :=
    integral_prod K hK_int
  have hprod_to_I :
      (∫ p : Ω × (ℝ × ℝ), K p ∂(μ.prod (ν.prod ν))) =
        ∫ ω, (I ω) ^ 2 ∂μ :=
    hprod_int_eq.trans hI_viaK.symm
  have hprod_to_ω :
      (∫ p : Ω × (ℝ × ℝ), K p ∂(μ.prod (ν.prod ν))) =
        ∫ q : ℝ × ℝ, ∫ ω, K (ω, q) ∂μ ∂(ν.prod ν) :=
    integral_prod_symm K hK_int
  have hI_eq_q :
      (∫ ω, (I ω) ^ 2 ∂μ) =
        ∫ q : ℝ × ℝ, ∫ ω, K (ω, q) ∂μ ∂(ν.prod ν) :=
    hprod_to_I.symm.trans hprod_to_ω
  have hcov_fun_int :
      Integrable (fun q : ℝ × ℝ => ∫ ω, K (ω, q) ∂μ) (ν.prod ν) :=
    hK_int.integral_prod_right
  let R : ℝ × ℝ → ℝ := fun q =>
    g q.1 * g q.2 * (F (min q.1 q.2) - F q.1 * F q.2)
  have hfun_eq : (fun q : ℝ × ℝ => ∫ ω, K (ω, q) ∂μ) = R := by
    funext q
    exact hcovK q.1 q.2
  have hR_int : Integrable R (ν.prod ν) := by
    rw [← hfun_eq]
    exact hcov_fun_int
  have hq_integral :
      (∫ q : ℝ × ℝ, ∫ ω, K (ω, q) ∂μ ∂(ν.prod ν)) =
        ∫ q : ℝ × ℝ, R q ∂(ν.prod ν) := by
    apply integral_congr_ae
    filter_upwards with q
    exact congrFun hfun_eq q
  have hR_prod :
      (∫ q : ℝ × ℝ, R q ∂(ν.prod ν)) =
        ∫ y, (∫ z, g y * g z * (F (min y z) - F y * F z) ∂ν) ∂ν := by
    simpa [R] using integral_prod R hR_int
  refine ⟨hI2_int, ?_⟩
  exact hI_eq_q.trans (hq_integral.trans hR_prod)
  /- @proof-region region.target-node.session.23fa445a34a3b6f9 end -/

end Statlib.Imported

