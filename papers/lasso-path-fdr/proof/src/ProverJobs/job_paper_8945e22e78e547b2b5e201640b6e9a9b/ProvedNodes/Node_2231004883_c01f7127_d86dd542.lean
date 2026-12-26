import Statlib.StatFoundation.Convergence.AnalysisTools.CdfQuantile
import Statlib.StatFoundation.RandomVariable.Gaussian.Standard
import Lean
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Vocabulary
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Base

namespace PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem scalar_shift_profiles_c01f7127 : ∀ (a : ℝ) (ha : 0 < a),
    let gamma : Measure ℝ := gaussianReal 0 1
    let x : ℝ → ℝ := fun t => gamma.real {w : ℝ | a < |t + w|}
    let r : ℝ → ℝ := fun t => ∫ w : ℝ, (lassoSoftThreshold a (t + w) - t) ^ 2 ∂gamma
    let b : ℝ := 2 * lassoPhi (-a)
    x 0 = b ∧
    r 0 = 2 * lassoH a ∧
    b < 1 ∧
    (∀ t : ℝ, 0 ≤ t → b ≤ x t ∧ x t < 1) ∧
    Continuous x ∧
    Continuous r ∧
    Filter.Tendsto x Filter.atTop (nhds 1) ∧
    Filter.Tendsto r Filter.atTop (nhds (1 + a ^ 2)) := by
  /- @proof-region region.target-node.session.d2bdf0fb10ce9561 begin -/
  intro a ha
  dsimp only
  let γ : Measure ℝ := gaussianReal 0 1
  let X : ℝ → ℝ := fun t => γ.real {w : ℝ | a < |t + w|}
  let R : ℝ → ℝ := fun t => ∫ w : ℝ, (lassoSoftThreshold a (t + w) - t) ^ 2 ∂γ
  change X 0 = 2 * lassoPhi (-a) ∧ R 0 = 2 * lassoH a ∧
    2 * lassoPhi (-a) < 1 ∧ (∀ t : ℝ, 0 ≤ t → 2 * lassoPhi (-a) ≤ X t ∧ X t < 1) ∧
    Continuous X ∧ Continuous R ∧ Filter.Tendsto X Filter.atTop (nhds 1) ∧
    Filter.Tendsto R Filter.atTop (nhds (1 + a ^ 2))
  have hclip : ∀ u : ℝ, lassoSoftThreshold a u = u - min a (max (-a) u) := by
    intro u
    rcases lt_trichotomy u 0 with hn | hz | hp
    · rw [lassoSoftThreshold, Real.sign_of_neg hn, abs_of_neg hn]
      have hm : max (-a) u ≤ a := max_le (by linarith) (by linarith)
      rw [min_eq_right hm]
      by_cases h : u ≤ -a
      · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ -u - a)]
        ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_right (by linarith : -u - a ≤ 0)]
        ring
    · subst u
      simp [lassoSoftThreshold, max_eq_right (by linarith : -a ≤ 0), min_eq_right ha.le]
    · rw [lassoSoftThreshold, Real.sign_of_pos hp, abs_of_pos hp,
        max_eq_right (by linarith : -a ≤ u)]
      by_cases h : u ≤ a
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_left (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
        ring
  let F : ℝ → ℝ → ℝ := fun t w => (w - min a (max (-a) (t + w))) ^ 2
  have hR : R = fun t => ∫ w, F t w ∂γ := by
    funext t
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp [F]
    rw [hclip]
    congr 1
    ring
  have hF (t w : ℝ) : ‖F t w‖ ≤ 2 * w ^ 2 + 2 * a ^ 2 := by
    let c := min a (max (-a) (t + w))
    have hc : |c| ≤ a := abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
    have hc2 : c ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg c, sq_abs c]
    change ‖(w - c) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (w + c)]
  have hmean : (∫ w : ℝ, w ∂γ) = 0 := integral_id_gaussianReal
  have hsecond : (∫ w : ℝ, w ^ 2 ∂γ) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun w : ℝ => w) continuous_id.measurable.aemeasurable] at hv
    simpa [γ, hmean, integral_id_gaussianReal] using hv
  have hi (n : ℕ) : Integrable (fun w : ℝ => w ^ n) γ :=
    (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
      (μ₀ := 0) (v := 1) n (1 : ENNReal) (by simp)).integrable le_rfl
  have hi₁ : Integrable (fun w : ℝ => w) γ := by simpa using hi 1
  have hbound : Integrable (fun w : ℝ => 2 * w ^ 2 + 2 * a ^ 2) γ :=
    ((hi 2).const_mul 2).add (integrable_const _)
  have hFw (t : ℝ) : Continuous (F t) := by
    dsimp [F]
    fun_prop
  have hFt (w : ℝ) : Continuous (fun t => F t w) := by
    dsimp [F]
    fun_prop
  haveI : NoAtoms γ := noAtoms_gaussianReal one_ne_zero
  have hlaw : Measure.map (fun w : ℝ => -w) γ = γ := by
    simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hpdf (s : Set ℝ) : γ.real s = ∫ w in s, lassoPhiDensity w := by
    change (gaussianReal 0 1 s).toReal = _
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
    · rfl
    · exact integral_nonneg (f := gaussianPDFReal 0 1) (fun w => gaussianPDFReal_nonneg 0 1 w)
  have hleft (c : ℝ) : γ.real (Set.Iio c) = lassoPhi c := by
    rw [lassoPhi, cdf_eq_real]
    change γ.real (Set.Iio c) = γ.real (Set.Iic c)
    rw [hpdf, hpdf, integral_Iic_eq_integral_Iio]
  have htail (c : ℝ) : γ.real (Set.Ioi c) = lassoPhi (-c) := by
    rw [← hleft]
    have he : (fun w : ℝ => -w) ⁻¹' Set.Iio (-c) = Set.Ioi c := by
      ext w
      change -w < -c ↔ c < w
      exact neg_lt_neg_iff
    change (γ (Set.Ioi c)).toReal = (γ (Set.Iio (-c))).toReal
    rw [← he, ← Measure.map_apply continuous_neg.measurable measurableSet_Iio, hlaw]
  have hcdf : Continuous lassoPhi :=
    Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms γ inferInstance inferInstance
  have hXform (t : ℝ) : X t = lassoPhi (t - a) + lassoPhi (-a - t) := by
    have he : {w : ℝ | a < |t + w|} = Set.Ioi (a - t) ∪ Set.Iio (-a - t) := by
      ext w
      change a < |t + w| ↔ a - t < w ∨ w < -a - t
      by_cases h : 0 ≤ t + w
      · rw [abs_of_nonneg h]
        constructor
        · intro hw
          exact Or.inl (by linarith)
        · rintro (hw | hw) <;> linarith
      · rw [abs_of_neg (lt_of_not_ge h)]
        constructor
        · intro hw
          exact Or.inr (by linarith)
        · rintro (hw | hw) <;> linarith
    have hd : Disjoint (Set.Ioi (a - t)) (Set.Iio (-a - t)) := by
      refine Set.disjoint_left.mpr fun w hw hv => ?_
      change a - t < w at hw
      change w < -a - t at hv
      linarith
    change γ.real {w : ℝ | a < |t + w|} = _
    rw [he, measureReal_union hd measurableSet_Iio, htail, hleft]
    ring_nf
  have hX0 : X 0 = 2 * lassoPhi (-a) := by
    rw [hXform]
    simp
    ring
  have hdp (w : ℝ) : HasDerivAt lassoPhiDensity (-w * lassoPhiDensity w) w :=
    Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal w
  have hpc : Continuous lassoPhiDensity := continuous_iff_continuousAt.mpr fun w =>
    (hdp w).continuousAt
  have hcdfI (w : ℝ) : lassoPhi w = ∫ u in Set.Iic w, lassoPhiDensity u := by
    rw [lassoPhi, cdf_eq_real]
    exact hpdf _
  have hdif (u v : ℝ) (h : u ≤ v) :
      lassoPhi v - lassoPhi u = ∫ w in u..v, lassoPhiDensity w := by
    rw [intervalIntegral.integral_of_le h, hcdfI u, hcdfI v]
    have hp : Integrable lassoPhiDensity volume := integrable_gaussianPDFReal 0 1
    have he := setIntegral_union (Set.Iic_disjoint_Ioc (a := u) (b := u) (c := v) le_rfl)
      measurableSet_Ioc hp.integrableOn hp.integrableOn
    rw [Set.Iic_union_Ioc_eq_Iic h] at he
    linarith
  have hcdfD (v : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity v) v := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hpc.intervalIntegrable v v)
      (hpc.stronglyMeasurableAtFilter volume (nhds v)) hpc.continuousAt).const_add (lassoPhi v)
    have he : (fun u => lassoPhi v + ∫ w in v..u, lassoPhiDensity w) = lassoPhi := by
      funext u
      rcases le_total v u with huv | huv
      · rw [← hdif v u huv]
        ring
      · rw [intervalIntegral.integral_symm u v, ← hdif u v huv]
        ring
    rwa [he] at h
  have hR0 : R 0 = 2 * lassoH a := by
    let J : ℝ → ℝ := fun w => (w - a) ^ 2
    let K : ℝ → ℝ := (Set.Ioi a).indicator J
    have hJ : Continuous J := by
      dsimp [J]
      fun_prop
    have hKm : Measurable K := hJ.measurable.indicator measurableSet_Ioi
    have hfold : (∫ w, F 0 w ∂γ) = 2 * ∫ w in Set.Ioi a, J w ∂γ := by
      have hsplit (w : ℝ) : F 0 w = K w + K (-w) := by
        dsimp [F]
        rw [zero_add]
        by_cases hp : a < w
        · have hm : ¬ a < -w := by linarith
          have h1 : w ∈ Set.Ioi a := hp
          have h2 : -w ∉ Set.Ioi a := hm
          simp [K, J, h1, h2, max_eq_right (by linarith : -a ≤ w), min_eq_left hp.le]
        · by_cases hn : a < -w
          · have h1 : w ∉ Set.Ioi a := hp
            have h2 : -w ∈ Set.Ioi a := hn
            simp [K, J, h1, h2, max_eq_left (by linarith : w ≤ -a),
              min_eq_right (by linarith : -a ≤ a)]
            ring
          · have h1 : w ∉ Set.Ioi a := hp
            have h2 : -w ∉ Set.Ioi a := hn
            simp [K, h1, h2, max_eq_right (by linarith : -a ≤ w),
              min_eq_right (le_of_not_gt hp)]
      have hKi : Integrable K γ := by
        refine hbound.mono' hKm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
        have hk : 0 ≤ K w := by
          by_cases h : w ∈ Set.Ioi a <;> simp [K, J, h, sq_nonneg]
        have hk' : 0 ≤ K (-w) := by
          by_cases h : -w ∈ Set.Ioi a <;> simp [K, J, h, sq_nonneg]
        have hb := hF 0 w
        rw [hsplit, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hk hk')] at hb
        rw [Real.norm_eq_abs, abs_of_nonneg hk]
        linarith
      have hKn : Integrable (fun w => K (-w)) γ := by
        refine hbound.mono' (hKm.comp continuous_neg.measurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => ?_)
        have hb := hF 0 (-w)
        have hk : ‖K (-w)‖ ≤ ‖F 0 (-w)‖ := by
          rw [hsplit, neg_neg]
          have hpos (v : ℝ) : 0 ≤ K v := by
            by_cases h : v ∈ Set.Ioi a <;> simp [K, J, h, sq_nonneg]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hpos _),
            abs_of_nonneg (add_nonneg (hpos _) (hpos _))]
          linarith [hpos w]
        exact hk.trans (by simpa using hb)
      have hsym : (∫ w, K (-w) ∂γ) = ∫ w, K w ∂γ := by
        have hm := integral_map (μ := γ) continuous_neg.measurable.aemeasurable
          (f := K) hKm.aestronglyMeasurable
        rw [hlaw] at hm
        exact hm.symm
      simp_rw [hsplit]
      rw [integral_add hKi hKn, hsym, show (∫ w, K w ∂γ) = ∫ w in Set.Ioi a, J w ∂γ from
        integral_indicator measurableSet_Ioi]
      ring
    rw [hR]
    change (∫ w, F 0 w ∂γ) = _
    rw [hfold]
    congr 1
    have he : (∫ w in Set.Ioi a, J w ∂γ) = ∫ w in Set.Ioi a, lassoPhiDensity w * J w := by
      rw [← integral_indicator measurableSet_Ioi, show γ = gaussianReal 0 1 from rfl,
        integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [] with w
      by_cases h : w ∈ Set.Ioi a <;> simp [h, lassoPhiDensity]
    rw [he]
    let c : ℝ := (√(2 * Real.pi))⁻¹
    have hφ (w : ℝ) : lassoPhiDensity w = c * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
      rw [lassoPhiDensity, gaussianPDFReal_def]
      push_cast
      simp only [sub_zero, mul_one]
      congr 2
      ring
    have hl0 : Filter.Tendsto lassoPhiDensity Filter.atTop (nhds 0) := by
      have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 2 : ℝ))
        (by norm_num) 0).mono_left atTop_le_cocompact
      rw [show lassoPhiDensity = fun w => c * Real.exp (-(1 / 2 : ℝ) * w ^ 2) from funext hφ]
      simpa only [Real.rpow_zero, one_mul, mul_zero] using h.const_mul c
    have hl1 : Filter.Tendsto (fun w => w * lassoPhiDensity w) Filter.atTop (nhds 0) := by
      have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 2 : ℝ))
        (by norm_num) 1).mono_left atTop_le_cocompact
      have hh := h.const_mul c
      rw [mul_zero] at hh
      refine hh.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with w hw
      simp only [Real.rpow_one, abs_of_nonneg hw, hφ]
      ring
    let G : ℝ → ℝ := fun w => (1 + a ^ 2) * lassoPhi w - (w - 2 * a) * lassoPhiDensity w
    have hG (w : ℝ) : HasDerivAt G (lassoPhiDensity w * J w) w := by
      have hd := ((hcdfD w).const_mul (1 + a ^ 2)).sub
        (((hasDerivAt_id w).sub_const (2 * a)).mul (hdp w))
      convert hd using 1 <;> dsimp [G, J, id] <;> ring
    have ht : Filter.Tendsto G Filter.atTop (nhds (1 + a ^ 2)) := by
      have hC : Filter.Tendsto lassoPhi Filter.atTop (nhds 1) := tendsto_cdf_atTop γ
      have h := (hC.const_mul (1 + a ^ 2)).sub (hl1.sub (hl0.const_mul (2 * a)))
      simp only [mul_one, mul_zero, sub_zero] at h
      refine h.congr' (Filter.Eventually.of_forall fun w => ?_)
      dsimp [G]
      ring
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun w _ => hG w)
      (fun w _ => mul_nonneg (gaussianPDFReal_nonneg 0 1 w) (sq_nonneg (w - a))) ht]
    have hs := measureReal_add_measureReal_compl (μ := γ) (s := Set.Iic a) measurableSet_Iic
    have hcomp : (Set.Iic a)ᶜ = Set.Ioi a := by
      ext w
      change (¬ w ≤ a) ↔ a < w
      exact not_le
    have hl : γ.real (Set.Iic a) = lassoPhi a := by rw [lassoPhi, cdf_eq_real]
    rw [hcomp, hl, htail, probReal_univ] at hs
    have hs' : 1 - lassoPhi a = lassoPhi (-a) := by linarith
    dsimp [G, lassoH]
    rw [← hs']
    ring
  have hXlt (t : ℝ) : X t < 1 := by
    have hmono : StrictMonoOn lassoPhi Set.univ :=
      strictMonoOn_of_deriv_pos convex_univ hcdf.continuousOn fun w _ => by
        rw [(hcdfD w).deriv]
        exact gaussianPDFReal_pos 0 1 w one_ne_zero
    have hlt : lassoPhi (-a - t) < lassoPhi (a - t) := hmono (by simp) (by simp) (by linarith)
    have he := measureReal_add_measureReal_compl (μ := γ) (s := Set.Iic (a - t)) measurableSet_Iic
    have he' : lassoPhi (a - t) + lassoPhi (t - a) = 1 := by
      have hcomp : (Set.Iic (a - t))ᶜ = Set.Ioi (a - t) := by
        ext w
        change (¬ w ≤ a - t) ↔ a - t < w
        exact not_le
      rw [hcomp, htail, probReal_univ] at he
      have hl : γ.real (Set.Iic (a - t)) = lassoPhi (a - t) := by
        rw [lassoPhi, cdf_eq_real]
      rw [hl, show -(a - t) = t - a by ring] at he
      exact he
    rw [hXform]
    linarith
  have hXle (t : ℝ) (ht : 0 ≤ t) : X 0 ≤ X t := by
    have hd (s : ℝ) : HasDerivAt X (lassoPhiDensity (s - a) - lassoPhiDensity (-a - s)) s := by
      rw [show X = fun v => lassoPhi (v - a) + lassoPhi (-a - v) from funext hXform]
      have h₁ := (hcdfD (s - a)).comp s ((hasDerivAt_id s).sub_const a)
      have h₂ := (hcdfD (-a - s)).comp s ((hasDerivAt_id s).const_sub (-a))
      simpa [Function.comp_def, sub_eq_add_neg] using h₁.add h₂
    have hm : MonotoneOn X (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
      · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs₀ : 0 ≤ s := interior_subset hs
        rw [(hd s).deriv, sub_nonneg, lassoPhiDensity, gaussianPDFReal_def]
        change (√(2 * Real.pi * (↑(1 : NNReal) : ℝ)))⁻¹ * _ ≤ _
        unfold lassoPhiDensity
        rw [gaussianPDFReal_def]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [mul_nonneg ha.le hs₀]
    exact hm (by show (0 : ℝ) ≤ 0; exact le_rfl) (by show 0 ≤ t; exact ht) ht
  have hXcont : Continuous X := by
    rw [show X = fun t => lassoPhi (t - a) + lassoPhi (-a - t) from funext hXform]
    exact (hcdf.comp (continuous_id.sub continuous_const)).add
      (hcdf.comp (continuous_const.sub continuous_id))
  have hRcont : Continuous R := by
    rw [hR]
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun s => (hFw s).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall (hF s))
      hbound (Filter.Eventually.of_forall fun w => (hFt w).continuousAt)
  have hXlim : Filter.Tendsto X Filter.atTop (nhds 1) := by
    have hbot : Filter.Tendsto (fun t : ℝ => -a - t) Filter.atTop Filter.atBot := by
      simpa only [sub_eq_add_neg] using
        Filter.tendsto_atBot_add_const_left Filter.atTop (-a) Filter.tendsto_neg_atTop_atBot
    have htop : Filter.Tendsto (fun t : ℝ => t - a) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-a) (f := fun t : ℝ => t) Filter.tendsto_id
    have h₁ : Filter.Tendsto lassoPhi Filter.atTop (nhds 1) := tendsto_cdf_atTop γ
    have h₀ : Filter.Tendsto lassoPhi Filter.atBot (nhds 0) := tendsto_cdf_atBot γ
    simpa only [show X = fun t => lassoPhi (t - a) + lassoPhi (-a - t) from funext hXform,
      add_zero] using (h₁.comp htop).add (h₀.comp hbot)
  have hRlim : Filter.Tendsto R Filter.atTop (nhds (1 + a ^ 2)) := by
    have hlimint : (∫ w : ℝ, (w - a) ^ 2 ∂γ) = 1 + a ^ 2 := by
      have hp (w : ℝ) : (w - a) ^ 2 = w ^ 2 - (2 * a) * w + a ^ 2 := by ring
      simp_rw [hp]
      have hs : Integrable (fun w : ℝ => w ^ 2 - (2 * a) * w) γ :=
        (hi 2).sub (hi₁.const_mul _)
      have hm : Integrable (fun w : ℝ => (2 * a) * w) γ := hi₁.const_mul _
      rw [integral_add hs (integrable_const (a ^ 2)),
        integral_sub (hi 2) hm, integral_const_mul, hmean, hsecond, integral_const]
      simp
    rw [hR, ← hlimint]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun s => (hFw s).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall (hF s)) hbound ?_
    refine Filter.Eventually.of_forall fun w => tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (a - w)] with t ht
    have hw : a ≤ t + w := by linarith
    exact (congrArg (fun c : ℝ => (w - c) ^ 2) (min_eq_left (hw.trans (le_max_right _ _)))).symm
  refine ⟨hX0, hR0, hX0 ▸ hXlt 0, ?_, hXcont, hRcont, hXlim, hRlim⟩
  intro t ht
  exact ⟨hX0 ▸ hXle t ht, hXlt t⟩
  /- @proof-region region.target-node.session.d2bdf0fb10ce9561 end -/

end

end Statlib.Imported

