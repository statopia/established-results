import AppendixC6
import AppendixC4
import AMP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

/-! ### Pointwise properties of `xFn` and the averaged C.1 parameter -/

lemma xFn_ge_x0 {α : ℝ} (hα : 0 < α) (t : ℝ) :
    2 * Phi (-α) ≤ xFn α t := by
  rw [← xFn_zero α]
  by_cases ht : 0 ≤ t
  · rcases eq_or_lt_of_le ht with rfl | hpos
    · exact le_refl _
    · exact (xFn_strictMonoOn hα (Set.mem_Ici.mpr (le_refl 0))
        (Set.mem_Ici.mpr ht) hpos).le
  · push_neg at ht
    rw [← xFn_neg α t]
    exact (xFn_strictMonoOn hα (Set.mem_Ici.mpr (le_refl 0))
      (Set.mem_Ici.mpr (by linarith)) (by linarith)).le

lemma xFn_lt_one_all {α : ℝ} (hα : 0 < α) (t : ℝ) : xFn α t < 1 := by
  by_cases ht : 0 ≤ t
  · exact (xFn_pos_range hα ht).2
  · push_neg at ht
    have h := (xFn_pos_range hα (by linarith : 0 ≤ -t)).2
    rwa [xFn_neg] at h

lemma priorXFn_ge_x0 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {α τ : ℝ} (hα : 0 < α) :
    2 * Phi (-α) ≤ priorXFn ν α τ := by
  have hint : Integrable (fun x : ℝ => xFn α (x / τ)) ν :=
    integrable_priorXFn (ν := ν) (τ := τ) hα
  have hconst : Integrable (fun _ : ℝ => (2 * Phi (-α) : ℝ)) ν := integrable_const _
  have hmono := integral_mono_ae hconst hint
    (Eventually.of_forall fun x => xFn_ge_x0 hα (x / τ))
  calc
    2 * Phi (-α) = ∫ _x : ℝ, (2 * Phi (-α) : ℝ) ∂ν := by simp
    _ ≤ priorXFn ν α τ := hmono

lemma priorXFn_lt_x0_add {ν : Measure ℝ} {ε α τ : ℝ}
    (hν : IsPriorLaw ν ε) (hε0 : 0 < ε) (hα : 0 < α) :
    priorXFn ν α τ < 2 * Phi (-α) + ε * (1 - 2 * Phi (-α)) := by
  haveI : IsProbabilityMeasure ν := hν.1
  let s : Set ℝ := {x : ℝ | x ≠ 0}
  have hs_meas : MeasurableSet s := by
    have hset : s = ({0} : Set ℝ)ᶜ := by ext x; simp [s]
    rw [hset]
    exact (measurableSet_singleton 0).compl
  let f : ℝ → ℝ := fun x => 1 - xFn α (x / τ)
  have hx_int : Integrable (fun x : ℝ => xFn α (x / τ)) (ν.restrict s) :=
    (integrable_priorXFn (ν := ν) (τ := τ) hα).mono_measure Measure.restrict_le_self
  have h1_int : Integrable (fun _ : ℝ => (1 : ℝ)) (ν.restrict s) := integrable_const 1
  have hf_int : Integrable f (ν.restrict s) := h1_int.sub hx_int
  have hf_nonneg : 0 ≤ᶠ[ae (ν.restrict s)] f :=
    Eventually.of_forall fun x => by
      have := xFn_lt_one_all hα (x / τ)
      dsimp [f]
      linarith
  have hsupp : Function.support f = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    dsimp [f]
    exact sub_ne_zero.mpr (ne_of_gt (by
      have := xFn_lt_one_all hα (x / τ)
      simpa using sub_pos.mpr this))
  have huniv_pos : 0 < (ν.restrict s) Set.univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hν.2.1]
    exact ENNReal.ofReal_pos.mpr hε0
  have hpos_restrict : 0 < ∫ x, f x ∂(ν.restrict s) := by
    rw [integral_pos_iff_support_of_nonneg_ae hf_nonneg hf_int, hsupp]
    exact huniv_pos
  have hpos_set : 0 < ∫ x in s, f x ∂ν := by
    simpa [f] using hpos_restrict
  have hsub : (∫ x in s, f x ∂ν) =
      (∫ x in s, (1 : ℝ) ∂ν) - (∫ x in s, xFn α (x / τ) ∂ν) := by
    exact integral_sub h1_int hx_int
  have hone : (∫ x in s, (1 : ℝ) ∂ν) = ε := by
    rw [setIntegral_const]
    rw [measureReal_def, hν.2.1, ENNReal.toReal_ofReal hε0.le]
    simp [smul_eq_mul]
  have hsplit := priorXFn_eq_fdInf_add_setIntegral (ν := ν) (ε := ε) (α := α) (τ := τ)
    hν hε0.le hα
  have hset_integral : (∫ x in s, xFn α (x / τ) ∂ν) = priorXFn ν α τ - fdInf ν ε α := by
    linarith
  have hfd : fdInf ν ε α = (1 - ε) * (2 * Phi (-α)) := by
    unfold fdInf
    ring
  rw [hsub, hone, hset_integral, hfd] at hpos_set
  linarith

def avgEps0 (ν : Measure ℝ) (ε α τ : ℝ) : ℝ :=
  (priorXFn ν α τ - 2 * Phi (-α)) / (ε * (1 - 2 * Phi (-α)))

lemma avgEps0_nonneg {ν : Measure ℝ} {ε α τ : ℝ} [IsProbabilityMeasure ν]
    (hε0 : 0 < ε) (hα : 0 < α) : 0 ≤ avgEps0 ν ε α τ := by
  have hx0lt : 2 * Phi (-α) < 1 := x0_lt_one hα
  have hge := priorXFn_ge_x0 (ν := ν) (α := α) (τ := τ) hα
  have hnum : 0 ≤ priorXFn ν α τ - 2 * Phi (-α) := by linarith
  have hden : 0 < ε * (1 - 2 * Phi (-α)) := mul_pos hε0 (by linarith)
  unfold avgEps0
  exact div_nonneg hnum hden.le

lemma avgEps0_lt_one {ν : Measure ℝ} {ε α τ : ℝ}
    (hν : IsPriorLaw ν ε) (hε0 : 0 < ε) (hα : 0 < α) :
    avgEps0 ν ε α τ < 1 := by
  have hx0lt : 2 * Phi (-α) < 1 := x0_lt_one hα
  have hlt := priorXFn_lt_x0_add (ν := ν) (ε := ε) (α := α) (τ := τ) hν hε0 hα
  have hden : 0 < ε * (1 - 2 * Phi (-α)) := mul_pos hε0 (by linarith)
  unfold avgEps0
  rw [div_lt_one hden]
  linarith

lemma avgEps0_mul_eps {ν : Measure ℝ} {ε α τ : ℝ} (hε0 : ε ≠ 0) (hα : 0 < α) :
    ε * avgEps0 ν ε α τ = (priorXFn ν α τ - 2 * Phi (-α)) / (1 - 2 * Phi (-α)) := by
  have hx0lt : 2 * Phi (-α) < 1 := x0_lt_one hα
  have hden : 1 - 2 * Phi (-α) ≠ 0 := by linarith
  unfold avgEps0
  field_simp [hε0, hden]

lemma tppInfCurve_eq_avgEps0 {ν : Measure ℝ} {ε α τ : ℝ}
    (hε0 : 0 < ε) (hα : 0 < α) :
    tppInfCurve ν ε α τ = (1 - avgEps0 ν ε α τ) * (2 * Phi (-α)) + avgEps0 ν ε α τ := by
  have hx0lt : 2 * Phi (-α) < 1 := x0_lt_one hα
  have hden : 1 - 2 * Phi (-α) ≠ 0 := by linarith
  unfold tppInfCurve tdInf fdInf avgEps0
  field_simp [hε0.ne', hden]
  ring

lemma priorXFn_eq_c4b_expr {ν : Measure ℝ} {ε α τ : ℝ}
    (hε0 : 0 < ε) (hα : 0 < α) :
    priorXFn ν α τ = (1 - ε * avgEps0 ν ε α τ) * (2 * Phi (-α)) +
      ε * avgEps0 ν ε α τ := by
  have hx0lt : 2 * Phi (-α) < 1 := x0_lt_one hα
  have hden : 1 - 2 * Phi (-α) ≠ 0 := by linarith
  rw [avgEps0_mul_eps hε0.ne' hα]
  field_simp [hden]
  ring

lemma fdpInfCurve_eq_fdpInf_tpp {ν : Measure ℝ} {ε α τ : ℝ} (hε0 : 0 < ε) :
    fdpInfCurve ν ε α τ = fdpInf ε α (tppInfCurve ν ε α τ) := by
  have hden : ε ≠ 0 := hε0.ne'
  have htd : tppInfCurve ν ε α τ = tdInf ν ε α τ / ε := rfl
  unfold fdpInfCurve fdpInf fdInf
  rw [htd]
  have hmul : ε * (tdInf ν ε α τ / ε) = tdInf ν ε α τ := by field_simp [hden]
  rw [hmul]

/-! ### Pointwise Jensen reduction and the C.4 inequalities -/

def xEps (α t : ℝ) : ℝ :=
  (xFn α t - 2 * Phi (-α)) / (1 - 2 * Phi (-α))

lemma xEps_zero (α : ℝ) : xEps α 0 = 0 := by
  simp [xEps, xFn_zero]

lemma xEps_neg (α t : ℝ) : xEps α (-t) = xEps α t := by
  unfold xEps
  rw [xFn_neg]

lemma xEps_lt_one {α t : ℝ} (hα : 0 < α) : xEps α t < 1 := by
  have hx0 : 0 < 1 - 2 * Phi (-α) := by linarith [x0_lt_one hα]
  have hlt := xFn_lt_one_all hα t
  unfold xEps
  rw [div_lt_one hx0]
  linarith

lemma xEps_gt_zero_of_ne_zero {α t : ℝ} (hα : 0 < α) (ht : t ≠ 0) : 0 < xEps α t := by
  have hx0 : 0 < 1 - 2 * Phi (-α) := by linarith [x0_lt_one hα]
  have hgt : 2 * Phi (-α) < xFn α t := by
    by_cases htpos : 0 < t
    · rw [← xFn_zero α]
      exact xFn_strictMonoOn hα (Set.mem_Ici.mpr (le_refl 0))
        (Set.mem_Ici.mpr htpos.le) htpos
    · have htneg : t < 0 := lt_of_le_of_ne (le_of_not_gt htpos) ht
      rw [← xFn_neg α t]
      rw [← xFn_zero α]
      exact xFn_strictMonoOn hα (Set.mem_Ici.mpr (le_refl 0))
        (Set.mem_Ici.mpr (by linarith)) (by linarith)
  unfold xEps
  exact div_pos (by linarith) hx0

lemma xFn_eq_interp_xEps {α t : ℝ} (hα : 0 < α) :
    xFn α t = (1 - xEps α t) * (2 * Phi (-α)) + xEps α t := by
  have hne : 1 - 2 * Phi (-α) ≠ 0 := by linarith [x0_lt_one hα]
  unfold xEps
  field_simp [hne]
  ring

lemma yFn_ge_interp_xEps {α t : ℝ} (hα : 0 < α) :
    (1 - xEps α t) * EetaSq α + xEps α t * (1 + α ^ 2) ≤ yFn α t := by
  by_cases ht0 : t = 0
  · subst t
    simp [xEps_zero, yFn_zero]
  · have he0 : 0 < xEps α t := xEps_gt_zero_of_ne_zero hα ht0
    have he1 : xEps α t < 1 := xEps_lt_one hα
    have hx := xFn_eq_interp_xEps (α := α) (t := t) hα
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · have hx' : xFn α (-t) = (1 - xEps α t) * (2 * Phi (-α)) + xEps α t := by
        rw [xFn_neg]
        exact hx
      have hJ := C1_jensen_yFn hα (by linarith : 0 ≤ -t) he0 he1 hx'
      rwa [yFn_neg hα t] at hJ
    · exact C1_jensen_yFn hα htpos.le he0 he1 hx

lemma priorYFn_ge_interp {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε α τ : ℝ} (hν : IsPriorLaw ν ε) (hε0 : 0 < ε) (hα : 0 < α) (hτ : 0 < τ) :
    τ ^ 2 * ((1 - ε * avgEps0 ν ε α τ) * EetaSq α +
      (ε * avgEps0 ν ε α τ) * (1 + α ^ 2)) ≤ priorYFn ν α τ := by
  let e : ℝ → ℝ := fun x => xEps α (x / τ)
  let g : ℝ → ℝ := fun x => yFn α (x / τ)
  let h : ℝ → ℝ := fun x => EetaSq α + (1 + α ^ 2 - EetaSq α) * e x
  have hx_int : Integrable (fun x : ℝ => xFn α (x / τ)) ν :=
    integrable_priorXFn (ν := ν) (τ := τ) hα
  have hconst_int : Integrable (fun _ : ℝ => 2 * Phi (-α)) ν := integrable_const _
  have he_int : Integrable e ν := by
    have hdiff : Integrable (fun x : ℝ => xFn α (x / τ) - 2 * Phi (-α)) ν :=
      hx_int.sub hconst_int
    have hc : (1 - 2 * Phi (-α)) ≠ 0 := by linarith [x0_lt_one hα]
    have hfun : e = fun x => (1 - 2 * Phi (-α))⁻¹ *
        (xFn α (x / τ) - 2 * Phi (-α)) := by
      funext x
      unfold e xEps
      rw [div_eq_mul_inv, mul_comm]
    rw [hfun]
    exact hdiff.const_mul _
  have hh_int : Integrable h ν :=
    (integrable_const (EetaSq α)).add (he_int.const_mul (1 + α ^ 2 - EetaSq α))
  have hg_int : Integrable g ν :=
    integrable_priorYFn_integrand (ν := ν) (τ := τ) hν.2.2 hα.le hτ.ne'
  have hpoint : (fun x => h x) ≤ᶠ[ae ν] g := by
    filter_upwards with x
    have hp := yFn_ge_interp_xEps (α := α) (t := x / τ) hα
    dsimp [h, g, e]
    nlinarith
  have hmono := integral_mono_ae hh_int hg_int hpoint
  have hInt_e : (∫ x, e x ∂ν) = ε * avgEps0 ν ε α τ := by
    have hne : 1 - 2 * Phi (-α) ≠ 0 := by linarith [x0_lt_one hα]
    have hInt_diff : (∫ x, (xFn α (x / τ) - 2 * Phi (-α)) ∂ν) =
        priorXFn ν α τ - 2 * Phi (-α) := by
      rw [integral_sub hx_int hconst_int]
      simp [priorXFn]
    have hInt_e' : (∫ x, e x ∂ν) =
        (1 - 2 * Phi (-α))⁻¹ * (priorXFn ν α τ - 2 * Phi (-α)) := by
      have hfun : e = fun x => (1 - 2 * Phi (-α))⁻¹ *
          (xFn α (x / τ) - 2 * Phi (-α)) := by
        funext x
        unfold e xEps
        rw [div_eq_mul_inv, mul_comm]
      rw [hfun, integral_const_mul, hInt_diff]
    rw [hInt_e']
    calc
      (1 - 2 * Phi (-α))⁻¹ * (priorXFn ν α τ - 2 * Phi (-α))
          = (priorXFn ν α τ - 2 * Phi (-α)) / (1 - 2 * Phi (-α)) := by
        rw [div_eq_mul_inv, mul_comm]
      _ = ε * avgEps0 ν ε α τ := (avgEps0_mul_eps hε0.ne' hα).symm
  have hInt_h : (∫ x, h x ∂ν) =
      (1 - ε * avgEps0 ν ε α τ) * EetaSq α +
        (ε * avgEps0 ν ε α τ) * (1 + α ^ 2) := by
    dsimp [h]
    rw [integral_add (integrable_const _) (he_int.const_mul _)]
    rw [integral_const_mul, hInt_e]
    simp
    ring
  have hInt_g : (∫ x, g x ∂ν) = priorYFn ν α τ / τ ^ 2 := by
    simpa [g] using priorYFn_scaled (ν := ν) (α := α) (τ := τ) hτ.ne'
  rw [hInt_h] at hmono
  rw [hInt_g] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (sq_nonneg τ)
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have : τ ^ 2 * (priorYFn ν α τ / τ ^ 2) = priorYFn ν α τ := by
    field_simp [hτ.ne']
  rwa [this] at hmul

lemma C4a_of_AMP {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ σ ε lam α τ : ℝ} (hν : IsPriorLaw ν ε) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hstate : IsAMPState ν δ σ lam α τ) :
    (1 - ε * avgEps0 ν ε α τ) * EetaSq α +
      (ε * avgEps0 ν ε α τ) * (1 + α ^ 2) ≤ δ := by
  have hα : 0 < α := lt_of_le_of_lt (le_max_right _ _) hstate.alpha_pos
  have hτ2pos : 0 < τ ^ 2 := sq_pos_of_pos hstate.tau_pos
  have hinterp := priorYFn_ge_interp (ν := ν) (ε := ε) (α := α) (τ := τ)
    hν hε0 hα hstate.tau_pos
  have hLdiv : (1 - ε * avgEps0 ν ε α τ) * EetaSq α +
      (ε * avgEps0 ν ε α τ) * (1 + α ^ 2) ≤ priorYFn ν α τ / τ ^ 2 := by
    rw [le_div_iff₀ hτ2pos]
    simpa [mul_comm] using hinterp
  have hPle : priorYFn ν α τ ≤ δ * τ ^ 2 := by
    have hdiv : priorYFn ν α τ / δ = τ ^ 2 - σ ^ 2 := by
      linarith [hstate.tau_eq]
    have hsq : 0 ≤ σ ^ 2 := sq_nonneg σ
    have : priorYFn ν α τ / δ ≤ τ ^ 2 := by linarith
    simpa [mul_comm] using (div_le_iff₀ hδ0).mp this
  have hPdivle : priorYFn ν α τ / τ ^ 2 ≤ δ := by
    rw [div_le_iff₀ hτ2pos]
    exact hPle
  linarith

lemma C4a_strict_of_AMP {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ σ ε lam α τ : ℝ} (hν : IsPriorLaw ν ε) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hσ : 0 < σ) (hstate : IsAMPState ν δ σ lam α τ) :
    (1 - ε * avgEps0 ν ε α τ) * EetaSq α +
      (ε * avgEps0 ν ε α τ) * (1 + α ^ 2) < δ := by
  have hα : 0 < α := lt_of_le_of_lt (le_max_right _ _) hstate.alpha_pos
  have hτ2pos : 0 < τ ^ 2 := sq_pos_of_pos hstate.tau_pos
  have hinterp := priorYFn_ge_interp (ν := ν) (ε := ε) (α := α) (τ := τ)
    hν hε0 hα hstate.tau_pos
  have hLdiv : (1 - ε * avgEps0 ν ε α τ) * EetaSq α +
      (ε * avgEps0 ν ε α τ) * (1 + α ^ 2) ≤ priorYFn ν α τ / τ ^ 2 := by
    rw [le_div_iff₀ hτ2pos]
    simpa [mul_comm] using hinterp
  have hPle : priorYFn ν α τ < δ * τ ^ 2 := by
    have hdiv : priorYFn ν α τ / δ = τ ^ 2 - σ ^ 2 := by
      linarith [hstate.tau_eq]
    have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have : priorYFn ν α τ / δ < τ ^ 2 := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hδ0).mp this
  have hPdivlt : priorYFn ν α τ / τ ^ 2 < δ := by
    rw [div_lt_iff₀ hτ2pos]
    exact hPle
  linarith

lemma C4b_of_AMP {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ σ ε lam α τ : ℝ} (hν : IsPriorLaw ν ε) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hlam : 0 < lam)
    (hstate : IsAMPState ν δ σ lam α τ) :
    (1 - ε * avgEps0 ν ε α τ) * (2 * Phi (-α)) +
      ε * avgEps0 ν ε α τ < min δ 1 := by
  have hα : 0 < α := lt_of_le_of_lt (le_max_right _ _) hstate.alpha_pos
  have hε00 : 0 ≤ avgEps0 ν ε α τ := avgEps0_nonneg (ν := ν) (α := α) (τ := τ) hε0 hα
  have hε01 : avgEps0 ν ε α τ < 1 := avgEps0_lt_one hν hε0 hα
  have hprodpos : 0 < (1 - priorXFn ν α τ / δ) * (α * τ) := by
    rw [← hstate.lambda_eq]
    exact hlam
  have hατpos : 0 < α * τ := mul_pos hα hstate.tau_pos
  have hfactor : 0 < 1 - priorXFn ν α τ / δ := by
    by_contra hnot
    have hle : 1 - priorXFn ν α τ / δ ≤ 0 := le_of_not_gt hnot
    have : (1 - priorXFn ν α τ / δ) * (α * τ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hατpos.le
    linarith
  have hpriorlt : priorXFn ν α τ < δ := by
    have hdivlt : priorXFn ν α τ / δ < 1 := by linarith
    exact (div_lt_one hδ0).mp hdivlt
  have hprior_eq := priorXFn_eq_c4b_expr (ν := ν) (ε := ε) (α := α) (τ := τ) hε0 hα
  have hz0 : 0 ≤ ε * avgEps0 ν ε α τ := mul_nonneg hε0.le hε00
  have hz1 : ε * avgEps0 ν ε α τ < 1 := by
    have h1 : ε * avgEps0 ν ε α τ < ε * 1 := mul_lt_mul_of_pos_left hε01 hε0
    linarith
  have hx0lt : 2 * Phi (-α) < 1 := x0_lt_one hα
  have hlt1 : (1 - ε * avgEps0 ν ε α τ) * (2 * Phi (-α)) +
      ε * avgEps0 ν ε α τ < 1 := by
    nlinarith
  exact lt_min (by linarith) hlt1

lemma C2_tpp_lt_uStar_le {δ ε α ε0 : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα0 : 0 < α) (hε00 : 0 ≤ ε0) (hε01 : ε0 < 1)
    (hC4a : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) ≤ δ)
    (hC4b : (1 - ε * ε0) * (2 * Phi (-α)) + (ε * ε0) < min δ 1) :
    2 * (1 - ε0) * Phi (-α) + ε0 < uStar δ ε := by
  by_cases hDT : δ < 1 ∧ epsStar δ < ε
  · have hδ1 : δ < 1 := hDT.1
    have hzlt : ε * ε0 < epsStar δ := by
      by_contra hge
      push_neg at hge
      have hFeps_le : Feps (ε * ε0) α ≤ δ := by
        rw [← Feps_of_C4a hα0]
        exact hC4a
      have hFes_le : Feps (epsStar δ) α ≤ Feps (ε * ε0) α := by
        rcases eq_or_lt_of_le hge with heq | hlt'
        · rw [heq]
        · exact (Feps_strictMono_eps hα0 hlt').le
      have hgeδ : δ ≤ Feps (epsStar δ) α := Feps_epsStar_ge hδ0 hδ1 hα0
      have hFeq : Feps (epsStar δ) α = δ := le_antisymm (le_trans hFes_le hFeps_le) hgeδ
      have hαcrit : α = tCrit δ := by
        by_contra hne
        have hgt := Feps_epsStar_gt_of_ne_tCrit hδ0 hδ1 hα0 hne
        linarith
      rw [hαcrit] at hC4b
      have hval : δ ≤ (1 - ε * ε0) * (2 * Phi (-(tCrit δ))) + ε * ε0 := by
        have hx0le : 2 * Phi (-(tCrit δ)) ≤ 1 := (x0_lt_one (tCrit_pos hδ0 hδ1)).le
        calc
          δ = (1 - epsStar δ) * (2 * Phi (-(tCrit δ))) + epsStar δ :=
            (C4b_at_tCrit_epsStar hδ0 hδ1).symm
          _ ≤ (1 - ε * ε0) * (2 * Phi (-(tCrit δ))) + ε * ε0 := by
            nlinarith
      have hC4bδ : (1 - ε * ε0) * (2 * Phi (-(tCrit δ))) + ε * ε0 < δ :=
        lt_of_lt_of_le hC4b (min_le_left _ _)
      linarith
    have hε0lt : ε0 < epsStar δ / ε := by
      rw [lt_div_iff₀ hε0]
      simpa [mul_comm] using hzlt
    have h1zpos : 0 < 1 - ε * ε0 := by
      have h1 : ε * ε0 < 1 := by
        have := mul_lt_mul_of_pos_left hε01 hε0
        rw [mul_one] at this
        linarith
      linarith
    have hPbound : 2 * Phi (-α) < (δ - ε * ε0) / (1 - ε * ε0) := by
      have hmin : (1 - ε * ε0) * (2 * Phi (-α)) + (ε * ε0) < δ :=
        lt_of_lt_of_le hC4b (min_le_left _ _)
      rw [lt_div_iff₀ h1zpos]
      linarith
    have htpp_lt : 2 * (1 - ε0) * Phi (-α) + ε0 <
        1 - (1 - ε0) * (1 - δ) / (1 - ε * ε0) := by
      have h1ε0pos : 0 < 1 - ε0 := by linarith
      have hmul := mul_lt_mul_of_pos_left hPbound h1ε0pos
      have heq : (1 - ε0) * ((δ - ε * ε0) / (1 - ε * ε0)) + ε0 =
          1 - (1 - ε0) * (1 - δ) / (1 - ε * ε0) := by
        have h1zpos' : 1 - ε0 * ε ≠ 0 := by
          rw [mul_comm ε0 ε]
          exact h1zpos.ne'
        field_simp [h1zpos.ne', h1zpos']
        ring
      linarith
    have hltu := C2_algebra_bound hδ0 hδ1 hε0 hε1 hε00 hε0lt hDT.2
    linarith
  · have hus : uStar δ ε = 1 := by unfold uStar; rw [if_neg hDT]
    rw [hus]
    have hP : 2 * Phi (-α) < 1 := by
      have h := Phi_strictMono (show -α < (0 : ℝ) by linarith)
      rw [Phi_zero] at h
      linarith
    have h1ε0pos : 0 < 1 - ε0 := by linarith
    have h1 : (1 - ε0) * (2 * Phi (-α)) < (1 - ε0) * 1 :=
      mul_lt_mul_of_pos_left hP h1ε0pos
    nlinarith

lemma tppInfCurve_lt_uStar_of_AMP {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ σ ε lam α τ : ℝ} (hν : IsPriorLaw ν ε) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hlam : 0 < lam) (hstate : IsAMPState ν δ σ lam α τ) :
    tppInfCurve ν ε α τ < uStar δ ε := by
  have hα : 0 < α := lt_of_le_of_lt (le_max_right _ _) hstate.alpha_pos
  have he0 : 0 ≤ avgEps0 ν ε α τ := avgEps0_nonneg (ν := ν) (α := α) (τ := τ) hε0 hα
  have he1 : avgEps0 ν ε α τ < 1 := avgEps0_lt_one hν hε0 hα
  have hC4a := C4a_of_AMP (ν := ν) (δ := δ) (σ := σ) (ε := ε) (lam := lam)
    (α := α) (τ := τ) hν hδ0 hε0 hstate
  have hC4b := C4b_of_AMP (ν := ν) (δ := δ) (σ := σ) (ε := ε) (lam := lam)
    (α := α) (τ := τ) hν hδ0 hε0 hε1 hlam hstate
  have htpp : 2 * (1 - avgEps0 ν ε α τ) * Phi (-α) + avgEps0 ν ε α τ =
      tppInfCurve ν ε α τ := by
    rw [tppInfCurve_eq_avgEps0 hε0 hα]
    ring
  rw [← htpp]
  exact C2_tpp_lt_uStar_le hδ0 hε0 hε1 hα he0 he1 hC4a hC4b

lemma Ueq_ge_of_C4a_le {δ ε α ε0 u : ℝ} (hε0 : 0 < ε)
    (hα0 : 0 < α)
    (htpp : 2 * (1 - ε0) * Phi (-α) + ε0 = u)
    (hC4a : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) ≤ δ) :
    u ≤ Ueq δ ε α := by
  have hFδ : Feps (ε * ε0) α ≤ δ := by
    rw [← Feps_of_C4a hα0]
    exact hC4a
  have hh : 0 < hFun α := hFun_pos hα0
  have hw : 0 < wFun α := wFun_pos hα0
  have hεh : 0 < ε * hFun α := mul_pos hε0 hh
  have hF1 : Feps (ε * ε0) α = 2 * gFun α + (ε * ε0) * hFun α :=
    Feps_eq_two_g_add _ _
  have hF2 : Feps ε α = 2 * gFun α + ε * hFun α := Feps_eq_two_g_add _ _
  have hineq : Feps ε α - δ ≤ ε * (1 - ε0) * hFun α := by
    nlinarith
  have hdiv : (Feps ε α - δ) / (ε * hFun α) ≤ 1 - ε0 := by
    rw [div_le_iff₀ hεh]
    have : ε * (1 - ε0) * hFun α = (1 - ε0) * (ε * hFun α) := by ring
    linarith
  have hwdiv : wFun α * ((Feps ε α - δ) / (ε * hFun α)) ≤ wFun α * (1 - ε0) :=
    mul_le_mul_of_nonneg_left hdiv hw.le
  have hu_eq : 1 - wFun α * (1 - ε0) = u := by
    rw [← htpp]
    unfold wFun
    ring
  have hUeq_eq : Ueq δ ε α = 1 - wFun α * ((Feps ε α - δ) / (ε * hFun α)) := by
    unfold Ueq
    rw [mul_div_assoc]
  rw [hUeq_eq]
  linarith

lemma lemma_C3_boundary_ge {δ ε α ε0 u : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα0 : 0 < α) (hε00 : 0 ≤ ε0) (hε01 : ε0 < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (htpp : 2 * (1 - ε0) * Phi (-α) + ε0 = u)
    (hC4a : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) ≤ δ) :
    fdpInf ε α u ≥ qStar δ ε u := by
  have hUeq : u ≤ Ueq δ ε α := Ueq_ge_of_C4a_le hε0 hα0 htpp hC4a
  have htStarU : Ueq δ ε (tStar δ ε u) = u := Ueq_tStar hδ0 hε0 hε1 hu0 hult
  have htRoot_lt_tStar : tRoot δ ε < tStar δ ε u :=
    tRoot_lt_tStar hδ0 hε0 hε1 hu0 hult
  have htCrit_lt_tStar : tCrit δ < tStar δ ε u :=
    tStar_gt_tCrit hδ0 hε0 hε1 hu0 hult
  have hα_le_tStar : α ≤ tStar δ ε u := by
    by_cases hαroot : α ≤ tRoot δ ε
    · exact le_trans hαroot htRoot_lt_tStar.le
    · push_neg at hαroot
      have hαcrit : tCrit δ < α := lt_of_le_of_lt (tCrit_le_tRoot hδ0 hε0) hαroot
      have hα_in : α ∈ Set.Ioi (max (tCrit δ) (tRoot δ ε)) := by
        simp only [Set.mem_Ioi, max_lt_iff]
        exact ⟨hαcrit, hαroot⟩
      have hts_in : tStar δ ε u ∈ Set.Ioi (max (tCrit δ) (tRoot δ ε)) := by
        simp only [Set.mem_Ioi, max_lt_iff]
        exact ⟨htCrit_lt_tStar, htRoot_lt_tStar⟩
      by_contra hnot
      have hlt : tStar δ ε u < α := lt_of_not_ge hnot
      have hanti := Ueq_strictAntiOn_branch hδ0 hε0 hε1
      have hltU : Ueq δ ε α < Ueq δ ε (tStar δ ε u) := hanti hts_in hα_in hlt
      rw [htStarU] at hltU
      linarith
  have hPhi : Phi (-(tStar δ ε u)) ≤ Phi (-α) :=
    Phi_mono (by linarith)
  have hApos : 0 < 2 * (1 - ε) := by linarith
  have hPpos : 0 < Phi (-α) := Phi_pos _
  have hP'pos : 0 < Phi (-(tStar δ ε u)) := Phi_pos _
  have hA : 0 < 2 * (1 - ε) * Phi (-α) := mul_pos hApos hPpos
  have hA' : 0 < 2 * (1 - ε) * Phi (-(tStar δ ε u)) := mul_pos hApos hP'pos
  have hB : 0 < ε * u := mul_pos hε0 hu0
  have hD : 0 < 2 * (1 - ε) * Phi (-α) + ε * u := by linarith
  have hD' : 0 < 2 * (1 - ε) * Phi (-(tStar δ ε u)) + ε * u := by linarith
  have hnum : 2 * (1 - ε) * Phi (-(tStar δ ε u)) ≤ 2 * (1 - ε) * Phi (-α) :=
    mul_le_mul_of_nonneg_left hPhi hApos.le
  have hcross : (2 * (1 - ε) * Phi (-(tStar δ ε u))) *
      (2 * (1 - ε) * Phi (-α) + ε * u) ≤
      (2 * (1 - ε) * Phi (-α)) *
      (2 * (1 - ε) * Phi (-(tStar δ ε u)) + ε * u) := by
    nlinarith
  unfold fdpInf qStar
  rw [if_neg hu0.ne']
  exact (div_le_div_iff₀ hD' hD).mpr hcross

lemma fdpInfCurve_ge_qStar_of_AMP {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ σ ε lam α τ : ℝ} (hν : IsPriorLaw ν ε) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hlam : 0 < lam) (hstate : IsAMPState ν δ σ lam α τ) :
    fdpInfCurve ν ε α τ ≥ qStar δ ε (tppInfCurve ν ε α τ) := by
  have hα : 0 < α := lt_of_le_of_lt (le_max_right _ _) hstate.alpha_pos
  have he0 : 0 ≤ avgEps0 ν ε α τ := avgEps0_nonneg (ν := ν) (α := α) (τ := τ) hε0 hα
  have he1 : avgEps0 ν ε α τ < 1 := avgEps0_lt_one hν hε0 hα
  have htpp_lt := tppInfCurve_lt_uStar_of_AMP (ν := ν) (δ := δ) (σ := σ)
    (ε := ε) (lam := lam) (α := α) (τ := τ) hν hδ0 hε0 hε1 hlam hstate
  have htpp_pos : 0 < tppInfCurve ν ε α τ := by
    have hform : tppInfCurve ν ε α τ =
        (1 - avgEps0 ν ε α τ) * (2 * Phi (-α)) + avgEps0 ν ε α τ :=
      tppInfCurve_eq_avgEps0 hε0 hα
    rw [hform]
    have hP : 0 < Phi (-α) := Phi_pos _
    nlinarith [he0, he1]
  have htpp_form : 2 * (1 - avgEps0 ν ε α τ) * Phi (-α) + avgEps0 ν ε α τ =
      tppInfCurve ν ε α τ := by
    rw [tppInfCurve_eq_avgEps0 hε0 hα]
    ring
  have hC4a := C4a_of_AMP (ν := ν) (δ := δ) (σ := σ) (ε := ε) (lam := lam)
    (α := α) (τ := τ) hν hδ0 hε0 hstate
  rw [fdpInfCurve_eq_fdpInf_tpp (ν := ν) (ε := ε) (α := α) (τ := τ) hε0]
  exact lemma_C3_boundary_ge hδ0 hε0 hε1 hα he0 he1 htpp_pos htpp_lt
    htpp_form hC4a

lemma fdpInfCurve_gt_qStar_of_AMP {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ σ ε lam α τ : ℝ} (hν : IsPriorLaw ν ε) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hσ : 0 < σ) (hlam : 0 < lam) (hstate : IsAMPState ν δ σ lam α τ) :
    fdpInfCurve ν ε α τ > qStar δ ε (tppInfCurve ν ε α τ) := by
  have hα : 0 < α := lt_of_le_of_lt (le_max_right _ _) hstate.alpha_pos
  have he0 : 0 ≤ avgEps0 ν ε α τ := avgEps0_nonneg (ν := ν) (α := α) (τ := τ) hε0 hα
  have he1 : avgEps0 ν ε α τ < 1 := avgEps0_lt_one hν hε0 hα
  have htpp_lt := tppInfCurve_lt_uStar_of_AMP (ν := ν) (δ := δ) (σ := σ)
    (ε := ε) (lam := lam) (α := α) (τ := τ) hν hδ0 hε0 hε1 hlam hstate
  have htpp_pos : 0 < tppInfCurve ν ε α τ := by
    have hform : tppInfCurve ν ε α τ =
        (1 - avgEps0 ν ε α τ) * (2 * Phi (-α)) + avgEps0 ν ε α τ :=
      tppInfCurve_eq_avgEps0 hε0 hα
    rw [hform]
    have hP : 0 < Phi (-α) := Phi_pos _
    nlinarith [he0, he1]
  have htpp_form : 2 * (1 - avgEps0 ν ε α τ) * Phi (-α) + avgEps0 ν ε α τ =
      tppInfCurve ν ε α τ := by
    rw [tppInfCurve_eq_avgEps0 hε0 hα]
    ring
  have hC4a := C4a_strict_of_AMP (ν := ν) (δ := δ) (σ := σ) (ε := ε) (lam := lam)
    (α := α) (τ := τ) hν hδ0 hε0 hσ hstate
  rw [fdpInfCurve_eq_fdpInf_tpp (ν := ν) (ε := ε) (α := α) (τ := τ) hε0]
  exact lemma_C3_boundary hδ0 hε0 hε1 hα he0 he1 htpp_pos htpp_lt htpp_form hC4a

end
end LassoFDR
