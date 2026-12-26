import Mathlib

open scoped Matrix
open scoped Matrix.Norms.L2Operator
open MeasureTheory Filter Topology Complex
open Polynomial
open Classical

set_option maxHeartbeats 4000000

namespace SkewSymmetricFactors

/-! ## Semicircle transform and its basic analytic properties -/

/-- The real interval `[-2, 2]` viewed as a subset of `ℂ`. -/
noncomputable def bulkInterval : Set ℂ :=
  Complex.ofReal '' Set.Icc (-2 : ℝ) 2

/-- A branch of `sqrt (z^2 - 4)` on `ℂ \ [-2, 2]`, chosen to be asymptotic to `z` at infinity. -/
noncomputable def semicircleRoot (z : ℂ) : ℂ :=
  z * Complex.sqrt (1 - (4 : ℂ) / z ^ 2)

/-- The Stieltjes transform of the variance-one semicircle law on its natural domain. -/
noncomputable def msc (z : ℂ) : ℂ :=
  (-z + semicircleRoot z) / 2

lemma two_ne_zero_nat : (2 : ℕ) ≠ 0 := by norm_num

lemma Complex.sqrt_sq' (w : ℂ) : Complex.sqrt w ^ 2 = w := by
  unfold Complex.sqrt
  simpa using Complex.cpow_nat_inv_pow w two_ne_zero_nat

lemma bulkInterval_closed : IsClosed bulkInterval := by
  simpa [bulkInterval] using (isCompact_Icc.image continuous_ofReal).isClosed

lemma zero_mem_bulkInterval : (0 : ℂ) ∈ bulkInterval :=
  ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩

lemma outSemicircle_ne_zero {z : ℂ} (hz : z ∉ bulkInterval) : z ≠ 0 := by
  intro h
  apply hz
  simpa [h] using zero_mem_bulkInterval

lemma one_sub_four_div_sq_mem_slitPlane {z : ℂ} (hz : z ∉ bulkInterval) :
    1 - (4 : ℂ) / z ^ 2 ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := outSemicircle_ne_zero hz
  have hzsq : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hsum_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hpow_normSq_pos : 0 < Complex.normSq (z ^ 2) := Complex.normSq_pos.mpr hzsq
  have hsqim : (z ^ 2).im = 2 * z.re * z.im := by
    rw [pow_two, Complex.mul_im]
    ring
  have hinv_im_eq : ((z ^ 2)⁻¹).im = -(z ^ 2).im / Complex.normSq (z ^ 2) := by
    rw [Complex.inv_im]
  have hinv_im_zero_iff : ((z ^ 2)⁻¹).im = 0 ↔ z.re = 0 ∨ z.im = 0 := by
    rw [hinv_im_eq, hsqim]
    have hden : Complex.normSq (z ^ 2) ≠ 0 := hpow_normSq_pos.ne'
    constructor
    · intro h
      have hnum : -(2 * z.re * z.im) = 0 := by
        exact (div_eq_zero_iff.mp h).resolve_right hden
      have hprod : z.re * z.im = 0 := by linarith
      exact mul_eq_zero.mp hprod
    · rintro (hre | him)
      · simp [hre]
      · simp [him]
  rw [Complex.mem_slitPlane_iff]
  by_cases hinv0 : ((z ^ 2)⁻¹).im = 0
  · left
    have hcases : z.re = 0 ∨ z.im = 0 := hinv_im_zero_iff.mp hinv0
    rcases hcases with hrez | himz
    · -- purely imaginary `z`
      have hzimag : z = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hrez]
      have hy0 : z.im ≠ 0 := by
        intro h0
        apply hz
        rw [hzimag, h0]
        simpa using zero_mem_bulkInterval
      have hzsq_eq : z ^ 2 = ((-(z.im ^ 2) : ℝ) : ℂ) := by
        conv_lhs => rw [hzimag]
        rw [pow_two]
        ring_nf
        simp
      have hre_expr : (1 - (4 : ℂ) / z ^ 2).re = 1 + 4 / (z.im) ^ 2 := by
        rw [hzsq_eq]
        rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
        norm_num
        have hy2 : (z.im) ^ 2 ≠ 0 := pow_ne_zero 2 hy0
        field_simp [hy2]
        ring
      rw [hre_expr]
      have hpos : (0 : ℝ) < 4 / (z.im) ^ 2 := div_pos (by norm_num) (sq_pos_of_ne_zero hy0)
      linarith
    · -- real `z`
      have hzreal : z = (z.re : ℂ) := by
        apply Complex.ext <;> simp [himz]
      have hx0 : z.re ≠ 0 := by
        intro h0
        apply hz
        rw [hzreal, h0]
        simpa using zero_mem_bulkInterval
      have hnotbulk : ¬ |z.re| ≤ 2 := by
        intro habs
        apply hz
        refine ⟨z.re, ⟨?_, ?_⟩, hzreal.symm⟩
        · exact (abs_le.mp habs).1
        · exact (abs_le.mp habs).2
      have hgt2 : 2 < |z.re| := lt_of_not_ge hnotbulk
      have hsqgt : 4 < (z.re) ^ 2 := by
        nlinarith [sq_abs z.re, abs_nonneg z.re]
      have hzsq_eq : z ^ 2 = ((z.re ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hzreal]
        rw [pow_two]
        push_cast
        ring
      have hre_expr : (1 - (4 : ℂ) / z ^ 2).re = 1 - 4 / (z.re) ^ 2 := by
        rw [hzsq_eq]
        rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
        norm_num
      rw [hre_expr]
      have hdivlt : 4 / (z.re) ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_ne_zero hx0)]
        exact hsqgt
      linarith
  · right
    have hsub : (1 - (4 : ℂ) / z ^ 2).im = -4 * ((z ^ 2)⁻¹).im := by
      rw [div_eq_mul_inv]
      simp [Complex.sub_im, Complex.mul_im]
    rw [hsub]
    intro hzero
    apply hinv0
    nlinarith

lemma semicircleRoot_sq {z : ℂ} (hz : z ≠ 0) : semicircleRoot z ^ 2 = z ^ 2 - 4 := by
  unfold semicircleRoot
  rw [mul_pow, Complex.sqrt_sq']
  field_simp [hz]

lemma msc_continuousAt {z : ℂ} (hz : z ∉ bulkInterval) : ContinuousAt msc z := by
  have hz0 : z ≠ 0 := outSemicircle_ne_zero hz
  have hw : 1 - (4 : ℂ) / z ^ 2 ∈ Complex.slitPlane :=
    one_sub_four_div_sq_mem_slitPlane hz
  have hden : ContinuousAt (fun z : ℂ => 1 - (4 : ℂ) / z ^ 2) z := by
    have hzsq : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    exact continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow 2) (by simpa using hzsq))
  have hsqrt : ContinuousAt (fun z : ℂ => Complex.sqrt (1 - (4 : ℂ) / z ^ 2)) z := by
    have hcpow : ContinuousAt (fun w : ℂ => w ^ (2⁻¹ : ℂ))
        (1 - (4 : ℂ) / z ^ 2) := continuousAt_cpow_const (b := (2⁻¹ : ℂ)) hw
    have hcomp : ContinuousAt
        ((fun w : ℂ => w ^ (2⁻¹ : ℂ)) ∘ fun z : ℂ => 1 - (4 : ℂ) / z ^ 2) z :=
      ContinuousAt.comp (f := fun z : ℂ => 1 - (4 : ℂ) / z ^ 2)
        (g := fun w : ℂ => w ^ (2⁻¹ : ℂ)) hcpow hden
    simpa [Complex.sqrt] using hcomp
  have hroot : ContinuousAt semicircleRoot z := by
    simpa [semicircleRoot] using (continuousAt_id.mul hsqrt)
  simpa [msc] using ((continuousAt_id.neg.add hroot).div_const 2)

lemma msc_continuousOn_compl : ContinuousOn msc bulkIntervalᶜ := by
  intro z hz
  exact (msc_continuousAt hz).continuousWithinAt

lemma msc_differentiableAt {z : ℂ} (hz : z ∉ bulkInterval) : DifferentiableAt ℂ msc z := by
  have hw : 1 - (4 : ℂ) / z ^ 2 ∈ Complex.slitPlane :=
    one_sub_four_div_sq_mem_slitPlane hz
  have hden : DifferentiableAt ℂ (fun z : ℂ => 1 - (4 : ℂ) / z ^ 2) z := by
    have hz0 : z ≠ 0 := outSemicircle_ne_zero hz
    have hzsq : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    exact DifferentiableAt.sub (differentiableAt_const (1 : ℂ))
      (DifferentiableAt.div (differentiableAt_const (4 : ℂ)) (differentiableAt_id.pow 2)
        (by simpa using hzsq))
  have hsqrt : DifferentiableAt ℂ (fun z : ℂ => Complex.sqrt (1 - (4 : ℂ) / z ^ 2)) z := by
    simpa [Complex.sqrt] using DifferentiableAt.cpow_const (f := fun z : ℂ => 1 - (4 : ℂ) / z ^ 2)
      (c := (2⁻¹ : ℂ)) hden hw
  have hroot : DifferentiableAt ℂ semicircleRoot z := by
    simpa [semicircleRoot] using differentiableAt_id.mul hsqrt
  simpa [msc] using (differentiableAt_id.neg.add hroot).div_const 2

lemma msc_analyticOnNhd_compl : AnalyticOnNhd ℂ msc bulkIntervalᶜ := by
  have hdiff : DifferentiableOn ℂ msc bulkIntervalᶜ := fun z hz => (msc_differentiableAt hz).differentiableWithinAt
  exact hdiff.analyticOnNhd bulkInterval_closed.isOpen_compl

lemma msc_ofReal_eq {x : ℝ} (hx : 2 < x) : msc (x : ℂ) = ((-x + Real.sqrt (x ^ 2 - 4)) / 2 : ℂ) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hx2_ne : (x : ℂ) ^ 2 ≠ 0 := by
    norm_cast
    nlinarith
  have hnonneg : 0 ≤ 1 - 4 / x ^ 2 := by
    rw [sub_nonneg]
    rw [div_le_one₀ (by positivity)]
    nlinarith
  have hsqrt_real : Complex.sqrt (1 - (4 : ℂ) / (x : ℂ) ^ 2) =
      (Real.sqrt (1 - 4 / x ^ 2) : ℂ) := by
    have hcast : (1 : ℂ) - (4 : ℂ) / (x : ℂ) ^ 2 = ((1 - 4 / x ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact Complex.sqrt_of_nonneg (by exact_mod_cast hnonneg)
  unfold msc semicircleRoot
  rw [hsqrt_real]
  have hreal : (x : ℂ) * (Real.sqrt (1 - 4 / x ^ 2) : ℂ) =
      (Real.sqrt (x ^ 2 - 4) : ℂ) := by
    norm_cast
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    calc
      x * Real.sqrt (1 - 4 / x ^ 2) = Real.sqrt (x ^ 2) * Real.sqrt (1 - 4 / x ^ 2) := by
        rw [Real.sqrt_sq hx0.le]
      _ = Real.sqrt (x ^ 2 * (1 - 4 / x ^ 2)) := by
        rw [Real.sqrt_mul hx2]
      _ = Real.sqrt (x ^ 2 - 4) := by
        congr 1
        field_simp [hx0.ne']
  rw [hreal]

lemma msc_rho_eq {θ : ℝ} (hθ : 1 < θ) :
    msc ((θ + θ⁻¹ : ℝ) : ℂ) = (-(θ⁻¹ : ℂ)) := by
  have hθ0 : 0 < θ := by linarith
  have hρ : 2 < θ + θ⁻¹ := by
    have : 1 < θ ^ 2 := by nlinarith [sq_nonneg (θ - 1)]
    have h : 2 * θ < θ ^ 2 + 1 := by nlinarith
    have hdiv : 2 < θ + θ⁻¹ := by
      field_simp [hθ0.ne']
      nlinarith
    exact hdiv
  rw [msc_ofReal_eq hρ]
  have hsq : (θ + θ⁻¹) ^ 2 - 4 = (θ - θ⁻¹) ^ 2 := by
    field_simp [hθ0.ne']
    ring
  have hdiff_pos : 0 < θ - θ⁻¹ := by
    have : θ⁻¹ < θ := by
      rw [inv_lt_comm₀ hθ0 (by linarith : (0:ℝ) < θ)]
      have h1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
      linarith
    linarith
  rw [hsq, Real.sqrt_sq hdiff_pos.le]
  norm_num
  field_simp [hθ0.ne']
  ring

lemma msc_rho_eps_eq (θ : ℝ) (hθ : 1 < θ) :
    1 + (θ : ℂ) * msc ((θ + θ⁻¹ : ℝ) : ℂ) = 0 := by
  rw [msc_rho_eq hθ]
  have hθ0 : (θ : ℂ) ≠ 0 := by exact_mod_cast (show θ ≠ 0 by linarith)
  field_simp [hθ0]
  ring


/-! ## Real-variable properties of the semicircle transform -/

/-- The real-valued semicircle Stieltjes transform for `x > 2`. -/
noncomputable def mscReal (x : ℝ) : ℝ :=
  (-x + Real.sqrt (x ^ 2 - 4)) / 2

lemma msc_ofReal_eq_mscReal {x : ℝ} (hx : 2 < x) :
    msc (x : ℂ) = (mscReal x : ℂ) := by
  simpa [mscReal] using msc_ofReal_eq hx

lemma mscReal_lt_zero {x : ℝ} (hx : 2 < x) : mscReal x < 0 := by
  have hnonneg : 0 ≤ x ^ 2 - 4 := by nlinarith
  have hsqrt_lt : Real.sqrt (x ^ 2 - 4) < x := by
    rw [Real.sqrt_lt' (by linarith : (0 : ℝ) < x)]
    nlinarith
  unfold mscReal
  linarith

lemma mscReal_gt_neg_one {x : ℝ} (hx : 2 < x) : -1 < mscReal x := by
  have hx2 : 0 ≤ x - 2 := by linarith
  have hlt : x - 2 < Real.sqrt (x ^ 2 - 4) := by
    rw [Real.lt_sqrt hx2]
    nlinarith
  have hx_sqrt : -x + Real.sqrt (x ^ 2 - 4) > -2 := by linarith
  unfold mscReal
  linarith

lemma mscReal_strictMonoOn : StrictMonoOn mscReal (Set.Ioi (2 : ℝ)) := by
  intro x hx y hy hxy
  have hx2 : (2 : ℝ) < x := hx
  have hy2 : (2 : ℝ) < y := hy
  have hxnonneg : 0 ≤ x ^ 2 - 4 := by nlinarith
  have hynonneg : 0 ≤ y ^ 2 - 4 := by nlinarith
  have hsqrt_lt : Real.sqrt (x ^ 2 - 4) < Real.sqrt (y ^ 2 - 4) := by
    apply Real.sqrt_lt_sqrt hxnonneg
    nlinarith
  have hxden_pos : 0 < x + Real.sqrt (x ^ 2 - 4) := by
    linarith [Real.sqrt_nonneg (x ^ 2 - 4)]
  have hyden_pos : 0 < y + Real.sqrt (y ^ 2 - 4) := by
    linarith [Real.sqrt_nonneg (y ^ 2 - 4)]
  have hden_lt : x + Real.sqrt (x ^ 2 - 4) < y + Real.sqrt (y ^ 2 - 4) := by linarith
  have hrecip : 1 / (y + Real.sqrt (y ^ 2 - 4)) < 1 / (x + Real.sqrt (x ^ 2 - 4)) :=
    one_div_lt_one_div_of_lt hxden_pos hden_lt
  have hxident : x - Real.sqrt (x ^ 2 - 4) = 4 / (x + Real.sqrt (x ^ 2 - 4)) := by
    have hypos : 0 < x + Real.sqrt (x ^ 2 - 4) := hxden_pos
    field_simp [hypos.ne']
    have hsquare := Real.sq_sqrt hxnonneg
    nlinarith
  have hyident : y - Real.sqrt (y ^ 2 - 4) = 4 / (y + Real.sqrt (y ^ 2 - 4)) := by
    have hypos : 0 < y + Real.sqrt (y ^ 2 - 4) := hyden_pos
    field_simp [hypos.ne']
    have hsquare := Real.sq_sqrt hynonneg
    nlinarith
  have hfour : 4 / (y + Real.sqrt (y ^ 2 - 4)) < 4 / (x + Real.sqrt (x ^ 2 - 4)) := by
    calc
      4 / (y + Real.sqrt (y ^ 2 - 4)) = 4 * (1 / (y + Real.sqrt (y ^ 2 - 4))) := by ring
      _ < 4 * (1 / (x + Real.sqrt (x ^ 2 - 4))) := by gcongr
      _ = 4 / (x + Real.sqrt (x ^ 2 - 4)) := by ring
  have hdiff_gt : y - Real.sqrt (y ^ 2 - 4) < x - Real.sqrt (x ^ 2 - 4) := by
    rw [hxident, hyident]
    exact hfour
  unfold mscReal
  linarith

lemma mscReal_injOn : Set.InjOn mscReal (Set.Ioi (2 : ℝ)) :=
  mscReal_strictMonoOn.injOn

lemma msc_quadratic {z : ℂ} (hz : z ≠ 0) : msc z ^ 2 + z * msc z + 1 = 0 := by
  unfold msc
  have hs := semicircleRoot_sq hz
  calc
    ((-z + semicircleRoot z) / 2) ^ 2 + z * ((-z + semicircleRoot z) / 2) + 1 =
        (semicircleRoot z ^ 2 - z ^ 2 + 4) / 4 := by ring
    _ = 0 := by rw [hs]; ring

/-- Exact algebraic factorization of the spike factor `1 + θ m_sc(z)`. -/
lemma one_add_mul_msc_factor {z : ℂ} (hz : z ≠ 0) (θ : ℂ) (hθ : θ ≠ 0) :
    (1 + θ * msc z) * (msc z + z - θ⁻¹) = z - (θ + θ⁻¹) := by
  have hquad := msc_quadratic hz
  have hzero : msc z ^ 2 + z * msc z = -1 := by
    linear_combination hquad
  have hcancel : θ * msc z * θ⁻¹ = msc z := by
    calc
      θ * msc z * θ⁻¹ = θ * θ⁻¹ * msc z := by ring
      _ = msc z := by rw [mul_inv_cancel₀ hθ, one_mul]
  calc
    (1 + θ * msc z) * (msc z + z - θ⁻¹) =
        z - θ⁻¹ + θ * (msc z ^ 2 + z * msc z) + (msc z - θ * msc z * θ⁻¹) := by ring
    _ = z - θ⁻¹ + θ * (msc z ^ 2 + z * msc z) := by rw [hcancel]; ring
    _ = z - θ⁻¹ + θ * (-1) := by rw [hzero]
    _ = z - (θ + θ⁻¹) := by ring

lemma one_add_mul_msc_zero_iff {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : 1 < θ) :
    1 + (θ : ℂ) * msc z = 0 ↔ z = ((θ + θ⁻¹ : ℝ) : ℂ) := by
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast (show θ ≠ 0 by linarith)
  have hfac := one_add_mul_msc_factor hz (θ : ℂ) hθc
  constructor
  · intro h
    rw [h, zero_mul] at hfac
    have hz' : z = (θ : ℂ) + (θ : ℂ)⁻¹ := sub_eq_zero.mp hfac.symm
    rw [hz', Complex.ofReal_add, Complex.ofReal_inv]
  · rintro rfl
    have hρ : (2 : ℝ) < θ + θ⁻¹ := by
      have : 1 < θ ^ 2 := by nlinarith [sq_nonneg (θ - 1)]
      have hθ0 : 0 < θ := by linarith
      have h : 2 * θ < θ ^ 2 + 1 := by nlinarith
      field_simp [hθ0.ne']
      nlinarith
    have hval : msc (((θ + θ⁻¹ : ℝ) : ℂ)) = -(θ⁻¹ : ℂ) := msc_rho_eq hθ
    rw [hval]
    have hθc' : (θ : ℂ) ≠ 0 := by exact_mod_cast (show θ ≠ 0 by linarith)
    field_simp [hθc']
    ring

lemma one_sub_mul_msc_real_ne_zero {x : ℝ} (hx : 2 < x) {θ : ℝ} (hθ : 0 < θ) :
    1 - θ * mscReal x ≠ 0 := by
  have hm : mscReal x < 0 := mscReal_lt_zero hx
  have hprod : θ * mscReal x < 0 := mul_neg_of_pos_of_neg hθ hm
  linarith

lemma two_lt_add_inv_of_ne_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≠ 1) :
    2 < θ + θ⁻¹ := by
  have hsq : 0 < (θ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hθ1)
  field_simp [hθ0.ne']
  nlinarith

lemma one_sub_theta_msc_ne_zero_of_re_pos {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hre : 0 < z.re) :
    1 - (θ : ℂ) * msc z ≠ 0 := by
  intro hzero
  have hz0 : z ≠ 0 := by
    intro hz; subst hz; simpa using hre
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  have hmul : (θ : ℂ) * msc z = 1 := by linear_combination -hzero
  have hm : msc z = (θ : ℂ)⁻¹ := by
    have := congrArg (fun w => (θ : ℂ)⁻¹ * w) hmul
    simpa [hθc, mul_comm, mul_left_comm, mul_assoc] using this
  have hquad := msc_quadratic hz0
  rw [hm] at hquad
  have hinv : (θ : ℂ) * (θ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hθc
  have hprod0 : (θ : ℂ) * (((θ : ℂ)⁻¹) ^ 2 + z * (θ : ℂ)⁻¹ + 1) = 0 := by
    rw [hquad, mul_zero]
  have hprod : (θ : ℂ) * ((θ : ℂ)⁻¹) ^ 2 + z + (θ : ℂ) = 0 := by
    have h := hprod0
    rw [show (θ : ℂ) * (((θ : ℂ)⁻¹) ^ 2 + z * (θ : ℂ)⁻¹ + 1) =
        (θ : ℂ) * ((θ : ℂ)⁻¹) ^ 2 + ((θ : ℂ) * (θ : ℂ)⁻¹) * z + (θ : ℂ) by ring] at h
    rw [hinv, one_mul] at h
    exact h
  have hred : (θ : ℂ) * ((θ : ℂ)⁻¹) ^ 2 = (θ : ℂ)⁻¹ := by
    calc
      (θ : ℂ) * ((θ : ℂ)⁻¹) ^ 2 = ((θ : ℂ) * (θ : ℂ)⁻¹) * (θ : ℂ)⁻¹ := by ring
      _ = (θ : ℂ)⁻¹ := by rw [hinv, one_mul]
  rw [hred] at hprod
  have hreval : z.re = -(θ + θ⁻¹) := by
    have hzsum : z.re + (θ + θ⁻¹) = 0 := by
      have h := congrArg Complex.re hprod
      simp [Complex.ofReal_inv] at h
      linarith
    linarith
  have hpos : 0 < θ + θ⁻¹ := add_pos hθ (inv_pos.mpr hθ)
  linarith

lemma one_add_theta_msc_ne_zero_of_le_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {z : ℂ} (hre : 2 < z.re) (hzbulk : z ∉ bulkInterval) :
    1 + (θ : ℂ) * msc z ≠ 0 := by
  intro hzero
  have hz0 : z ≠ 0 := by
    intro hz; subst hz; change 2 < (0 : ℝ) at hre; norm_num at hre
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0.ne'
  have hmul : (θ : ℂ) * msc z = -1 := by linear_combination hzero
  have hm : msc z = -((θ : ℂ)⁻¹) := by
    have := congrArg (fun w => (θ : ℂ)⁻¹ * w) hmul
    calc
      msc z = (θ : ℂ)⁻¹ * ((θ : ℂ) * msc z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hθc, one_mul]
      _ = -((θ : ℂ)⁻¹) := by rw [hmul]; ring
  have hquad := msc_quadratic hz0
  rw [hm] at hquad
  have hinv : (θ : ℂ) * (θ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hθc
  have hprod0 : (θ : ℂ) * ((-(θ : ℂ)⁻¹) ^ 2 + z * (-(θ : ℂ)⁻¹) + 1) = 0 := by
    rw [hquad, mul_zero]
  have hprod : -z + ((θ : ℂ) * ((θ : ℂ)⁻¹) ^ 2 + (θ : ℂ)) = 0 := by
    have h := hprod0
    rw [show (θ : ℂ) * ((-(θ : ℂ)⁻¹) ^ 2 + z * (-(θ : ℂ)⁻¹) + 1) =
        (θ : ℂ) * ((θ : ℂ)⁻¹) ^ 2 - ((θ : ℂ) * (θ : ℂ)⁻¹) * z + (θ : ℂ) by ring] at h
    rw [hinv, one_mul] at h
    linear_combination h
  have hred : (θ : ℂ) * ((θ : ℂ)⁻¹) ^ 2 = (θ : ℂ)⁻¹ := by
    calc
      (θ : ℂ) * ((θ : ℂ)⁻¹) ^ 2 = ((θ : ℂ) * (θ : ℂ)⁻¹) * (θ : ℂ)⁻¹ := by ring
      _ = (θ : ℂ)⁻¹ := by rw [hinv, one_mul]
  rw [hred] at hprod
  have hzexpr : z - ((θ + θ⁻¹ : ℝ) : ℂ) = 0 := by
    simp only [Complex.ofReal_add, Complex.ofReal_inv]
    linear_combination -hprod
  have hzrho : z = ((θ + θ⁻¹ : ℝ) : ℂ) := sub_eq_zero.mp hzexpr
  by_cases hθeq : θ = 1
  · subst θ
    have hz2 : z = (2 : ℂ) := by norm_num at hzrho ⊢; exact hzrho
    apply hzbulk
    rw [hz2]
    exact ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩
  · have hθlt : θ < 1 := lt_of_le_of_ne hθ1 hθeq
    have hrho2 : 2 < θ + θ⁻¹ := two_lt_add_inv_of_ne_one hθ0 hθeq
    have hm_real : mscReal (θ + θ⁻¹) = -(θ⁻¹) := by
      have h1 : msc z = msc ((θ + θ⁻¹ : ℝ) : ℂ) := by rw [hzrho]
      rw [msc_ofReal_eq_mscReal hrho2] at h1
      have h2 : (mscReal (θ + θ⁻¹) : ℂ) = -((θ⁻¹ : ℝ) : ℂ) := by
        rw [← h1, hm]; norm_cast
      exact_mod_cast h2
    have hgt := mscReal_gt_neg_one hrho2
    have hθinv : 1 < θ⁻¹ := (one_lt_inv₀ hθ0).mpr hθlt
    linarith

lemma one_add_msc_aux_ne_zero {θ : ℝ} (hθ : 1 < θ) {z : ℂ} (hz0 : z ≠ 0) :
    msc z + z - (θ : ℂ)⁻¹ ≠ 0 := by
  intro hg
  have hθ0 : 0 < θ := by linarith
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0.ne'
  have hfac := one_add_mul_msc_factor hz0 (θ : ℂ) hθc
  rw [hg, mul_zero] at hfac
  have hzrho : z = ((θ + θ⁻¹ : ℝ) : ℂ) := by
    have hz' : z = (θ : ℂ) + (θ : ℂ)⁻¹ := by
      simpa [Complex.ofReal_add, Complex.ofReal_inv] using sub_eq_zero.mp hfac.symm
    simpa [Complex.ofReal_add, Complex.ofReal_inv] using hz'
  have hg' := hg
  rw [hzrho, msc_rho_eq hθ] at hg'
  have hzcast : ((θ + θ⁻¹ : ℝ) : ℂ) = (θ : ℂ) + (θ : ℂ)⁻¹ := by
    simp [Complex.ofReal_add, Complex.ofReal_inv]
  rw [hzcast] at hg'
  have hdiff : (θ : ℂ) - (θ : ℂ)⁻¹ = 0 := by linear_combination hg'
  have hreal : θ = θ⁻¹ := by
    have hre := congrArg Complex.re hdiff
    simp at hre
    exact sub_eq_zero.mp hre
  have hθ2 : θ ^ 2 = 1 := by
    field_simp [hθ0.ne'] at hreal
    nlinarith
  nlinarith

/-- The supercritical outlier location `ρ(θ) = θ + θ⁻¹`. -/
noncomputable def outlierLoc (θ : ℝ) : ℂ :=
  ((θ + θ⁻¹ : ℝ) : ℂ)

/-- The real value of the outlier location `ρ(θ) = θ + θ⁻¹`. -/
noncomputable def rhoReal (θ : ℝ) : ℝ := θ + θ⁻¹

lemma outlierLoc_eq_ofReal (θ : ℝ) : outlierLoc θ = (rhoReal θ : ℂ) := rfl

lemma ofReal_mem_ball_outlier_iff {y v δ : ℝ} :
    ((y : ℂ) ∈ Metric.ball (outlierLoc v) δ) ↔ |y - rhoReal v| < δ := by
  rw [Metric.mem_ball, outlierLoc_eq_ofReal, dist_eq_norm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

lemma outlierLoc_re (θ : ℝ) : (outlierLoc θ).re = θ + θ⁻¹ := by
  simp [outlierLoc]

lemma two_lt_outlierLoc_re {θ : ℝ} (hθ : 1 < θ) :
    2 < (outlierLoc θ).re := by
  rw [outlierLoc_re]
  exact two_lt_add_inv_of_ne_one (by linarith) (by linarith)

lemma add_inv_inj_on_Ioi_one {θ φ : ℝ} (hθ : 1 < θ) (hφ : 1 < φ)
    (h : θ + θ⁻¹ = φ + φ⁻¹) : θ = φ := by
  have hθ0 : 0 < θ := by linarith
  have hφ0 : 0 < φ := by linarith
  have hprod : (θ - φ) * (θ * φ - 1) = 0 := by
    field_simp [hθ0.ne', hφ0.ne'] at h
    nlinarith
  rcases mul_eq_zero.mp hprod with hsub | hprod1
  · exact sub_eq_zero.mp hsub
  · have hgt : 1 < θ * φ := by nlinarith
    nlinarith

lemma outlierLoc_inj {θ φ : ℝ} (hθ : 1 < θ) (hφ : 1 < φ)
    (h : outlierLoc θ = outlierLoc φ) : θ = φ := by
  apply add_inv_inj_on_Ioi_one hθ hφ
  have hre := congrArg Complex.re h
  simpa [outlierLoc_re] using hre

lemma outlierLoc_re_strictMono {θ φ : ℝ} (hθ : 1 < θ) (hφ : 1 < φ) (hθφ : θ < φ) :
    (outlierLoc θ).re < (outlierLoc φ).re := by
  have hθ0 : 0 < θ := by linarith
  have hφ0 : 0 < φ := by linarith
  rw [outlierLoc_re, outlierLoc_re]
  have hdiff : (φ + φ⁻¹) - (θ + θ⁻¹) = (φ - θ) * (θ * φ - 1) / (θ * φ) := by
    field_simp [hθ0.ne', hφ0.ne']
    ring
  have hpos : 0 < (φ - θ) * (θ * φ - 1) / (θ * φ) := by
    apply div_pos
    · apply mul_pos
      · linarith
      · nlinarith
    · positivity
  linarith

lemma rhoReal_strictMono {θ φ : ℝ} (hθ : 1 < θ) (hφ : 1 < φ) (hθφ : θ < φ) :
    rhoReal θ < rhoReal φ := by
  simpa [rhoReal, outlierLoc] using outlierLoc_re_strictMono hθ hφ hθφ

lemma dist_outlierLoc_eq (v w : ℝ) :
    dist (outlierLoc v) (outlierLoc w) = |rhoReal v - rhoReal w| := by
  rw [outlierLoc_eq_ofReal, outlierLoc_eq_ofReal, dist_eq_norm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

lemma one_add_mul_msc_eq_sub_mul_inv {θ : ℝ} (hθ : 1 < θ) {z : ℂ} (hz0 : z ≠ 0) :
    1 + (θ : ℂ) * msc z =
      (z - outlierLoc θ) * (msc z + z - (θ : ℂ)⁻¹)⁻¹ := by
  have hθ0 : 0 < θ := by linarith
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0.ne'
  have hden : msc z + z - (θ : ℂ)⁻¹ ≠ 0 := one_add_msc_aux_ne_zero hθ hz0
  have hfac := one_add_mul_msc_factor hz0 (θ : ℂ) hθc
  calc
    1 + (θ : ℂ) * msc z =
        ((1 + (θ : ℂ) * msc z) * (msc z + z - (θ : ℂ)⁻¹)) *
          (msc z + z - (θ : ℂ)⁻¹)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
    _ = (z - ((θ : ℂ) + (θ : ℂ)⁻¹)) *
          (msc z + z - (θ : ℂ)⁻¹)⁻¹ := by rw [hfac]
    _ = (z - outlierLoc θ) * (msc z + z - (θ : ℂ)⁻¹)⁻¹ := by
        congr 2
        simp [outlierLoc, Complex.ofReal_add, Complex.ofReal_inv]


/-! ## Probabilistic model from Assumptions 2.1 and 2.2 -/

/-- Index type for upper-triangular pairs `k < l`. -/
abbrev UpperPair : Type := {p : ℕ × ℕ // p.1 < p.2}

/-- A fixed reference upper-triangular index, used when truncating a common distribution. -/
def refUpperPair : UpperPair := ⟨(0, 1), by decide⟩

/-- The `2r` signal-coordinate index set. -/
abbrev SignalIndex (r : ℕ) := Fin r ⊕ Fin r

/-- A square complex matrix indexed by the signal coordinates. -/
abbrev SignalMatrix (r : ℕ) := Matrix (SignalIndex r) (SignalIndex r) ℂ

/-- Assumption 2.1: an infinite i.i.d. centered array with variance `σ^2` and finite fourth moment. -/
structure NoiseAssumptions (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] where
  σ : ℝ
  σ_pos : 0 < σ
  ε : UpperPair → Ω → ℝ
  measurable_ε : ∀ p, Measurable (ε p)
  iid_ε : ProbabilityTheory.iIndepFun ε μ
  ident_ε : ∀ p q, ProbabilityTheory.IdentDistrib (ε p) (ε q) μ μ
  mean_ε : ∀ p, ∫ ω, ε p ω ∂μ = 0
  variance_ε : ∀ p, ∫ ω, (ε p ω) ^ 2 ∂μ = σ ^ 2
  fourth_integrable : ∀ p, Integrable (fun ω => (ε p ω) ^ 4) μ

/-- Assumption 2.2: deterministic ordered strengths and deterministic orthonormal directions. -/
structure SignalAssumptions where
  r : ℕ
  θ : Fin r → ℝ
  θ_pos : ∀ j, 0 < θ j
  θ_antitone : Antitone θ
  u : ∀ n, Fin r → EuclideanSpace ℝ (Fin n)
  v : ∀ n, Fin r → EuclideanSpace ℝ (Fin n)
  hu_orthonormal : ∀ n, 2 * r ≤ n → Orthonormal ℝ (u n)
  hv_orthonormal : ∀ n, 2 * r ≤ n → Orthonormal ℝ (v n)
  huv_orthogonal : ∀ n, 2 * r ≤ n → ∀ j k, inner ℝ (u n j) (v n k) = 0

/-- The combined data of Assumptions 2.1 and 2.2. -/
structure FactorModel (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] where
  noise : NoiseAssumptions Ω μ
  signal : SignalAssumptions

namespace FactorModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The real skew-symmetric matrix associated with an upper-triangular array. -/
noncomputable def EOf (η : UpperPair → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l =>
    if h : k < l then η ⟨(k.val, l.val), h⟩ ω
    else if h' : l < k then -η ⟨(l.val, k.val), h'⟩ ω
    else 0

/-- The real skew-symmetric noise matrix `E_n(ω)`. -/
noncomputable def En (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  EOf M.noise.ε n ω

lemma En_apply_of_lt (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) {k l : Fin n} (h : k.val < l.val) :
    M.En n ω k l = M.noise.ε ⟨(k.val, l.val), h⟩ ω := by
  have hlt : k < l := Fin.lt_def.mpr h
  simp only [En, EOf, Matrix.of_apply]
  rw [dif_pos hlt]

lemma En_apply_of_gt (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) {k l : Fin n} (h : l.val < k.val) :
    M.En n ω k l = -M.noise.ε ⟨(l.val, k.val), h⟩ ω := by
  have hnot : ¬ k < l := by
    rw [Fin.lt_def]
    omega
  have hgt : l < k := Fin.lt_def.mpr h
  simp only [En, EOf, Matrix.of_apply]
  rw [dif_neg hnot, dif_pos hgt]

lemma En_apply_of_eq (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (k : Fin n) :
    M.En n ω k k = 0 := by
  have hnot : ¬ k < k := lt_irrefl k
  simp only [En, EOf, Matrix.of_apply]
  rw [dif_neg hnot, dif_neg hnot]

lemma En_transpose (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) :
    (M.En n ω)ᵀ = -M.En n ω := by
  ext k l
  by_cases hkl : k.val < l.val
  · rw [Matrix.transpose_apply, Matrix.neg_apply, M.En_apply_of_gt n ω hkl,
      M.En_apply_of_lt n ω hkl]
  · by_cases hlk : l.val < k.val
    · rw [Matrix.transpose_apply, Matrix.neg_apply, M.En_apply_of_lt n ω hlk,
        M.En_apply_of_gt n ω hlk]
      simp
    · have hvals : k.val = l.val := by omega
      have hfin : k = l := Fin.ext hvals
      subst hfin
      simp [Matrix.transpose_apply, M.En_apply_of_eq]

lemma EOf_transpose (η : UpperPair → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (EOf η n ω)ᵀ = -EOf η n ω := by
  have hlt : ∀ {k l : Fin n} (h : k.val < l.val),
      EOf η n ω k l = η ⟨(k.val, l.val), h⟩ ω := by
    intro k l h
    have hk : k < l := Fin.lt_def.mpr h
    simp only [EOf, Matrix.of_apply]
    rw [dif_pos hk]
  have hgt : ∀ {k l : Fin n} (h : l.val < k.val),
      EOf η n ω k l = -η ⟨(l.val, k.val), h⟩ ω := by
    intro k l h
    have hnot : ¬ k < l := by rw [Fin.lt_def]; omega
    have hk : l < k := Fin.lt_def.mpr h
    simp only [EOf, Matrix.of_apply]
    rw [dif_neg hnot, dif_pos hk]
  have heq : ∀ (k : Fin n), EOf η n ω k k = 0 := by
    intro k
    have hnot : ¬ k < k := lt_irrefl k
    simp only [EOf, Matrix.of_apply]
    rw [dif_neg hnot, dif_neg hnot]
  ext k l
  by_cases hkl : k.val < l.val
  · rw [Matrix.transpose_apply, Matrix.neg_apply, hgt hkl, hlt hkl]
  · by_cases hlk : l.val < k.val
    · rw [Matrix.transpose_apply, Matrix.neg_apply, hlt hlk, hgt hlk]
      simp
    · have hval : k.val = l.val := by omega
      have hfin : k = l := Fin.ext hval
      subst hfin
      rw [Matrix.transpose_apply, Matrix.neg_apply]
      rw [heq k, neg_zero]

/-- The Hermitian matrix `W_n(η) = i E_n(η) / √n` built from any real upper-triangular array. -/
noncomputable def WOf (η : UpperPair → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((Real.sqrt n : ℂ)⁻¹) • ((Complex.I : ℂ) • (EOf η n ω).map Complex.ofReal)

/-- The random Hermitian noise matrix `W_n`. -/
noncomputable def Wn (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  WOf M.noise.ε n ω

lemma WOf_isHermitian (η : UpperPair → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (WOf η n ω).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro k l
  have htrans := congr_fun (congr_fun (EOf_transpose η n ω) k) l
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at htrans
  simp [WOf, Matrix.smul_apply, Matrix.map_apply, htrans, Complex.star_def]

lemma Wn_isHermitian (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) :
    (M.Wn n ω).IsHermitian :=
  WOf_isHermitian M.noise.ε n ω

/-- The columns `w_{j,+} = (u_j - i v_j)/√2` and `w_{j,-} = (u_j + i v_j)/√2`. -/
noncomputable def wPlus {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℂ :=
  ((u i : ℂ) - Complex.I * (v i : ℂ)) / (Real.sqrt 2 : ℂ)

noncomputable def wMinus {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℂ :=
  ((u i : ℂ) + Complex.I * (v i : ℂ)) / (Real.sqrt 2 : ℂ)

lemma star_wPlus {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    star (wPlus u v i) = wMinus u v i := by
  simp [wPlus, wMinus]

lemma star_wMinus {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    star (wMinus u v i) = wPlus u v i := by
  simp [wPlus, wMinus, sub_eq_add_neg]

lemma complex_dot_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (∑ i, (x i : ℂ) * (y i : ℂ)) = (inner ℝ x y : ℂ) := by
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial]
  push_cast
  exact Finset.sum_congr rfl (by intro i _; ring)

lemma sum_pair_eq {n : ℕ} (r s : Fin n → ℝ) :
    (∑ i, (((r i : ℂ) + Complex.I * (s i : ℂ)) / 2)) =
    (((((∑ i, r i : ℝ) : ℂ) + Complex.I * ((∑ i, s i : ℝ) : ℂ)) / 2)) := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  · rw [Complex.ofReal_sum]
  · rw [Complex.ofReal_sum]

lemma scalar_mul_pm (a b c d : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) / (Real.sqrt 2 : ℂ)) *
      (((c : ℂ) - Complex.I * (d : ℂ)) / (Real.sqrt 2 : ℂ)) =
    ((((a * c + b * d : ℝ) : ℂ) + Complex.I * ((b * c - a * d : ℝ) : ℂ)) / 2) := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  rw [hsq]
  ring_nf
  push_cast
  rw [Complex.I_sq]
  ring

lemma scalar_mul_mm (a b c d : ℝ) :
    (((a : ℂ) + Complex.I * (b : ℂ)) / (Real.sqrt 2 : ℂ)) *
      (((c : ℂ) + Complex.I * (d : ℂ)) / (Real.sqrt 2 : ℂ)) =
    ((((a * c - b * d : ℝ) : ℂ) + Complex.I * ((a * d + b * c : ℝ) : ℂ)) / 2) := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  rw [hsq]
  ring_nf
  push_cast
  rw [Complex.I_sq]
  ring

lemma scalar_mul_pp (a b c d : ℝ) :
    (((a : ℂ) - Complex.I * (b : ℂ)) / (Real.sqrt 2 : ℂ)) *
      (((c : ℂ) - Complex.I * (d : ℂ)) / (Real.sqrt 2 : ℂ)) =
    ((((a * c - b * d : ℝ) : ℂ) + Complex.I * (-(a * d + b * c) : ℝ)) / 2) := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  rw [hsq]
  ring_nf
  push_cast
  rw [Complex.I_sq]
  ring

lemma scalar_mul_mp (a b c d : ℝ) :
    (((a : ℂ) - Complex.I * (b : ℂ)) / (Real.sqrt 2 : ℂ)) *
      (((c : ℂ) + Complex.I * (d : ℂ)) / (Real.sqrt 2 : ℂ)) =
    ((((a * c + b * d : ℝ) : ℂ) + Complex.I * ((a * d - b * c : ℝ) : ℂ)) / 2) := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  rw [hsq]
  ring_nf
  push_cast
  rw [Complex.I_sq]
  ring

lemma scalar_diff_w (a b c d : ℝ) :
    (((a : ℂ) - Complex.I * (b : ℂ)) / (Real.sqrt 2 : ℂ)) *
        (((c : ℂ) + Complex.I * (d : ℂ)) / (Real.sqrt 2 : ℂ)) -
      (((a : ℂ) + Complex.I * (b : ℂ)) / (Real.sqrt 2 : ℂ)) *
        (((c : ℂ) - Complex.I * (d : ℂ)) / (Real.sqrt 2 : ℂ)) =
    Complex.I * ((a * d - b * c : ℝ) : ℂ) := by
  rw [scalar_mul_mp, scalar_mul_pm]
  field_simp
  ring_nf
  push_cast
  ring

lemma sum_star_wPlus_mul_wPlus {n : ℕ} (u v u' v' : EuclideanSpace ℝ (Fin n)) :
    (∑ i, star (wPlus u v i) * wPlus u' v' i) =
    ((((inner ℝ u u' + inner ℝ v v' : ℝ) : ℂ) +
      Complex.I * ((inner ℝ v u' - inner ℝ u v' : ℝ) : ℂ)) / 2) := by
  simp_rw [star_wPlus]
  have hpt : ∀ i : Fin n,
      wMinus u v i * wPlus u' v' i =
      (((((u i * u' i + v i * v' i) : ℝ) : ℂ) +
        Complex.I * (((v i * u' i - u i * v' i) : ℝ) : ℂ)) / 2) := by
    intro i
    exact scalar_mul_pm (u i) (v i) (u' i) (v' i)
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  · simp_rw [Complex.ofReal_add, Complex.ofReal_mul]
    rw [Finset.sum_add_distrib, complex_dot_eq u u', complex_dot_eq v v']
  · simp_rw [Complex.ofReal_sub, Complex.ofReal_mul]
    rw [Finset.sum_sub_distrib, complex_dot_eq v u', complex_dot_eq u v']

lemma sum_star_wMinus_mul_wMinus {n : ℕ} (u v u' v' : EuclideanSpace ℝ (Fin n)) :
    (∑ i, star (wMinus u v i) * wMinus u' v' i) =
    ((((inner ℝ u u' + inner ℝ v v' : ℝ) : ℂ) +
      Complex.I * ((inner ℝ u v' - inner ℝ v u' : ℝ) : ℂ)) / 2) := by
  simp_rw [star_wMinus]
  have hpt : ∀ i : Fin n,
      wPlus u v i * wMinus u' v' i =
      (((((u i * u' i + v i * v' i) : ℝ) : ℂ) +
        Complex.I * (((u i * v' i - v i * u' i) : ℝ) : ℂ)) / 2) := by
    intro i
    exact scalar_mul_mp (u i) (v i) (u' i) (v' i)
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  · simp_rw [Complex.ofReal_add, Complex.ofReal_mul]
    rw [Finset.sum_add_distrib, complex_dot_eq u u', complex_dot_eq v v']
  · simp_rw [Complex.ofReal_sub, Complex.ofReal_mul]
    rw [Finset.sum_sub_distrib, complex_dot_eq u v', complex_dot_eq v u']

lemma sum_star_wPlus_mul_wMinus {n : ℕ} (u v u' v' : EuclideanSpace ℝ (Fin n)) :
    (∑ i, star (wPlus u v i) * wMinus u' v' i) =
    ((((inner ℝ u u' - inner ℝ v v' : ℝ) : ℂ) +
      Complex.I * ((inner ℝ u v' + inner ℝ v u' : ℝ) : ℂ)) / 2) := by
  simp_rw [star_wPlus]
  have hpt : ∀ i : Fin n,
      wMinus u v i * wMinus u' v' i =
      (((((u i * u' i - v i * v' i) : ℝ) : ℂ) +
        Complex.I * (((u i * v' i + v i * u' i) : ℝ) : ℂ)) / 2) := by
    intro i
    exact scalar_mul_mm (u i) (v i) (u' i) (v' i)
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  · simp_rw [Complex.ofReal_sub, Complex.ofReal_mul]
    rw [Finset.sum_sub_distrib, complex_dot_eq u u', complex_dot_eq v v']
  · simp_rw [Complex.ofReal_add, Complex.ofReal_mul]
    rw [Finset.sum_add_distrib, complex_dot_eq u v', complex_dot_eq v u']

lemma sum_star_wMinus_mul_wPlus {n : ℕ} (u v u' v' : EuclideanSpace ℝ (Fin n)) :
    (∑ i, star (wMinus u v i) * wPlus u' v' i) =
    ((((inner ℝ u u' - inner ℝ v v' : ℝ) : ℂ) +
      Complex.I * (-(inner ℝ u v' + inner ℝ v u') : ℝ)) / 2) := by
  simp_rw [star_wMinus]
  have hpt : ∀ i : Fin n,
      wPlus u v i * wPlus u' v' i =
      (((((u i * u' i - v i * v' i) : ℝ) : ℂ) +
        Complex.I * (-(u i * v' i + v i * u' i) : ℝ)) / 2) := by
    intro i
    exact scalar_mul_pp (u i) (v i) (u' i) (v' i)
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  · simp_rw [Complex.ofReal_sub, Complex.ofReal_mul]
    rw [Finset.sum_sub_distrib, complex_dot_eq u u', complex_dot_eq v v']
  · simp_rw [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [complex_dot_eq u v', complex_dot_eq v u']

/-- The matrix `U_n` whose columns are `w_{1,+},...,w_{r,+},w_{1,-},...,w_{r,-}`. -/
noncomputable def Un (M : FactorModel Ω μ) (n : ℕ) :
    Matrix (Fin n) (Fin M.signal.r ⊕ Fin M.signal.r) ℂ :=
  Matrix.of fun i a =>
    match a with
    | Sum.inl j => wPlus (M.signal.u n j) (M.signal.v n j) i
    | Sum.inr j => wMinus (M.signal.u n j) (M.signal.v n j) i

lemma Un_conjTranspose_mul_Un (M : FactorModel Ω μ) (n : ℕ) (hn : 2 * M.signal.r ≤ n) :
    (M.Un n)ᴴ * M.Un n = 1 := by
  have hu := orthonormal_iff_ite.mp (M.signal.hu_orthonormal n hn)
  have hv := orthonormal_iff_ite.mp (M.signal.hv_orthonormal n hn)
  have huv := M.signal.huv_orthogonal n hn
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Un, Matrix.of_apply, Matrix.one_apply]
  rcases a with j | j <;> rcases b with k | k
  · rw [sum_star_wPlus_mul_wPlus]
    simp [hu, hv, huv, real_inner_comm]
    split_ifs <;> norm_num

  · rw [sum_star_wPlus_mul_wMinus]
    simp [hu, hv, huv, real_inner_comm]
  · rw [sum_star_wMinus_mul_wPlus]
    simp [hu, hv, huv, real_inner_comm]
  · rw [sum_star_wMinus_mul_wMinus]
    simp [hu, hv, huv, real_inner_comm]
    split_ifs <;> norm_num

/-- The `a`-th column of `U_n`, viewed as a vector in `ℂ^n`. -/
noncomputable def colVec (M : FactorModel Ω μ) (n : ℕ) (a : Fin M.signal.r ⊕ Fin M.signal.r) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => M.Un n i a)

lemma inner_colVec (M : FactorModel Ω μ) (n : ℕ) (a b : Fin M.signal.r ⊕ Fin M.signal.r) :
    inner ℂ (M.colVec n a) (M.colVec n b) = ((M.Un n)ᴴ * M.Un n) a b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, colVec,
    WithLp.ofLp_toLp, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma colVec_norm_eq_one (M : FactorModel Ω μ) (n : ℕ) (hn : 2 * M.signal.r ≤ n)
    (a : Fin M.signal.r ⊕ Fin M.signal.r) : ‖M.colVec n a‖ = 1 := by
  have hinner : inner ℂ (M.colVec n a) (M.colVec n a) = 1 := by
    rw [M.inner_colVec n a a, M.Un_conjTranspose_mul_Un n hn]
    simp
  have hsq : ((‖M.colVec n a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (M.colVec n a)).symm.trans hinner
  have hsq_real : ‖M.colVec n a‖ ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (M.colVec n a)]

/-- The diagonal matrix `Θ = diag(θ_1,...,θ_r,-θ_1,...,-θ_r)`. -/
noncomputable def Theta (M : FactorModel Ω μ) :
    Matrix (Fin M.signal.r ⊕ Fin M.signal.r) (Fin M.signal.r ⊕ Fin M.signal.r) ℂ :=
  Matrix.diagonal fun a =>
    match a with
    | Sum.inl j => (M.signal.θ j : ℂ)
    | Sum.inr j => (-M.signal.θ j : ℂ)

/-- The limiting determinant `F(z) = det(I + m_sc(z) Θ)`, written as a scalar product. -/
noncomputable def limitingDet (M : FactorModel Ω μ) (z : ℂ) : ℂ :=
  ∏ q : Fin M.signal.r,
    (1 + (M.signal.θ q : ℂ) * msc z) *
      (1 - (M.signal.θ q : ℂ) * msc z)

lemma limitingDet_eq_det (M : FactorModel Ω μ) (z : ℂ) :
    M.limitingDet z = (1 + msc z • M.Theta).det := by
  unfold limitingDet
  have hdiag : (1 + msc z • M.Theta) =
      Matrix.diagonal (fun a : Fin M.signal.r ⊕ Fin M.signal.r =>
        match a with
        | Sum.inl j => 1 + (M.signal.θ j : ℂ) * msc z
        | Sum.inr j => 1 - (M.signal.θ j : ℂ) * msc z) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rcases a with j | j
      · simp [Theta, mul_comm]
      · simp [Theta]
        ring
    · simp [Theta, hab]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_sum_type, Finset.prod_mul_distrib]

/-- The number of signal strengths equal to `θ_j`. -/
noncomputable def spikeMass (M : FactorModel Ω μ) (j : Fin M.signal.r) : ℕ :=
  (Finset.univ.filter fun q : Fin M.signal.r => M.signal.θ q = M.signal.θ j).card

/-- The zero-free factor remaining after removing the zero `(z - ρ(θ_j))` from the
supercritical spike factor. -/
noncomputable def spikeH (M : FactorModel Ω μ) (j : Fin M.signal.r) (z : ℂ) : ℂ :=
  ∏ q : Fin M.signal.r,
    if M.signal.θ q = M.signal.θ j then
      (msc z + z - (M.signal.θ j : ℂ)⁻¹)⁻¹ *
        (1 - (M.signal.θ j : ℂ) * msc z)
    else
      (1 + (M.signal.θ q : ℂ) * msc z) *
        (1 - (M.signal.θ q : ℂ) * msc z)

lemma limitingDet_eq_zero_iff_of_re_gt_two (M : FactorModel Ω μ) {z : ℂ}
    (hre : 2 < z.re) (hzbulk : z ∉ bulkInterval) :
    M.limitingDet z = 0 ↔
      ∃ q : Fin M.signal.r, 1 < M.signal.θ q ∧ z = outlierLoc (M.signal.θ q) := by
  have hz0 : z ≠ 0 := by
    intro hz
    subst hz
    change 2 < (0 : ℝ) at hre
    norm_num at hre
  have hre0 : 0 < z.re := by linarith
  constructor
  · intro hzero
    unfold limitingDet at hzero
    obtain ⟨q, _, hq⟩ := Finset.prod_eq_zero_iff.mp hzero
    rw [mul_eq_zero] at hq
    have hsub : 1 - (M.signal.θ q : ℂ) * msc z ≠ 0 :=
      one_sub_theta_msc_ne_zero_of_re_pos (M.signal.θ_pos q) hre0
    have hplus : 1 + (M.signal.θ q : ℂ) * msc z = 0 := by
      rcases hq with h | h
      · exact h
      · exact (hsub h).elim
    by_cases hle : M.signal.θ q ≤ 1
    · exact (one_add_theta_msc_ne_zero_of_le_one (M.signal.θ_pos q) hle hre hzbulk hplus).elim
    · push_neg at hle
      refine ⟨q, hle, ?_⟩
      exact (one_add_mul_msc_zero_iff hz0 hle).mp hplus
  · rintro ⟨q, hq1, rfl⟩
    unfold limitingDet
    rw [Finset.prod_eq_zero_iff]
    refine ⟨q, Finset.mem_univ _, ?_⟩
    rw [mul_eq_zero]
    left
    have hz0' : outlierLoc (M.signal.θ q) ≠ 0 := by
      intro h
      have hgt := two_lt_outlierLoc_re hq1
      rw [h] at hgt
      norm_num at hgt
    exact (one_add_mul_msc_zero_iff hz0' hq1).mpr rfl

lemma limitingDet_factor_spikeH (M : FactorModel Ω μ) (j : Fin M.signal.r)
    (hθj : 1 < M.signal.θ j) {z : ℂ} (hz0 : z ≠ 0) :
    M.limitingDet z =
      (z - outlierLoc (M.signal.θ j)) ^ M.spikeMass j * M.spikeH j z := by
  unfold limitingDet spikeH
  let same : Fin M.signal.r → Prop := fun q => M.signal.θ q = M.signal.θ j
  let step : Fin M.signal.r → ℂ := fun q => if same q then z - outlierLoc (M.signal.θ j) else 1
  let hfac : Fin M.signal.r → ℂ := fun q =>
    if same q then
      (msc z + z - (M.signal.θ j : ℂ)⁻¹)⁻¹ *
        (1 - (M.signal.θ j : ℂ) * msc z)
    else
      (1 + (M.signal.θ q : ℂ) * msc z) *
        (1 - (M.signal.θ q : ℂ) * msc z)
  have hprod : (∏ q : Fin M.signal.r,
      (1 + (M.signal.θ q : ℂ) * msc z) * (1 - (M.signal.θ q : ℂ) * msc z)) =
      ∏ q : Fin M.signal.r, step q * hfac q := by
    apply Finset.prod_congr rfl
    intro q _
    by_cases hq : M.signal.θ q = M.signal.θ j
    · have hθq : 1 < M.signal.θ q := by simpa [hq] using hθj
      have hθeq : (M.signal.θ q : ℂ) = (M.signal.θ j : ℂ) := by
        exact_mod_cast hq
      simp only [step, hfac, same, hq, if_true]
      rw [one_add_mul_msc_eq_sub_mul_inv hθj hz0]
      ring
    · simp [step, hfac, same, hq]
  rw [hprod, Finset.prod_mul_distrib]
  congr 1
  · have hstep : (∏ q : Fin M.signal.r, step q) =
        (Finset.univ.filter same).prod
          (fun _ : Fin M.signal.r => z - outlierLoc (M.signal.θ j)) := by
      dsimp [step]
      rw [← Finset.prod_filter]
    rw [hstep, Finset.prod_const]
    rfl

/-- Outer product of two real column vectors. -/
def outer {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x i * y j

/-- The real skew-symmetric signal matrix `S_n`. -/
noncomputable def Sn (M : FactorModel Ω μ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin M.signal.r,
    M.signal.θ j • (outer (M.signal.u n j) (M.signal.v n j) -
      outer (M.signal.v n j) (M.signal.u n j))

/-- The complex signal `i S_n`. -/
noncomputable def iSn (M : FactorModel Ω μ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (Complex.I : ℂ) • (M.Sn n).map Complex.ofReal

lemma iSn_eq_Un_theta (M : FactorModel Ω μ) (n : ℕ) :
    M.iSn n = M.Un n * M.Theta * (M.Un n)ᴴ := by
  ext i j
  have hR : (M.Un n * M.Theta * (M.Un n)ᴴ) i j =
      ∑ a : Fin M.signal.r ⊕ Fin M.signal.r,
        M.Un n i a * M.Theta a a * star (M.Un n j a) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp [Theta, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [hR]
  have hsplit : (∑ a : Fin M.signal.r ⊕ Fin M.signal.r,
        M.Un n i a * M.Theta a a * star (M.Un n j a)) =
      ∑ q : Fin M.signal.r,
        (M.signal.θ q : ℂ) *
          (wPlus (M.signal.u n q) (M.signal.v n q) i *
              wMinus (M.signal.u n q) (M.signal.v n q) j -
            wMinus (M.signal.u n q) (M.signal.v n q) i *
              wPlus (M.signal.u n q) (M.signal.v n q) j) := by
    rw [Fintype.sum_sum_type]
    simp only [Un, Theta, Matrix.of_apply, Matrix.diagonal_apply_eq, star_wPlus,
      star_wMinus, map_neg, neg_mul, mul_neg]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsplit]
  have hpt : ∀ q : Fin M.signal.r,
      (M.signal.θ q : ℂ) *
          (wPlus (M.signal.u n q) (M.signal.v n q) i *
              wMinus (M.signal.u n q) (M.signal.v n q) j -
            wMinus (M.signal.u n q) (M.signal.v n q) i *
              wPlus (M.signal.u n q) (M.signal.v n q) j) =
        (M.signal.θ q : ℂ) * (Complex.I * (((M.signal.u n q i * M.signal.v n q j -
          M.signal.v n q i * M.signal.u n q j : ℝ) : ℂ))) := by
    intro q
    congr 1
    exact scalar_diff_w (M.signal.u n q i) (M.signal.v n q i)
      (M.signal.u n q j) (M.signal.v n q j)
  simp_rw [hpt]
  simp only [iSn, Sn, Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply,
    Matrix.sub_apply, Matrix.smul_apply, outer, Matrix.of_apply, smul_eq_mul]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  push_cast
  ring

lemma isHermitian_mul_conjTranspose {m n : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (U : Matrix m n ℂ) (B : Matrix n n ℂ)
    (hB : B.IsHermitian) : (U * B * Uᴴ).IsHermitian := by
  unfold Matrix.IsHermitian at hB ⊢
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hB]
  simp [Matrix.mul_assoc]

lemma Theta_isHermitian (M : FactorModel Ω μ) : M.Theta.IsHermitian := by
  unfold Matrix.IsHermitian
  simp [Theta, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def]

lemma iSn_isHermitian (M : FactorModel Ω μ) (n : ℕ) : (M.iSn n).IsHermitian := by
  rw [M.iSn_eq_Un_theta]
  exact isHermitian_mul_conjTranspose _ _ M.Theta_isHermitian

lemma iSn_rank_le (M : FactorModel Ω μ) (n : ℕ) :
    Matrix.rank (M.iSn n) ≤ 2 * M.signal.r := by
  rw [M.iSn_eq_Un_theta]
  have h1 : Matrix.rank (M.Un n * M.Theta * (M.Un n)ᴴ) ≤
      Matrix.rank (M.Un n * M.Theta) := Matrix.rank_mul_le_left _ _
  have h2 : Matrix.rank (M.Un n * M.Theta) ≤ Matrix.rank (M.Un n) :=
    Matrix.rank_mul_le_left _ _
  have h3 : Matrix.rank (M.Un n) ≤ Fintype.card (Fin M.signal.r ⊕ Fin M.signal.r) :=
    Matrix.rank_le_card_width _
  have hcard : Fintype.card (Fin M.signal.r ⊕ Fin M.signal.r) = 2 * M.signal.r := by
    simp [Fintype.card_sum]
    omega
  omega

/-- The Hermitian total matrix `H_n = W_n + i S_n`. -/
noncomputable def Hn (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  M.Wn n ω + M.iSn n

lemma Hn_isHermitian (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) :
    (M.Hn n ω).IsHermitian := by
  simpa [Hn] using (M.Wn_isHermitian n ω).add (M.iSn_isHermitian n)

lemma det_perturbation_formula {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (W : Matrix n n ℂ) (U : Matrix n m ℂ)
    (D : Matrix m m ℂ) (z : ℂ) (hdet : IsUnit (W - z • (1 : Matrix n n ℂ)).det) :
    (W + U * D * Uᴴ - z • (1 : Matrix n n ℂ)).det =
      (W - z • (1 : Matrix n n ℂ)).det *
        (1 + D * (Uᴴ * (W - z • (1 : Matrix n n ℂ))⁻¹ * U)).det := by
  have hrew : W + U * D * Uᴴ - z • (1 : Matrix n n ℂ) =
      (W - z • (1 : Matrix n n ℂ)) + U * (D * Uᴴ) := by
    simp [Matrix.mul_assoc, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  rw [hrew, Matrix.det_add_mul U (D * Uᴴ) hdet]
  congr 2
  rw [Matrix.mul_assoc D Uᴴ]
  congr 1
  simp [Matrix.mul_assoc]

/-- The resolvent `G_n(z) = (W_n - z I)^{-1}`. -/
noncomputable def Gn (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

/-- The compressed resolvent `M_n(z) = U_n^* G_n(z) U_n`. -/
noncomputable def Mn (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (z : ℂ) :
    Matrix (Fin M.signal.r ⊕ Fin M.signal.r) (Fin M.signal.r ⊕ Fin M.signal.r) ℂ :=
  (M.Un n)ᴴ * M.Gn n ω z * M.Un n

lemma Mn_apply_eq_inner (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (z : ℂ)
    (a b : Fin M.signal.r ⊕ Fin M.signal.r) :
    M.Mn n ω z a b = inner ℂ (M.colVec n a)
      ((M.Gn n ω z).toEuclideanLin (M.colVec n b)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Mn, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, colVec,
    WithLp.ofLp_toLp, Matrix.toEuclideanLin_apply_piLp_toLp, Matrix.mulVec, Pi.star_apply]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_mul]
  conv_rhs =>
    enter [2, x]
    rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma det_Hn_sub_eq (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (z : ℂ)
    (hdet : IsUnit (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) :
    (M.Hn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det *
        (1 + M.Theta * M.Mn n ω z).det := by
  have hH : M.Hn n ω = M.Wn n ω + M.Un n * M.Theta * (M.Un n)ᴴ := by
    simp [Hn, iSn_eq_Un_theta]
  rw [hH]
  simpa [Mn, Gn, Matrix.mul_assoc] using
    det_perturbation_formula (M.Wn n ω) (M.Un n) M.Theta z hdet

lemma det_Hn_sub_zero_iff (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (z : ℂ)
    (hdet : IsUnit (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) :
    (M.Hn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 ↔
      (1 + M.Theta * M.Mn n ω z).det = 0 := by
  rw [M.det_Hn_sub_eq n ω z hdet]
  have hne : (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 :=
    hdet.ne_zero
  rw [mul_eq_zero]
  simp [hne]

/-- The rank-`2r` perturbation `H_n(D) = W_n + U_n D U_n^*` used in Lemma A.10. -/
noncomputable def HnD (M : FactorModel Ω μ) (D : SignalMatrix M.signal.r) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  M.Wn n ω + M.Un n * D * (M.Un n)ᴴ

lemma HnD_isHermitian (M : FactorModel Ω μ) (D : SignalMatrix M.signal.r) (hD : D.IsHermitian)
    (n : ℕ) (ω : Ω) : (M.HnD D n ω).IsHermitian := by
  simpa [HnD] using (M.Wn_isHermitian n ω).add (isHermitian_mul_conjTranspose (M.Un n) D hD)

lemma det_HnD_sub_eq (M : FactorModel Ω μ) (D : SignalMatrix M.signal.r)
    (n : ℕ) (ω : Ω) (z : ℂ)
    (hdet : IsUnit (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) :
    (M.HnD D n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det *
        (1 + D * M.Mn n ω z).det := by
  simpa [HnD, Mn, Gn, Matrix.mul_assoc] using
    det_perturbation_formula (M.Wn n ω) (M.Un n) D z hdet

/-- The `k`-th largest eigenvalue of a Hermitian matrix, zero-based. -/
noncomputable def orderedEig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (k : ℕ) : ℝ :=
  if hk : k < n then hA.eigenvalues₀ ⟨k, by simpa using hk⟩ else 0

/-- The paper's one-based eigenvalue `λ_j`, with out-of-range auxiliary indices set to zero. -/
noncomputable def lam (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (j : ℕ) : ℝ :=
  orderedEig (M.Hn n ω) (M.Hn_isHermitian n ω) (j - 1)

end FactorModel

/-! ## Deterministic Hermitian-matrix tools -/

noncomputable def eigVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (i : Fin n) : ℝ :=
  hA.eigenvalues₀ ⟨i.val, by simpa using i.isLt⟩

noncomputable def cardEquiv (n : ℕ) : Fin n ≃ Fin (Fintype.card (Fin n)) :=
  (Fin.castOrderIso (by simp : n = Fintype.card (Fin n))).toEquiv

noncomputable def ordBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  let e0 : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  hA.eigenvectorBasis.reindex (e0.symm.trans (cardEquiv n).symm)

lemma ordBasis_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (i : Fin n) :
    A.toEuclideanLin (ordBasis A hA i) = (eigVal A hA i : ℂ) • (ordBasis A hA i) := by
  let e0 : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hvec : ordBasis A hA i = hA.eigenvectorBasis (e0 (cardEquiv n i)) := by
    simp [ordBasis, OrthonormalBasis.reindex_apply, e0]
  rw [hvec, Matrix.toEuclideanLin_toLp]
  simp only [Matrix.toLin'_apply, hA.mulVec_eigenvectorBasis]
  have hscalar : hA.eigenvalues (e0 (cardEquiv n i)) = eigVal A hA i := by
    show hA.eigenvalues₀
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
          (e0 (cardEquiv n i))) = hA.eigenvalues₀ ⟨i.val, by simpa using i.isLt⟩
    congr 1
    have he0 : e0 = (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))) := rfl
    rw [he0]
    apply Fin.ext
    simp [cardEquiv, Fin.castOrderIso]
  rw [hscalar, ← hvec, ← WithLp.toLp_smul]
  rfl

lemma inner_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    inner ℂ x (A.toEuclideanLin x) =
      ∑ i : Fin n, ((‖(ordBasis A hA).repr x i‖ ^ 2 * eigVal A hA i : ℝ) : ℂ) := by
  let b := ordBasis A hA
  have hTx : A.toEuclideanLin x =
      ∑ i : Fin n, (b.repr x i * (eigVal A hA i : ℂ)) • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ordBasis_eig, smul_smul]
  rw [hTx, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right]
  have hstar : inner ℂ x (b i) = star (b.repr x i) := by
    have hconj : star (inner ℂ x (b i)) = b.repr x i := by
      simpa [Complex.star_def, b.repr_apply_apply] using inner_conj_symm (b i) x
    calc
      inner ℂ x (b i) = star (star (inner ℂ x (b i))) := by simp
      _ = star (b.repr x i) := by rw [hconj]
  rw [hstar]
  have hnorm : b.repr x i * star (b.repr x i) = (‖b.repr x i‖ ^ 2 : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj' (b.repr x i)
  have hcomm : b.repr x i * (eigVal A hA i : ℂ) * star (b.repr x i) =
      (b.repr x i * star (b.repr x i)) * (eigVal A hA i : ℂ) := by ring
  rw [hcomm, hnorm]
  simpa [b, Complex.ofReal_pow]

lemma inner_re_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ x (A.toEuclideanLin x)).re =
      ∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 * eigVal A hA i := by
  have hsum : (∑ i : Fin n,
      ((‖(ordBasis A hA).repr x i‖ ^ 2 * eigVal A hA i : ℝ) : ℂ)) =
      (((∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 * eigVal A hA i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
  rw [inner_eq_sum A hA x, hsum, Complex.ofReal_re]

lemma repr_eq_zero_of_mem_span {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (s : Finset (Fin n)) (x : EuclideanSpace ℂ (Fin n))
    (hx : x ∈ Submodule.span ℂ (Set.range fun i : {i : Fin n // i ∈ s} => ordBasis A hA i))
    {i : Fin n} (hi : i ∉ s) : (ordBasis A hA).repr x i = 0 := by
  let b := ordBasis A hA
  let p : (y : EuclideanSpace ℂ (Fin n)) → y ∈ Submodule.span ℂ
      (Set.range fun i : {i : Fin n // i ∈ s} => b i) → Prop :=
    fun y _ => b.repr y i = 0
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨j, rfl⟩
    have hne : i ≠ (j : Fin n) := by
      intro h
      exact hi (h ▸ j.prop)
    rw [b.repr_self]
    simp [EuclideanSpace.single_apply, hne]
  · simp
  · intro y z hy hz ihy ihz
    simp [map_add, ihy, ihz]
  · intro a y hy ihy
    simp [map_smul, ihy]

lemma sum_sq_repr_eq_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    (∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa [OrthonormalBasis.repr_apply_apply, sq_abs] using
    (ordBasis A hA).sum_sq_norm_inner_right x

lemma norm_sq_repr_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 := by
  rw [← sum_sq_repr_eq_norm_sq A hA x]

lemma repr_apply_A {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (ordBasis A hA).repr (A.toEuclideanLin x) i =
      (ordBasis A hA).repr x i * (eigVal A hA i : ℂ) := by
  let b := ordBasis A hA
  have hsym : ∀ y z : EuclideanSpace ℂ (Fin n),
      inner ℂ (A.toEuclideanLin y) z = inner ℂ y (A.toEuclideanLin z) :=
    (Matrix.isHermitian_iff_isSymmetric.mp hA)
  calc
    b.repr (A.toEuclideanLin x) i = inner ℂ (b i) (A.toEuclideanLin x) :=
      b.repr_apply_apply (A.toEuclideanLin x) i
    _ = inner ℂ (A.toEuclideanLin (b i)) x := (hsym (b i) x).symm
    _ = inner ℂ ((eigVal A hA i : ℂ) • b i) x := by rw [ordBasis_eig]
    _ = (eigVal A hA i : ℂ) * inner ℂ (b i) x := by
      rw [inner_smul_left]
      simp [Complex.conj_ofReal]
    _ = b.repr x i * (eigVal A hA i : ℂ) := by
      rw [b.repr_apply_apply]
      ring

lemma norm_shifted_apply_sq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (z : ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    ‖(A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 *
        ‖(eigVal A hA i : ℂ) - z‖ ^ 2 := by
  let b := ordBasis A hA
  let B : Matrix (Fin n) (Fin n) ℂ := A - z • 1
  have hrepr : b.repr (B.toEuclideanLin x) =
      fun i => b.repr x i * ((eigVal A hA i : ℂ) - z) := by
    ext i
    have hBx : B.toEuclideanLin x = A.toEuclideanLin x - z • x := by
      apply WithLp.ofLp_injective
      simp [B, Matrix.ofLp_toEuclideanLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [hBx]
    have hlin := map_sub b.repr (A.toEuclideanLin x) (z • x)
    change (b.repr (A.toEuclideanLin x - z • x)) i = _
    rw [hlin]
    simp only [map_smul]
    change b.repr (A.toEuclideanLin x) i - z * b.repr x i = _
    rw [repr_apply_A A hA x i]
    ring
  have hnorm : ‖B.toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin n, ‖b.repr (B.toEuclideanLin x) i‖ ^ 2 := by
    have h1 : ‖B.toEuclideanLin x‖ ^ 2 = ‖b.repr (B.toEuclideanLin x)‖ ^ 2 := by
      rw [b.repr.norm_map]
    rw [h1]
    simpa using EuclideanSpace.norm_sq_eq (b.repr (B.toEuclideanLin x))
  rw [hnorm]
  apply Finset.sum_congr rfl
  intro i _
  change ‖b.repr (B.toEuclideanLin x) i‖ ^ 2 =
    ‖b.repr x i‖ ^ 2 * ‖(eigVal A hA i : ℂ) - z‖ ^ 2
  rw [hrepr]
  simp only [norm_mul, mul_pow]

lemma norm_apply_sq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖A.toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 * (eigVal A hA i) ^ 2 := by
  have h := norm_shifted_apply_sq_eq A hA 0 x
  simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

lemma norm_le_of_abs_eigVal_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i : Fin n, |eigVal A hA i| ≤ M) : ‖A‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x => ?_
  change ‖A.toEuclideanLin x‖ ≤ M * ‖x‖
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [norm_apply_sq_eq A hA x]
    calc
      (∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 * (eigVal A hA i) ^ 2)
          ≤ ∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 * M ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hsq_le : (eigVal A hA i) ^ 2 ≤ M ^ 2 := by
              have hpow := pow_le_pow_left₀ (abs_nonneg (eigVal A hA i)) (hM i) 2
              simpa [sq_abs] using hpow
            exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = (∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2) * M ^ 2 := by
            rw [Finset.sum_mul]
      _ = ‖x‖ ^ 2 * M ^ 2 := by
            rw [← norm_sq_repr_eq A hA x]
      _ = (M * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg x))).mp hsq

lemma abs_eigVal_le_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (i : Fin n) : |eigVal A hA i| ≤ ‖A‖ := by
  let e := ordBasis A hA i
  have he : ‖e‖ = 1 := (ordBasis A hA).orthonormal.norm_eq_one i
  have hx : ‖A.toEuclideanLin e‖ = |eigVal A hA i| := by
    rw [ordBasis_eig, norm_smul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hop : ‖A.toEuclideanLin e‖ ≤ ‖A‖ * ‖e‖ := by
    have h := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm e
    have hnorm := Matrix.l2_opNorm_toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
    simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, hnorm] using h
  rw [hx, he, mul_one] at hop
  exact hop

lemma euclidean_norm_le_sum_norm {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℂ ι) : ‖x‖ ≤ ∑ i : ι, ‖x i‖ := by
  have hsq : ‖x‖ ^ 2 = ∑ i : ι, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq x
  have hsum := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : ι => ‖x i‖)
    (by intro i _; exact norm_nonneg _)
  have hnonneg : 0 ≤ ∑ i : ι, ‖x i‖ := Finset.sum_nonneg (by intro i _; exact norm_nonneg _)
  have hsqle : ‖x‖ ^ 2 ≤ (∑ i : ι, ‖x i‖) ^ 2 := by
    rw [hsq]
    exact hsum
  exact (sq_le_sq₀ (norm_nonneg x) hnonneg).mp hsqle

lemma norm_le_sum_entries {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖A‖ ≤ ∑ i : m, ∑ j : n, ‖A i j‖ := by
  let S : ℝ := ∑ i : m, ∑ j : n, ‖A i j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hS0 fun x => ?_
  change ‖A.toEuclideanLin x‖ ≤ S * ‖x‖
  calc
    ‖A.toEuclideanLin x‖ ≤ ∑ i : m, ‖(A.toEuclideanLin x) i‖ :=
      euclidean_norm_le_sum_norm _
    _ = ∑ i : m, ‖∑ j : n, A i j * x j‖ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Matrix.toEuclideanLin_apply_piLp_toLp, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖x j‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖∑ j : n, A i j * x j‖ ≤ ∑ j : n, ‖A i j * x j‖ := norm_sum_le _ _
        _ = ∑ j : n, ‖A i j‖ * ‖x j‖ := by
          apply Finset.sum_congr rfl; intro j _; rw [norm_mul]
    _ ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hxcoord : ‖x j‖ ≤ ‖x‖ := by
        have hsq := EuclideanSpace.norm_sq_eq x
        have hle : ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [hsq]
          exact Finset.single_le_sum (f := fun i : n => ‖x i‖ ^ 2)
            (fun i _ => sq_nonneg (‖x i‖)) (Finset.mem_univ j)
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
      exact mul_le_mul_of_nonneg_left hxcoord (norm_nonneg _)
    _ = S * ‖x‖ := by
      simp only [S, Finset.sum_mul]

lemma entry_norm_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ n := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  let col : EuclideanSpace ℂ m := A.toEuclideanLin e
  have hcoord : ‖A i j‖ ≤ ‖col‖ := by
    have hsq := EuclideanSpace.norm_sq_eq col
    have hle : ‖col i‖ ^ 2 ≤ ‖col‖ ^ 2 := by
      rw [hsq]
      exact Finset.single_le_sum (f := fun k : m => ‖col k‖ ^ 2)
        (fun k _ => sq_nonneg (‖col k‖)) (Finset.mem_univ i)
    have hcoordle : ‖col i‖ ≤ ‖col‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
    have hval : col i = A i j := by
      simp [col, e, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.single_apply]
    simpa [hval] using hcoordle
  have hcol : ‖col‖ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
  rw [he, mul_one] at hcol
  exact hcoord.trans hcol

lemma norm_one_matrix_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) x‖ ≤ 1 * ‖x‖
  have hx : Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) x = x := by
    apply WithLp.ofLp_injective
    simp [Matrix.toEuclideanLin_apply]
  rw [hx, one_mul]

lemma norm_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) :
    ‖c • (1 : Matrix ι ι ℂ)‖ ≤ ‖c‖ := by
  calc
    ‖c • (1 : Matrix ι ι ℂ)‖ ≤ ‖c‖ * ‖(1 : Matrix ι ι ℂ)‖ := norm_smul_le c _
    _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left norm_one_matrix_le_one (norm_nonneg _)
    _ = ‖c‖ := mul_one _

lemma norm_sub_tendsto_zero_of_entry_tendsto {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : ℕ → Matrix m n ℂ) (B : Matrix m n ℂ)
    (h : ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (B i j))) :
    Tendsto (fun k => ‖A k - B‖) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k => ∑ i : m, ∑ j : n, ‖A k i j - B i j‖)
      atTop (𝓝 0) := by
    have hzero : (∑ i : m, ∑ j : n, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    have hd : Tendsto (fun k => A k i j - B i j) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => B i j) atTop (𝓝 (B i j)) := tendsto_const_nhds
      simpa using (h i j).sub hconst
    have hn := (continuous_norm.tendsto (0 : ℂ)).comp hd
    simpa using hn
  exact squeeze_zero (fun k => norm_nonneg _)
    (fun k => norm_le_sum_entries (A k - B)) hsum

lemma det_uniform_continuous_closedBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ A B : Matrix ι ι ℂ,
      ‖A‖ ≤ R → ‖B‖ ≤ R → ‖A - B‖ < δ → ‖A.det - B.det‖ < ε := by
  intro ε hε
  have hcont : ContinuousOn (fun A : Matrix ι ι ℂ => A.det)
      (Metric.closedBall (0 : Matrix ι ι ℂ) R) :=
    (by fun_prop : Continuous (fun A : Matrix ι ι ℂ => A.det)).continuousOn
  have huc := (isCompact_closedBall (0 : Matrix ι ι ℂ) R).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  refine ⟨δ, hδpos, fun A B hA hB hdiff => ?_⟩
  have hA' : A ∈ Metric.closedBall (0 : Matrix ι ι ℂ) R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hA
  have hB' : B ∈ Metric.closedBall (0 : Matrix ι ι ℂ) R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hB
  have hdist : dist A B < δ := by simpa [dist_eq_norm] using hdiff
  have := hδ A hA' B hB' hdist
  simpa [dist_eq_norm] using this

lemma half_le_norm_of_real_sub {x d : ℝ} {z : ℂ} (hd : 0 < d)
    (hsep : ∀ y : ℝ, -2 ≤ y → y ≤ 2 → d ≤ ‖z - (y : ℂ)‖)
    (hx : |x| ≤ 2 + d / 2) : d / 2 ≤ ‖(x : ℂ) - z‖ := by
  have hclamp : ∃ y : ℝ, -2 ≤ y ∧ y ≤ 2 ∧ |x - y| ≤ d / 2 := by
    by_cases hxle : x ≤ 2
    · by_cases hxge : -2 ≤ x
      · refine ⟨x, hxge, hxle, ?_⟩
        simp only [sub_self, abs_zero]
        linarith [hd]
      · push_neg at hxge
        have hxabs : |x| = -x := abs_of_neg (by linarith)
        refine ⟨-2, by norm_num, by norm_num, ?_⟩
        have hx2 : -x - 2 ≤ d / 2 := by
          have hxx := hx
          rw [hxabs] at hxx
          linarith
        have hval : |x - (-2)| = -x - 2 := by
          rw [show x - (-2) = x + 2 by ring, abs_of_nonpos (by linarith)]
          ring
        rw [hval]
        exact hx2
    · push_neg at hxle
      have hxpos : |x| = x := abs_of_pos (by linarith)
      refine ⟨2, by norm_num, by norm_num, ?_⟩
      have hx2 : x - 2 ≤ d / 2 := by
        have hxx := hx
        rw [hxpos] at hxx
        linarith
      have hval : |x - 2| = x - 2 := abs_of_nonneg (by linarith)
      rw [hval]
      exact hx2
  obtain ⟨y, hy1, hy2, hxy⟩ := hclamp
  have hsep' := hsep y hy1 hy2
  have htri : ‖z - (y : ℂ)‖ ≤ ‖z - (x : ℂ)‖ + |x - y| := by
    calc
      ‖z - (y : ℂ)‖ = ‖(z - (x : ℂ)) + ((x : ℂ) - (y : ℂ))‖ := by ring_nf
      _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ) - (y : ℂ)‖ := norm_add_le _ _
      _ = ‖z - (x : ℂ)‖ + |x - y| := by
            congr 1
            simpa using Complex.norm_real (x - y)
  have hmid : d / 2 ≤ ‖z - (x : ℂ)‖ := by linarith
  simpa [norm_sub_rev] using hmid

lemma norm_lower_of_dist_eigVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (z : ℂ) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ i : Fin n, d ≤ ‖(eigVal A hA i : ℂ) - z‖) :
    ∀ x : EuclideanSpace ℂ (Fin n),
      d * ‖x‖ ≤ ‖(A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin x‖ := by
  intro x
  have hsq : (d * ‖x‖) ^ 2 ≤
      ‖(A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin x‖ ^ 2 := by
    rw [norm_shifted_apply_sq_eq A hA z x]
    calc
      (d * ‖x‖) ^ 2 = d ^ 2 * ∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 := by
        rw [mul_pow, ← norm_sq_repr_eq A hA x]
      _ = ∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 * d ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i : Fin n, ‖(ordBasis A hA).repr x i‖ ^ 2 * ‖(eigVal A hA i : ℂ) - z‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hdi := hdist i
        have hsqle : d ^ 2 ≤ ‖(eigVal A hA i : ℂ) - z‖ ^ 2 := by
          nlinarith [norm_nonneg ((eigVal A hA i : ℂ) - z)]
        exact mul_le_mul_of_nonneg_left hsqle (sq_nonneg _)
  nlinarith [norm_nonneg ((A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).toEuclideanLin x),
    norm_nonneg x, mul_nonneg hd.le (norm_nonneg x)]

lemma det_sub_scalar_eq_prod (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (z : ℂ) :
    (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      ∏ i : Fin n, ((eigVal A hA i : ℂ) - z) := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = U * D * star U := by
    rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have hU : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property)
  have hrepr : A - z • 1 = U * (D - z • 1) * star U := by
    rw [hspec]
    calc
      U * D * star U - z • (1 : Matrix (Fin n) (Fin n) ℂ)
          = U * D * star U - (z • (1 : Matrix (Fin n) (Fin n) ℂ)) * (U * star U) := by rw [hU, mul_one]
      _ = U * D * star U - z • (U * star U) := by rw [Matrix.smul_mul, Matrix.one_mul]
      _ = U * (D - z • 1) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
            simp [Matrix.mul_assoc, mul_one, Matrix.smul_mul, Matrix.mul_smul]
  rw [hrepr, Matrix.det_mul, Matrix.det_mul, mul_assoc]
  have hUU : U.det * (star U).det = 1 := by
    have h1 : (U * star U).det = 1 := by rw [hU, Matrix.det_one]
    rw [Matrix.det_mul] at h1
    exact h1
  rw [mul_left_comm U.det (D - z • 1).det (star U).det, hUU, mul_one]
  have hDmat : D - z • (1 : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i : Fin n => (hA.eigenvalues i : ℂ) - z) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Matrix.diagonal_apply]
    · simp [D, Matrix.diagonal_apply, hij]
  have hD : (D - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      ∏ i : Fin n, ((hA.eigenvalues i : ℂ) - z) := by
    rw [hDmat, Matrix.det_diagonal]
  rw [hD]
  let e0 : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let p : Fin n ≃ Fin n := e0.symm.trans (finCongr (by simp))
  have he : ∀ i : Fin n, hA.eigenvalues i = eigVal A hA (p i) := by
    intro i
    simp [Matrix.IsHermitian.eigenvalues, eigVal, p, e0]
  exact Fintype.prod_equiv p _ _ (fun i => by rw [he i])

lemma det_sub_scalar_ne_zero (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (z : ℂ)
    (hne : ∀ i : Fin n, (eigVal A hA i : ℂ) - z ≠ 0) :
    (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
  rw [det_sub_scalar_eq_prod A hA z]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hne i

lemma det_sub_scalar_isUnit (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (z : ℂ)
    (hne : ∀ i : Fin n, (eigVal A hA i : ℂ) - z ≠ 0) :
    IsUnit (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
  isUnit_iff_ne_zero.mpr (det_sub_scalar_ne_zero A hA z hne)

lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  apply WithLp.ofLp_injective
  ext i
  simp [Matrix.mulVec_mulVec]

lemma norm_inv_sub_scalar_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (z : ℂ) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ i : Fin n, d ≤ ‖(eigVal A hA i : ℂ) - z‖) :
    ‖(A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹‖ ≤ d⁻¹ := by
  let B : Matrix (Fin n) (Fin n) ℂ := A - z • 1
  have hne : ∀ i : Fin n, (eigVal A hA i : ℂ) - z ≠ 0 := by
    intro i h
    have hdi := hdist i
    rw [h, norm_zero] at hdi
    linarith
  have hunit : IsUnit B.det := det_sub_scalar_isUnit A hA z hne
  have hlower : ∀ x : EuclideanSpace ℂ (Fin n), d * ‖x‖ ≤ ‖B.toEuclideanLin x‖ :=
    norm_lower_of_dist_eigVal A hA z hd hdist
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hd.le) fun x => ?_
  change ‖B⁻¹.toEuclideanLin x‖ ≤ d⁻¹ * ‖x‖
  let y := B⁻¹.toEuclideanLin x
  have hBy : B.toEuclideanLin y = x := by
    dsimp [y]
    rw [toEuclideanLin_mul_apply]
    rw [Matrix.mul_nonsing_inv B hunit]
    apply WithLp.ofLp_injective
    simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.one_mulVec]
  have hlow := hlower y
  rw [hBy] at hlow
  have hdne : d ≠ 0 := hd.ne'
  calc
    ‖B⁻¹.toEuclideanLin x‖ = ‖y‖ := rfl
    _ = d⁻¹ * (d * ‖y‖) := by field_simp [hdne]
    _ ≤ d⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hd.le)

lemma inv_sub_scalar_inv_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z w : ℂ)
    (hz : IsUnit (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det)
    (hw : IsUnit (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) :
    (A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
      (A - w • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
    (z - w) • ((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
      (A - w • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) := by
  let Bz : Matrix (Fin n) (Fin n) ℂ := A - z • 1
  let Bw : Matrix (Fin n) (Fin n) ℂ := A - w • 1
  change Bz⁻¹ - Bw⁻¹ = (z - w) • (Bz⁻¹ * Bw⁻¹)
  calc
    Bz⁻¹ - Bw⁻¹ = Bz⁻¹ * (Bw * Bw⁻¹) - (Bz⁻¹ * Bz) * Bw⁻¹ := by
      rw [Matrix.mul_nonsing_inv Bw hw, Matrix.nonsing_inv_mul Bz hz]
      simp
    _ = Bz⁻¹ * (Bw - Bz) * Bw⁻¹ := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Bz⁻¹ * ((z - w) • (1 : Matrix (Fin n) (Fin n) ℂ)) * Bw⁻¹ := by
      congr 2
      simp [Bz, Bw]
      ext i j
      by_cases h : i = j <;> simp [Matrix.smul_apply, h]
    _ = (z - w) • (Bz⁻¹ * Bw⁻¹) := by
      simp [Matrix.mul_smul]

lemma inner_le_of_mem_span {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (s : Finset (Fin n)) (x : EuclideanSpace ℂ (Fin n))
    (hx : x ∈ Submodule.span ℂ
      (Set.range fun i : {i : Fin n // i ∈ s} => ordBasis A hA i))
    {c : ℝ} (hc : ∀ i ∈ s, eigVal A hA i ≤ c) :
    (inner ℂ x (A.toEuclideanLin x)).re ≤ c * ‖x‖ ^ 2 := by
  let b := ordBasis A hA
  let w : Fin n → ℝ := fun i => ‖b.repr x i‖ ^ 2
  have hw0 : ∀ i, 0 ≤ w i := fun i => sq_nonneg _
  calc
    (inner ℂ x (A.toEuclideanLin x)).re = ∑ i, w i * eigVal A hA i :=
      inner_re_eq_sum A hA x
    _ ≤ ∑ i, w i * c := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · exact mul_le_mul_of_nonneg_left (hc i hi) (hw0 i)
      · have hz : b.repr x i = 0 := repr_eq_zero_of_mem_span A hA s x hx hi
        simp [w, hz]
    _ = c * ∑ i, w i := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = c * ‖x‖ ^ 2 := by rw [sum_sq_repr_eq_norm_sq A hA x]

lemma inner_lt_of_mem_span {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (s : Finset (Fin n)) (x : EuclideanSpace ℂ (Fin n)) (hx0 : x ≠ 0)
    (hx : x ∈ Submodule.span ℂ
      (Set.range fun i : {i : Fin n // i ∈ s} => ordBasis A hA i))
    {c : ℝ} (hc : ∀ i ∈ s, c < eigVal A hA i) :
    c * ‖x‖ ^ 2 < (inner ℂ x (A.toEuclideanLin x)).re := by
  let b := ordBasis A hA
  let w : Fin n → ℝ := fun i => ‖b.repr x i‖ ^ 2
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hex : ∃ a ∈ Finset.univ, b.repr x a ≠ 0 := by
    by_contra h
    push_neg at h
    have : x = 0 := by
      conv_lhs => rw [← b.sum_repr x]
      simp [h]
    exact hx0 this
  obtain ⟨a, -, ha⟩ := hex
  have hwa : 0 < w a := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
  have ha_mem : a ∈ s := by
    by_contra ha_not
    have hz : b.repr x a = 0 := repr_eq_zero_of_mem_span A hA s x hx ha_not
    exact ha hz
  have hle : ∀ i ∈ Finset.univ, c * w i ≤ w i * eigVal A hA i := by
    intro i _
    by_cases hi : i ∈ s
    · have h := mul_le_mul_of_nonneg_right (le_of_lt (hc i hi)) (sq_nonneg ‖b.repr x i‖)
      simpa [w, mul_comm] using h
    · have hz : b.repr x i = 0 := repr_eq_zero_of_mem_span A hA s x hx hi
      simp [w, hz]
  have hlt : ∃ i ∈ Finset.univ, c * w i < w i * eigVal A hA i := by
    refine ⟨a, Finset.mem_univ _, ?_⟩
    have h := mul_lt_mul_of_pos_right (hc a ha_mem) hwa
    linarith [show c * w a = w a * c by ring, show w a * eigVal A hA a = w a * eigVal A hA a by rfl]
  have hsumlt : ∑ i, c * w i < ∑ i, w i * eigVal A hA i :=
    Finset.sum_lt_sum hle hlt
  rw [inner_re_eq_sum A hA x, ← sum_sq_repr_eq_norm_sq A hA x, Finset.mul_sum]
  exact hsumlt

lemma eigVal_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {i j : Fin n} (hij : i ≤ j) : eigVal A hA j ≤ eigVal A hA i := by
  have hij' : (⟨i.val, by simpa using i.isLt⟩ : Fin (Fintype.card (Fin n))) ≤
      ⟨j.val, by simpa using j.isLt⟩ := Fin.le_def.mpr (Fin.le_def.mp hij)
  exact hA.eigenvalues₀_antitone hij'

lemma eigVal_gt_of_card_gt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : ℝ) {C : ℕ}
    (hC : (Finset.univ.filter fun i : Fin n => x < eigVal A hA i).card = C)
    {k : ℕ} (hk : k < C) (hkn : k < n) :
    x < eigVal A hA ⟨k, hkn⟩ := by
  by_contra hnot
  have hle : eigVal A hA ⟨k, hkn⟩ ≤ x := le_of_not_gt hnot
  have hsub : (Finset.univ.filter fun i : Fin n => x < eigVal A hA i) ⊆
      Finset.Iio (⟨k, hkn⟩ : Fin n) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Iio]
    by_contra hik
    have hki : (⟨k, hkn⟩ : Fin n) ≤ i := le_of_not_gt hik
    have hanti := eigVal_antitone A hA hki
    linarith [hi.2]
  have hcardle := Finset.card_le_card hsub
  simp [Fin.card_Iio] at hcardle
  omega

lemma eigVal_le_of_card_gt_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : ℝ) {C : ℕ}
    (hC : (Finset.univ.filter fun i : Fin n => x < eigVal A hA i).card = C)
    {k : ℕ} (hk : C ≤ k) (hkn : k < n) :
    eigVal A hA ⟨k, hkn⟩ ≤ x := by
  by_contra hnot
  have hxlt : x < eigVal A hA ⟨k, hkn⟩ := lt_of_not_ge hnot
  have hsub : Finset.Iic (⟨k, hkn⟩ : Fin n) ⊆
      Finset.univ.filter fun i : Fin n => x < eigVal A hA i := by
    intro i hi
    rw [Finset.mem_Iic] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, lt_of_lt_of_le hxlt ?_⟩
    exact eigVal_antitone A hA hi
  have hcardle := Finset.card_le_card hsub
  have hcardIic : (Finset.Iic (⟨k, hkn⟩ : Fin n)).card = k + 1 := by
    simp [Fin.card_Iic]
  rw [hcardIic] at hcardle
  omega

lemma card_filter_gt_theta_le {r : ℕ} {θ : Fin r → ℝ} (hanti : Antitone θ) (j : Fin r) :
    (Finset.univ.filter fun q : Fin r => θ j < θ q).card ≤ j.val := by
  have hsub : (Finset.univ.filter fun q : Fin r => θ j < θ q) ⊆ Finset.Iio j := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_Iio]
    by_contra hqj
    have hjq : j ≤ q := le_of_not_gt hqj
    have hle := hanti hjq
    linarith [hq.2]
  have hcard := Finset.card_le_card hsub
  simpa [Fin.card_Iio] using hcard

lemma lt_card_filter_ge_theta_le {r : ℕ} {θ : Fin r → ℝ} (hanti : Antitone θ) (j : Fin r) :
    j.val < (Finset.univ.filter fun q : Fin r => θ j ≤ θ q).card := by
  have hsub : Finset.Iic j ⊆
      Finset.univ.filter fun q : Fin r => θ j ≤ θ q := by
    intro q hq
    rw [Finset.mem_Iic] at hq
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hanti hq⟩
  have hcard := Finset.card_le_card hsub
  have hc : (Finset.Iic j).card = j.val + 1 := by simp [Fin.card_Iic]
  rw [hc] at hcard
  omega

lemma card_eig_union_outlier_balls {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (θ : Fin r → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (V : Finset ℝ)
    (hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      4 * δ < |rhoReal v - rhoReal w|)
    (hcount : ∀ v ∈ V,
      (Finset.univ.filter fun i : Fin n =>
        (eigVal A hA i : ℂ) ∈ Metric.ball (outlierLoc v) δ).card =
        (Finset.univ.filter fun q : Fin r => θ q = v).card)
    (T : Finset ℝ) (hT : T ⊆ V) :
    (Finset.univ.filter fun i : Fin n =>
      ∃ v ∈ T, (eigVal A hA i : ℂ) ∈ Metric.ball (outlierLoc v) δ).card =
      (Finset.univ.filter fun q : Fin r => θ q ∈ T).card := by
  classical
  let B : ℝ → Finset (Fin n) := fun v => Finset.univ.filter fun i : Fin n =>
    (eigVal A hA i : ℂ) ∈ Metric.ball (outlierLoc v) δ
  have hUnion : (Finset.univ.filter fun i : Fin n =>
      ∃ v ∈ T, (eigVal A hA i : ℂ) ∈ Metric.ball (outlierLoc v) δ) = T.biUnion B := by
    ext i
    simp [B, Finset.mem_biUnion]
  have hpair : (T : Set ℝ).PairwiseDisjoint B := by
    intro v hv w hw hne
    change Disjoint (B v) (B w)
    rw [Finset.disjoint_left]
    intro i hiv hiw
    have hvball : (eigVal A hA i : ℂ) ∈ Metric.ball (outlierLoc v) δ :=
      (Finset.mem_filter.mp hiv).2
    have hwball : (eigVal A hA i : ℂ) ∈ Metric.ball (outlierLoc w) δ :=
      (Finset.mem_filter.mp hiw).2
    have hvdist : dist (eigVal A hA i : ℂ) (outlierLoc v) < δ :=
      Metric.mem_ball.mp hvball
    have hwdist : dist (eigVal A hA i : ℂ) (outlierLoc w) < δ :=
      Metric.mem_ball.mp hwball
    have htri : dist (outlierLoc v) (outlierLoc w) < 2 * δ := by
      calc
        dist (outlierLoc v) (outlierLoc w) ≤
            dist (outlierLoc v) (eigVal A hA i : ℂ) +
              dist (eigVal A hA i : ℂ) (outlierLoc w) := dist_triangle _ _ _
        _ = dist (eigVal A hA i : ℂ) (outlierLoc v) +
              dist (eigVal A hA i : ℂ) (outlierLoc w) := by rw [dist_comm]
        _ < δ + δ := add_lt_add hvdist hwdist
        _ = 2 * δ := by ring
    have hsep := hdisj v (hT hv) w (hT hw) hne
    rw [dist_outlierLoc_eq] at htri
    linarith
  rw [hUnion, Finset.card_biUnion hpair]
  have hsum : (∑ v ∈ T, (B v).card) =
      ∑ v ∈ T, (Finset.univ.filter fun q : Fin r => θ q = v).card := by
    apply Finset.sum_congr rfl
    intro v hv
    exact hcount v (hT hv)
  rw [hsum]
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ T θ

lemma filter_eig_gt_eq_union_outlier_balls {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) {r : ℕ} (θ : Fin r → ℝ) (j : Fin r) (hθj : 1 < θ j)
    {δ L : ℝ} (hδ : 0 < δ) (V : Finset ℝ) (hjV : θ j ∈ V)
    (hVgt : ∀ v ∈ V, 1 < v)
    (hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      4 * δ < |rhoReal v - rhoReal w|)
    (hleL : ∀ i : Fin n, eigVal A hA i ≤ L)
    (hcover : ∀ i : Fin n, 2 + 2 * δ ≤ eigVal A hA i → eigVal A hA i ≤ L →
      ∃ v ∈ V, |eigVal A hA i - rhoReal v| < δ)
    (h2low : 2 + 4 * δ < rhoReal (θ j)) :
    (Finset.univ.filter fun i : Fin n => rhoReal (θ j) + δ < eigVal A hA i) =
      (Finset.univ.filter fun i : Fin n =>
        ∃ v ∈ V.filter (fun v => θ j < v),
          (eigVal A hA i : ℂ) ∈ Metric.ball (outlierLoc v) δ) := by
  ext i
  constructor
  · intro hi
    have hy : rhoReal (θ j) + δ < eigVal A hA i := (Finset.mem_filter.mp hi).2
    have hylow : 2 + 2 * δ ≤ eigVal A hA i := by linarith
    have hyL : eigVal A hA i ≤ L := hleL i
    obtain ⟨v, hvV, hvclose⟩ := hcover i hylow hyL
    have hvgt : θ j < v := by
      by_contra hnot
      have hvle : v ≤ θ j := le_of_not_gt hnot
      have hrhole : rhoReal v ≤ rhoReal (θ j) := by
        rcases lt_or_eq_of_le hvle with hlt | heq
        · exact le_of_lt (rhoReal_strictMono (hVgt v hvV) hθj hlt)
        · rw [heq]
      have hlt : eigVal A hA i < rhoReal v + δ := by
        rw [abs_lt] at hvclose
        linarith
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨v, Finset.mem_filter.mpr ⟨hvV, hvgt⟩, ?_⟩
    rw [ofReal_mem_ball_outlier_iff]
    exact hvclose
  · intro hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨v, hvmem, hball⟩
    have hvV : v ∈ V := (Finset.mem_filter.mp hvmem).1
    have hvgt : θ j < v := (Finset.mem_filter.mp hvmem).2
    have hball' : |eigVal A hA i - rhoReal v| < δ :=
      ofReal_mem_ball_outlier_iff.mp hball
    have hsep := hdisj v hvV (θ j) hjV (ne_of_gt hvgt)
    have hmono := rhoReal_strictMono hθj (hVgt v hvV) hvgt
    rw [abs_of_pos (by linarith : 0 < rhoReal v - rhoReal (θ j))] at hsep
    have hgt : rhoReal v - δ < eigVal A hA i := by
      rw [abs_lt] at hball'
      linarith
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by linarith⟩

lemma filter_eig_gt_low_eq_union_outlier_balls {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) {r : ℕ} (θ : Fin r → ℝ) (j : Fin r) (hθj : 1 < θ j)
    {δ L : ℝ} (hδ : 0 < δ) (V : Finset ℝ) (hjV : θ j ∈ V)
    (hVgt : ∀ v ∈ V, 1 < v)
    (hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      4 * δ < |rhoReal v - rhoReal w|)
    (hleL : ∀ i : Fin n, eigVal A hA i ≤ L)
    (hcover : ∀ i : Fin n, 2 + 2 * δ ≤ eigVal A hA i → eigVal A hA i ≤ L →
      ∃ v ∈ V, |eigVal A hA i - rhoReal v| < δ)
    (h2low : 2 + 4 * δ < rhoReal (θ j)) :
    (Finset.univ.filter fun i : Fin n => rhoReal (θ j) - δ < eigVal A hA i) =
      (Finset.univ.filter fun i : Fin n =>
        ∃ v ∈ V.filter (fun v => θ j ≤ v),
          (eigVal A hA i : ℂ) ∈ Metric.ball (outlierLoc v) δ) := by
  ext i
  constructor
  · intro hi
    have hy : rhoReal (θ j) - δ < eigVal A hA i := (Finset.mem_filter.mp hi).2
    have hylow : 2 + 2 * δ ≤ eigVal A hA i := by linarith
    have hyL : eigVal A hA i ≤ L := hleL i
    obtain ⟨v, hvV, hvclose⟩ := hcover i hylow hyL
    have hvge : θ j ≤ v := by
      by_contra hnot
      have hvlt : v < θ j := lt_of_not_ge hnot
      have hball' : |eigVal A hA i - rhoReal v| < δ := hvclose
      rw [abs_lt] at hball'
      have hsep := hdisj v hvV (θ j) hjV (ne_of_lt hvlt)
      have hmono := rhoReal_strictMono (hVgt v hvV) hθj hvlt
      rw [abs_of_neg (by linarith : rhoReal v - rhoReal (θ j) < 0)] at hsep
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨v, Finset.mem_filter.mpr ⟨hvV, hvge⟩, ?_⟩
    rw [ofReal_mem_ball_outlier_iff]
    exact hvclose
  · intro hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨v, hvmem, hball⟩
    have hvV : v ∈ V := (Finset.mem_filter.mp hvmem).1
    have hvge : θ j ≤ v := (Finset.mem_filter.mp hvmem).2
    have hball' : |eigVal A hA i - rhoReal v| < δ :=
      ofReal_mem_ball_outlier_iff.mp hball
    have hgt : rhoReal v - δ < eigVal A hA i := by
      rw [abs_lt] at hball'
      linarith
    have htarget : rhoReal (θ j) - δ < eigVal A hA i := by
      rcases lt_or_eq_of_le hvge with hlt | heq
      · have hsep := hdisj v hvV (θ j) hjV (ne_of_gt hlt)
        have hmono := rhoReal_strictMono hθj (hVgt v hvV) hlt
        rw [abs_of_pos (by linarith : 0 < rhoReal v - rhoReal (θ j))] at hsep
        linarith
      · rw [heq]
        exact hgt
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, htarget⟩

lemma abs_eigVal_le_endpoints {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hn : 0 < n) (i : Fin n) :
    |eigVal A hA i| ≤
      max (|eigVal A hA ⟨0, hn⟩|) (|eigVal A hA ⟨n - 1, by omega⟩|) := by
  let M : ℝ := max (|eigVal A hA ⟨0, hn⟩|) (|eigVal A hA ⟨n - 1, by omega⟩|)
  have hM0 : |eigVal A hA ⟨0, hn⟩| ≤ M := le_max_left _ _
  have hM1 : |eigVal A hA ⟨n - 1, by omega⟩| ≤ M := le_max_right _ _
  have hle_top : eigVal A hA i ≤ eigVal A hA ⟨0, hn⟩ := by
    apply eigVal_antitone A hA
    exact Fin.le_def.mpr (Nat.zero_le _)
  have hle_bot : eigVal A hA ⟨n - 1, by omega⟩ ≤ eigVal A hA i := by
    apply eigVal_antitone A hA
    exact Fin.le_def.mpr (by simp only; omega)
  change |eigVal A hA i| ≤ M
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (eigVal A hA ⟨n - 1, by omega⟩)]
  · linarith [le_abs_self (eigVal A hA ⟨0, hn⟩)]

lemma finrank_eigSpan {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (s : Finset (Fin n)) :
    Module.finrank ℂ ↥(Submodule.span ℂ
      (Set.range fun i : {i : Fin n // i ∈ s} => ordBasis A hA i)) = s.card := by
  have hli : LinearIndependent ℂ (fun i : {i : Fin n // i ∈ s} => ordBasis A hA i) :=
    (ordBasis A hA).orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_coe]

lemma nonempty_inf_of_dimensions {n : ℕ} (V W : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hdim : n < Module.finrank ℂ ↥V + Module.finrank ℂ ↥W) :
    V ⊓ W ≠ ⊥ := by
  intro hbot
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hinf : Module.finrank ℂ ↥(V ⊓ W) = 0 := by rw [hbot, finrank_bot]
  have hsup_le : Module.finrank ℂ ↥(V ⊔ W) ≤ n := by
    calc
      Module.finrank ℂ ↥(V ⊔ W) ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) :=
        Submodule.finrank_le (V ⊔ W)
      _ = n := finrank_euclideanSpace_fin
  omega

lemma weyl_half {n : ℕ} (A B E : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : B = A + E) (j : Fin n) :
    eigVal B hB j ≤ eigVal A hA j + ‖E‖ := by
  by_contra hnot
  have hgt : eigVal A hA j + ‖E‖ < eigVal B hB j := lt_of_not_ge hnot
  let t : ℝ := eigVal A hA j + ‖E‖
  let sB : Finset (Fin n) := Finset.univ.filter fun i => t < eigVal B hB i
  let sA : Finset (Fin n) := Finset.univ.filter fun i => eigVal A hA i ≤ eigVal A hA j
  let V := Submodule.span ℂ (Set.range fun i : {i : Fin n // i ∈ sB} => ordBasis B hB i)
  let W := Submodule.span ℂ (Set.range fun i : {i : Fin n // i ∈ sA} => ordBasis A hA i)
  have hcardB : j.val + 1 ≤ sB.card := by
    have hsub : Finset.Iic j ⊆ sB := by
      intro i hi
      simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_Iic] at hi
      exact lt_of_lt_of_le hgt (eigVal_antitone B hB hi)
    have hc := Finset.card_le_card hsub
    rwa [Fin.card_Iic] at hc
  have hcardA : n - j.val ≤ sA.card := by
    have hsub : Finset.Ici j ⊆ sA := by
      intro i hi
      simp only [sA, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_Ici] at hi
      exact eigVal_antitone A hA hi
    have hc := Finset.card_le_card hsub
    rwa [Fin.card_Ici] at hc
  have hdimV : Module.finrank ℂ ↥V = sB.card := finrank_eigSpan B hB sB
  have hdimW : Module.finrank ℂ ↥W = sA.card := finrank_eigSpan A hA sA
  have hdim : n < Module.finrank ℂ ↥V + Module.finrank ℂ ↥W := by
    rw [hdimV, hdimW]
    omega
  have hne : V ⊓ W ≠ ⊥ := nonempty_inf_of_dimensions V W hdim
  obtain ⟨x, hxinf, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxV : x ∈ V := hxinf.1
  have hxW : x ∈ W := hxinf.2
  have hlow : t * ‖x‖ ^ 2 < (inner ℂ x (B.toEuclideanLin x)).re := by
    apply inner_lt_of_mem_span B hB sB x hx0 hxV
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have huppA : (inner ℂ x (A.toEuclideanLin x)).re ≤ eigVal A hA j * ‖x‖ ^ 2 := by
    apply inner_le_of_mem_span A hA sA x hxW
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hE_bound : (inner ℂ x (E.toEuclideanLin x)).re ≤ ‖E‖ * ‖x‖ ^ 2 := by
    have hnorm_inner := norm_inner_le_norm (𝕜 := ℂ) x (E.toEuclideanLin x)
    have hre_le : (inner ℂ x (E.toEuclideanLin x)).re ≤ ‖inner ℂ x (E.toEuclideanLin x)‖ :=
      Complex.re_le_norm _
    have hEx : ‖E.toEuclideanLin x‖ ≤ ‖E‖ * ‖x‖ := by
      have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) E).le_opNorm x
      have hnorm := Matrix.l2_opNorm_toEuclideanCLM (n := Fin n) E
      simpa [hnorm] using h
    calc
      (inner ℂ x (E.toEuclideanLin x)).re ≤ ‖inner ℂ x (E.toEuclideanLin x)‖ := hre_le
      _ ≤ ‖x‖ * ‖E.toEuclideanLin x‖ := hnorm_inner
      _ ≤ ‖x‖ * (‖E‖ * ‖x‖) := mul_le_mul_of_nonneg_left hEx (norm_nonneg x)
      _ = ‖E‖ * ‖x‖ ^ 2 := by ring
  have hBlin : B.toEuclideanLin x = A.toEuclideanLin x + E.toEuclideanLin x := by
    rw [hAB]
    simp
  have hsplit : (inner ℂ x (B.toEuclideanLin x)).re =
      (inner ℂ x (A.toEuclideanLin x)).re + (inner ℂ x (E.toEuclideanLin x)).re := by
    rw [hBlin, inner_add_right]
    simp
  have hle : (inner ℂ x (B.toEuclideanLin x)).re ≤ t * ‖x‖ ^ 2 := by
    rw [hsplit]
    have h := add_le_add huppA hE_bound
    nlinarith [sq_nonneg ‖x‖, h]
  nlinarith

lemma weyl_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (j : Fin n) :
    |eigVal A hA j - eigVal B hB j| ≤ ‖A - B‖ := by
  have hAB1 : B = A + (B - A) := by ext i j; simp [sub_eq_add_neg]
  have hBA1 : A = B + (A - B) := by ext i j; simp [sub_eq_add_neg]
  have h1 : eigVal A hA j ≤ eigVal B hB j + ‖A - B‖ := by
    have := weyl_half B A (A - B) hB hA hBA1 j
    have hnorm : ‖B - A‖ = ‖A - B‖ := norm_sub_rev _ _
    simpa [hnorm] using this
  have h2 : eigVal B hB j ≤ eigVal A hA j + ‖A - B‖ := by
    have := weyl_half A B (B - A) hA hB hAB1 j
    simpa [norm_sub_rev] using this
  rw [abs_le]
  constructor <;> linarith

lemma orderedEig_eq_eigVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {k : ℕ} (hk : k < n) :
    FactorModel.orderedEig A hA k = eigVal A hA ⟨k, hk⟩ := by
  simp [FactorModel.orderedEig, eigVal, hk]

lemma orderedEig_abs_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {k : ℕ} (hk : k < n) :
    |FactorModel.orderedEig A hA k - FactorModel.orderedEig B hB k| ≤ ‖A - B‖ := by
  rw [orderedEig_eq_eigVal A hA hk, orderedEig_eq_eigVal B hB hk]
  simpa using weyl_bound A B hA hB ⟨k, hk⟩

/-! ## Spectral distributions, Stieltjes transforms, and cited probabilistic inputs -/

/-- The empirical spectral distribution function of an `n × n` Hermitian matrix. -/
noncomputable def esdCdf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin n => eigVal A hA i ≤ x).card : ℝ) / (n : ℝ)

/-- The distribution function of the variance-one semicircle law on `[-2, 2]`. -/
noncomputable def semicircleCdf (x : ℝ) : ℝ :=
  if x ≤ -2 then 0
  else if x ≤ 2 then
    1 / 2 + (x * Real.sqrt (4 - x ^ 2) / 4 + Real.arcsin (x / 2)) / Real.pi
  else 1

lemma semicircleCdf_lt_one_of_lt_two {x : ℝ} (hx : x < 2) : semicircleCdf x < 1 := by
  have aux : ∀ y : ℝ, 0 < y → y < 1 →
      Real.arcsin y + y * Real.sqrt (1 - y ^ 2) < Real.pi / 2 := by
    intro y hy0 hy1
    let θ := Real.arccos y
    have hθpos : 0 < θ := Real.arccos_pos.mpr hy1
    have hθlt : θ < Real.pi / 2 := by
      rw [Real.arccos_lt_pi_div_two]
      exact hy0
    have hcos : Real.cos θ = y := Real.cos_arccos (by linarith) hy1.le
    have hsin : Real.sin θ = Real.sqrt (1 - y ^ 2) := Real.sin_arccos y
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsin_pos : 0 < Real.sin θ := by
      rw [hsin]
      exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])
    have hsin_lt : Real.sin θ < θ := by
      have habs := Real.abs_sin_lt_abs (ne_of_gt hθpos)
      simpa [abs_of_pos hθpos, abs_of_pos hsin_pos] using habs
    have hprod : y * Real.sqrt (1 - y ^ 2) ≤ Real.sin θ := by
      rw [← hsin, ← hcos]
      calc Real.cos θ * Real.sin θ ≤ 1 * Real.sin θ :=
            mul_le_mul_of_nonneg_right hcos_le hsin_pos.le
        _ = Real.sin θ := one_mul _
    have harc : Real.arcsin y = Real.pi / 2 - θ := Real.arcsin_eq_pi_div_two_sub_arccos y
    rw [harc]
    linarith
  unfold semicircleCdf
  split_ifs with h1 h2
  · norm_num
  · by_cases hx0 : x ≤ 0
    · have hsqrt : 0 ≤ Real.sqrt (4 - x ^ 2) := Real.sqrt_nonneg _
      have hprod : x * Real.sqrt (4 - x ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hx0 hsqrt
      have hasin : Real.arcsin (x / 2) ≤ 0 := by
        rw [← Real.arcsin_zero]
        exact Real.arcsin_le_arcsin (by linarith)
      have hsum : x * Real.sqrt (4 - x ^ 2) / 4 + Real.arcsin (x / 2) ≤ 0 := by
        have hdiv : x * Real.sqrt (4 - x ^ 2) / 4 ≤ 0 := by linarith
        linarith
      have hlt : (x * Real.sqrt (4 - x ^ 2) / 4 + Real.arcsin (x / 2)) / Real.pi ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hsum Real.pi_pos.le
      linarith
    · push_neg at hx0
      have hx2 : 0 < x := hx0
      let y : ℝ := x / 2
      have hy0 : 0 < y := by dsimp [y]; linarith
      have hy1 : y < 1 := by dsimp [y]; linarith
      have hsqrt_rel : Real.sqrt (4 - x ^ 2) = 2 * Real.sqrt (1 - y ^ 2) := by
        have hxey : x = 2 * y := by dsimp [y]; ring
        rw [hxey]
        have hnonneg : 0 ≤ 1 - y ^ 2 := by nlinarith [sq_nonneg y]
        rw [show 4 - (2 * y) ^ 2 = 4 * (1 - y ^ 2) by ring]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have h4 : Real.sqrt 4 = 2 := by norm_num
        rw [h4]
      have hprod_eq : x * Real.sqrt (4 - x ^ 2) / 4 = y * Real.sqrt (1 - y ^ 2) := by
        rw [hsqrt_rel, show x = 2 * y by dsimp [y]; ring]
        ring
      have hasin_eq : Real.arcsin (x / 2) = Real.arcsin y := by rfl
      rw [hprod_eq, hasin_eq]
      have hsum_lt := aux y hy0 hy1
      have hdiv : (y * Real.sqrt (1 - y ^ 2) + Real.arcsin y) / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ Real.pi_pos]
        nlinarith [Real.pi_pos]
      linarith
  · linarith

namespace FactorModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The all-moments strengthening of Assumption 2.1 used in Assumption A.6. -/
def AllMoments (M : FactorModel Ω μ) : Prop :=
  ∀ (p : UpperPair) (k : ℕ), Integrable (fun ω => |M.noise.ε p ω| ^ k) μ

/-- The normalized all-moments regime of Assumption A.6. -/
def Normalized (M : FactorModel Ω μ) : Prop :=
  M.noise.σ = 1 ∧ M.AllMoments

/-- The empirical Stieltjes transform `n⁻¹ Tr G_n(z)`. -/
noncomputable def mn (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (z : ℂ) : ℂ :=
  ((n : ℂ)⁻¹) * (M.Gn n ω z).trace

/-- The largest eigenvalue `ξ₁` of `W_n`. -/
noncomputable def xiMax (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) : ℝ :=
  if hn : 1 ≤ n then
    orderedEig (M.Wn n ω) (M.Wn_isHermitian n ω) 0
  else 0

/-- The smallest eigenvalue `ξ_n` of `W_n`. -/
noncomputable def xiMin (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) : ℝ :=
  if hn : 1 ≤ n then
    orderedEig (M.Wn n ω) (M.Wn_isHermitian n ω) (n - 1)
  else 0

/-- Bai–Silverstein (2010, Theorem 2.5): almost-sure weak convergence to the semicircle law,
stated through distribution functions. -/
axiom baiSilverstein_cdf (M : FactorModel Ω μ) (hM : M.Normalized) :
    ∀ᵐ ω ∂μ, ∀ x : ℝ,
      Tendsto (fun n => esdCdf (M.Wn n ω) (M.Wn_isHermitian n ω) x) atTop
        (𝓝 (semicircleCdf x))

/-- Bai–Silverstein (2010, Theorem 5.2): convergence of the extreme eigenvalues of `W_n`. -/
axiom baiSilverstein_edges (M : FactorModel Ω μ) (hM : M.Normalized) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => M.xiMax n ω) atTop (𝓝 2) ∧
      Tendsto (fun n => M.xiMin n ω) atTop (𝓝 (-2))

lemma norm_Wn_le_max_endpoints (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (hn : 0 < n) :
    ‖M.Wn n ω‖ ≤ max (|M.xiMax n ω|) (|M.xiMin n ω|) := by
  have hn1 : 1 ≤ n := hn
  have hM0 : 0 ≤ max (|M.xiMax n ω|) (|M.xiMin n ω|) :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  apply norm_le_of_abs_eigVal_le _ _ hM0
  intro i
  have hle := abs_eigVal_le_endpoints (M.Wn n ω) (M.Wn_isHermitian n ω) hn i
  have hxiMax : M.xiMax n ω =
      eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) ⟨0, hn⟩ := by
    simp [xiMax, hn1, FactorModel.orderedEig, hn, eigVal]
  have hxiMin : M.xiMin n ω =
      eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) ⟨n - 1, by omega⟩ := by
    have hnsub : n - 1 < n := by omega
    simp [xiMin, hn1, FactorModel.orderedEig, hnsub, eigVal]
  simpa [hxiMax, hxiMin] using hle

lemma xiMax_le_norm_Wn (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (hn : 0 < n) :
    M.xiMax n ω ≤ ‖M.Wn n ω‖ := by
  have hn1 : 1 ≤ n := hn
  have hxiMax : M.xiMax n ω =
      eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) ⟨0, hn⟩ := by
    simp [xiMax, hn1, FactorModel.orderedEig, hn, eigVal]
  rw [hxiMax]
  exact (le_abs_self _).trans (abs_eigVal_le_norm _ _ _)

lemma norm_Wn_tendsto_two (M : FactorModel Ω μ) (hM : M.Normalized) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ‖M.Wn n ω‖) atTop (𝓝 2) := by
  filter_upwards [baiSilverstein_edges M hM] with ω hEdges
  have hmax : Tendsto (fun n => |M.xiMax n ω|) atTop (𝓝 2) := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (continuous_abs.tendsto 2).comp hEdges.1
  have hmin : Tendsto (fun n => |M.xiMin n ω|) atTop (𝓝 2) := by
    have := (continuous_abs.tendsto (-2)).comp hEdges.2
    simpa [abs_of_neg (by norm_num : (-2 : ℝ) < 0)] using this
  have hmaxBoth : Tendsto (fun n => max (|M.xiMax n ω|) (|M.xiMin n ω|)) atTop (𝓝 2) := by
    simpa using hmax.max hmin
  refine hEdges.1.squeeze' hmaxBoth ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact M.xiMax_le_norm_Wn n ω (Nat.zero_lt_of_lt hn)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact M.norm_Wn_le_max_endpoints n ω (Nat.zero_lt_of_lt hn)

/-- Bai–Silverstein (2010, Theorems 2.5 and 5.2): convergence of the empirical Stieltjes
transform away from the limiting support. -/
axiom baiSilverstein_stieltjes (M : FactorModel Ω μ) (hM : M.Normalized) :
    ∀ᵐ ω ∂μ, ∀ x : ℂ, x ∉ bulkInterval →
      Tendsto (fun n => M.mn n ω x) atTop (𝓝 (msc x))

/-- The rank inequality of Bai–Silverstein (2010, Theorem A.43). -/
axiom baiSilverstein_rank_cdf {n : ℕ} (Q R : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (x : ℝ) :
    |esdCdf Q hQ x - esdCdf R hR x| ≤ (Matrix.rank (Q - R) : ℝ) / (n : ℝ)

lemma esdCdf_Hn_tendsto (M : FactorModel Ω μ) (hM : M.Normalized) :
    ∀ᵐ ω ∂μ, ∀ x : ℝ,
      Tendsto (fun n => esdCdf (M.Hn n ω) (M.Hn_isHermitian n ω) x) atTop
        (𝓝 (semicircleCdf x)) := by
  filter_upwards [baiSilverstein_cdf M hM] with ω hW
  intro x
  have hdiff : Tendsto
      (fun n => esdCdf (M.Hn n ω) (M.Hn_isHermitian n ω) x -
        esdCdf (M.Wn n ω) (M.Wn_isHermitian n ω) x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hg : Tendsto (fun n : ℕ => ((2 * M.signal.r : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' ?_ ?_ hg
    · exact Eventually.of_forall fun n => norm_nonneg _
    · filter_upwards [eventually_ge_atTop (max 1 (2 * M.signal.r))] with n hn
      have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
      have hn2 : 2 * M.signal.r ≤ n := (le_max_right _ _).trans hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
      have hHminusW : M.Hn n ω - M.Wn n ω = M.iSn n := by
        ext i j
        simp [Hn]
      have hrank0 := baiSilverstein_rank_cdf (M.Hn n ω) (M.Wn n ω)
        (M.Hn_isHermitian n ω) (M.Wn_isHermitian n ω) x
      have hrank : |esdCdf (M.Hn n ω) (M.Hn_isHermitian n ω) x -
          esdCdf (M.Wn n ω) (M.Wn_isHermitian n ω) x| ≤
          (Matrix.rank (M.iSn n) : ℝ) / (n : ℝ) := by
        rwa [hHminusW] at hrank0
      have hnonneg : (0 : ℝ) ≤ (2 * M.signal.r : ℕ) := Nat.cast_nonneg _
      have hbound : (Matrix.rank (M.iSn n) : ℝ) / (n : ℝ) ≤
          ((2 * M.signal.r : ℕ) : ℝ) / (n : ℝ) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast M.iSn_rank_le n) hn0.le
      rw [Real.norm_eq_abs]
      exact hrank.trans hbound
  have hsum := (hW x).add hdiff
  have hEq : (fun n => esdCdf (M.Hn n ω) (M.Hn_isHermitian n ω) x) =
      fun n => esdCdf (M.Wn n ω) (M.Wn_isHermitian n ω) x +
        (esdCdf (M.Hn n ω) (M.Hn_isHermitian n ω) x -
          esdCdf (M.Wn n ω) (M.Wn_isHermitian n ω) x) := by
    funext n
    ring
  rw [hEq]
  simpa using hsum

/-- Isotropic local law of Erdős–Knowles–Yau and Bloemendal–Knowles–Yin, in the almost-sure
normalized form obtained in the paper after Borel–Cantelli. -/
axiom erdosBloemendal_isotropic_local_law (M : FactorModel Ω μ) (hM : M.Normalized)
    (x : ℂ) (hx : x ∉ bulkInterval)
    (v w : ∀ n, EuclideanSpace ℂ (Fin n))
    (hv : ∀ᶠ n in atTop, ‖v n‖ = 1) (hw : ∀ᶠ n in atTop, ‖w n‖ = 1) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => inner ℂ (w n) ((M.Gn n ω x).toEuclideanLin (v n)) -
        msc x * inner ℂ (w n) (v n)) atTop (𝓝 0)

lemma Mn_tendsto_entry (M : FactorModel Ω μ) (hM : M.Normalized)
    (x : ℂ) (hx : x ∉ bulkInterval)
    (a b : Fin M.signal.r ⊕ Fin M.signal.r) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => M.Mn n ω x a b) atTop
      (𝓝 ((msc x • (1 :
        Matrix (Fin M.signal.r ⊕ Fin M.signal.r) (Fin M.signal.r ⊕ Fin M.signal.r) ℂ)) a b)) := by
  have hv : ∀ᶠ n in atTop, ‖M.colVec n b‖ = 1 := by
    filter_upwards [eventually_ge_atTop (2 * M.signal.r)] with n hn
    exact M.colVec_norm_eq_one n hn b
  have hw : ∀ᶠ n in atTop, ‖M.colVec n a‖ = 1 := by
    filter_upwards [eventually_ge_atTop (2 * M.signal.r)] with n hn
    exact M.colVec_norm_eq_one n hn a
  filter_upwards [erdosBloemendal_isotropic_local_law M hM x hx
      (fun n => M.colVec n b) (fun n => M.colVec n a) hv hw] with ω hlim
  have hconstFun : (fun n => msc x * inner ℂ (M.colVec n a) (M.colVec n b)) =ᶠ[atTop]
      fun _ : ℕ => (msc x • (1 :
        Matrix (Fin M.signal.r ⊕ Fin M.signal.r) (Fin M.signal.r ⊕ Fin M.signal.r) ℂ)) a b := by
    filter_upwards [eventually_ge_atTop (2 * M.signal.r)] with n hn
    rw [M.inner_colVec n a b, M.Un_conjTranspose_mul_Un n hn]
    simp [Matrix.smul_apply, Matrix.one_apply]
  have hconst : Tendsto (fun n => msc x * inner ℂ (M.colVec n a) (M.colVec n b)) atTop
      (𝓝 ((msc x • (1 :
        Matrix (Fin M.signal.r ⊕ Fin M.signal.r) (Fin M.signal.r ⊕ Fin M.signal.r) ℂ)) a b)) :=
    Tendsto.congr' hconstFun.symm tendsto_const_nhds
  have hsum := hlim.add hconst
  have hsum' : Tendsto
      (fun n => inner ℂ (M.colVec n a) ((M.Gn n ω x).toEuclideanLin (M.colVec n b)) -
        msc x * inner ℂ (M.colVec n a) (M.colVec n b) +
        msc x * inner ℂ (M.colVec n a) (M.colVec n b)) atTop
      (𝓝 ((msc x • (1 :
        Matrix (Fin M.signal.r ⊕ Fin M.signal.r) (Fin M.signal.r ⊕ Fin M.signal.r) ℂ)) a b)) := by
    simpa using hsum
  refine Tendsto.congr' ?_ hsum'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  symm
  rw [M.Mn_apply_eq_inner]
  ring

lemma Un_norm_le_one (M : FactorModel Ω μ) (n : ℕ) (hn : 2 * M.signal.r ≤ n) :
    ‖M.Un n‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (M.Un n)
  rw [M.Un_conjTranspose_mul_Un n hn] at h
  have hsq : ‖M.Un n‖ * ‖M.Un n‖ ≤ 1 := by
    rw [← h]
    exact norm_one_matrix_le_one
  nlinarith [norm_nonneg (M.Un n)]

lemma Un_conjTranspose_norm_le_one (M : FactorModel Ω μ) (n : ℕ)
    (hn : 2 * M.signal.r ≤ n) : ‖(M.Un n)ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]
  exact M.Un_norm_le_one n hn

lemma Mn_norm_sub_le (M : FactorModel Ω μ) (n : ℕ) (ω : Ω)
    (hn : 2 * M.signal.r ≤ n) (z w : ℂ) :
    ‖M.Mn n ω z - M.Mn n ω w‖ ≤ ‖M.Gn n ω z - M.Gn n ω w‖ := by
  have heq : M.Mn n ω z - M.Mn n ω w =
      (M.Un n)ᴴ * (M.Gn n ω z - M.Gn n ω w) * M.Un n := by
    simp [Mn, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  calc
    ‖(M.Un n)ᴴ * (M.Gn n ω z - M.Gn n ω w) * M.Un n‖
        ≤ ‖(M.Un n)ᴴ * (M.Gn n ω z - M.Gn n ω w)‖ * ‖M.Un n‖ :=
          Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(M.Un n)ᴴ‖ * ‖M.Gn n ω z - M.Gn n ω w‖) * ‖M.Un n‖ := by
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖M.Gn n ω z - M.Gn n ω w‖) * 1 := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right (M.Un_conjTranspose_norm_le_one n hn) (norm_nonneg _))
            (M.Un_norm_le_one n hn) (norm_nonneg _) (by positivity)
    _ = ‖M.Gn n ω z - M.Gn n ω w‖ := by ring

/-- Compact-set resolvent bounds and Lipschitz continuity for `M_n(z)` (Lemma A.9). -/
lemma Mn_compact_lipschitz (M : FactorModel Ω μ) (hM : M.Normalized)
    {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ bulkIntervalᶜ) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z ∈ K, ∀ w ∈ K,
      ‖M.Mn n ω z - M.Mn n ω w‖ ≤ C * dist z w := by
  classical
  by_cases hKne : K.Nonempty
  · have hdisj : Disjoint K bulkInterval :=
      Set.disjoint_left.mpr fun z hzK hzB => hKc hzK hzB
    obtain ⟨r, hrpos, hrsep⟩ :=
      Metric.exists_pos_forall_lt_edist hK bulkInterval_closed hdisj
    let d : ℝ := (r : ℝ)
    have hdpos : 0 < d := by exact_mod_cast hrpos
    have hKsep : ∀ z ∈ K, ∀ y ∈ bulkInterval, d ≤ dist z y := by
      intro z hz y hy
      have hlt := hrsep z hz y hy
      have hle : (r : ENNReal) ≤ edist z y := le_of_lt hlt
      rw [edist_nndist] at hle
      have hle_nn : r ≤ nndist z y := ENNReal.coe_le_coe.mp hle
      rw [dist_nndist]
      exact_mod_cast hle_nn
    filter_upwards [M.norm_Wn_tendsto_two hM] with ω hWlim
    have hC0pos : 0 < (d / 2)⁻¹ := inv_pos.mpr (half_pos hdpos)
    refine ⟨((d / 2)⁻¹) ^ 2, sq_pos_of_pos hC0pos, ?_⟩
    have hWbound : ∀ᶠ n in atTop, ‖M.Wn n ω‖ ≤ 2 + d / 2 :=
      hWlim.eventually (Iic_mem_nhds (by linarith : (2 : ℝ) < 2 + d / 2))
    have hspec : ∀ᶠ n in atTop, ∀ z ∈ K,
        ‖M.Gn n ω z‖ ≤ (d / 2)⁻¹ ∧
        IsUnit (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
      filter_upwards [hWbound] with n hWle
      intro z hz
      have hdistz : ∀ i : Fin n,
          d / 2 ≤ ‖(eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i : ℂ) - z‖ := by
        intro i
        have hx : |eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i| ≤ 2 + d / 2 :=
          (abs_eigVal_le_norm (M.Wn n ω) (M.Wn_isHermitian n ω) i).trans hWle
        refine half_le_norm_of_real_sub hdpos ?_ hx
        intro y hy1 hy2
        have hyB : (y : ℂ) ∈ bulkInterval := ⟨y, ⟨hy1, hy2⟩, rfl⟩
        have hdist := hKsep z hz y hyB
        simpa [dist_eq_norm] using hdist
      constructor
      · simpa [Gn] using
          norm_inv_sub_scalar_le (M.Wn n ω) (M.Wn_isHermitian n ω) z
            (half_pos hdpos) hdistz
      · apply det_sub_scalar_isUnit
        intro i hzero
        have hd := hdistz i
        rw [hzero, norm_zero] at hd
        linarith [half_pos hdpos]
    filter_upwards [eventually_ge_atTop (2 * M.signal.r), hspec] with n hn hsn
    intro z hz w hw
    have hCpos : 0 < (d / 2)⁻¹ := inv_pos.mpr (half_pos hdpos)
    have hres_eq : M.Gn n ω z - M.Gn n ω w =
        (z - w) • (M.Gn n ω z * M.Gn n ω w) := by
      simpa [Gn] using inv_sub_scalar_inv_eq (M.Wn n ω) z w (hsn z hz).2 (hsn w hw).2
    calc
      ‖M.Mn n ω z - M.Mn n ω w‖ ≤ ‖M.Gn n ω z - M.Gn n ω w‖ :=
        M.Mn_norm_sub_le n ω hn z w
      _ = ‖(z - w) • (M.Gn n ω z * M.Gn n ω w)‖ := by rw [hres_eq]
      _ = ‖z - w‖ * ‖M.Gn n ω z * M.Gn n ω w‖ := norm_smul _ _
      _ ≤ ‖z - w‖ * (‖M.Gn n ω z‖ * ‖M.Gn n ω w‖) := by
            exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖z - w‖ * ((d / 2)⁻¹ * (d / 2)⁻¹) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hsn z hz).1 (hsn w hw).1 (norm_nonneg _) hCpos.le)
              (norm_nonneg _)
      _ = (d / 2)⁻¹ ^ 2 * dist z w := by
            rw [dist_eq_norm]
            ring
  · exact Eventually.of_forall fun _ =>
      ⟨1, zero_lt_one, Eventually.of_forall fun _ z hz _ _ => (hKne ⟨z, hz⟩).elim⟩

/-- Entrywise convergence yields operator-norm convergence of `M_n(x)` to `m_sc(x) I`. -/
lemma Mn_matrix_norm_tendsto (M : FactorModel Ω μ) (hM : M.Normalized)
    (x : ℂ) (hx : x ∉ bulkInterval) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => ‖M.Mn n ω x - msc x • (1 : SignalMatrix M.signal.r)‖)
      atTop (𝓝 0) := by
  let B : SignalMatrix M.signal.r := msc x • (1 : SignalMatrix M.signal.r)
  have hall : ∀ᵐ ω ∂μ, ∀ a b : Fin M.signal.r ⊕ Fin M.signal.r,
      Tendsto (fun n => M.Mn n ω x a b) atTop (𝓝 (B a b)) := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    exact M.Mn_tendsto_entry hM x hx a b
  filter_upwards [hall] with ω hω
  exact norm_sub_tendsto_zero_of_entry_tendsto
    (fun n => M.Mn n ω x) B (fun a b => hω a b)


/-- The full first assertion (20) of Lemma A.9. -/
lemma Mn_uniform_tendsto (M : FactorModel Ω μ) (hM : M.Normalized)
    {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ bulkIntervalᶜ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
      ‖M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)‖ ≤ ε := by
  classical
  by_cases hKne : K.Nonempty
  · haveI : Nonempty K := hKne.to_subtype
    let q : ℕ → K := TopologicalSpace.denseSeq K
    have hconv_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, Tendsto
        (fun n => ‖M.Mn n ω (q k : ℂ) - msc (q k : ℂ) • (1 : SignalMatrix M.signal.r)‖)
        atTop (𝓝 0) := by
      rw [ae_all_iff]
      intro k
      exact M.Mn_matrix_norm_tendsto hM (q k : ℂ) (hKc (q k).2)
    filter_upwards [M.Mn_compact_lipschitz hM hK hKc, hconv_all] with ω hlip hconv
    rcases hlip with ⟨C, hCpos, hLipEvent⟩
    intro ε hε
    have hmsc_uc := hK.uniformContinuousOn_of_continuous
      (msc_continuousOn_compl.mono hKc)
    rw [Metric.uniformContinuousOn_iff] at hmsc_uc
    obtain ⟨η1, hη1pos, hη1⟩ := hmsc_uc (ε / 3) (by positivity)
    let η2 : ℝ := ε / (12 * C)
    have hη2pos : 0 < η2 := by dsimp [η2]; positivity
    have hCη2 : C * η2 = ε / 12 := by
      dsimp [η2]
      field_simp [ne_of_gt hCpos]
    let η : ℝ := min η1 η2
    have hηpos : 0 < η := lt_min hη1pos hη2pos
    have hcover : K ⊆ ⋃ k : ℕ, Metric.ball (q k : ℂ) η := by
      intro z hz
      have hz_mem : (⟨z, hz⟩ : K) ∈ closure (Set.range (TopologicalSpace.denseSeq K)) := by
        rw [(TopologicalSpace.denseRange_denseSeq K).closure_eq]
        simp
      rw [Metric.mem_closure_iff] at hz_mem
      obtain ⟨y, hy, hdist⟩ := hz_mem η hηpos
      rcases hy with ⟨k, rfl⟩
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simpa [Metric.mem_ball, dist_comm, q] using hdist
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun k : ℕ => Metric.ball (q k : ℂ) η)
      (fun _ => Metric.isOpen_ball) hcover
    have hcenters : ∀ᶠ n in atTop, ∀ k ∈ F,
        ‖M.Mn n ω (q k : ℂ) - msc (q k : ℂ) • (1 : SignalMatrix M.signal.r)‖ ≤ ε / 3 := by
      rw [eventually_all_finset F]
      intro k _
      have hk := (hconv k).eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
      filter_upwards [hk] with n hn
      exact hn
    have hevent : ∀ᶠ n in atTop, ∀ z ∈ K,
        ‖M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)‖ ≤ ε := by
      filter_upwards [hcenters, hLipEvent] with n hcenter_n hlip_n
      intro z hz
      rcases Set.mem_iUnion₂.mp (hF hz) with ⟨k, hkF, hzk⟩
      have hdistη : dist z (q k : ℂ) < η := by simpa [Metric.mem_ball] using hzk
      have hdistη1 : dist z (q k : ℂ) < η1 := lt_of_lt_of_le hdistη (min_le_left _ _)
      have hdistη2 : dist z (q k : ℂ) < η2 := lt_of_lt_of_le hdistη (min_le_right _ _)
      have hmscdiff : dist (msc z) (msc (q k : ℂ)) < ε / 3 :=
        hη1 z hz (q k : ℂ) (q k).2 hdistη1
      have hmat_lt : ‖M.Mn n ω z - M.Mn n ω (q k : ℂ)‖ < ε / 3 := by
        calc
          ‖M.Mn n ω z - M.Mn n ω (q k : ℂ)‖
              ≤ C * dist z (q k : ℂ) := hlip_n z hz (q k : ℂ) (q k).2
          _ < C * η2 := mul_lt_mul_of_pos_left hdistη2 hCpos
          _ = ε / 12 := hCη2
          _ < ε / 3 := by linarith
      have hscalar : ‖msc (q k : ℂ) • (1 : SignalMatrix M.signal.r) -
          msc z • (1 : SignalMatrix M.signal.r)‖ < ε / 3 := by
        rw [← sub_smul]
        have hle : ‖(msc (q k : ℂ) - msc z) • (1 : SignalMatrix M.signal.r)‖ ≤
            ‖msc (q k : ℂ) - msc z‖ := norm_smul_one_le _
        exact hle.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hmscdiff)
      have htri : ‖M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)‖ ≤
          ‖M.Mn n ω z - M.Mn n ω (q k : ℂ)‖ +
            ‖M.Mn n ω (q k : ℂ) - msc (q k : ℂ) • (1 : SignalMatrix M.signal.r)‖ +
            ‖msc (q k : ℂ) • (1 : SignalMatrix M.signal.r) -
              msc z • (1 : SignalMatrix M.signal.r)‖ := by
        let A := M.Mn n ω z - M.Mn n ω (q k : ℂ)
        let B := M.Mn n ω (q k : ℂ) - msc (q k : ℂ) • (1 : SignalMatrix M.signal.r)
        let D := msc (q k : ℂ) • (1 : SignalMatrix M.signal.r) -
          msc z • (1 : SignalMatrix M.signal.r)
        have heq : M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r) = A + (B + D) := by
          dsimp [A, B, D]
          abel
        calc
          ‖M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)‖ = ‖A + (B + D)‖ := by rw [heq]
          _ ≤ ‖A‖ + ‖B + D‖ := norm_add_le _ _
          _ ≤ ‖A‖ + (‖B‖ + ‖D‖) := add_le_add le_rfl (norm_add_le _ _)
          _ = ‖A‖ + ‖B‖ + ‖D‖ := by ring
      have hcenter_lt := hcenter_n k hkF
      linarith
    exact eventually_atTop.mp hevent
  · exact Eventually.of_forall fun _ => by
      intro ε hε
      exact ⟨0, fun _ _ z hz => (hKne ⟨z, hz⟩).elim⟩

/-- Lemma A.9, assertion (21), for an arbitrary fixed signal-space matrix `D`. -/
lemma det_uniform_tendsto (M : FactorModel Ω μ) (hM : M.Normalized)
    (D : SignalMatrix M.signal.r)
    {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ bulkIntervalᶜ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
      ‖(1 + D * M.Mn n ω z).det - (1 + msc z • D).det‖ ≤ ε := by
  obtain ⟨Cmsc₀, hCmsc₀⟩ :=
    hK.exists_bound_of_continuousOn (msc_continuousOn_compl.mono hKc)
  let Cmsc : ℝ := max Cmsc₀ 0
  have hCmsc_nonneg : 0 ≤ Cmsc := le_max_right _ _
  have hCmsc : ∀ z ∈ K, ‖msc z‖ ≤ Cmsc := fun z hz =>
    (hCmsc₀ z hz).trans (le_max_left _ _)
  let nD : ℝ := ‖D‖
  have hnD_nonneg : 0 ≤ nD := norm_nonneg D
  let R : ℝ := 1 + nD * (Cmsc + 1)
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    nlinarith [mul_nonneg hnD_nonneg (by linarith : 0 ≤ Cmsc + 1)]
  filter_upwards [M.Mn_uniform_tendsto hM hK hKc] with ω hMn
  intro ε hε
  have hMnOne := hMn 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := hMnOne
  have hbound_event : ∀ n ≥ N₁, ∀ z ∈ K,
      ‖1 + D * M.Mn n ω z‖ ≤ R ∧ ‖1 + msc z • D‖ ≤ R := by
    intro n hn z hz
    have hMn_le : ‖M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)‖ ≤ 1 :=
      hN₁ n hn z hz
    have hMn_norm : ‖M.Mn n ω z‖ ≤ Cmsc + 1 := by
      have hsplit : M.Mn n ω z =
          (M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)) +
            msc z • (1 : SignalMatrix M.signal.r) := by abel
      calc
        ‖M.Mn n ω z‖ = ‖(M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)) +
            msc z • (1 : SignalMatrix M.signal.r)‖ := by
          exact congrArg norm hsplit
        _ ≤ ‖M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)‖ +
              ‖msc z • (1 : SignalMatrix M.signal.r)‖ := norm_add_le _ _
        _ ≤ 1 + ‖msc z‖ := add_le_add hMn_le (norm_smul_one_le _)
        _ ≤ Cmsc + 1 := by
          have := hCmsc z hz
          linarith
    constructor
    · calc
        ‖1 + D * M.Mn n ω z‖ ≤ ‖(1 : SignalMatrix M.signal.r)‖ +
            ‖D * M.Mn n ω z‖ := norm_add_le _ _
        _ ≤ 1 + nD * ‖M.Mn n ω z‖ := by
          exact add_le_add norm_one_matrix_le_one (Matrix.l2_opNorm_mul D (M.Mn n ω z))
        _ ≤ 1 + nD * (Cmsc + 1) := by
          have hmul := mul_le_mul_of_nonneg_left hMn_norm hnD_nonneg
          linarith
        _ = R := rfl
    · calc
        ‖1 + msc z • D‖ ≤ ‖(1 : SignalMatrix M.signal.r)‖ + ‖msc z • D‖ :=
          norm_add_le _ _
        _ ≤ 1 + ‖msc z‖ * nD := by
          exact add_le_add norm_one_matrix_le_one (norm_smul_le (msc z) D)
        _ ≤ 1 + Cmsc * nD := by
          have hmul := mul_le_mul_of_nonneg_right (hCmsc z hz) hnD_nonneg
          linarith
        _ ≤ 1 + nD * (Cmsc + 1) := by
          have hC0 := hCmsc_nonneg
          nlinarith
        _ = R := rfl
  obtain ⟨δ, hδpos, hdet⟩ := det_uniform_continuous_closedBall (ι := SignalIndex M.signal.r) R ε hε
  let η : ℝ := δ / (2 * (nD + 1))
  have hηpos : 0 < η := by
    dsimp [η]
    positivity
  have hMnSmall := hMn η hηpos
  obtain ⟨N₂, hN₂⟩ := hMnSmall
  refine ⟨max N₁ N₂, fun n hn z hz => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hb := hbound_event n hn₁ z hz
  have hsmall := hN₂ n hn₂ z hz
  have hdiff : (1 + D * M.Mn n ω z) - (1 + msc z • D) =
      D * (M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)) := by
    calc
      (1 + D * M.Mn n ω z) - (1 + msc z • D) = D * M.Mn n ω z - msc z • D := by abel
      _ = D * M.Mn n ω z - D * (msc z • (1 : SignalMatrix M.signal.r)) := by
        rw [Matrix.mul_smul, mul_one]
      _ = D * (M.Mn n ω z - msc z • (1 : SignalMatrix M.signal.r)) := by
        rw [Matrix.mul_sub]
  have hdiff_le : ‖(1 + D * M.Mn n ω z) - (1 + msc z • D)‖ ≤
      nD * (δ / (2 * (nD + 1))) := by
    rw [hdiff]
    exact (Matrix.l2_opNorm_mul D _).trans
      (mul_le_mul_of_nonneg_left hsmall hnD_nonneg)
  have hdiff_lt : ‖(1 + D * M.Mn n ω z) - (1 + msc z • D)‖ < δ := by
    have hratio : nD * (δ / (2 * (nD + 1))) < δ := by
      have hnd1 : 0 < nD + 1 := by linarith
      have hlt : nD / (nD + 1) < 1 := by
        rw [div_lt_one hnd1]
        linarith
      have : nD * (δ / (2 * (nD + 1))) = (nD / (nD + 1)) * (δ / 2) := by
        field_simp [ne_of_gt hnd1]
      rw [this]
      calc
        (nD / (nD + 1)) * (δ / 2) < 1 * (δ / 2) :=
          mul_lt_mul_of_pos_right hlt (half_pos hδpos)
        _ < δ := by linarith
    exact hdiff_le.trans_lt hratio
  exact (hdet _ _ hb.1 hb.2 hdiff_lt).le

/-- The specialized determinant convergence (21) in Lemma A.9. -/
lemma det_uniform_tendsto_theta (M : FactorModel Ω μ) (hM : M.Normalized)
    {K : Set ℂ} (hK : IsCompact K) (hKc : K ⊆ bulkIntervalᶜ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
      ‖(1 + M.Theta * M.Mn n ω z).det - (1 + msc z • M.Theta).det‖ ≤ ε :=
  M.det_uniform_tendsto hM M.Theta hK hKc

/-- A compact real set disjoint from `[-2,2]` has a positive distance from that interval. -/
lemma compact_real_gap {K : Set ℝ} (hK : IsCompact K)
    (hKbulk : ∀ x ∈ K, x ∉ Set.Icc (-2 : ℝ) 2) :
    ∃ d > 0, ∀ x ∈ K, ∀ y ∈ Set.Icc (-2 : ℝ) 2, d ≤ |x - y| := by
  have hdisj : Disjoint K (Set.Icc (-2 : ℝ) 2) :=
    Set.disjoint_left.mpr fun x hxK hxI => hKbulk x hxK hxI
  obtain ⟨r, hrpos, hr⟩ :=
    Metric.exists_pos_forall_lt_edist hK isCompact_Icc.isClosed hdisj
  refine ⟨(r : ℝ), by exact_mod_cast hrpos, ?_⟩
  intro x hx y hy
  have hlt := hr x hx y hy
  have hle : (r : ENNReal) ≤ edist x y := le_of_lt hlt
  rw [edist_nndist] at hle
  have hle_nn : r ≤ nndist x y := ENNReal.coe_le_coe.mp hle
  have hdist : (r : ℝ) ≤ dist x y := by
    rw [dist_nndist]
    exact_mod_cast hle_nn
  simpa [Real.dist_eq] using hdist

/-- Away from the limiting bulk `[-2,2]`, `W_n` eventually has no eigenvalue on a fixed
compact real set. -/
lemma Wn_no_eigenvalue_on_compact_real (M : FactorModel Ω μ) (hM : M.Normalized)
    {K : Set ℝ} (hK : IsCompact K)
    (hKbulk : ∀ x ∈ K, x ∉ Set.Icc (-2 : ℝ) 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ x ∈ K,
      IsUnit (M.Wn n ω - (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  obtain ⟨d, hdpos, hgap⟩ := compact_real_gap hK hKbulk
  filter_upwards [M.norm_Wn_tendsto_two hM] with ω hnorm
  have hbound : ∀ᶠ n in atTop, ‖M.Wn n ω‖ ≤ 2 + d / 2 :=
    hnorm.eventually (Iic_mem_nhds (by linarith : (2 : ℝ) < 2 + d / 2))
  filter_upwards [hbound] with n hn x hx
  rw [isUnit_iff_ne_zero]
  intro hzero
  rw [det_sub_scalar_eq_prod (M.Wn n ω) (M.Wn_isHermitian n ω) (x : ℂ)] at hzero
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
  have hxeq : eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i = x := by
    have hc : ((eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i : ℝ) : ℂ) = (x : ℂ) := by
      exact sub_eq_zero.mp hi
    exact_mod_cast hc
  have hxabs : |eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i| ≤ 2 + d / 2 :=
    (abs_eigVal_le_norm (M.Wn n ω) (M.Wn_isHermitian n ω) i).trans hn
  have hsep : ∀ y : ℝ, -2 ≤ y → y ≤ 2 → d ≤ ‖(x : ℂ) - (y : ℂ)‖ := by
    intro y hy1 hy2
    have hle := hgap x hx y ⟨hy1, hy2⟩
    have hnorm : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    simpa [abs_sub_comm] using hle
  have hdist := half_le_norm_of_real_sub hdpos hsep hxabs
  rw [hxeq, sub_self, norm_zero] at hdist
  linarith

/-- Lemma A.10: if the limiting determinant does not vanish on a compact real set away from
`[-2,2]`, then `H_n(D)` eventually has no eigenvalue on that set. -/
lemma eigenvalue_exclusion_D (M : FactorModel Ω μ) (hM : M.Normalized)
    (D : SignalMatrix M.signal.r)
    {K : Set ℝ} (hK : IsCompact K)
    (hKbulk : ∀ x ∈ K, x ∉ Set.Icc (-2 : ℝ) 2)
    (hFD : ∀ x ∈ K, (1 + msc (x : ℂ) • D).det ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ x ∈ K,
      (M.HnD D n ω - (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
  let KC : Set ℂ := (fun x : ℝ => (x : ℂ)) '' K
  have hKC : IsCompact KC := hK.image_of_continuousOn Complex.continuous_ofReal.continuousOn
  have hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ)) K bulkIntervalᶜ := by
    intro x hx
    rintro ⟨y, hyI, hyz⟩
    have hxy : x = y := Complex.ofReal_injective hyz.symm
    exact hKbulk x hx (by simpa [hxy] using hyI)
  have hKCc : KC ⊆ bulkIntervalᶜ := by
    rintro z ⟨x, hx, rfl⟩
    exact hmaps hx
  have hmscK : ContinuousOn (fun x : ℝ => msc (x : ℂ)) K :=
    msc_continuousOn_compl.comp Complex.continuous_ofReal.continuousOn hmaps
  have hmatK : ContinuousOn
      (fun x : ℝ => (1 : SignalMatrix M.signal.r) + msc (x : ℂ) • D) K :=
    continuousOn_const.add (hmscK.smul continuousOn_const)
  have hdetcont : Continuous (fun A : SignalMatrix M.signal.r => A.det) := by fun_prop
  have hFcont : ContinuousOn (fun x : ℝ => (1 + msc (x : ℂ) • D).det) K :=
    hdetcont.comp_continuousOn hmatK
  have hnormcont : ContinuousOn (fun x : ℝ => ‖(1 + msc (x : ℂ) • D).det‖) K :=
    continuous_norm.comp_continuousOn hFcont
  obtain ⟨c, hcpos, hc⟩ := hK.exists_forall_le' hnormcont
    (fun x hx => norm_pos_iff.mpr (hFD x hx))
  have hconv := M.det_uniform_tendsto hM D hKC hKCc
  filter_upwards [hconv, M.Wn_no_eigenvalue_on_compact_real hM hK hKbulk] with ω hconvω hWunit
  have hsmall := hconvω (c / 2) (by positivity)
  obtain ⟨N, hN⟩ := hsmall
  filter_upwards [hWunit, eventually_ge_atTop N] with n hWn hn x hx
  have hzKC : (x : ℂ) ∈ KC := ⟨x, hx, rfl⟩
  have hclose : ‖(1 + D * M.Mn n ω (x : ℂ)).det -
      (1 + msc (x : ℂ) • D).det‖ ≤ c / 2 := hN n hn (x : ℂ) hzKC
  have hFn_ne : (1 + D * M.Mn n ω (x : ℂ)).det ≠ 0 := by
    intro hFnzero
    have hleC : ‖(1 + msc (x : ℂ) • D).det‖ ≤ c / 2 := by
      calc
        ‖(1 + msc (x : ℂ) • D).det‖ =
            ‖(1 + D * M.Mn n ω (x : ℂ)).det -
              (1 + msc (x : ℂ) • D).det‖ := by
          rw [hFnzero, zero_sub, norm_neg]
        _ ≤ c / 2 := hclose
    linarith [hc x hx]
  have hWdet : IsUnit (M.Wn n ω - (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
    hWn x hx
  rw [M.det_HnD_sub_eq D n ω (x : ℂ) hWdet]
  exact mul_ne_zero hWdet.ne_zero hFn_ne

end FactorModel

/-! ## Circle integrals and logarithmic derivatives -/

lemma circleIntegral_inv_sub_mem_ball {c a : ℂ} {R : ℝ}
    (ha : a ∈ Metric.ball c R) :
    (∮ z in C(c, R), (z - a)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (E := ℂ) (R := R) (c := c) (w := a) (f := fun _ => (1 : ℂ)) (s := ∅)
    Set.countable_empty (by simpa using ha) continuousOn_const
    (fun _ _ => differentiableAt_const (1 : ℂ))
  simpa using h

lemma circleIntegral_inv_sub_not_mem_closedBall {c a : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (ha : a ∉ Metric.closedBall c R) :
    (∮ z in C(c, R), (z - a)⁻¹) = 0 := by
  have hneq : ∀ z ∈ Metric.closedBall c R, z - a ≠ 0 := by
    intro z hz h
    exact ha (by simpa [sub_eq_zero.mp h] using hz)
  have hcont : ContinuousOn (fun z : ℂ => (z - a)⁻¹) (Metric.closedBall c R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hneq
  have hdiff : ∀ z ∈ Metric.ball c R \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun z : ℂ => (z - a)⁻¹) z := by
    intro z hz
    have hzcb : z ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hz.1
    exact (differentiableAt_id.sub_const a).inv (hneq z hzcb)
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR
    Set.countable_empty hcont hdiff

lemma logDeriv_sub (a z : ℂ) : logDeriv (fun w : ℂ => w - a) z = (z - a)⁻¹ := by
  simp [logDeriv_apply]

lemma logDeriv_const_sub (a z : ℂ) : logDeriv (fun w : ℂ => a - w) z = (z - a)⁻¹ := by
  have hd : deriv (fun w : ℂ => a - w) z = -1 := by
    simpa using ((hasDerivAt_id z).const_sub a).deriv
  rw [logDeriv_apply, hd]
  rw [show a - z = -(z - a) by ring]
  by_cases h : z = a
  · subst h; simp
  · field_simp [sub_ne_zero.mpr h]

lemma logDeriv_sub_pow (a : ℂ) (k : ℕ) (z : ℂ) :
    logDeriv (fun w : ℂ => (w - a) ^ k) z = (k : ℂ) * (z - a)⁻¹ := by
  have h := logDeriv_fun_pow (f := fun w : ℂ => w - a) (x := z)
    (differentiableAt_id.sub_const a) k
  simpa [logDeriv_sub] using h

lemma closedBall_ofReal_re_gt_two {c R : ℝ} (hc : 2 < c - R) {z : ℂ}
    (hz : z ∈ Metric.closedBall (c : ℂ) R) : 2 < z.re := by
  have hdist : dist z (c : ℂ) ≤ R := by simpa [Metric.mem_closedBall] using hz
  have hnorm : ‖z - (c : ℂ)‖ ≤ R := by simpa [dist_eq_norm] using hdist
  have hreabs : |z.re - c| ≤ ‖z - (c : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (z - (c : ℂ))
    simpa [Complex.sub_re] using h
  have hneg : -(z.re - c) ≤ |z.re - c| := neg_le_abs _
  linarith

lemma not_mem_bulkInterval_of_re_gt_two {z : ℂ} (hz : 2 < z.re) : z ∉ bulkInterval := by
  rintro ⟨y, hyI, hyz⟩
  have hy : y = z.re := by
    calc y = (y : ℂ).re := by simp
      _ = z.re := by rw [← hyz]
  linarith [hyI.2]

lemma closedBall_ofReal_subset_bulk_compl {c R : ℝ} (hc : 2 < c - R) :
    Metric.closedBall (c : ℂ) R ⊆ bulkIntervalᶜ := by
  intro z hz
  exact not_mem_bulkInterval_of_re_gt_two (closedBall_ofReal_re_gt_two hc hz)

/-- A holomorphic function that does not vanish on a slightly larger closed ball has zero
logarithmic-derivative integral around the inner circle. -/
lemma circleIntegral_logDeriv_eq_zero {c : ℂ} {R R' : ℝ} (hR : 0 ≤ R) (hRR : R < R')
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall c R'))
    (hne : ∀ z ∈ Metric.closedBall c R', f z ≠ 0) :
    (∮ z in C(c, R), logDeriv f z) = 0 := by
  have hsub : Metric.closedBall c R ⊆ Metric.ball c R' :=
    Metric.closedBall_subset_ball hRR
  have hR'pos : 0 < R' := by linarith
  have hf_ball : DifferentiableOn ℂ f (Metric.ball c R') :=
    hf.mono Metric.ball_subset_closedBall
  have hne_ball : ∀ z ∈ Metric.ball c R', f z ≠ 0 :=
    fun z hz => hne z (Metric.ball_subset_closedBall hz)
  have hd_ball : DifferentiableOn ℂ (deriv f) (Metric.ball c R') :=
    hf_ball.deriv Metric.isOpen_ball
  have hlog_ball : DifferentiableOn ℂ (logDeriv f) (Metric.ball c R') :=
    fun z hz => (hd_ball z hz).div (hf_ball z hz) (hne_ball z hz)
  have hcont : ContinuousOn (logDeriv f) (Metric.closedBall c R) :=
    hlog_ball.continuousOn.mono hsub
  have hdiff : ∀ z ∈ Metric.ball c R \ (∅ : Set ℂ), DifferentiableAt ℂ (logDeriv f) z := by
    intro z hz
    have hz' : z ∈ Metric.ball c R' := Metric.ball_subset_ball (by linarith : R ≤ R') hz.1
    exact hlog_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hz')
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR
    Set.countable_empty hcont hdiff

lemma circleIntegrable_logDeriv_of_diff_ne {c : ℂ} {R R' : ℝ} (hR : 0 ≤ R) (hRR : R < R')
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall c R'))
    (hne : ∀ z ∈ Metric.closedBall c R', f z ≠ 0) :
    CircleIntegrable (logDeriv f) c R := by
  have hsub : Metric.closedBall c R ⊆ Metric.ball c R' :=
    Metric.closedBall_subset_ball hRR
  have hR'pos : 0 < R' := by linarith
  have hf_ball : DifferentiableOn ℂ f (Metric.ball c R') :=
    hf.mono Metric.ball_subset_closedBall
  have hne_ball : ∀ z ∈ Metric.ball c R', f z ≠ 0 :=
    fun z hz => hne z (Metric.ball_subset_closedBall hz)
  have hd_ball : DifferentiableOn ℂ (deriv f) (Metric.ball c R') :=
    hf_ball.deriv Metric.isOpen_ball
  have hlog_ball : DifferentiableOn ℂ (logDeriv f) (Metric.ball c R') :=
    fun z hz => (hd_ball z hz).div (hf_ball z hz) (hne_ball z hz)
  have hsphere_sub : Metric.sphere c R ⊆ Metric.ball c R' :=
    Metric.sphere_subset_closedBall.trans hsub
  exact (hlog_ball.continuousOn.mono hsphere_sub).circleIntegrable hR

lemma continuousOn_logDeriv_of_open_neighborhood {K U : Set ℂ} (hKU : K ⊆ U)
    (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hne : ∀ z ∈ U, f z ≠ 0) :
    ContinuousOn (logDeriv f) K := by
  have hd : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hlog : DifferentiableOn ℂ (logDeriv f) U :=
    fun z hz => (hd z hz).div (hf z hz) (hne z hz)
  exact hlog.continuousOn.mono hKU

/-- If `g` is strictly closer to `f` than `f` is to zero on a circle, then the logarithmic
derivatives of `f` and `g` have the same circle integral. This is the analytic core of
Rouché's theorem, using the principal logarithm on the right half-plane. -/
lemma circleIntegral_logDeriv_eq_of_close {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    {f g : ℂ → ℂ}
    (hgap : ∀ z ∈ Metric.sphere c R, ‖g z - f z‖ < ‖f z‖)
    (hf_diff : ∀ z ∈ Metric.sphere c R, DifferentiableAt ℂ f z)
    (hg_diff : ∀ z ∈ Metric.sphere c R, DifferentiableAt ℂ g z)
    (hf_cont : ContinuousOn (logDeriv f) (Metric.sphere c R))
    (hg_cont : ContinuousOn (logDeriv g) (Metric.sphere c R)) :
    (∮ z in C(c, R), logDeriv g z) = (∮ z in C(c, R), logDeriv f z) := by
  have hf_ne : ∀ z ∈ Metric.sphere c R, f z ≠ 0 := by
    intro z hz hzero
    have h := hgap z hz
    have h' : ‖g z‖ < 0 := by simpa [hzero] using h
    linarith [norm_nonneg (g z)]
  have hg_ne : ∀ z ∈ Metric.sphere c R, g z ≠ 0 := by
    intro z hz hzero
    have h := hgap z hz
    rw [hzero, zero_sub, norm_neg] at h
    exact (lt_irrefl _ h)
  let q : ℂ → ℂ := fun z => g z / f z
  have hq_norm : ∀ z ∈ Metric.sphere c R, ‖q z - 1‖ < 1 := by
    intro z hz
    have hfne := hf_ne z hz
    have hqeq : q z - 1 = (g z - f z) / f z := by
      dsimp [q]
      field_simp [hfne]
    rw [hqeq, norm_div]
    rw [div_lt_one (norm_pos_iff.mpr hfne)]
    exact hgap z hz
  have hq_slit : ∀ z ∈ Metric.sphere c R, q z ∈ Complex.slitPlane := by
    intro z hz
    have hnorm := hq_norm z hz
    have hre_abs : |(q z - 1).re| ≤ ‖q z - 1‖ := Complex.abs_re_le_norm _
    have hre_lt : |(q z - 1).re| < 1 := lt_of_le_of_lt hre_abs hnorm
    have hre_neg : -1 < (q z - 1).re := (abs_lt.mp hre_lt).1
    have hre_pos : 0 < (q z).re := by
      have : (q z - 1).re = (q z).re - 1 := by simp
      linarith
    exact Or.inl hre_pos
  have hq_diff : ∀ z ∈ Metric.sphere c R, DifferentiableAt ℂ q z :=
    fun z hz => (hg_diff z hz).div (hf_diff z hz) (hf_ne z hz)
  have hderiv : ∀ z ∈ Metric.sphere c R,
      HasDerivWithinAt (fun w => Complex.log (q w)) (logDeriv q z) (Metric.sphere c R) z := by
    intro z hz
    have hd0 : HasDerivAt (fun w => Complex.log (q w)) (logDeriv q z) z := by
      have hcomp := (hasDerivAt_log (hq_slit z hz)).comp z (hq_diff z hz).hasDerivAt
      simpa [logDeriv_apply, div_eq_mul_inv, mul_comm] using hcomp
    exact hd0.hasDerivWithinAt
  have hint0 : (∮ z in C(c, R), logDeriv q z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR hderiv
  have hcongr : Set.EqOn (logDeriv q) (fun z => logDeriv g z - logDeriv f z)
      (Metric.sphere c R) := by
    intro z hz
    exact logDeriv_div z (hg_ne z hz) (hf_ne z hz) (hg_diff z hz) (hf_diff z hz)
  rw [circleIntegral.integral_congr hR hcongr] at hint0
  have hsub := circleIntegral.integral_sub
    (hg_cont.circleIntegrable hR) (hf_cont.circleIntegrable hR)
  rw [hsub] at hint0
  exact sub_eq_zero.mp hint0

/-! ### Polynomial root counting from the logarithmic-derivative integral -/

lemma sum_count_indicator_eq_countP {α : Type*} [DecidableEq α]
    (s : Multiset α) (P : α → Prop) [DecidablePred P] :
    (∑ a ∈ s.toFinset, if P a then (s.count a : ℂ) else 0) = (s.countP P : ℂ) := by
  classical
  have hto : (s.filter P).toFinset = s.toFinset.filter P := by
    ext a
    simp
  have h1 : (∑ a ∈ s.toFinset, if P a then s.count a else 0) =
      ∑ a ∈ s.toFinset.filter P, s.count a := by
    rw [Finset.sum_filter]
  have h2 : (∑ a ∈ s.toFinset.filter P, s.count a) =
      ∑ a ∈ (s.filter P).toFinset, (s.filter P).count a := by
    rw [hto]
    apply Finset.sum_congr rfl
    intro a ha
    have hP : P a := (Finset.mem_filter.mp ha).2
    simp [hP]
  have h3 : (∑ a ∈ (s.filter P).toFinset, (s.filter P).count a) =
      (s.filter P).card := Multiset.toFinset_sum_count_eq _
  have hnat := h1.trans (h2.trans h3)
  rw [Multiset.countP_eq_card_filter]
  exact_mod_cast hnat

lemma circleIntegral_poly_logDeriv (p : ℂ[X]) (hp : p ≠ 0) {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hno : ∀ z ∈ Metric.sphere c R, p.eval z ≠ 0) :
    (∮ z in C(c, R), logDeriv (fun w : ℂ => p.eval w) z) =
      (2 * (Real.pi : ℂ) * I) *
        (p.roots.countP (fun a => a ∈ Metric.ball c R) : ℂ) := by
  classical
  let P : ℂ → Prop := fun a => a ∈ Metric.ball c R
  have hroot_not_sphere : ∀ a ∈ p.roots, a ∉ Metric.sphere c R := by
    intro a ha hmem
    have hroot : p.eval a = 0 := (Polynomial.mem_roots hp).mp ha
    exact hno a hmem hroot
  have hEq : Set.EqOn (logDeriv (fun w : ℂ => p.eval w))
      (fun z => ∑ a ∈ p.roots.toFinset, (p.roots.count a : ℂ) * (z - a)⁻¹)
      (Metric.sphere c R) := by
    intro z hz
    have hz_ne : p.eval z ≠ 0 := hno z hz
    have hsplit := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hz_ne
    have hsplit' : p.derivative.eval z / p.eval z =
        (p.roots.map (fun a => (z - a)⁻¹)).sum := by
      simpa [one_div] using hsplit
    rw [logDeriv_apply, Polynomial.deriv, hsplit']
    rw [Finset.sum_multiset_map_count p.roots (fun a => (z - a)⁻¹)]
    apply Finset.sum_congr rfl
    intro a _
    simp [nsmul_eq_mul]
  have hcont_sum : ContinuousOn
      (fun z => ∑ a ∈ p.roots.toFinset, (p.roots.count a : ℂ) * (z - a)⁻¹)
      (Metric.sphere c R) := by
    apply continuousOn_finset_sum
    intro a ha
    have hmem : a ∈ p.roots := Multiset.mem_toFinset.mp ha
    have hnot : a ∉ Metric.sphere c R := hroot_not_sphere a hmem
    have hne : ∀ z ∈ Metric.sphere c R, z - a ≠ 0 := by
      intro z hz h
      exact hnot (sub_eq_zero.mp h ▸ hz)
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ hne)
  have hcongr := circleIntegral.integral_congr hR hEq
  rw [hcongr]
  have hterm_int : ∀ a ∈ p.roots.toFinset,
      CircleIntegrable (fun z : ℂ => (p.roots.count a : ℂ) * (z - a)⁻¹) c R := by
    intro a ha
    have hmem : a ∈ p.roots := Multiset.mem_toFinset.mp ha
    have hnot : a ∉ Metric.sphere c R := hroot_not_sphere a hmem
    have hne : ∀ z ∈ Metric.sphere c R, z - a ≠ 0 := by
      intro z hz h
      exact hnot (sub_eq_zero.mp h ▸ hz)
    exact (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).inv₀ hne)).circleIntegrable hR
  rw [circleIntegral.integral_fun_sum hterm_int]
  have hterm_eval : ∀ a ∈ p.roots.toFinset,
      (∮ z in C(c, R), (p.roots.count a : ℂ) * (z - a)⁻¹) =
        if P a then (p.roots.count a : ℂ) * (2 * (Real.pi : ℂ) * I) else 0 := by
    intro a ha
    rw [circleIntegral.integral_const_mul]
    by_cases hball : a ∈ Metric.ball c R
    · rw [if_pos hball, circleIntegral_inv_sub_mem_ball hball]
    · have hnotSphere : a ∉ Metric.sphere c R :=
        hroot_not_sphere a (Multiset.mem_toFinset.mp ha)
      have hnotClosed : a ∉ Metric.closedBall c R := by
        intro hcb
        have hle : dist a c ≤ R := Metric.mem_closedBall.mp hcb
        have hne : dist a c ≠ R := by
          intro heq
          exact hnotSphere (Metric.mem_sphere.mpr heq)
        have hlt : dist a c < R := lt_of_le_of_ne hle hne
        exact hball (Metric.mem_ball.mpr hlt)
      rw [if_neg hball, circleIntegral_inv_sub_not_mem_closedBall hR hnotClosed]
      ring
  calc
    (∑ a ∈ p.roots.toFinset,
        ∮ z in C(c, R), (p.roots.count a : ℂ) * (z - a)⁻¹)
        = ∑ a ∈ p.roots.toFinset,
            if P a then (p.roots.count a : ℂ) * (2 * (Real.pi : ℂ) * I) else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hterm_eval a ha
    _ = (∑ a ∈ p.roots.toFinset, if P a then (p.roots.count a : ℂ) else 0) *
            (2 * (Real.pi : ℂ) * I) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          by_cases hP : P a <;> simp [hP]
    _ = (p.roots.countP P : ℂ) * (2 * (Real.pi : ℂ) * I) := by
          rw [sum_count_indicator_eq_countP]
    _ = (2 * (Real.pi : ℂ) * I) *
        (p.roots.countP (fun a => a ∈ Metric.ball c R) : ℂ) := by ring

noncomputable def detPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ℂ[X] :=
  ∏ i : Fin n, (C (eigVal A hA i : ℂ) - X)

lemma roots_C_sub_X (a : ℂ) : (C a - X : ℂ[X]).roots = {a} := by
  have hCneg : (C (-1) : ℂ[X]) = -1 := by simp
  rw [show C a - X = C (-1) * (X - C a) by
    rw [hCneg, neg_one_mul]
    ring]
  rw [roots_C_mul _ (by norm_num : (-1 : ℂ) ≠ 0), roots_X_sub_C]

lemma detPoly_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    detPoly A hA ≠ 0 := by
  unfold detPoly
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by
    rw [show C (eigVal A hA i : ℂ) - X = -(X - C (eigVal A hA i : ℂ)) by ring]
    exact neg_ne_zero.mpr (X_sub_C_ne_zero (eigVal A hA i : ℂ))

lemma detPoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (z : ℂ) :
    (detPoly A hA).eval z = (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  rw [det_sub_scalar_eq_prod A hA z]
  simp [detPoly, Polynomial.eval_prod]

lemma detPoly_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    (detPoly A hA).roots = Finset.univ.val.map (fun i : Fin n => (eigVal A hA i : ℂ)) := by
  unfold detPoly
  rw [roots_prod]
  · simp_rw [roots_C_sub_X]
    exact Multiset.bind_singleton Finset.univ.val (fun i : Fin n => (eigVal A hA i : ℂ))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      rw [show C (eigVal A hA i : ℂ) - X = -(X - C (eigVal A hA i : ℂ)) by ring]
      exact neg_ne_zero.mpr (X_sub_C_ne_zero (eigVal A hA i : ℂ))

lemma det_sub_scalar_differentiableAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (z : ℂ) :
    DifferentiableAt ℂ
      (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) z := by
  have hfun : (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) =
      fun w : ℂ => (detPoly A hA).eval w := by
    funext w
    exact (detPoly_eval A hA w).symm
  rw [hfun]
  exact (detPoly A hA).differentiableAt

lemma circleIntegrable_logDeriv_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hno : ∀ z ∈ Metric.sphere c R,
      (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    CircleIntegrable
      (logDeriv (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det)) c R := by
  let U : Set ℂ := {z | (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0}
  have hUopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcont : ContinuousAt
        (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) z :=
      (det_sub_scalar_differentiableAt A hA z).continuousAt
    have hmem : {w : ℂ | (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0} ∈ 𝓝 z :=
      hcont.eventually ((isOpen_ne (x := (0 : ℂ))).mem_nhds hz)
    simpa [U] using hmem
  have hdiffU : DifferentiableOn ℂ
      (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) U :=
    fun z _ => (det_sub_scalar_differentiableAt A hA z).differentiableWithinAt
  have hcontlog : ContinuousOn
      (logDeriv (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det))
      (Metric.sphere c R) :=
    continuousOn_logDeriv_of_open_neighborhood hno hUopen hdiffU (fun z hz => hz)
  exact hcontlog.circleIntegrable hR

lemma countP_map_eq_card_filter {n : ℕ} (f : Fin n → ℂ) (P : ℂ → Prop) [DecidablePred P] :
    (Finset.univ.val.map f).countP P = (Finset.univ.filter fun i => P (f i)).card := by
  rw [Multiset.countP_map]
  simpa using (Finset.card_val (Finset.univ.filter fun i => P (f i)))

lemma circleIntegral_det_sub_scalar_logDeriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hno : ∀ z ∈ Metric.sphere c R,
      (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    (∮ z in C(c, R), logDeriv
      (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) z) =
      (2 * (Real.pi : ℂ) * I) *
        ((Finset.univ.filter fun i : Fin n =>
          (eigVal A hA i : ℂ) ∈ Metric.ball c R).card : ℂ) := by
  classical
  have hfun : (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) =
      fun w : ℂ => (detPoly A hA).eval w := by
    funext w
    exact (detPoly_eval A hA w).symm
  have hpoly_ne : ∀ z ∈ Metric.sphere c R, (detPoly A hA).eval z ≠ 0 := by
    intro z hz
    rw [detPoly_eval]
    exact hno z hz
  rw [hfun, circleIntegral_poly_logDeriv (detPoly A hA) (detPoly_ne_zero A hA) hR hpoly_ne]
  rw [detPoly_roots]
  rw [countP_map_eq_card_filter]

lemma circleIntegral_det_ratio_logDeriv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hnoA : ∀ z ∈ Metric.sphere c R,
      (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (hnoB : ∀ z ∈ Metric.sphere c R,
      (B - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    (∮ z in C(c, R), logDeriv
      (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det /
        (B - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) z) =
      (2 * (Real.pi : ℂ) * I) *
          ((Finset.univ.filter fun i : Fin n =>
            (eigVal A hA i : ℂ) ∈ Metric.ball c R).card : ℂ) -
        (2 * (Real.pi : ℂ) * I) *
          ((Finset.univ.filter fun i : Fin n =>
            (eigVal B hB i : ℂ) ∈ Metric.ball c R).card : ℂ) := by
  let num : ℂ → ℂ := fun w => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det
  let den : ℂ → ℂ := fun w => (B - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det
  have hEq : Set.EqOn (logDeriv (fun w : ℂ => num w / den w))
      (fun z => logDeriv num z - logDeriv den z) (Metric.sphere c R) := by
    intro z hz
    exact logDeriv_div z (hnoA z hz) (hnoB z hz)
      (det_sub_scalar_differentiableAt A hA z)
      (det_sub_scalar_differentiableAt B hB z)
  rw [circleIntegral.integral_congr hR hEq]
  rw [circleIntegral.integral_sub
    (circleIntegrable_logDeriv_det A hA hR hnoA)
    (circleIntegrable_logDeriv_det B hB hR hnoB)]
  rw [circleIntegral_det_sub_scalar_logDeriv A hA hR hnoA]
  rw [circleIntegral_det_sub_scalar_logDeriv B hB hR hnoB]

lemma continuousOn_logDeriv_det_ratio {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℂ} {R : ℝ}
    (hnoA : ∀ z ∈ Metric.sphere c R,
      (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (hnoB : ∀ z ∈ Metric.sphere c R,
      (B - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    ContinuousOn
      (logDeriv (fun w : ℂ =>
        (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det /
          (B - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det))
      (Metric.sphere c R) := by
  let fA : ℂ → ℂ := fun w => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det
  let fB : ℂ → ℂ := fun w => (B - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det
  let UA : Set ℂ := {z | fA z ≠ 0}
  let UB : Set ℂ := {z | fB z ≠ 0}
  have hUA : IsOpen UA := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcont : ContinuousAt fA z :=
      (det_sub_scalar_differentiableAt A hA z).continuousAt
    exact hcont.eventually ((isOpen_ne (x := (0 : ℂ))).mem_nhds hz)
  have hUB : IsOpen UB := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcont : ContinuousAt fB z :=
      (det_sub_scalar_differentiableAt B hB z).continuousAt
    exact hcont.eventually ((isOpen_ne (x := (0 : ℂ))).mem_nhds hz)
  have hAdiff : DifferentiableOn ℂ fA UA :=
    fun z _ => (det_sub_scalar_differentiableAt A hA z).differentiableWithinAt
  have hBdiff : DifferentiableOn ℂ fB UB :=
    fun z _ => (det_sub_scalar_differentiableAt B hB z).differentiableWithinAt
  have hAcont : ContinuousOn (logDeriv fA) (Metric.sphere c R) :=
    continuousOn_logDeriv_of_open_neighborhood
      (K := Metric.sphere c R) (U := UA) (fun z hz => hnoA z hz) hUA hAdiff
      (fun z hz => hz)
  have hBcont : ContinuousOn (logDeriv fB) (Metric.sphere c R) :=
    continuousOn_logDeriv_of_open_neighborhood
      (K := Metric.sphere c R) (U := UB) (fun z hz => hnoB z hz) hUB hBdiff
      (fun z hz => hz)
  have hsub : ContinuousOn (fun z => logDeriv fA z - logDeriv fB z)
      (Metric.sphere c R) := hAcont.sub hBcont
  refine hsub.congr ?_
  intro z hz
  exact logDeriv_div z (hnoA z hz) (hnoB z hz)
    (det_sub_scalar_differentiableAt A hA z)
    (det_sub_scalar_differentiableAt B hB z)

namespace FactorModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma limitingDet_differentiableAt (M : FactorModel Ω μ) {z : ℂ}
    (hzb : z ∉ bulkInterval) : DifferentiableAt ℂ M.limitingDet z := by
  unfold limitingDet
  have hm : DifferentiableAt ℂ msc z := msc_differentiableAt hzb
  apply DifferentiableAt.fun_finset_prod
  intro q _
  exact ((hm.const_mul (M.signal.θ q : ℂ)).const_add 1).mul
    ((hm.const_mul (M.signal.θ q : ℂ)).const_sub 1)

lemma spikeH_differentiableAt (M : FactorModel Ω μ) (j : Fin M.signal.r)
    (hθj : 1 < M.signal.θ j) {z : ℂ} (hzb : z ∉ bulkInterval) :
    DifferentiableAt ℂ (M.spikeH j) z := by
  unfold spikeH
  have hm : DifferentiableAt ℂ msc z := msc_differentiableAt hzb
  have hz0 : z ≠ 0 := outSemicircle_ne_zero hzb
  apply DifferentiableAt.fun_finset_prod
  intro q _
  by_cases hq : M.signal.θ q = M.signal.θ j
  · simp only [if_pos hq]
    have hden : msc z + z - (M.signal.θ j : ℂ)⁻¹ ≠ 0 :=
      one_add_msc_aux_ne_zero hθj hz0
    have hden_diff : DifferentiableAt ℂ
        (fun w : ℂ => msc w + w - (M.signal.θ j : ℂ)⁻¹) z :=
      (hm.add differentiableAt_id).sub_const _
    have hinv : DifferentiableAt ℂ
        (fun w : ℂ => (msc w + w - (M.signal.θ j : ℂ)⁻¹)⁻¹) z :=
      hden_diff.inv hden
    exact hinv.mul ((hm.const_mul (M.signal.θ j : ℂ)).const_sub 1)
  · simp only [if_neg hq]
    exact ((hm.const_mul (M.signal.θ q : ℂ)).const_add 1).mul
      ((hm.const_mul (M.signal.θ q : ℂ)).const_sub 1)

lemma spikeH_ne_zero (M : FactorModel Ω μ) (j : Fin M.signal.r)
    (hθj : 1 < M.signal.θ j) {c : ℂ} {R : ℝ} {z : ℂ}
    (hre : 2 < z.re) (hzb : z ∉ bulkInterval)
    (havoid : ∀ q : Fin M.signal.r, 1 < M.signal.θ q → M.signal.θ q ≠ M.signal.θ j →
      outlierLoc (M.signal.θ q) ∉ Metric.closedBall c R)
    (hzball : z ∈ Metric.closedBall c R) :
    M.spikeH j z ≠ 0 := by
  unfold spikeH
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  have hz0 : z ≠ 0 := outSemicircle_ne_zero hzb
  by_cases hq : M.signal.θ q = M.signal.θ j
  · simp only [if_pos hq]
    exact mul_ne_zero
      (inv_ne_zero (one_add_msc_aux_ne_zero hθj hz0))
      (one_sub_theta_msc_ne_zero_of_re_pos (M.signal.θ_pos j) (by linarith))
  · simp only [if_neg hq]
    have hminus : 1 - (M.signal.θ q : ℂ) * msc z ≠ 0 :=
      one_sub_theta_msc_ne_zero_of_re_pos (M.signal.θ_pos q) (by linarith)
    have hplus : 1 + (M.signal.θ q : ℂ) * msc z ≠ 0 := by
      by_cases hle : M.signal.θ q ≤ 1
      · exact one_add_theta_msc_ne_zero_of_le_one (M.signal.θ_pos q) hle hre hzb
      · push_neg at hle
        intro hzero
        have hzeq : z = outlierLoc (M.signal.θ q) :=
          (one_add_mul_msc_zero_iff hz0 hle).mp hzero
        exact havoid q hle hq (hzeq ▸ hzball)
    exact mul_ne_zero hplus hminus

lemma Wn_det_ne_zero_of_closedBall_high (M : FactorModel Ω μ) (hM : M.Normalized)
    {c R : ℝ} (hc : 2 < c - R) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (c : ℂ) R,
      (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
  let d : ℝ := (c - R - 2) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  filter_upwards [M.norm_Wn_tendsto_two hM] with ω hW
  have hbound : ∀ᶠ n in atTop, ‖M.Wn n ω‖ ≤ 2 + d :=
    hW.eventually (Iic_mem_nhds (by dsimp [d]; linarith))
  filter_upwards [hbound] with n hn z hz
  intro hzero
  rw [det_sub_scalar_eq_prod (M.Wn n ω) (M.Wn_isHermitian n ω) z] at hzero
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
  have hz_eq : (eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i : ℂ) = z :=
    sub_eq_zero.mp hi
  have hzre : 2 + d < z.re := by
    have hdist : dist z (c : ℂ) ≤ R := Metric.mem_closedBall.mp hz
    have hnorm : ‖z - (c : ℂ)‖ ≤ R := by simpa [dist_eq_norm] using hdist
    have hreabs : |z.re - c| ≤ ‖z - (c : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (z - (c : ℂ))
      simpa [Complex.sub_re] using h
    have hneg : -(z.re - c) ≤ |z.re - c| := neg_le_abs _
    dsimp [d]
    linarith
  have heig_le : eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i ≤ 2 + d :=
    (le_abs_self _).trans
      ((abs_eigVal_le_norm (M.Wn n ω) (M.Wn_isHermitian n ω) i).trans hn)
  have hre_eq : z.re = eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i := by
    rw [← hz_eq]
    simp
  linarith

lemma circleIntegral_limitingDet_logDeriv (M : FactorModel Ω μ) (j : Fin M.signal.r)
    (hθj : 1 < M.signal.θ j) {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hregion : ∀ z ∈ Metric.closedBall (outlierLoc (M.signal.θ j)) R', 2 < z.re)
    (havoid : ∀ q : Fin M.signal.r, 1 < M.signal.θ q → M.signal.θ q ≠ M.signal.θ j →
      outlierLoc (M.signal.θ q) ∉ Metric.closedBall (outlierLoc (M.signal.θ j)) R') :
    (∮ z in C(outlierLoc (M.signal.θ j), R),
        logDeriv (fun w : ℂ => M.limitingDet w) z) =
      (2 * (Real.pi : ℂ) * I) * (M.spikeMass j : ℂ) := by
  let ρ : ℂ := outlierLoc (M.signal.θ j)
  let k : ℕ := M.spikeMass j
  have hbulkR : ∀ z ∈ Metric.closedBall ρ R', z ∉ bulkInterval :=
    fun z hz => not_mem_bulkInterval_of_re_gt_two (hregion z hz)
  have hHdiff : DifferentiableOn ℂ (M.spikeH j) (Metric.closedBall ρ R') :=
    fun z hz => (M.spikeH_differentiableAt j hθj (hbulkR z hz)).differentiableWithinAt
  have hHne : ∀ z ∈ Metric.closedBall ρ R', M.spikeH j z ≠ 0 :=
    fun z hz => M.spikeH_ne_zero j hθj (hregion z hz) (hbulkR z hz) havoid hz
  have hHint : (∮ z in C(ρ, R), logDeriv (M.spikeH j) z) = 0 :=
    circleIntegral_logDeriv_eq_zero hR.le hRR' hHdiff hHne
  have hH_int : CircleIntegrable (logDeriv (M.spikeH j)) ρ R :=
    circleIntegrable_logDeriv_of_diff_ne hR.le hRR' hHdiff hHne
  have hP_int : CircleIntegrable (fun z : ℂ => (k : ℂ) * (z - ρ)⁻¹) ρ R := by
    have hne : ∀ z ∈ Metric.sphere ρ R, z - ρ ≠ 0 := by
      intro z hz h
      have hzρ : z = ρ := sub_eq_zero.mp h
      have hdist : dist z ρ = R := Metric.mem_sphere.mp hz
      rw [hzρ] at hdist
      simp at hdist
      linarith
    exact (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).inv₀ hne)).circleIntegrable hR.le
  have hsphere_sub : Metric.sphere ρ R ⊆ Metric.closedBall ρ R' := by
    intro z hz
    have hdist : dist z ρ = R := Metric.mem_sphere.mp hz
    exact Metric.mem_closedBall.mpr (by rw [hdist]; exact hRR'.le)
  have hEq : Set.EqOn (logDeriv (fun w : ℂ => M.limitingDet w))
      (fun z => logDeriv (fun w : ℂ => (w - ρ) ^ k) z +
        logDeriv (M.spikeH j) z) (Metric.sphere ρ R) := by
    intro z hz
    have hzR' := hsphere_sub hz
    have hbulk := hbulkR z hzR'
    have hzb0 : z ≠ 0 := outSemicircle_ne_zero hbulk
    have hzρ : z ≠ ρ := by
      intro hzr
      have hdist : dist z ρ = R := Metric.mem_sphere.mp hz
      rw [hzr] at hdist
      simp at hdist
      linarith
    have hP_ne : (z - ρ) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hzρ)
    have hH_ne : M.spikeH j z ≠ 0 := hHne z hzR'
    have hP_diff : DifferentiableAt ℂ (fun w : ℂ => (w - ρ) ^ k) z :=
      (differentiableAt_id.sub_const ρ).pow k
    have hH_diff : DifferentiableAt ℂ (M.spikeH j) z :=
      M.spikeH_differentiableAt j hθj hbulk
    have hev : (fun w : ℂ => M.limitingDet w) =ᶠ[𝓝 z]
        fun w => (w - ρ) ^ k * M.spikeH j w := by
      filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hzb0] with w hw
      exact M.limitingDet_factor_spikeH j hθj hw
    have hlogeq : logDeriv (fun w : ℂ => M.limitingDet w) z =
        logDeriv (fun w : ℂ => (w - ρ) ^ k * M.spikeH j w) z := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hlogeq]
    exact logDeriv_mul z hP_ne hH_ne hP_diff hH_diff
  rw [circleIntegral.integral_congr hR.le hEq]
  simp_rw [logDeriv_sub_pow]
  rw [circleIntegral.integral_add hP_int hH_int]
  have hP_eval : (∮ z in C(ρ, R), (k : ℂ) * (z - ρ)⁻¹) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    rw [circleIntegral.integral_const_mul]
    rw [circleIntegral_inv_sub_mem_ball (Metric.mem_ball_self hR)]
  rw [hP_eval, hHint]
  change (M.spikeMass j : ℂ) * (2 * (Real.pi : ℂ) * I) + 0 =
    (2 * (Real.pi : ℂ) * I) * (M.spikeMass j : ℂ)
  ring

/-- Finite-`n` Rouché count: if the disk around a supercritical outlier location contains no
other outlier location, then eventually it contains exactly `spikeMass j` eigenvalues of
`H_n`, counted with multiplicity. -/
lemma rouche_eigenvalue_count (M : FactorModel Ω μ) (hM : M.Normalized)
    (j : Fin M.signal.r) (hθj : 1 < M.signal.θ j)
    {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hregion : ∀ z ∈ Metric.closedBall (outlierLoc (M.signal.θ j)) R', 2 < z.re)
    (havoid : ∀ q : Fin M.signal.r, 1 < M.signal.θ q → M.signal.θ q ≠ M.signal.θ j →
      outlierLoc (M.signal.θ q) ∉ Metric.closedBall (outlierLoc (M.signal.θ j)) R') :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      (Finset.univ.filter fun i : Fin n =>
        (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈
          Metric.ball (outlierLoc (M.signal.θ j)) R).card =
        M.spikeMass j := by
  classical
  let c : ℂ := outlierLoc (M.signal.θ j)
  let ρ : ℝ := M.signal.θ j + (M.signal.θ j)⁻¹
  have hc_eq : c = (ρ : ℂ) := by
    simp [c, ρ, outlierLoc]
  let K : Set ℂ := Metric.sphere c R
  have hKcompact : IsCompact K := isCompact_sphere c R
  have hcR' : 2 < ρ - R' := by
    have hmem : ((ρ - R' : ℝ) : ℂ) ∈ Metric.closedBall c R' := by
      rw [hc_eq]
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      have hsub : ((ρ - R' : ℝ) : ℂ) - (ρ : ℂ) = -((R' : ℂ)) := by
        push_cast
        ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hre := hregion ((ρ - R' : ℝ) : ℂ) hmem
    simpa using hre
  have hKbulk : K ⊆ bulkIntervalᶜ := by
    intro z hz
    have hzR' : z ∈ Metric.closedBall c R' := by
      have hdist : dist z c = R := Metric.mem_sphere.mp hz
      exact Metric.mem_closedBall.mpr (by rw [hdist]; exact hRR'.le)
    exact not_mem_bulkInterval_of_re_gt_two (hregion z hzR')
  have hFneK : ∀ z ∈ K, M.limitingDet z ≠ 0 := by
    intro z hz
    have hzR' : z ∈ Metric.closedBall c R' := by
      have hdist : dist z c = R := Metric.mem_sphere.mp hz
      exact Metric.mem_closedBall.mpr (by rw [hdist]; exact hRR'.le)
    have hre : 2 < z.re := hregion z hzR'
    have hzb : z ∉ bulkInterval := not_mem_bulkInterval_of_re_gt_two hre
    rw [M.limitingDet_factor_spikeH j hθj (outSemicircle_ne_zero hzb)]
    apply mul_ne_zero
    · apply pow_ne_zero
      intro hsub
      have hzc : z = c := sub_eq_zero.mp hsub
      have hdist : dist z c = R := Metric.mem_sphere.mp hz
      rw [hzc, dist_self] at hdist
      linarith
    · exact M.spikeH_ne_zero j hθj hre hzb havoid hzR'
  have hFdiffK : ContinuousOn (fun z => M.limitingDet z) K := by
    intro z hz
    have hzR' : z ∈ Metric.closedBall c R' := by
      have hdist : dist z c = R := Metric.mem_sphere.mp hz
      exact Metric.mem_closedBall.mpr (by rw [hdist]; exact hRR'.le)
    exact (show DifferentiableAt ℂ (fun w : ℂ => M.limitingDet w) z from
      M.limitingDet_differentiableAt
        (not_mem_bulkInterval_of_re_gt_two (hregion z hzR'))).continuousAt.continuousWithinAt
  have hnormcontK : ContinuousOn (fun z => ‖M.limitingDet z‖) K :=
    continuous_norm.comp_continuousOn hFdiffK
  obtain ⟨m, hmpos, hmle⟩ := hKcompact.exists_forall_le' hnormcontK
    (fun z hz => norm_pos_iff.mpr (hFneK z hz))
  let U : Set ℂ := {z | 2 < z.re ∧ R / 2 < dist z c ∧ dist z c < R'}
  have hUopen : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const Complex.continuous_re
    · apply IsOpen.inter
      · exact isOpen_lt continuous_const (continuous_id.dist continuous_const)
      · exact isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hKU : K ⊆ U := by
    intro z hz
    have hzR' : z ∈ Metric.closedBall c R' := by
      have hdist : dist z c = R := Metric.mem_sphere.mp hz
      exact Metric.mem_closedBall.mpr (by rw [hdist]; exact hRR'.le)
    have hdist : dist z c = R := Metric.mem_sphere.mp hz
    refine ⟨hregion z hzR', ?_, ?_⟩
    · rw [hdist]
      linarith
    · rw [hdist]
      exact hRR'
  have hneU : ∀ z ∈ U, M.limitingDet z ≠ 0 := by
    intro z hz
    have hre : 2 < z.re := hz.1
    have hdist_gt : R / 2 < dist z c := hz.2.1
    have hdist_lt : dist z c < R' := hz.2.2
    have hzb : z ∉ bulkInterval := not_mem_bulkInterval_of_re_gt_two hre
    have hzcl : z ∈ Metric.closedBall c R' := Metric.mem_closedBall.mpr hdist_lt.le
    rw [M.limitingDet_factor_spikeH j hθj (outSemicircle_ne_zero hzb)]
    apply mul_ne_zero
    · apply pow_ne_zero
      intro hsub
      have hzc : z = c := sub_eq_zero.mp hsub
      rw [hzc, dist_self] at hdist_gt
      linarith
    · exact M.spikeH_ne_zero j hθj hre hzb havoid hzcl
  have hdiffU : DifferentiableOn ℂ (fun w => M.limitingDet w) U := by
    intro z hz
    exact (M.limitingDet_differentiableAt
      (not_mem_bulkInterval_of_re_gt_two hz.1)).differentiableWithinAt
  have hFlog_cont : ContinuousOn
      (logDeriv (fun w : ℂ => M.limitingDet w)) K :=
    continuousOn_logDeriv_of_open_neighborhood hKU hUopen hdiffU hneU
  have hconv := M.det_uniform_tendsto_theta hM hKcompact hKbulk
  have hW := M.Wn_det_ne_zero_of_closedBall_high hM (c := ρ) (R := R')
    (by simpa [ρ] using hcR')
  have hC : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact_mod_cast Real.pi_ne_zero
    · exact Complex.I_ne_zero
  filter_upwards [hconv, hW] with ω hconvω hWω
  have hsmall := hconvω (m / 2) (half_pos hmpos)
  obtain ⟨N, hN⟩ := hsmall
  filter_upwards [hWω, eventually_ge_atTop N] with n hWn hn
  have hWclosed : ∀ z ∈ Metric.closedBall c R',
      (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
    intro z hz
    rw [hc_eq] at hz
    exact hWn z hz
  have hnoWsphere : ∀ z ∈ Metric.sphere c R,
      (M.Wn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
    intro z hz
    have hzcb : z ∈ Metric.closedBall c R := Metric.sphere_subset_closedBall hz
    exact hWclosed z (Metric.closedBall_subset_closedBall hRR'.le hzcb)
  have hcardW0 : (Finset.univ.filter fun i : Fin n =>
      (eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i : ℂ) ∈ Metric.ball c R).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hmem
    have hball' : (eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i : ℂ) ∈ Metric.ball c R := hmem
    have hcb : (eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i : ℂ) ∈
        Metric.closedBall c R := by
      exact Metric.ball_subset_closedBall hball'
    have hdet := hWclosed _ (Metric.closedBall_subset_closedBall hRR'.le hcb)
    rw [det_sub_scalar_eq_prod (M.Wn n ω) (M.Wn_isHermitian n ω)] at hdet
    apply hdet
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact sub_eq_zero.mpr rfl
  have hclose_sphere : ∀ z ∈ Metric.sphere c R,
      ‖(1 + M.Theta * M.Mn n ω z).det - M.limitingDet z‖ ≤ m / 2 := by
    intro z hz
    rw [M.limitingDet_eq_det]
    exact hN n hn z hz
  have hnoHsphere : ∀ z ∈ Metric.sphere c R,
      (M.Hn n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
    intro z hz hzero
    have hdetW := hnoWsphere z hz
    have hrel := M.det_Hn_sub_eq n ω z (isUnit_iff_ne_zero.mpr hdetW)
    rw [hzero] at hrel
    have hFn0 : (1 + M.Theta * M.Mn n ω z).det = 0 := by
      rcases mul_eq_zero.mp hrel.symm with h | h
      · exact (hdetW h).elim
      · exact h
    have hcl := hclose_sphere z hz
    rw [hFn0, zero_sub, norm_neg] at hcl
    have hmin := hmle z hz
    linarith
  let g : ℂ → ℂ := fun w =>
    (M.Hn n ω - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det /
      (M.Wn n ω - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det
  have hgap : ∀ z ∈ Metric.sphere c R,
      ‖g z - M.limitingDet z‖ < ‖M.limitingDet z‖ := by
    intro z hz
    have hdetW := hnoWsphere z hz
    have hrel := M.det_Hn_sub_eq n ω z (isUnit_iff_ne_zero.mpr hdetW)
    have hgz : g z = (1 + M.Theta * M.Mn n ω z).det := by
      dsimp [g]
      rw [hrel]
      field_simp [hdetW]
    rw [hgz]
    have hcl := hclose_sphere z hz
    have hmin := hmle z hz
    linarith [norm_nonneg (M.limitingDet z)]
  have hFdiff : ∀ z ∈ Metric.sphere c R,
      DifferentiableAt ℂ (fun w : ℂ => M.limitingDet w) z := by
    intro z hz
    have hzR' : z ∈ Metric.closedBall c R' := by
      have hdist : dist z c = R := Metric.mem_sphere.mp hz
      exact Metric.mem_closedBall.mpr (by rw [hdist]; exact hRR'.le)
    exact M.limitingDet_differentiableAt
      (not_mem_bulkInterval_of_re_gt_two (hregion z hzR'))
  have hgdiff : ∀ z ∈ Metric.sphere c R, DifferentiableAt ℂ g z := by
    intro z hz
    exact (det_sub_scalar_differentiableAt (M.Hn n ω) (M.Hn_isHermitian n ω) z).div
      (det_sub_scalar_differentiableAt (M.Wn n ω) (M.Wn_isHermitian n ω) z)
      (hnoWsphere z hz)
  have hgcont : ContinuousOn (logDeriv g) (Metric.sphere c R) :=
    continuousOn_logDeriv_det_ratio (M.Hn n ω) (M.Wn n ω)
      (M.Hn_isHermitian n ω) (M.Wn_isHermitian n ω) hnoHsphere hnoWsphere
  have hrouche : (∮ z in C(c, R), logDeriv g z) =
      (∮ z in C(c, R), logDeriv (fun w : ℂ => M.limitingDet w) z) :=
    circleIntegral_logDeriv_eq_of_close hR.le hgap hFdiff hgdiff hFlog_cont hgcont
  have hratio := circleIntegral_det_ratio_logDeriv (M.Hn n ω) (M.Wn n ω)
    (M.Hn_isHermitian n ω) (M.Wn_isHermitian n ω) hR.le hnoHsphere hnoWsphere
  have hlim := circleIntegral_limitingDet_logDeriv M j hθj hR hRR' hregion havoid
  have heq1 :
      (2 * (Real.pi : ℂ) * I) *
          ((Finset.univ.filter fun i : Fin n =>
            (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈ Metric.ball c R).card : ℂ) -
        (2 * (Real.pi : ℂ) * I) *
          ((Finset.univ.filter fun i : Fin n =>
            (eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i : ℂ) ∈ Metric.ball c R).card : ℂ) =
      (2 * (Real.pi : ℂ) * I) * (M.spikeMass j : ℂ) := by
    calc
      (2 * (Real.pi : ℂ) * I) *
          ((Finset.univ.filter fun i : Fin n =>
            (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈ Metric.ball c R).card : ℂ) -
        (2 * (Real.pi : ℂ) * I) *
          ((Finset.univ.filter fun i : Fin n =>
            (eigVal (M.Wn n ω) (M.Wn_isHermitian n ω) i : ℂ) ∈ Metric.ball c R).card : ℂ)
          = (∮ z in C(c, R), logDeriv g z) := hratio.symm
      _ = (∮ z in C(c, R), logDeriv (fun w : ℂ => M.limitingDet w) z) := hrouche
      _ = (2 * (Real.pi : ℂ) * I) * (M.spikeMass j : ℂ) := hlim
  rw [hcardW0] at heq1
  have heq2 : (2 * (Real.pi : ℂ) * I) *
      ((Finset.univ.filter fun i : Fin n =>
        (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈ Metric.ball c R).card : ℂ) =
      (2 * (Real.pi : ℂ) * I) * (M.spikeMass j : ℂ) := by
    simpa using heq1
  have hcast : ((Finset.univ.filter fun i : Fin n =>
      (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈ Metric.ball c R).card : ℂ) =
      (M.spikeMass j : ℂ) := mul_left_cancel₀ hC heq2
  exact_mod_cast hcast

/-- A finite positive radius separating the supercritical outlier locations. -/
lemma exists_supercritical_separation_radius (M : FactorModel Ω μ)
    (hne : (Finset.univ.filter fun q : Fin M.signal.r => 1 < M.signal.θ q).Nonempty) :
    ∃ δ > 0,
      (∀ q : Fin M.signal.r, 1 < M.signal.θ q →
        2 + 4 * δ < (outlierLoc (M.signal.θ q)).re) ∧
      (∀ q p : Fin M.signal.r, 1 < M.signal.θ q → 1 < M.signal.θ p →
        M.signal.θ q ≠ M.signal.θ p →
        4 * δ < dist (outlierLoc (M.signal.θ q)) (outlierLoc (M.signal.θ p))) := by
  classical
  let S : Finset (Fin M.signal.r) :=
    Finset.univ.filter fun q : Fin M.signal.r => 1 < M.signal.θ q
  let V : Finset ℝ := S.image M.signal.θ
  have hVne : V.Nonempty := hne.image M.signal.θ
  let rho : ℝ → ℝ := fun v => v + v⁻¹
  let G : Finset ℝ := V.image fun v => rho v - 2
  have hGne : G.Nonempty := hVne.image _
  let gapPart : ℝ := G.min' hGne
  have hgapPart_pos : 0 < gapPart := by
    have hmem : gapPart ∈ G := Finset.min'_mem G hGne
    rcases Finset.mem_image.mp hmem with ⟨v, hv, hvEq⟩
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hq1 : 1 < M.signal.θ q := (Finset.mem_filter.mp hq).2
    have hgt := two_lt_outlierLoc_re hq1
    rw [outlierLoc_re] at hgt
    rw [← hvEq]
    have hrho : rho (M.signal.θ q) = M.signal.θ q + (M.signal.θ q)⁻¹ := rfl
    rw [hrho]
    linarith
  let P : Finset (ℝ × ℝ) := (V.product V).filter fun p => p.1 ≠ p.2
  let D : Finset ℝ := P.image fun p => |rho p.1 - rho p.2|
  let sep : ℝ := if hD : D.Nonempty then D.min' hD else 1
  have hsep_pos : 0 < sep := by
    by_cases hD : D.Nonempty
    · have hsep_eq : sep = D.min' hD := by
        dsimp [sep]
        exact dif_pos hD
      rw [hsep_eq]
      have hmem : D.min' hD ∈ D := Finset.min'_mem D hD
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hpEq⟩
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hprod := (Finset.mem_filter.mp hp).1
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨q, hq, hqEq⟩
      rcases Finset.mem_image.mp h2 with ⟨r, hr, hrEq⟩
      rw [← hpEq]
      have hpne' : M.signal.θ q ≠ M.signal.θ r := by
        rw [hqEq, hrEq]
        exact hpne
      have hq1 : 1 < M.signal.θ q := (Finset.mem_filter.mp hq).2
      have hr1 : 1 < M.signal.θ r := (Finset.mem_filter.mp hr).2
      rcases lt_or_gt_of_ne hpne' with hlt | hgt
      · have hmono := outlierLoc_re_strictMono hq1 hr1 hlt
        rw [outlierLoc_re, outlierLoc_re] at hmono
        apply abs_pos.mpr
        intro hsub
        have hrho1 : rho (M.signal.θ q) = M.signal.θ q + (M.signal.θ q)⁻¹ := rfl
        have hrho2 : rho (M.signal.θ r) = M.signal.θ r + (M.signal.θ r)⁻¹ := rfl
        rw [← hqEq, ← hrEq] at hsub
        rw [hrho1, hrho2] at hsub
        linarith
      · have hmono := outlierLoc_re_strictMono hr1 hq1 hgt
        rw [outlierLoc_re, outlierLoc_re] at hmono
        apply abs_pos.mpr
        intro hsub
        have hrho1 : rho (M.signal.θ q) = M.signal.θ q + (M.signal.θ q)⁻¹ := rfl
        have hrho2 : rho (M.signal.θ r) = M.signal.θ r + (M.signal.θ r)⁻¹ := rfl
        rw [← hqEq, ← hrEq] at hsub
        rw [hrho1, hrho2] at hsub
        linarith
    · have hsep_eq : sep = 1 := by
        dsimp [sep]
        exact dif_neg hD
      rw [hsep_eq]
      norm_num
  let δ : ℝ := min (gapPart / 8) (sep / 8)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by positivity)
  refine ⟨δ, hδpos, ?_, ?_⟩
  · intro q hq1
    have hqv : M.signal.θ q ∈ V := by
      dsimp [V]
      exact Finset.mem_image.mpr
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩, rfl⟩
    have hmem : rho (M.signal.θ q) - 2 ∈ G := by
      dsimp [G]
      exact Finset.mem_image.mpr ⟨_, hqv, rfl⟩
    have hle : gapPart ≤ rho (M.signal.θ q) - 2 :=
      (Finset.isLeast_min' G hGne).2 hmem
    have hδle : δ ≤ gapPart / 8 := min_le_left _ _
    have hgt : 2 + 4 * δ < rho (M.signal.θ q) := by
      have : 4 * δ ≤ gapPart / 2 := by linarith
      linarith
    rw [outlierLoc_re]
    dsimp [rho] at hgt
    exact hgt
  · intro q p hq1 hp1 hneq
    have hqv : M.signal.θ q ∈ V := by
      dsimp [V]
      exact Finset.mem_image.mpr
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩, rfl⟩
    have hpv : M.signal.θ p ∈ V := by
      dsimp [V]
      exact Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩, rfl⟩
    have hpair : (M.signal.θ q, M.signal.θ p) ∈ P := by
      dsimp [P]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqv, hpv⟩, hneq⟩
    have hDne : D.Nonempty := ⟨_, Finset.mem_image.mpr ⟨_, hpair, rfl⟩⟩
    have hmem : |rho (M.signal.θ q) - rho (M.signal.θ p)| ∈ D :=
      Finset.mem_image.mpr ⟨_, hpair, rfl⟩
    have hle : sep ≤ |rho (M.signal.θ q) - rho (M.signal.θ p)| := by
      dsimp [sep]
      rw [dif_pos hDne]
      exact (Finset.isLeast_min' D hDne).2 hmem
    have hδle : δ ≤ sep / 8 := min_le_right _ _
    have hdist_eq : dist (outlierLoc (M.signal.θ q)) (outlierLoc (M.signal.θ p)) =
        |rho (M.signal.θ q) - rho (M.signal.θ p)| := by
      have h1 : outlierLoc (M.signal.θ q) = (rho (M.signal.θ q) : ℂ) := by
        simp [outlierLoc, rho]
      have h2 : outlierLoc (M.signal.θ p) = (rho (M.signal.θ p) : ℂ) := by
        simp [outlierLoc, rho]
      rw [h1, h2, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hdist_eq]
    have : 4 * δ ≤ sep / 2 := by linarith
    linarith

lemma Theta_norm_le (M : FactorModel Ω μ) :
    ‖M.Theta‖ ≤ 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| := by
  have hrow : ∀ a : Fin M.signal.r ⊕ Fin M.signal.r,
      (∑ b : Fin M.signal.r ⊕ Fin M.signal.r, ‖M.Theta a b‖) =
        (match a with
          | Sum.inl j => |M.signal.θ j|
          | Sum.inr j => |M.signal.θ j|) := by
    intro a
    rcases a with j | j
    · rw [Fintype.sum_sum_type]
      have hinl : (∑ x : Fin M.signal.r, ‖M.Theta (Sum.inl j) (Sum.inl x)‖) =
          |M.signal.θ j| := by
        rw [Finset.sum_eq_single j]
        · simp [Theta, Matrix.diagonal_apply]
        · intro x _ hxj
          simp [Theta, Matrix.diagonal_apply, Ne.symm hxj]
        · simp
      have hinr : (∑ x : Fin M.signal.r, ‖M.Theta (Sum.inl j) (Sum.inr x)‖) = 0 := by
        simp [Theta, Matrix.diagonal_apply]
      rw [hinl, hinr, add_zero]
    · rw [Fintype.sum_sum_type]
      have hinl : (∑ x : Fin M.signal.r, ‖M.Theta (Sum.inr j) (Sum.inl x)‖) = 0 := by
        simp [Theta, Matrix.diagonal_apply]
      have hinr : (∑ x : Fin M.signal.r, ‖M.Theta (Sum.inr j) (Sum.inr x)‖) =
          |M.signal.θ j| := by
        rw [Finset.sum_eq_single j]
        · simp [Theta, Matrix.diagonal_apply]
        · intro x _ hxj
          simp [Theta, Matrix.diagonal_apply, Ne.symm hxj]
        · simp
      rw [hinl, hinr, zero_add]
  calc
    ‖M.Theta‖ ≤ ∑ a : Fin M.signal.r ⊕ Fin M.signal.r,
        ∑ b : Fin M.signal.r ⊕ Fin M.signal.r, ‖M.Theta a b‖ :=
      norm_le_sum_entries _
    _ = 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| := by
      simp_rw [hrow]
      rw [Fintype.sum_sum_type]
      simp [Finset.sum_add_distrib]
      ring

lemma iSn_norm_le (M : FactorModel Ω μ) (n : ℕ) (hn : 2 * M.signal.r ≤ n) :
    ‖M.iSn n‖ ≤ 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| := by
  rw [M.iSn_eq_Un_theta]
  calc
    ‖M.Un n * M.Theta * (M.Un n)ᴴ‖ ≤ ‖M.Un n * M.Theta‖ * ‖(M.Un n)ᴴ‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ (‖M.Un n‖ * ‖M.Theta‖) * ‖(M.Un n)ᴴ‖ := by
      exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖M.Theta‖) * 1 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (M.Un_norm_le_one n hn) (norm_nonneg _))
        (M.Un_conjTranspose_norm_le_one n hn) (norm_nonneg _) (by positivity)
    _ = ‖M.Theta‖ := by ring
    _ ≤ 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| := M.Theta_norm_le

lemma Hn_norm_le (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (hn : 2 * M.signal.r ≤ n) :
    ‖M.Hn n ω‖ ≤ ‖M.Wn n ω‖ + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| := by
  calc
    ‖M.Hn n ω‖ = ‖M.Wn n ω + M.iSn n‖ := rfl
    _ ≤ ‖M.Wn n ω‖ + ‖M.iSn n‖ := norm_add_le _ _
    _ ≤ ‖M.Wn n ω‖ + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| :=
      add_le_add_right (M.iSn_norm_le n hn) _

lemma Hn_eigVal_abs_le_of_norm (M : FactorModel Ω μ) (n : ℕ) (ω : Ω)
    {L : ℝ} (hL : ‖M.Wn n ω‖ + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| ≤ L)
    (hn : 2 * M.signal.r ≤ n) (i : Fin n) :
    |eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i| ≤ L := by
  exact (abs_eigVal_le_norm _ _ i).trans ((M.Hn_norm_le n ω hn).trans hL)

/-- Under the all-moments normalized regime, all supercritical outlier eigenvalues and the
first bulk eigenvalue satisfy the deterministic disk bounds, almost surely and eventually. -/
lemma outlier_and_upper_event (M : FactorModel Ω μ) (hM : M.Normalized)
    {δ L : ℝ} (hδ : 0 < δ)
    (habove : ∀ q : Fin M.signal.r, 1 < M.signal.θ q →
      2 + 4 * δ < rhoReal (M.signal.θ q))
    (hsep : ∀ q p : Fin M.signal.r, 1 < M.signal.θ q → 1 < M.signal.θ p →
      M.signal.θ q ≠ M.signal.θ p →
      4 * δ < dist (outlierLoc (M.signal.θ q)) (outlierLoc (M.signal.θ p)))
    (hLnorm : 2 + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| < L)
    (hLedge : 2 + 2 * δ ≤ L) :
    let m := (Finset.univ.filter fun q : Fin M.signal.r => 1 < M.signal.θ q).card
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      (∀ j : Fin M.signal.r, 1 < M.signal.θ j →
        |M.lam n ω (j.val + 1) - rhoReal (M.signal.θ j)| ≤ δ) ∧
      M.lam n ω (m + 1) ≤ 2 + 2 * δ := by
  classical
  let S : Finset (Fin M.signal.r) :=
    Finset.univ.filter fun q : Fin M.signal.r => 1 < M.signal.θ q
  let m : ℕ := S.card
  let V : Finset ℝ := S.image M.signal.θ
  have hVgt : ∀ v ∈ V, 1 < v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    exact (Finset.mem_filter.mp hq).2
  have hVmem : ∀ q : Fin M.signal.r, 1 < M.signal.θ q → M.signal.θ q ∈ V := by
    intro q hq
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have hsepV : ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      4 * δ < |rhoReal v - rhoReal w| := by
    intro v hv w hw hne
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩
    have hq1 : 1 < M.signal.θ q := (Finset.mem_filter.mp hq).2
    have hr1 : 1 < M.signal.θ r := (Finset.mem_filter.mp hr).2
    have hneq : M.signal.θ q ≠ M.signal.θ r := hne
    have h := hsep q r hq1 hr1 hneq
    rwa [dist_outlierLoc_eq] at h
  have hregion : ∀ q : Fin M.signal.r, 1 < M.signal.θ q →
      ∀ z ∈ Metric.closedBall (outlierLoc (M.signal.θ q)) (2 * δ), 2 < z.re := by
    intro q hq z hz
    have hab := habove q hq
    have hc : 2 < rhoReal (M.signal.θ q) - 2 * δ := by linarith
    have hz' : z ∈ Metric.closedBall (rhoReal (M.signal.θ q) : ℂ) (2 * δ) := by
      simpa [outlierLoc_eq_ofReal] using hz
    exact closedBall_ofReal_re_gt_two hc hz'
  have havoid : ∀ q : Fin M.signal.r, 1 < M.signal.θ q →
      ∀ p : Fin M.signal.r, 1 < M.signal.θ p → M.signal.θ p ≠ M.signal.θ q →
        outlierLoc (M.signal.θ p) ∉
          Metric.closedBall (outlierLoc (M.signal.θ q)) (2 * δ) := by
    intro q hq p hp hpq hmem
    have hsep' := hsep q p hq hp hpq.symm
    rw [dist_outlierLoc_eq] at hsep'
    have hdist : dist (outlierLoc (M.signal.θ p)) (outlierLoc (M.signal.θ q)) ≤ 2 * δ :=
      Metric.mem_closedBall.mp hmem
    rw [dist_comm, dist_outlierLoc_eq] at hdist
    linarith
  have hrouche_all : ∀ᵐ ω ∂μ, ∀ q : Fin M.signal.r, 1 < M.signal.θ q →
      ∀ᶠ n in atTop,
        (Finset.univ.filter fun i : Fin n =>
          (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈
            Metric.ball (outlierLoc (M.signal.θ q)) δ).card = M.spikeMass q := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 1 < M.signal.θ q
    · filter_upwards [M.rouche_eigenvalue_count hM q hq hδ (by linarith : δ < 2 * δ)
          (hregion q hq) (havoid q hq)] with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun _ h => (hq h).elim
  let Ureal : Set ℝ := ⋃ v : ℝ, ⋃ (_ : v ∈ V),
    Set.Ioo (rhoReal v - δ) (rhoReal v + δ)
  let K : Set ℝ := Set.Icc (2 + 2 * δ) L ∩ Urealᶜ
  have hUopen : IsOpen Ureal :=
    isOpen_iUnion fun v => isOpen_iUnion fun _ => isOpen_Ioo
  have hKcompact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_compl_iff.mpr hUopen)
  have hKbulk : ∀ x ∈ K, x ∉ Set.Icc (-2 : ℝ) 2 := by
    intro x hx hxb
    have hxlow : 2 + 2 * δ ≤ x := (Set.mem_Icc.mp hx.1).1
    linarith [hxb.2]
  have hFD : ∀ x ∈ K, (1 + msc (x : ℂ) • M.Theta).det ≠ 0 := by
    intro x hx hzero
    have hxlow : 2 + 2 * δ ≤ x := (Set.mem_Icc.mp hx.1).1
    have hx2 : 2 < x := by linarith
    have hxre : 2 < ((x : ℂ)).re := by simpa using hx2
    have hzb : (x : ℂ) ∉ bulkInterval := not_mem_bulkInterval_of_re_gt_two hxre
    rw [← M.limitingDet_eq_det] at hzero
    obtain ⟨q, hq1, hqeq⟩ :=
      (M.limitingDet_eq_zero_iff_of_re_gt_two hxre hzb).mp hzero
    have hxU : x ∈ Ureal := by
      refine Set.mem_iUnion₂.mpr ⟨M.signal.θ q, hVmem q hq1, ?_⟩
      have hxrho : x = rhoReal (M.signal.θ q) := by
        have hre := congrArg Complex.re hqeq
        simpa [outlierLoc_eq_ofReal] using hre
      rw [hxrho]
      constructor <;> linarith [hδ]
    exact hx.2 hxU
  have hexcl := M.eigenvalue_exclusion_D hM M.Theta hKcompact hKbulk hFD
  filter_upwards [hrouche_all, M.norm_Wn_tendsto_two hM, hexcl] with ω hroucheω hWω hexclω
  have hWbound : ∀ᶠ n in atTop,
      ‖M.Wn n ω‖ + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| ≤ L := by
    have hlt : 2 < L - 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| := by linarith
    have hWlt := hWω.eventually (Iio_mem_nhds hlt)
    filter_upwards [hWlt] with n hn
    linarith
  have hrouche_n : ∀ᶠ n in atTop, ∀ q : Fin M.signal.r, 1 < M.signal.θ q →
      (Finset.univ.filter fun i : Fin n =>
        (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈
          Metric.ball (outlierLoc (M.signal.θ q)) δ).card = M.spikeMass q := by
    rw [Filter.eventually_all]
    intro q
    by_cases hq : 1 < M.signal.θ q
    · filter_upwards [hroucheω q hq] with n hn
      exact fun _ => hn
    · exact Eventually.of_forall fun _ h => (hq h).elim
  have hnLarge : ∀ᶠ n in atTop, 2 * M.signal.r ≤ n ∧ m + 1 ≤ n := by
    filter_upwards [eventually_ge_atTop (max (2 * M.signal.r) (m + 1))] with n hn
    constructor <;> omega
  filter_upwards [hWbound, hrouche_n, hexclω, hnLarge] with n hWn hcountn hexcln hlarge
  have hn2r : 2 * M.signal.r ≤ n := hlarge.1
  have hnm : m + 1 ≤ n := hlarge.2
  have hleL : ∀ i : Fin n, eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i ≤ L := by
    intro i
    have habs := M.Hn_eigVal_abs_le_of_norm n ω hWn hn2r i
    exact (le_abs_self _).trans habs
  have hcountV : ∀ v ∈ V,
      (Finset.univ.filter fun i : Fin n =>
        (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈
          Metric.ball (outlierLoc v) δ).card =
        (Finset.univ.filter fun q : Fin M.signal.r => M.signal.θ q = v).card := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hq1 : 1 < M.signal.θ q := (Finset.mem_filter.mp hq).2
    have hc := hcountn q hq1
    unfold FactorModel.spikeMass at hc
    simpa using hc
  have hcover_eig : ∀ i : Fin n, 2 + 2 * δ ≤ eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i →
      eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i ≤ L →
      ∃ v ∈ V, |eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i - rhoReal v| < δ := by
    intro i hlow hhigh
    by_contra hnot
    have hyU : eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i ∉ Ureal := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨v, hvV, hvI⟩
      exact hnot ⟨v, hvV, abs_lt.mpr ⟨by linarith [hvI.1], by linarith [hvI.2]⟩⟩
    have hyK : eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i ∈ K :=
      ⟨Set.mem_Icc.mpr ⟨hlow, hhigh⟩, hyU⟩
    have hHnDTheta : M.HnD M.Theta n ω = M.Hn n ω := by
      simp [HnD, Hn, M.iSn_eq_Un_theta]
    have hdet := hexcln _ hyK
    rw [hHnDTheta] at hdet
    rw [det_sub_scalar_eq_prod (M.Hn n ω) (M.Hn_isHermitian n ω)] at hdet
    apply hdet
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact sub_eq_zero.mpr rfl
  have htheta_in_V_iff : ∀ q : Fin M.signal.r,
      M.signal.θ q ∈ V ↔ 1 < M.signal.θ q := by
    intro q
    constructor
    · intro hqV
      rcases Finset.mem_image.mp hqV with ⟨r, hr, hrEq⟩
      have hr1 : 1 < M.signal.θ r := (Finset.mem_filter.mp hr).2
      rw [← hrEq]
      exact hr1
    · exact hVmem q
  have hcardV_eq_m : (Finset.univ.filter fun q : Fin M.signal.r =>
      M.signal.θ q ∈ V).card = m := by
    dsimp [m, S]
    congr 1
    ext q
    simp [htheta_in_V_iff q]
  have hcardAbove_le_m :
      (Finset.univ.filter fun i : Fin n =>
        2 + 2 * δ < eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i).card ≤ m := by
    have hsub : (Finset.univ.filter fun i : Fin n =>
        2 + 2 * δ < eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i) ⊆
        (Finset.univ.filter fun i : Fin n =>
          ∃ v ∈ V, (eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i : ℂ) ∈
            Metric.ball (outlierLoc v) δ) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlow : 2 + 2 * δ ≤ eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i :=
        le_of_lt hi.2
      obtain ⟨v, hvV, hvclose⟩ := hcover_eig i hlow (hleL i)
      refine ⟨v, hvV, ?_⟩
      rw [ofReal_mem_ball_outlier_iff]
      exact hvclose
    have hcardle := Finset.card_le_card hsub
    have hcardUnion := card_eig_union_outlier_balls (M.Hn n ω) (M.Hn_isHermitian n ω)
      M.signal.θ hδ V hsepV hcountV V (Finset.Subset.refl V)
    rw [hcardUnion, hcardV_eq_m] at hcardle
    exact hcardle
  have hupper : M.lam n ω (m + 1) ≤ 2 + 2 * δ := by
    have hltn : m < n := by omega
    have heig := eigVal_le_of_card_gt_le (M.Hn n ω) (M.Hn_isHermitian n ω)
      (2 + 2 * δ) rfl hcardAbove_le_m hltn
    have hlam : M.lam n ω (m + 1) =
        eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) ⟨m, hltn⟩ := by
      simp [FactorModel.lam, orderedEig_eq_eigVal, hltn]
    rw [hlam]
    exact heig
  constructor
  · intro j hj
    have hjlt : j.val < n := by have := j.isLt; omega
    have h2low : 2 + 4 * δ < rhoReal (M.signal.θ j) := habove j hj
    have hfilterHigh := filter_eig_gt_eq_union_outlier_balls (M.Hn n ω)
      (M.Hn_isHermitian n ω) M.signal.θ j hj hδ V (hVmem j hj) hVgt hsepV hleL
      hcover_eig h2low
    have hfilterLow := filter_eig_gt_low_eq_union_outlier_balls (M.Hn n ω)
      (M.Hn_isHermitian n ω) M.signal.θ j hj hδ V (hVmem j hj) hVgt hsepV hleL
      hcover_eig h2low
    let Tgt : Finset ℝ := V.filter fun v => M.signal.θ j < v
    let Tge : Finset ℝ := V.filter fun v => M.signal.θ j ≤ v
    have hTgtSub : Tgt ⊆ V := Finset.filter_subset _ _
    have hTgeSub : Tge ⊆ V := Finset.filter_subset _ _
    have hcardHighEq :
        (Finset.univ.filter fun i : Fin n =>
          rhoReal (M.signal.θ j) + δ <
            eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i).card =
        (Finset.univ.filter fun q : Fin M.signal.r => M.signal.θ j < M.signal.θ q).card := by
      rw [hfilterHigh]
      rw [card_eig_union_outlier_balls (M.Hn n ω) (M.Hn_isHermitian n ω)
        M.signal.θ hδ V hsepV hcountV Tgt hTgtSub]
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tgt]
      constructor
      · intro hq
        exact hq.2
      · intro hq
        exact ⟨(htheta_in_V_iff q).mpr (lt_trans hj hq), hq⟩
    have hHighLe : (Finset.univ.filter fun i : Fin n =>
        rhoReal (M.signal.θ j) + δ <
          eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i).card ≤ j.val := by
      rw [hcardHighEq]
      exact card_filter_gt_theta_le M.signal.θ_antitone j
    have hhigh := eigVal_le_of_card_gt_le (M.Hn n ω) (M.Hn_isHermitian n ω)
      (rhoReal (M.signal.θ j) + δ) rfl hHighLe hjlt
    have hcardLowEq :
        (Finset.univ.filter fun i : Fin n =>
          rhoReal (M.signal.θ j) - δ <
            eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i).card =
        (Finset.univ.filter fun q : Fin M.signal.r => M.signal.θ j ≤ M.signal.θ q).card := by
      rw [hfilterLow]
      rw [card_eig_union_outlier_balls (M.Hn n ω) (M.Hn_isHermitian n ω)
        M.signal.θ hδ V hsepV hcountV Tge hTgeSub]
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tge]
      constructor
      · intro hq
        exact hq.2
      · intro hq
        exact ⟨(htheta_in_V_iff q).mpr (lt_of_lt_of_le hj hq), hq⟩
    have hLowGt : j.val < (Finset.univ.filter fun i : Fin n =>
        rhoReal (M.signal.θ j) - δ <
          eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i).card := by
      rw [hcardLowEq]
      exact lt_card_filter_ge_theta_le M.signal.θ_antitone j
    have hlow := eigVal_gt_of_card_gt (M.Hn n ω) (M.Hn_isHermitian n ω)
      (rhoReal (M.signal.θ j) - δ) rfl hLowGt hjlt
    have hlam : M.lam n ω (j.val + 1) =
        eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) ⟨j.val, hjlt⟩ := by
      simp [FactorModel.lam, orderedEig_eq_eigVal, hjlt]
    rw [hlam, abs_le]
    constructor <;> linarith
  · exact hupper

lemma normalized_outliers_and_edge (M : FactorModel Ω μ) (hM : M.Normalized) :
    let m := (Finset.univ.filter fun q : Fin M.signal.r => 1 < M.signal.θ q).card
    ∀ᵐ ω ∂μ,
      (∀ j : Fin M.signal.r, 1 < M.signal.θ j →
        Tendsto (fun n => M.lam n ω (j.val + 1)) atTop
          (𝓝 (rhoReal (M.signal.θ j)))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n => M.lam n ω (m + k)) atTop (𝓝 2)) := by
  classical
  let S : Finset (Fin M.signal.r) :=
    Finset.univ.filter fun q : Fin M.signal.r => 1 < M.signal.θ q
  let m : ℕ := S.card
  have hsep0 : ∃ d > 0,
      (∀ q : Fin M.signal.r, 1 < M.signal.θ q →
        2 + 4 * d < rhoReal (M.signal.θ q)) ∧
      (∀ q p : Fin M.signal.r, 1 < M.signal.θ q → 1 < M.signal.θ p →
        M.signal.θ q ≠ M.signal.θ p →
        4 * d < dist (outlierLoc (M.signal.θ q)) (outlierLoc (M.signal.θ p))) := by
    by_cases hne : S.Nonempty
    · obtain ⟨d, hdpos, habove, hsep⟩ := M.exists_supercritical_separation_radius hne
      refine ⟨d, hdpos, ?_, ?_⟩
      · intro q hq
        simpa [outlierLoc_re] using habove q hq
      · exact hsep
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · intro q hq
        exact (hne ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩).elim
      · intro q p hq hp hneq
        exact (hne ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩).elim
  obtain ⟨d0, hd0pos, hd0above, hd0sep⟩ := hsep0
  let Δ : ℕ → ℝ := fun t => d0 / ((t : ℝ) + 1)
  have hΔpos : ∀ t : ℕ, 0 < Δ t := by
    intro t
    dsimp [Δ]
    positivity
  have hΔle : ∀ t : ℕ, Δ t ≤ d0 := by
    intro t
    dsimp [Δ]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hMain : ∀ᵐ ω ∂μ, ∀ t : ℕ, ∀ᶠ n in atTop,
      (∀ j : Fin M.signal.r, 1 < M.signal.θ j →
        |M.lam n ω (j.val + 1) - rhoReal (M.signal.θ j)| ≤ Δ t) ∧
      M.lam n ω (m + 1) ≤ 2 + 2 * Δ t := by
    rw [ae_all_iff]
    intro t
    have hδ : 0 < Δ t := hΔpos t
    have habove : ∀ q : Fin M.signal.r, 1 < M.signal.θ q →
        2 + 4 * Δ t < rhoReal (M.signal.θ q) := by
      intro q hq
      have hle := hΔle t
      have h0 := hd0above q hq
      linarith
    have hsep : ∀ q p : Fin M.signal.r, 1 < M.signal.θ q → 1 < M.signal.θ p →
        M.signal.θ q ≠ M.signal.θ p →
        4 * Δ t < dist (outlierLoc (M.signal.θ q)) (outlierLoc (M.signal.θ p)) := by
      intro q p hq hp hqp
      have hle := hΔle t
      have h0 := hd0sep q p hq hp hqp
      linarith
    let L : ℝ := max (2 + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| + 1)
      (2 + 2 * Δ t + 1)
    have hLnorm : 2 + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| < L := by
      dsimp [L]
      have := le_max_left (2 + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| + 1)
        (2 + 2 * Δ t + 1)
      linarith
    have hLedge : 2 + 2 * Δ t ≤ L := by
      dsimp [L]
      have := le_max_right (2 + 2 * ∑ j : Fin M.signal.r, |M.signal.θ j| + 1)
        (2 + 2 * Δ t + 1)
      linarith
    exact M.outlier_and_upper_event hM hδ habove hsep hLnorm hLedge
  filter_upwards [hMain, M.esdCdf_Hn_tendsto hM] with ω hMainω hESDω
  constructor
  · intro j hj
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, ht⟩ := exists_nat_gt (d0 / ε)
    have hΔt : Δ t < ε := by
      dsimp [Δ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
      have hlt := (div_lt_iff₀ hε).mp ht
      nlinarith
    filter_upwards [hMainω t] with n hn
    rw [Real.dist_eq]
    have hb := hn.1 j hj
    linarith
  · intro k hk
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, ht⟩ := exists_nat_gt (d0 / (ε / 2))
    have hΔt : Δ t < ε / 2 := by
      dsimp [Δ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
      have hhalf : 0 < ε / 2 := by linarith
      have hlt := (div_lt_iff₀ hhalf).mp ht
      nlinarith
    let x : ℝ := 2 - ε / 2
    have hxlt : x < 2 := by dsimp [x]; linarith
    have hsc : semicircleCdf x < 1 := semicircleCdf_lt_one_of_lt_two hxlt
    let η : ℝ := (1 - semicircleCdf x) / 2
    have hηpos : 0 < η := by
      dsimp [η]
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (((m + k : ℕ) : ℝ) / η)
    have hEsdEv : ∀ᶠ n in atTop,
        η < 1 - esdCdf (M.Hn n ω) (M.Hn_isHermitian n ω) x := by
      have hdist := (Metric.tendsto_nhds.mp (hESDω x)) η hηpos
      filter_upwards [hdist] with n hn
      rw [Real.dist_eq] at hn
      have hupper : esdCdf (M.Hn n ω) (M.Hn_isHermitian n ω) x -
          semicircleCdf x < η := (abs_lt.mp hn).2
      dsimp [η] at hupper ⊢
      linarith
    let Nbig : ℕ := max N (m + k)
    filter_upwards [hMainω t, hEsdEv, eventually_ge_atTop Nbig] with n hout hEsd hnN
    have hnge : m + k ≤ n := (le_max_right N (m + k)).trans hnN
    have hNle : N ≤ n := (le_max_left N (m + k)).trans hnN
    have hnposNat : 0 < n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnposNat
    let Cle : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i ≤ x
    let Cgt : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      x < eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i
    have hpartNat : Cle.card + Cgt.card = n := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n =>
          eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i ≤ x)
      have hnot : (Finset.univ.filter fun i : Fin n =>
          ¬ eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) i ≤ x) = Cgt := by
        ext i
        simp [Cgt]
      rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
      exact hpart
    have hOne : 1 - esdCdf (M.Hn n ω) (M.Hn_isHermitian n ω) x =
        (Cgt.card : ℝ) / (n : ℝ) := by
      have hpartR : (Cle.card : ℝ) + (Cgt.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hpartNat
      dsimp [esdCdf, Cle]
      field_simp [hnpos.ne']
      linarith
    have hCgt_real : η * (n : ℝ) < (Cgt.card : ℝ) := by
      have h1 : η < (Cgt.card : ℝ) / (n : ℝ) := by rwa [hOne] at hEsd
      exact (lt_div_iff₀ hnpos).mp h1
    have hηn : ((m + k : ℕ) : ℝ) < η * (n : ℝ) := by
      have hNlt : ((m + k : ℕ) : ℝ) / η < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast hNle)
      have := (div_lt_iff₀ hηpos).mp hNlt
      simpa [mul_comm] using this
    have hCgt_gt : m + k - 1 < Cgt.card := by
      have hreal : ((m + k - 1 : ℕ) : ℝ) < (Cgt.card : ℝ) := by
        have hsub : ((m + k - 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m + k)]
          simp
        rw [hsub]
        linarith
      exact_mod_cast hreal
    have hidx : m + k - 1 < n := by omega
    have hgtEig := eigVal_gt_of_card_gt (M.Hn n ω) (M.Hn_isHermitian n ω)
      x (C := Cgt.card) rfl hCgt_gt hidx
    have hlamEq : M.lam n ω (m + k) =
        eigVal (M.Hn n ω) (M.Hn_isHermitian n ω) ⟨m + k - 1, hidx⟩ := by
      simp [FactorModel.lam, orderedEig_eq_eigVal, hidx]
    have hmono : M.lam n ω (m + k) ≤ M.lam n ω (m + 1) := by
      have hidx1 : (m + 1) - 1 < n := by omega
      have hidxk : (m + k) - 1 < n := by omega
      simp only [FactorModel.lam]
      rw [orderedEig_eq_eigVal _ _ hidxk, orderedEig_eq_eigVal _ _ hidx1]
      apply eigVal_antitone
      exact Fin.le_def.mpr (by simp only [Fin.val_mk]; omega)
    have hUpper : M.lam n ω (m + k) < 2 + ε := by
      have := hmono.trans hout.2
      linarith
    have hLower : 2 - ε / 2 < M.lam n ω (m + k) := by
      rw [hlamEq]
      exact hgtEig
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ## Truncation of the noise array (Lemma A.11) -/

lemma abs_le_one_add_pow_four (r : ℝ) : |r| ≤ 1 + |r| ^ 4 := by
  have hr : 0 ≤ |r| := abs_nonneg r
  by_cases h : |r| ≤ 1
  · have h4 : 0 ≤ |r| ^ 4 := pow_nonneg hr 4
    linarith
  · have h1 : 1 ≤ |r| := le_of_not_ge h
    have hpow : |r| ^ 1 ≤ |r| ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 : 0 ≤ |r| ^ 4 := pow_nonneg hr 4
    simpa using hpow.trans (by linarith : |r| ^ 4 ≤ 1 + |r| ^ 4)

lemma sq_abs_le_one_add_pow_four (r : ℝ) : |r| ^ 2 ≤ 1 + |r| ^ 4 := by
  have hr : 0 ≤ |r| := abs_nonneg r
  by_cases h : |r| ≤ 1
  · have h2 : |r| ^ 2 ≤ 1 := by nlinarith [sq_nonneg (|r|)]
    have h4 : 0 ≤ |r| ^ 4 := pow_nonneg hr 4
    linarith
  · have h1 : 1 ≤ |r| := le_of_not_ge h
    have hpow : |r| ^ 2 ≤ |r| ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 : 0 ≤ |r| ^ 4 := pow_nonneg hr 4
    linarith

lemma poly_bound_abs_le (r : ℝ) : (3 * |r| + 2) ^ 2 ≤ 25 * (1 + |r| ^ 4) := by
  have hr : 0 ≤ |r| := abs_nonneg r
  by_cases h : |r| ≤ 1
  · have h4 : 0 ≤ |r| ^ 4 := pow_nonneg hr 4
    have hsum : 3 * |r| + 2 ≤ 5 := by linarith
    have hsum0 : 0 ≤ 3 * |r| + 2 := by linarith
    have hsq : (3 * |r| + 2) ^ 2 ≤ 25 := by nlinarith
    nlinarith
  · have h1 : 1 ≤ |r| := le_of_not_ge h
    have hsum : 3 * |r| + 2 ≤ 5 * |r| := by linarith
    have hsum0 : 0 ≤ 3 * |r| + 2 := by linarith
    have hsq : (3 * |r| + 2) ^ 2 ≤ (5 * |r|) ^ 2 :=
      pow_le_pow_left₀ hsum0 hsum 2
    have hpow : |r| ^ 2 ≤ |r| ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 : 0 ≤ |r| ^ 4 := pow_nonneg hr 4
    have h25 : (5 * |r|) ^ 2 ≤ 25 * |r| ^ 4 := by nlinarith
    nlinarith

lemma add_pow_four_bound (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  have h3 : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
    pow_le_pow_left₀ h2 h1 2
  have h6 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  nlinarith [sq_nonneg a, sq_nonneg b]

lemma abs_pow4_eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [← abs_pow]
  exact abs_of_nonneg (by positivity)

/-- Truncate a real number to `[-n,n]`, where `n` is a natural cutoff. -/
noncomputable def truncateValue (n : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ (n : ℝ) then x else 0

lemma measurable_truncateValue (n : ℕ) : Measurable (truncateValue n) := by
  have hs : MeasurableSet {x : ℝ | |x| ≤ (n : ℝ)} :=
    measurableSet_le continuous_abs.measurable measurable_const
  unfold truncateValue
  exact Measurable.ite hs measurable_id measurable_const

lemma truncateValue_abs_le_n (n : ℕ) (x : ℝ) : |truncateValue n x| ≤ (n : ℝ) := by
  unfold truncateValue
  split_ifs with h
  · exact h
  · simp

lemma truncateValue_abs_le_abs (n : ℕ) (x : ℝ) : |truncateValue n x| ≤ |x| := by
  unfold truncateValue
  split_ifs with h
  · exact le_rfl
  · simp

lemma tendsto_truncateValue (x : ℝ) :
    Tendsto (fun n : ℕ => truncateValue n x) atTop (𝓝 x) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, |x| ≤ (n : ℝ) :=
    hnat.eventually (eventually_ge_atTop |x|)
  have heq : (fun _ : ℕ => x) =ᶠ[atTop] fun n : ℕ => truncateValue n x := by
    filter_upwards [hev] with n hn
    simp [truncateValue, hn]
  exact Filter.Tendsto.congr' heq tendsto_const_nhds

noncomputable def truncMean (M : FactorModel Ω μ) (n : ℕ) : ℝ :=
  ∫ ω, truncateValue n (M.noise.ε refUpperPair ω) ∂μ

noncomputable def truncSecond (M : FactorModel Ω μ) (n : ℕ) : ℝ :=
  ∫ ω, (truncateValue n (M.noise.ε refUpperPair ω)) ^ 2 ∂μ

noncomputable def truncVar (M : FactorModel Ω μ) (n : ℕ) : ℝ :=
  ∫ ω, (truncateValue n (M.noise.ε refUpperPair ω) - M.truncMean n) ^ 2 ∂μ

noncomputable def truncStd (M : FactorModel Ω μ) (n : ℕ) : ℝ :=
  Real.sqrt (M.truncVar n)

noncomputable def truncEps (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) (ω : Ω) : ℝ :=
  (truncateValue n (M.noise.ε p ω) - M.truncMean n) / M.truncStd n

noncomputable def truncTau (M : FactorModel Ω μ) (n : ℕ) : ℝ :=
  Real.sqrt (∫ ω, (M.noise.ε refUpperPair ω - M.truncEps n refUpperPair ω) ^ 2 ∂μ)

lemma integrable_abs_pow_four (M : FactorModel Ω μ) (p : UpperPair) :
    Integrable (fun ω => |M.noise.ε p ω| ^ 4) μ := by
  simpa [abs_pow4_eq] using M.noise.fourth_integrable p

lemma integrable_one_add_abs_fourth (M : FactorModel Ω μ) (p : UpperPair) :
    Integrable (fun ω => 1 + |M.noise.ε p ω| ^ 4) μ := by
  simpa using (integrable_const (1 : ℝ)).add (M.integrable_abs_pow_four p)

lemma integrable_truncateValue_comp (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) :
    Integrable (fun ω => truncateValue n (M.noise.ε p ω)) μ := by
  have hmeas : Measurable (fun ω => truncateValue n (M.noise.ε p ω)) :=
    (measurable_truncateValue n).comp (M.noise.measurable_ε p)
  exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact truncateValue_abs_le_n n (M.noise.ε p ω))

lemma integrable_truncateValue_sq_comp (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) :
    Integrable (fun ω => (truncateValue n (M.noise.ε p ω)) ^ 2) μ := by
  have hmeas : Measurable (fun ω => (truncateValue n (M.noise.ε p ω)) ^ 2) :=
    ((measurable_truncateValue n).comp (M.noise.measurable_ε p)).pow measurable_const
  exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable ((n : ℝ) ^ 2)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (truncateValue_abs_le_n n _) 2)

lemma integrable_eps (M : FactorModel Ω μ) (p : UpperPair) :
    Integrable (M.noise.ε p) μ := by
  apply MeasureTheory.Integrable.mono' (M.integrable_one_add_abs_fourth p)
    (M.noise.measurable_ε p).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_le_one_add_pow_four (M.noise.ε p ω)

lemma integrable_eps_sq (M : FactorModel Ω μ) (p : UpperPair) :
    Integrable (fun ω => (M.noise.ε p ω) ^ 2) μ := by
  have hmeas : Measurable (fun ω => (M.noise.ε p ω) ^ 2) :=
    (M.noise.measurable_ε p).pow measurable_const
  apply MeasureTheory.Integrable.mono' (M.integrable_one_add_abs_fourth p)
    hmeas.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact sq_abs_le_one_add_pow_four (M.noise.ε p ω)

lemma truncVar_eq_second_sub_mean_sq (M : FactorModel Ω μ) (n : ℕ) :
    M.truncVar n = M.truncSecond n - (M.truncMean n) ^ 2 := by
  let f : Ω → ℝ := fun ω => truncateValue n (M.noise.ε refUpperPair ω)
  let c : ℝ := M.truncMean n
  have hf : Integrable f μ := M.integrable_truncateValue_comp n refUpperPair
  have hf2 : Integrable (fun ω => f ω ^ 2) μ :=
    M.integrable_truncateValue_sq_comp n refUpperPair
  have hlin : Integrable (fun ω => (2 * c) * f ω) μ := hf.const_mul (2 * c)
  have hconst : Integrable (fun _ : Ω => c ^ 2) μ := integrable_const _
  have hEq : (fun ω => (f ω - c) ^ 2) =
      (fun ω => f ω ^ 2 - (2 * c) * f ω) + (fun _ : Ω => c ^ 2) := by
    ext ω
    simp
    ring
  have hInt : ∫ ω, (f ω - c) ^ 2 ∂μ = (∫ ω, f ω ^ 2 ∂μ) - c ^ 2 := by
    rw [hEq]
    change ∫ a : Ω, (f a ^ 2 - (2 * c) * f a) + c ^ 2 ∂μ =
      (∫ ω, f ω ^ 2 ∂μ) - c ^ 2
    have hAdd : ∫ a : Ω, (f a ^ 2 - (2 * c) * f a) + c ^ 2 ∂μ =
        (∫ a : Ω, f a ^ 2 - (2 * c) * f a ∂μ) + ∫ _ : Ω, c ^ 2 ∂μ := by
      simpa [Pi.add_apply] using integral_add (hf2.sub hlin) hconst
    have hSub : ∫ a : Ω, f a ^ 2 - (2 * c) * f a ∂μ =
        (∫ a : Ω, f a ^ 2 ∂μ) - ∫ a : Ω, (2 * c) * f a ∂μ := by
      simpa [Pi.sub_apply] using integral_sub hf2 hlin
    rw [hAdd, hSub, integral_const_mul]
    have hcval : (∫ ω, f ω ∂μ) = c := rfl
    have hc2 : ∫ _ : Ω, c ^ 2 ∂μ = c ^ 2 := by
      simp [integral_const]
    rw [hc2, hcval]
    ring
  simpa [truncVar, truncSecond, truncMean, f, c] using hInt

lemma truncMean_tendsto_zero (M : FactorModel Ω μ) :
    Tendsto (fun n => M.truncMean n) atTop (𝓝 0) := by
  let ξ : Ω → ℝ := fun ω => M.noise.ε refUpperPair ω
  have hbound : Integrable (fun ω => 1 + |ξ ω| ^ 4) μ :=
    M.integrable_one_add_abs_fourth refUpperPair
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω => truncateValue n (ξ ω)) μ := by
    intro n
    exact ((measurable_truncateValue n).comp (M.noise.measurable_ε refUpperPair)).aestronglyMeasurable
  have hb : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ‖truncateValue n (ξ ω)‖ ≤ 1 + |ξ ω| ^ 4 := by
    intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact (truncateValue_abs_le_abs n (ξ ω)).trans (abs_le_one_add_pow_four (ξ ω))
  have hlim : ∀ᵐ ω ∂μ,
      Tendsto (fun n => truncateValue n (ξ ω)) atTop (𝓝 (ξ ω)) :=
    Eventually.of_forall fun ω => tendsto_truncateValue (ξ ω)
  have hInt := tendsto_integral_of_dominated_convergence
    (bound := fun ω => 1 + |ξ ω| ^ 4) hmeas hbound hb hlim
  simpa [truncMean, ξ, M.noise.mean_ε refUpperPair] using hInt

lemma truncSecond_tendsto_one (M : FactorModel Ω μ) (hσ : M.noise.σ = 1) :
    Tendsto (fun n => M.truncSecond n) atTop (𝓝 1) := by
  let ξ : Ω → ℝ := fun ω => M.noise.ε refUpperPair ω
  have hbound : Integrable (fun ω => 1 + |ξ ω| ^ 4) μ :=
    M.integrable_one_add_abs_fourth refUpperPair
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => (truncateValue n (ξ ω)) ^ 2) μ := by
    intro n
    exact (((measurable_truncateValue n).comp
      (M.noise.measurable_ε refUpperPair)).pow measurable_const).aestronglyMeasurable
  have hb : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ‖(truncateValue n (ξ ω)) ^ 2‖ ≤ 1 + |ξ ω| ^ 4 := by
    intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_pow]
    have h1 := truncateValue_abs_le_abs n (ξ ω)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact h2.trans (sq_abs_le_one_add_pow_four (ξ ω))
  have hlim : ∀ᵐ ω ∂μ,
      Tendsto (fun n => (truncateValue n (ξ ω)) ^ 2) atTop (𝓝 (ξ ω ^ 2)) :=
    Eventually.of_forall fun ω => by
      simpa using (tendsto_truncateValue (ξ ω)).pow 2
  have hInt := tendsto_integral_of_dominated_convergence
    (bound := fun ω => 1 + |ξ ω| ^ 4) hmeas hbound hb hlim
  have hInt1 : ∫ ω, ξ ω ^ 2 ∂μ = 1 := by
    have hv := M.noise.variance_ε refUpperPair
    simpa [ξ, hσ] using hv
  simpa [truncSecond, ξ, hInt1] using hInt

lemma truncVar_tendsto_one (M : FactorModel Ω μ) (hσ : M.noise.σ = 1) :
    Tendsto (fun n => M.truncVar n) atTop (𝓝 1) := by
  have hMean := M.truncMean_tendsto_zero
  have hSecond := M.truncSecond_tendsto_one hσ
  have h := hSecond.sub (hMean.pow 2)
  have hEq : (fun n => M.truncVar n) =
      fun n => M.truncSecond n - (M.truncMean n) ^ 2 := by
    funext n
    exact M.truncVar_eq_second_sub_mean_sq n
  rw [hEq]
  simpa using h

lemma truncStd_tendsto_one (M : FactorModel Ω μ) (hσ : M.noise.σ = 1) :
    Tendsto (fun n => M.truncStd n) atTop (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp (M.truncVar_tendsto_one hσ)
  simpa [truncStd] using h

lemma truncMean_abs_le (M : FactorModel Ω μ) (n : ℕ) :
    |M.truncMean n| ≤ (n : ℝ) := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => truncateValue n (M.noise.ε refUpperPair ω)) (C := (n : ℝ))
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact truncateValue_abs_le_n n (M.noise.ε refUpperPair ω))
  rw [measureReal_univ_eq_one, mul_one] at h
  simpa [truncMean, Real.norm_eq_abs] using h

lemma truncEps_abs_le (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) (ω : Ω)
    (hstd : 0 < M.truncStd n) :
    |M.truncEps n p ω| ≤ (2 * (n : ℝ)) / M.truncStd n := by
  have hnum : |truncateValue n (M.noise.ε p ω) - M.truncMean n| ≤ 2 * (n : ℝ) := by
    have h1 := truncateValue_abs_le_n n (M.noise.ε p ω)
    have h2 := M.truncMean_abs_le n
    have htri := abs_sub (truncateValue n (M.noise.ε p ω)) (M.truncMean n)
    linarith
  unfold truncEps
  rw [abs_div, abs_of_pos hstd]
  exact div_le_div_of_nonneg_right hnum hstd.le

lemma truncEps_measurable (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) :
    Measurable (M.truncEps n p) := by
  unfold truncEps
  exact (((measurable_truncateValue n).comp (M.noise.measurable_ε p)).sub
    measurable_const).div_const _

lemma truncEps_integral_zero (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) :
    ∫ ω, M.truncEps n p ω ∂μ = 0 := by
  have hcomp := (M.noise.ident_ε p refUpperPair).comp (measurable_truncateValue n)
  have htrunc_eq : ∫ ω, truncateValue n (M.noise.ε p ω) ∂μ = M.truncMean n := by
    simpa [truncMean, Function.comp] using hcomp.integral_eq
  have hfi := M.integrable_truncateValue_comp n p
  have hci : Integrable (fun _ : Ω => M.truncMean n) μ := integrable_const _
  have hsub : ∫ ω, truncateValue n (M.noise.ε p ω) - M.truncMean n ∂μ =
      (∫ ω, truncateValue n (M.noise.ε p ω) ∂μ) - ∫ _ : Ω, M.truncMean n ∂μ := by
    simpa [Pi.sub_apply] using integral_sub hfi hci
  unfold truncEps
  rw [integral_div, hsub, htrunc_eq]
  simp [integral_const]

lemma truncEps_sq_integral_one (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair)
    (hstd : 0 < M.truncStd n) :
    ∫ ω, (M.truncEps n p ω) ^ 2 ∂μ = 1 := by
  let g : ℝ → ℝ := fun x =>
    ((truncateValue n x - M.truncMean n) / M.truncStd n) ^ 2
  have hg : Measurable g := by
    dsimp [g]
    exact ((((measurable_truncateValue n).sub measurable_const).div_const _).pow
      measurable_const)
  have hcomp := (M.noise.ident_ε p refUpperPair).comp hg
  have hEqInt : ∫ ω, (M.truncEps n p ω) ^ 2 ∂μ =
      ∫ ω, g (M.noise.ε refUpperPair ω) ∂μ := by
    simpa [truncEps, g, Function.comp] using hcomp.integral_eq
  have hEqFn : (fun ω => g (M.noise.ε refUpperPair ω)) =
      fun ω => (truncateValue n (M.noise.ε refUpperPair ω) - M.truncMean n) ^ 2 /
        (M.truncStd n) ^ 2 := by
    ext ω
    dsimp [g]
    rw [div_pow]
  have hvarpos : 0 < M.truncVar n := by
    have := Real.sqrt_pos.mp hstd
    simpa [truncStd] using this
  have hs2 : (M.truncStd n) ^ 2 = M.truncVar n := by
    simpa [truncStd] using Real.sq_sqrt hvarpos.le
  rw [hEqInt, hEqFn, integral_div]
  change M.truncVar n / (M.truncStd n) ^ 2 = 1
  rw [hs2, div_self hvarpos.ne']

lemma truncEps_fourth_integrable (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair)
    (hstd : 0 < M.truncStd n) :
    Integrable (fun ω => (M.truncEps n p ω) ^ 4) μ := by
  have hmeas : Measurable (fun ω => (M.truncEps n p ω) ^ 4) :=
    (M.truncEps_measurable n p).pow measurable_const
  let B : ℝ := (2 * (n : ℝ)) / M.truncStd n
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (B ^ 4) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (M.truncEps_abs_le n p ω hstd) 4

lemma integrable_truncEps (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair)
    (hstd : 0 < M.truncStd n) :
    Integrable (M.truncEps n p) μ := by
  let B : ℝ := (2 * (n : ℝ)) / M.truncStd n
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine MeasureTheory.Integrable.of_bound (M.truncEps_measurable n p).aestronglyMeasurable B ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact M.truncEps_abs_le n p ω hstd

lemma integrable_truncEps_sq (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair)
    (hstd : 0 < M.truncStd n) :
    Integrable (fun ω => (M.truncEps n p ω) ^ 2) μ := by
  have hmeas : Measurable (fun ω => (M.truncEps n p ω) ^ 2) :=
    (M.truncEps_measurable n p).pow measurable_const
  let B : ℝ := (2 * (n : ℝ)) / M.truncStd n
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (B ^ 2) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (M.truncEps_abs_le n p ω hstd) 2

noncomputable def truncDiff (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) (ω : Ω) : ℝ :=
  M.noise.ε p ω - M.truncEps n p ω

lemma truncDiff_measurable (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) :
    Measurable (M.truncDiff n p) :=
  (M.noise.measurable_ε p).sub (M.truncEps_measurable n p)

lemma truncDiff_iid (M : FactorModel Ω μ) (n : ℕ) :
    ProbabilityTheory.iIndepFun (M.truncDiff n) μ := by
  let g : ℝ → ℝ := fun x => x - (truncateValue n x - M.truncMean n) / M.truncStd n
  have hg : Measurable g :=
    measurable_id.sub (((measurable_truncateValue n).sub measurable_const).div_const _)
  have hi := M.noise.iid_ε.comp (fun _ : UpperPair => g) (fun _ => hg)
  simpa [truncDiff, truncEps, g, Function.comp_def] using hi

lemma truncDiff_ident (M : FactorModel Ω μ) (n : ℕ) (p q : UpperPair) :
    ProbabilityTheory.IdentDistrib (M.truncDiff n p) (M.truncDiff n q) μ μ := by
  let g : ℝ → ℝ := fun x => x - (truncateValue n x - M.truncMean n) / M.truncStd n
  have hg : Measurable g :=
    measurable_id.sub (((measurable_truncateValue n).sub measurable_const).div_const _)
  have hcomp := (M.noise.ident_ε p q).comp hg
  simpa [truncDiff, truncEps, g, Function.comp_def] using hcomp

lemma truncDiff_integral_zero (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair)
    (hstd : 0 < M.truncStd n) :
    ∫ ω, M.truncDiff n p ω ∂μ = 0 := by
  have hfi := M.integrable_eps p
  have hti := M.integrable_truncEps n p hstd
  have hsub : ∫ ω, M.noise.ε p ω - M.truncEps n p ω ∂μ =
      (∫ ω, M.noise.ε p ω ∂μ) - ∫ ω, M.truncEps n p ω ∂μ := by
    simpa [Pi.sub_apply] using integral_sub hfi hti
  unfold truncDiff
  rw [hsub, M.noise.mean_ε p, M.truncEps_integral_zero n p]
  ring

lemma truncDiff_sq_integral_eq_tau_sq (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair) :
    ∫ ω, (M.truncDiff n p ω) ^ 2 ∂μ = (M.truncTau n) ^ 2 := by
  let g : ℝ → ℝ := fun x => (x - (truncateValue n x - M.truncMean n) / M.truncStd n) ^ 2
  have hg : Measurable g := by
    dsimp [g]
    exact (measurable_id.sub
      (((measurable_truncateValue n).sub measurable_const).div_const _)).pow measurable_const
  have hcomp := (M.noise.ident_ε p refUpperPair).comp hg
  have hEq : ∫ ω, (M.truncDiff n p ω) ^ 2 ∂μ =
      ∫ ω, (M.truncDiff n refUpperPair ω) ^ 2 ∂μ := by
    simpa [truncDiff, truncEps, g, Function.comp_def] using hcomp.integral_eq
  rw [hEq]
  unfold truncTau
  change ∫ ω, (M.noise.ε refUpperPair ω - M.truncEps n refUpperPair ω) ^ 2 ∂μ =
    Real.sqrt (∫ ω, (M.noise.ε refUpperPair ω - M.truncEps n refUpperPair ω) ^ 2 ∂μ) ^ 2
  have hnn : 0 ≤ ∫ ω, (M.noise.ε refUpperPair ω - M.truncEps n refUpperPair ω) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  rw [Real.sq_sqrt hnn]

lemma integrable_truncDiff_sq (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair)
    (hstd : 0 < M.truncStd n) :
    Integrable (fun ω => (M.truncDiff n p ω) ^ 2) μ := by
  let B : ℝ := (2 * (n : ℝ)) / M.truncStd n
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hbound : Integrable (fun ω => 2 * (M.noise.ε p ω) ^ 2 + 2 * B ^ 2) μ := by
    have hAdd : Integrable ((fun ω => 2 * (M.noise.ε p ω) ^ 2) +
        fun _ : Ω => 2 * B ^ 2) μ :=
      ((M.integrable_eps_sq p).const_mul 2).add (integrable_const (2 * B ^ 2))
    convert hAdd using 1
  have hmeas : Measurable (fun ω => (M.truncDiff n p ω) ^ 2) :=
    ((M.noise.measurable_ε p).sub (M.truncEps_measurable n p)).pow measurable_const
  apply MeasureTheory.Integrable.mono' hbound hmeas.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htabs := M.truncEps_abs_le n p ω hstd
  have htsq : (M.truncEps n p ω) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) htabs 2
  unfold truncDiff
  have hsqnonneg : 0 ≤ (M.noise.ε p ω + M.truncEps n p ω) ^ 2 := sq_nonneg _
  nlinarith

lemma integrable_truncDiff_fourth (M : FactorModel Ω μ) (n : ℕ) (p : UpperPair)
    (hstd : 0 < M.truncStd n) :
    Integrable (fun ω => (M.truncDiff n p ω) ^ 4) μ := by
  let B : ℝ := (2 * (n : ℝ)) / M.truncStd n
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hbound : Integrable (fun ω => 8 * |M.noise.ε p ω| ^ 4 + 8 * B ^ 4) μ := by
    have hAdd : Integrable ((fun ω => 8 * |M.noise.ε p ω| ^ 4) +
        fun _ : Ω => 8 * B ^ 4) μ :=
      ((M.integrable_abs_pow_four p).const_mul 8).add (integrable_const (8 * B ^ 4))
    convert hAdd using 1
  have hmeas : Measurable (fun ω => (M.truncDiff n p ω) ^ 4) :=
    (M.truncDiff_measurable n p).pow measurable_const
  apply MeasureTheory.Integrable.mono' hbound hmeas.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  have hdiff : |M.truncDiff n p ω| ≤ |M.noise.ε p ω| + B := by
    unfold truncDiff
    calc
      |M.noise.ε p ω - M.truncEps n p ω| ≤ |M.noise.ε p ω| + |M.truncEps n p ω| :=
        abs_sub _ _
      _ ≤ |M.noise.ε p ω| + B := by linarith [M.truncEps_abs_le n p ω hstd]
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hdiff 4
  have hsum := add_pow_four_bound |M.noise.ε p ω| B
  nlinarith

/-- Bai (1999, Theorem 2.12), the complex Hermitian extension of the Bai–Yin norm limit,
applied to a centered i.i.d. upper-triangular array with finite fourth moment. -/
axiom baiYin_skew_norm_limit
    (η : UpperPair → Ω → ℝ)
    (hmeas : ∀ p, Measurable (η p))
    (hiid : ProbabilityTheory.iIndepFun η μ)
    (hident : ∀ p q, ProbabilityTheory.IdentDistrib (η p) (η q) μ μ)
    (hmean : ∀ p, ∫ ω, η p ω ∂μ = 0)
    {τ : ℝ} (hτ : 0 < τ)
    (hvar : ∀ p, ∫ ω, (η p ω) ^ 2 ∂μ = τ ^ 2)
    (hfourth : ∀ p, Integrable (fun ω => (η p ω) ^ 4) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ‖WOf η n ω‖) atTop (𝓝 (2 * τ))

lemma truncDiff_norm_limit (M : FactorModel Ω μ) (n : ℕ) (hstd : 0 < M.truncStd n) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => ‖WOf (M.truncDiff n) k ω‖) atTop
      (𝓝 (2 * M.truncTau n)) := by
  by_cases hτpos : 0 < M.truncTau n
  · apply baiYin_skew_norm_limit (M.truncDiff n)
    · exact M.truncDiff_measurable n
    · exact M.truncDiff_iid n
    · exact M.truncDiff_ident n
    · intro p
      exact M.truncDiff_integral_zero n p hstd
    · exact hτpos
    · exact M.truncDiff_sq_integral_eq_tau_sq n
    · intro p
      exact M.integrable_truncDiff_fourth n p hstd
  · have hτ0 : M.truncTau n = 0 :=
      le_antisymm (le_of_not_gt hτpos) (Real.sqrt_nonneg _)
    rw [hτ0]
    simp only [mul_zero]
    have hrefIntZero : ∫ ω, (M.truncDiff n refUpperPair ω) ^ 2 ∂μ = 0 := by
      have hnn : 0 ≤ ∫ ω, (M.truncDiff n refUpperPair ω) ^ 2 ∂μ :=
        integral_nonneg fun ω => sq_nonneg _
      have hsqrt0 : Real.sqrt (∫ ω, (M.truncDiff n refUpperPair ω) ^ 2 ∂μ) = 0 := by
        simpa [truncTau] using hτ0
      exact (Real.sqrt_eq_zero hnn).mp hsqrt0
    have hall : ∀ᵐ ω ∂μ, ∀ p : UpperPair, M.truncDiff n p ω = 0 := by
      rw [MeasureTheory.ae_all_iff]
      intro p
      have hIntZero : ∫ ω, (M.truncDiff n p ω) ^ 2 ∂μ = 0 := by
        rw [M.truncDiff_sq_integral_eq_tau_sq n p, hτ0]
        norm_num
      have hsqae := (MeasureTheory.integral_eq_zero_iff_of_nonneg
        (fun ω => sq_nonneg (M.truncDiff n p ω))
        (M.integrable_truncDiff_sq n p hstd)).mp hIntZero
      filter_upwards [hsqae] with ω hω
      exact sq_eq_zero_iff.mp hω
    filter_upwards [hall] with ω hω
    have hWzero : ∀ k : ℕ, WOf (M.truncDiff n) k ω = 0 := by
      intro k
      ext i j
      simp [WOf, EOf, Matrix.smul_apply, Matrix.map_apply, hω]
    have heq : (fun k : ℕ => ‖WOf (M.truncDiff n) k ω‖) = fun _ : ℕ => (0 : ℝ) := by
      funext k
      rw [hWzero k]
      simp
    exact heq ▸ tendsto_const_nhds

noncomputable def truncNoise (M : FactorModel Ω μ) (n : ℕ) (hstd : 0 < M.truncStd n) :
    NoiseAssumptions Ω μ where
  σ := 1
  σ_pos := by norm_num
  ε := M.truncEps n
  measurable_ε := M.truncEps_measurable n
  iid_ε := by
    let g : ℝ → ℝ := fun x => (truncateValue n x - M.truncMean n) / M.truncStd n
    have hg : Measurable g :=
      ((measurable_truncateValue n).sub measurable_const).div_const _
    have hi := M.noise.iid_ε.comp (fun _ : UpperPair => g) (fun _ => hg)
    simpa [g, truncEps, Function.comp_def] using hi
  ident_ε := by
    intro p q
    let g : ℝ → ℝ := fun x => (truncateValue n x - M.truncMean n) / M.truncStd n
    have hg : Measurable g :=
      ((measurable_truncateValue n).sub measurable_const).div_const _
    have hcomp := (M.noise.ident_ε p q).comp hg
    simpa [g, truncEps, Function.comp_def] using hcomp
  mean_ε := fun p => M.truncEps_integral_zero n p
  variance_ε := by
    intro p
    simpa using M.truncEps_sq_integral_one n p hstd
  fourth_integrable := fun p => M.truncEps_fourth_integrable n p hstd

noncomputable def truncModel (M : FactorModel Ω μ) (n : ℕ) (hstd : 0 < M.truncStd n) :
    FactorModel Ω μ :=
  { noise := M.truncNoise n hstd
    signal := M.signal }

lemma truncNoise_moment_integrable (M : FactorModel Ω μ) (n : ℕ) (hstd : 0 < M.truncStd n)
    (p : UpperPair) (k : ℕ) :
    Integrable (fun ω => |(M.truncNoise n hstd).ε p ω| ^ k) μ := by
  change Integrable (fun ω => |M.truncEps n p ω| ^ k) μ
  have hmeas : Measurable (fun ω => |M.truncEps n p ω| ^ k) :=
    (continuous_abs.measurable.comp (M.truncEps_measurable n p)).pow measurable_const
  let B : ℝ := (2 * (n : ℝ)) / M.truncStd n
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (B ^ k) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) k)]
  exact pow_le_pow_left₀ (abs_nonneg _) (M.truncEps_abs_le n p ω hstd) k

lemma truncModel_normalized (M : FactorModel Ω μ) (n : ℕ) (hstd : 0 < M.truncStd n) :
    (M.truncModel n hstd).Normalized := by
  constructor
  · rfl
  · intro p k
    exact M.truncNoise_moment_integrable n hstd p k

lemma tendsto_truncEps_value (M : FactorModel Ω μ) (hσ : M.noise.σ = 1) (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (truncateValue n x - M.truncMean n) / M.truncStd n) atTop (𝓝 x) := by
  have hnum := (tendsto_truncateValue x).sub (M.truncMean_tendsto_zero)
  have hdiv := hnum.div (M.truncStd_tendsto_one hσ) (by norm_num)
  simpa using hdiv

lemma truncTau_tendsto_zero (M : FactorModel Ω μ) (hσ : M.noise.σ = 1) :
    Tendsto (fun n => M.truncTau n) atTop (𝓝 0) := by
  let ξ : Ω → ℝ := fun ω => M.noise.ε refUpperPair ω
  have hMean := M.truncMean_tendsto_zero
  have hStd := M.truncStd_tendsto_one hσ
  have hMeanEv : ∀ᶠ n : ℕ in atTop, |M.truncMean n| < 1 := by
    have hdist := (Metric.tendsto_nhds.mp hMean) 1 (by norm_num)
    filter_upwards [hdist] with n hn
    simpa [Real.dist_eq] using hn
  have hStdEv : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < M.truncStd n :=
    hStd.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
      (fun ω => (ξ ω - M.truncEps n refUpperPair ω) ^ 2) μ := by
    filter_upwards with n
    have h1 : Measurable (fun ω => ξ ω - M.truncEps n refUpperPair ω) :=
      (M.noise.measurable_ε refUpperPair).sub (M.truncEps_measurable n refUpperPair)
    exact (h1.pow measurable_const).aestronglyMeasurable
  have hBoundInt : Integrable (fun ω => 25 * (1 + |ξ ω| ^ 4)) μ :=
    (M.integrable_one_add_abs_fourth refUpperPair).const_mul 25
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂μ,
      ‖(ξ ω - M.truncEps n refUpperPair ω) ^ 2‖ ≤ 25 * (1 + |ξ ω| ^ 4) := by
    filter_upwards [hMeanEv, hStdEv] with n hnMean hnStd
    filter_upwards with ω
    have hstdpos : 0 < M.truncStd n := lt_trans (by norm_num) hnStd
    have hg : |M.truncEps n refUpperPair ω| ≤ 2 * |ξ ω| + 2 := by
      have hnum : |truncateValue n (ξ ω) - M.truncMean n| ≤ |ξ ω| + 1 := by
        have h1 := truncateValue_abs_le_abs n (ξ ω)
        have h2 := le_of_lt hnMean
        have htri := abs_sub (truncateValue n (ξ ω)) (M.truncMean n)
        linarith
      unfold truncEps
      rw [abs_div, abs_of_pos hstdpos]
      calc
        |truncateValue n (ξ ω) - M.truncMean n| / M.truncStd n ≤
            (|ξ ω| + 1) / M.truncStd n :=
          div_le_div_of_nonneg_right hnum hstdpos.le
        _ ≤ (|ξ ω| + 1) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hnStd.le
        _ = 2 * |ξ ω| + 2 := by ring
    have hdiff : |ξ ω - M.truncEps n refUpperPair ω| ≤ 3 * |ξ ω| + 2 := by
      have htri := abs_sub (ξ ω) (M.truncEps n refUpperPair ω)
      linarith [abs_nonneg (ξ ω), abs_nonneg (M.truncEps n refUpperPair ω)]
    have hsquare : |(ξ ω - M.truncEps n refUpperPair ω) ^ 2| ≤ (3 * |ξ ω| + 2) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [Real.norm_eq_abs]
    exact hsquare.trans (poly_bound_abs_le (ξ ω))
  have hlim : ∀ᵐ ω ∂μ, Tendsto
      (fun n => (ξ ω - M.truncEps n refUpperPair ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards with ω
    have hg : Tendsto (fun n : ℕ => M.truncEps n refUpperPair ω) atTop (𝓝 (ξ ω)) := by
      simpa [truncEps, ξ] using M.tendsto_truncEps_value hσ (ξ ω)
    have hconst : Tendsto (fun _ : ℕ => ξ ω) atTop (𝓝 (ξ ω)) := tendsto_const_nhds
    have h := (hconst.sub hg).pow 2
    simpa using h
  have hInt := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (bound := fun ω => 25 * (1 + |ξ ω| ^ 4))
    (F := fun n ω => (ξ ω - M.truncEps n refUpperPair ω) ^ 2)
    (f := fun _ => (0 : ℝ)) hmeas hbound hBoundInt hlim
  have hInt0 : ∫ _ : Ω, (0 : ℝ) ∂μ = 0 := by simp
  rw [hInt0] at hInt
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hInt
  simpa [truncTau, ξ] using hsqrt

lemma EOf_sub (η₁ η₂ : UpperPair → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EOf (fun p ω => η₁ p ω - η₂ p ω) n ω = EOf η₁ n ω - EOf η₂ n ω := by
  ext k l
  by_cases hkl : k < l
  · simp [EOf, Matrix.of_apply, Matrix.sub_apply, hkl]
  · by_cases hlk : l < k
    · simp [EOf, Matrix.of_apply, Matrix.sub_apply, hkl, hlk]
      ring
    · simp [EOf, Matrix.of_apply, Matrix.sub_apply, hkl, hlk]

lemma WOf_sub (η₁ η₂ : UpperPair → Ω → ℝ) (n : ℕ) (ω : Ω) :
    WOf (fun p ω => η₁ p ω - η₂ p ω) n ω = WOf η₁ n ω - WOf η₂ n ω := by
  ext i j
  have hE := congr_fun (congr_fun (EOf_sub η₁ η₂ n ω) i) j
  simp only [WOf, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, hE,
    Complex.ofReal_sub, smul_eq_mul]
  ring

lemma Hn_sub_truncModel (M : FactorModel Ω μ) (t : ℕ) (hstd : 0 < M.truncStd t)
    (n : ℕ) (ω : Ω) :
    M.Hn n ω - (M.truncModel t hstd).Hn n ω = WOf (M.truncDiff t) n ω := by
  have hW : M.Wn n ω - (M.truncModel t hstd).Wn n ω = WOf (M.truncDiff t) n ω := by
    simpa [truncDiff] using (WOf_sub M.noise.ε (M.truncEps t) n ω).symm
  calc
    M.Hn n ω - (M.truncModel t hstd).Hn n ω =
        M.Wn n ω + M.iSn n - ((M.truncModel t hstd).Wn n ω + M.iSn n) := rfl
    _ = M.Wn n ω - (M.truncModel t hstd).Wn n ω := by abel
    _ = WOf (M.truncDiff t) n ω := hW

lemma lam_abs_sub_truncModel_le (M : FactorModel Ω μ) (t : ℕ) (hstd : 0 < M.truncStd t)
    (n : ℕ) (ω : Ω) (j : ℕ) (hj : j < n) :
    |M.lam n ω (j + 1) - (M.truncModel t hstd).lam n ω (j + 1)| ≤
      ‖WOf (M.truncDiff t) n ω‖ := by
  have hH := M.Hn_sub_truncModel t hstd n ω
  have h0 := orderedEig_abs_sub_le (M.Hn n ω) ((M.truncModel t hstd).Hn n ω)
    (M.Hn_isHermitian n ω) ((M.truncModel t hstd).Hn_isHermitian n ω) (k := j) hj
  simpa [FactorModel.lam, hH] using h0

/-- The normalized version of Theorem 3.2 assuming only the finite fourth moment from
Assumption 2.1. This is obtained from `normalized_outliers_and_edge` by the truncation
argument of Lemma A.11. -/
lemma normalized_outliers_and_edge_of_fourth (M : FactorModel Ω μ)
    (hσ : M.noise.σ = 1) :
    let m := (Finset.univ.filter fun q : Fin M.signal.r => 1 < M.signal.θ q).card
    ∀ᵐ ω ∂μ,
      (∀ j : Fin M.signal.r, 1 < M.signal.θ j →
        Tendsto (fun n => M.lam n ω (j.val + 1)) atTop
          (𝓝 (rhoReal (M.signal.θ j)))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n => M.lam n ω (m + k)) atTop (𝓝 2)) := by
  classical
  let S : Finset (Fin M.signal.r) := Finset.univ.filter fun q => 1 < M.signal.θ q
  let m : ℕ := S.card
  have hStdEv : ∀ᶠ t : ℕ in atTop, 0 < M.truncStd t :=
    (M.truncStd_tendsto_one hσ).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hTau2 : Tendsto (fun t : ℕ => 2 * M.truncTau t) atTop (𝓝 0) := by
    simpa using (M.truncTau_tendsto_zero hσ).const_mul 2
  have hAll : ∀ᵐ ω ∂μ, ∀ t : ℕ, (ht : 0 < M.truncStd t) →
      ((∀ j : Fin M.signal.r, 1 < M.signal.θ j →
          Tendsto (fun n => (M.truncModel t ht).lam n ω (j.val + 1)) atTop
            (𝓝 (rhoReal (M.signal.θ j)))) ∧
        (∀ k : ℕ, 1 ≤ k →
          Tendsto (fun n => (M.truncModel t ht).lam n ω (m + k)) atTop (𝓝 2)) ∧
        Tendsto (fun n => ‖WOf (M.truncDiff t) n ω‖) atTop (𝓝 (2 * M.truncTau t))) := by
    rw [MeasureTheory.ae_all_iff]
    intro t
    by_cases ht : 0 < M.truncStd t
    · have hNorm := (M.truncModel t ht).normalized_outliers_and_edge
          (M.truncModel_normalized t ht)
      have hDiff := M.truncDiff_norm_limit t ht
      filter_upwards [hNorm, hDiff] with ω hNormω hDiffω
      intro _ht
      exact ⟨by simpa [truncModel] using hNormω.1,
        by simpa [truncModel] using hNormω.2, hDiffω⟩
    · filter_upwards with ω
      intro h
      exact (ht h).elim
  filter_upwards [hAll] with ω hω
  constructor
  · intro j hj
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hTauEv : ∀ᶠ t : ℕ in atTop, 2 * M.truncTau t < ε / 4 :=
      hTau2.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
    obtain ⟨t, htstd, httau⟩ := (hStdEv.and hTauEv).exists
    have hT := hω t htstd
    have hTruncLim : Tendsto
        (fun n => (M.truncModel t htstd).lam n ω (j.val + 1)) atTop
        (𝓝 (rhoReal (M.signal.θ j))) := hT.1 j hj
    have hNormLim : Tendsto (fun n => ‖WOf (M.truncDiff t) n ω‖) atTop
        (𝓝 (2 * M.truncTau t)) := hT.2.2
    have hTruncEv : ∀ᶠ n : ℕ in atTop,
        |(M.truncModel t htstd).lam n ω (j.val + 1) - rhoReal (M.signal.θ j)| <
          ε / 2 := by
      have hdist := (Metric.tendsto_nhds.mp hTruncLim) (ε / 2) (by linarith)
      filter_upwards [hdist] with n hn
      simpa [Real.dist_eq] using hn
    have hNormEv : ∀ᶠ n : ℕ in atTop,
        ‖WOf (M.truncDiff t) n ω‖ < ε / 2 := by
      have hdist := (Metric.tendsto_nhds.mp hNormLim) (ε / 4) (by linarith)
      filter_upwards [hdist] with n hn
      rw [Real.dist_eq] at hn
      have hup := (abs_lt.mp hn).2
      linarith
    filter_upwards [hTruncEv, hNormEv, eventually_ge_atTop (j.val + 1)] with n htn hdn hnj
    have hjn : j.val < n := by omega
    have hweyl := M.lam_abs_sub_truncModel_le t htstd n ω j.val hjn
    let rhoj : ℝ := rhoReal (M.signal.θ j)
    have hring : M.lam n ω (j.val + 1) - rhoj =
        (M.lam n ω (j.val + 1) - (M.truncModel t htstd).lam n ω (j.val + 1)) +
          ((M.truncModel t htstd).lam n ω (j.val + 1) - rhoj) := by
      ring
    have hclose : |M.lam n ω (j.val + 1) - rhoj| < ε := by
      rw [hring]
      exact (abs_add_le _ _).trans_lt (by linarith [hweyl, hdn, htn])
    simpa [rhoj, Real.dist_eq] using hclose
  · intro k hk
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hTauEv : ∀ᶠ t : ℕ in atTop, 2 * M.truncTau t < ε / 4 :=
      hTau2.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
    obtain ⟨t, htstd, httau⟩ := (hStdEv.and hTauEv).exists
    have hT := hω t htstd
    have hTruncLim : Tendsto
        (fun n => (M.truncModel t htstd).lam n ω (m + k)) atTop (𝓝 2) := hT.2.1 k hk
    have hNormLim : Tendsto (fun n => ‖WOf (M.truncDiff t) n ω‖) atTop
        (𝓝 (2 * M.truncTau t)) := hT.2.2
    have hTruncEv : ∀ᶠ n : ℕ in atTop,
        |(M.truncModel t htstd).lam n ω (m + k) - 2| < ε / 2 := by
      have hdist := (Metric.tendsto_nhds.mp hTruncLim) (ε / 2) (by linarith)
      filter_upwards [hdist] with n hn
      simpa [Real.dist_eq] using hn
    have hNormEv : ∀ᶠ n : ℕ in atTop,
        ‖WOf (M.truncDiff t) n ω‖ < ε / 2 := by
      have hdist := (Metric.tendsto_nhds.mp hNormLim) (ε / 4) (by linarith)
      filter_upwards [hdist] with n hn
      rw [Real.dist_eq] at hn
      have hup := (abs_lt.mp hn).2
      linarith
    filter_upwards [hTruncEv, hNormEv, eventually_ge_atTop (m + k)] with n htn hdn hnj
    have hqlt : m + k - 1 < n := by omega
    have hweyl := M.lam_abs_sub_truncModel_le t htstd n ω (m + k - 1) hqlt
    have hidx : m + k - 1 + 1 = m + k := by omega
    rw [hidx] at hweyl
    have hring : M.lam n ω (m + k) - 2 =
        (M.lam n ω (m + k) - (M.truncModel t htstd).lam n ω (m + k)) +
          ((M.truncModel t htstd).lam n ω (m + k) - 2) := by
      ring
    have hclose : |M.lam n ω (m + k) - 2| < ε := by
      rw [hring]
      exact (abs_add_le _ _).trans_lt (by linarith [hweyl, hdn, htn])
    simpa [Real.dist_eq] using hclose

end FactorModel

/-! ## Positive scaling of ordered eigenvalues -/

lemma hermitian_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {c : ℂ} (hc : star c = c) : (c • A).IsHermitian := by
  show (c • A)ᴴ = c • A
  rw [Matrix.conjTranspose_smul, hA, hc]

lemma charpoly_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {c : ℂ} (hc : star c = c) :
    (c • A).charpoly = ∏ i, (X - C (c * (hA.eigenvalues i : ℂ))) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_smul, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  have hdiag : c • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
      Matrix.diagonal (fun i => c * (hA.eigenvalues i : ℂ)) := by
    ext i j
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  simp [Matrix.charpoly_diagonal]

lemma eigenvalues₀_smul_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : k < n) :
    (by
      have hB : (((c : ℂ) • A)).IsHermitian := hermitian_smul A hA (by simp)
      exact hB.eigenvalues₀ ⟨k, by simpa using hk⟩) =
      c * hA.eigenvalues₀ ⟨k, by simpa using hk⟩ := by
  let cC : ℂ := (c : ℂ)
  let B : Matrix (Fin n) (Fin n) ℂ := cC • A
  have hB : B.IsHermitian := hermitian_smul A hA (by simp [cC])
  have hpolyB : B.charpoly = ∏ i, (X - C (cC * (hA.eigenvalues i : ℂ))) :=
    charpoly_smul A hA (by simp [cC])
  have hrootsB : B.charpoly.roots =
      Multiset.map (fun i : Fin n => cC * (hA.eigenvalues i : ℂ)) Finset.univ.val := by
    have hprod : Finset.univ.prod
        (fun i : Fin n => (X - C (cC * (hA.eigenvalues i : ℂ)))) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
    rw [hpolyB]
    change (Finset.univ.prod
      (fun i : Fin n => X - C (cC * (hA.eigenvalues i : ℂ)))).roots = _
    rw [Polynomial.roots_prod (fun i : Fin n => X - C (cC * (hA.eigenvalues i : ℂ)))
      Finset.univ hprod]
    simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton]
  have hrootmap : B.charpoly.roots = A.charpoly.roots.map (fun z => cC * z) := by
    rw [hrootsB, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    simp
  have hre : B.charpoly.roots.map Complex.re =
      (A.charpoly.roots.map Complex.re).map (fun x : ℝ => c * x) := by
    rw [hrootmap]
    calc
      (A.charpoly.roots.map (fun z => cC * z)).map Complex.re =
          A.charpoly.roots.map (Complex.re ∘ fun z => cC * z) := by rw [Multiset.map_map]
      _ = A.charpoly.roots.map ((fun x : ℝ => c * x) ∘ Complex.re) := by
        congr 1
        funext z
        simp [cC]
      _ = (A.charpoly.roots.map Complex.re).map (fun x : ℝ => c * x) := by rw [Multiset.map_map]
  have hsort : ((B.charpoly.roots.map Complex.re).sort (· ≥ ·)) =
      (((A.charpoly.roots.map Complex.re).sort (· ≥ ·)).map (fun x : ℝ => c * x)) := by
    have hm := Multiset.map_sort (s := A.charpoly.roots.map Complex.re)
      (f := fun x : ℝ => c * x) (r := (· ≥ ·)) (r' := (· ≥ ·))
      (by
        intro a _ b _
        constructor <;> intro hab
        · exact mul_le_mul_of_nonneg_left hab hc.le
        · exact le_of_mul_le_mul_left hab hc)
    rw [hre, hm]
  have hA_sort : ((Multiset.map Complex.re A.charpoly.roots).sort (· ≥ ·)) =
      List.ofFn hA.eigenvalues₀ := by
    simpa using hA.sort_roots_charpoly_eq_eigenvalues₀
  have hB_sort : ((Multiset.map Complex.re B.charpoly.roots).sort (· ≥ ·)) =
      List.ofFn hB.eigenvalues₀ := by
    simpa using hB.sort_roots_charpoly_eq_eigenvalues₀
  rw [hsort, hA_sort] at hB_sort
  have hget := congrArg (fun l : List ℝ => l[k]?) hB_sort
  simp [List.getElem?_map, List.getElem?_ofFn, Fintype.card_fin, hk] at hget
  simpa using hget.symm

lemma orderedEig_smul_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : k < n) :
    FactorModel.orderedEig ((c : ℂ) • A)
        (hermitian_smul A hA (by simp)) k =
      c * FactorModel.orderedEig A hA k := by
  simp only [FactorModel.orderedEig, dif_pos hk]
  exact eigenvalues₀_smul_pos A hA hc k hk

/-! ## Reduction to unit noise variance -/

namespace FactorModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def unitScaleNoise (M : FactorModel Ω μ) : NoiseAssumptions Ω μ where
  σ := 1
  σ_pos := by norm_num
  ε := fun p ω => (M.noise.σ)⁻¹ * M.noise.ε p ω
  measurable_ε := fun p => measurable_const.mul (M.noise.measurable_ε p)
  iid_ε := by
    let g : ℝ → ℝ := fun x => (M.noise.σ)⁻¹ * x
    have hg : Measurable g := measurable_const.mul measurable_id
    have hi := M.noise.iid_ε.comp (fun _ : UpperPair => g) (fun _ => hg)
    simpa [g, Function.comp_def] using hi
  ident_ε := by
    intro p q
    let g : ℝ → ℝ := fun x => (M.noise.σ)⁻¹ * x
    have hg : Measurable g := measurable_const.mul measurable_id
    have hcomp := (M.noise.ident_ε p q).comp hg
    simpa [g, Function.comp_def] using hcomp
  mean_ε := by
    intro p
    rw [integral_const_mul, M.noise.mean_ε p, mul_zero]
  variance_ε := by
    intro p
    have hfun : (fun ω => ((M.noise.σ)⁻¹ * M.noise.ε p ω) ^ 2) =
        fun ω => ((M.noise.σ)⁻¹) ^ 2 * (M.noise.ε p ω) ^ 2 := by
      ext ω
      ring
    rw [hfun, integral_const_mul, M.noise.variance_ε p]
    field_simp [M.noise.σ_pos.ne']
  fourth_integrable := by
    intro p
    have hfun : (fun ω => ((M.noise.σ)⁻¹ * M.noise.ε p ω) ^ 4) =
        fun ω => ((M.noise.σ)⁻¹) ^ 4 * (M.noise.ε p ω) ^ 4 := by
      ext ω
      ring
    rw [hfun]
    exact (M.noise.fourth_integrable p).const_mul _

noncomputable def unitScaleSignal (M : FactorModel Ω μ) : SignalAssumptions where
  r := M.signal.r
  θ := fun j => (M.noise.σ)⁻¹ * M.signal.θ j
  θ_pos := fun j => mul_pos (inv_pos.mpr M.noise.σ_pos) (M.signal.θ_pos j)
  θ_antitone := fun i j hij => mul_le_mul_of_nonneg_left (M.signal.θ_antitone hij)
    (inv_pos.mpr M.noise.σ_pos).le
  u := M.signal.u
  v := M.signal.v
  hu_orthonormal := M.signal.hu_orthonormal
  hv_orthonormal := M.signal.hv_orthonormal
  huv_orthogonal := M.signal.huv_orthogonal

noncomputable def unitScaleModel (M : FactorModel Ω μ) : FactorModel Ω μ :=
  { noise := M.unitScaleNoise
    signal := M.unitScaleSignal }

lemma unitScaleModel_sigma (M : FactorModel Ω μ) : (M.unitScaleModel).noise.σ = 1 := rfl

lemma EOf_const_mul (c : ℝ) (η : UpperPair → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EOf (fun p ω => c * η p ω) n ω = c • EOf η n ω := by
  ext k l
  by_cases hkl : k < l
  · simp [EOf, Matrix.of_apply, Matrix.smul_apply, hkl]
  · by_cases hlk : l < k
    · simp [EOf, Matrix.of_apply, Matrix.smul_apply, hkl, hlk]
    · simp [EOf, Matrix.of_apply, Matrix.smul_apply, hkl, hlk]

lemma WOf_const_mul (c : ℝ) (η : UpperPair → Ω → ℝ) (n : ℕ) (ω : Ω) :
    WOf (fun p ω => c * η p ω) n ω = (c : ℂ) • WOf η n ω := by
  ext i j
  have hE := congr_fun (congr_fun (EOf_const_mul c η n ω) i) j
  simp only [WOf, Matrix.smul_apply, Matrix.map_apply, hE, Complex.ofReal_mul,
    smul_eq_mul]
  ring

lemma unitScale_Wn (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) :
    (M.unitScaleModel).Wn n ω = (((M.noise.σ)⁻¹ : ℝ) : ℂ) • M.Wn n ω := by
  simpa [FactorModel.Wn, unitScaleModel, unitScaleNoise] using
    WOf_const_mul (M.noise.σ)⁻¹ M.noise.ε n ω

lemma unitScale_Sn (M : FactorModel Ω μ) (n : ℕ) :
    (M.unitScaleModel).Sn n = (M.noise.σ)⁻¹ • M.Sn n := by
  ext i j
  simp only [Sn, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, outer,
    Matrix.of_apply, smul_eq_mul, unitScaleModel, unitScaleSignal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma unitScale_iSn (M : FactorModel Ω μ) (n : ℕ) :
    (M.unitScaleModel).iSn n = (((M.noise.σ)⁻¹ : ℝ) : ℂ) • M.iSn n := by
  have hSn := unitScale_Sn M n
  ext i j
  simp only [iSn, Matrix.smul_apply, Matrix.map_apply, hSn, smul_eq_mul,
    Complex.ofReal_mul]
  ring

lemma unitScale_Hn (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) :
    (M.unitScaleModel).Hn n ω = (((M.noise.σ)⁻¹ : ℝ) : ℂ) • M.Hn n ω := by
  simp only [Hn]
  rw [unitScale_Wn, unitScale_iSn, smul_add]

lemma orderedEig_eq_of_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    FactorModel.orderedEig A hA k = FactorModel.orderedEig B hB k := by
  cases hAB
  have hp : hA = hB := Subsingleton.elim _ _
  cases hp
  rfl

lemma unitScale_lam (M : FactorModel Ω μ) (n : ℕ) (ω : Ω) (j : ℕ) (hj : j - 1 < n) :
    (M.unitScaleModel).lam n ω j = (M.noise.σ)⁻¹ * M.lam n ω j := by
  let c : ℝ := (M.noise.σ)⁻¹
  have hc : 0 < c := inv_pos.mpr M.noise.σ_pos
  have hH := unitScale_Hn M n ω
  have hsm : (((c : ℂ) • M.Hn n ω)).IsHermitian :=
    hermitian_smul (M.Hn n ω) (M.Hn_isHermitian n ω) (by simp [c])
  simp only [FactorModel.lam]
  calc
    orderedEig ((M.unitScaleModel).Hn n ω) ((M.unitScaleModel).Hn_isHermitian n ω) (j - 1) =
        orderedEig ((c : ℂ) • M.Hn n ω) hsm (j - 1) := by
      exact orderedEig_eq_of_eq hH _ _ (j - 1)
    _ = c * orderedEig (M.Hn n ω) (M.Hn_isHermitian n ω) (j - 1) :=
      orderedEig_smul_pos (M.Hn n ω) (M.Hn_isHermitian n ω) (k := j - 1) hc hj
    _ = c * orderedEig (M.Hn n ω) (M.Hn_isHermitian n ω) (j - 1) := rfl

end FactorModel

/-- Theorem 3.2 of *Skew-Symmetric Factor Models*: under Assumptions 2.1 and 2.2, the
supercritical positive eigenvalues converge to `θ_j + σ^2 / θ_j`, and every fixed bulk
index `m + k` converges to `2σ`. -/
theorem theorem_3_2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : FactorModel Ω μ) :
    let m := (Finset.univ.filter fun j : Fin M.signal.r => M.noise.σ < M.signal.θ j).card
    ∀ᵐ ω ∂μ,
      (∀ j : Fin M.signal.r, M.noise.σ < M.signal.θ j →
        Tendsto (fun n => M.lam n ω (j.val + 1)) atTop
          (𝓝 (M.signal.θ j + M.noise.σ ^ 2 / M.signal.θ j))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n => M.lam n ω (m + k)) atTop (𝓝 (2 * M.noise.σ))) := by
  classical
  let S : Finset (Fin M.signal.r) :=
    Finset.univ.filter fun j => M.noise.σ < M.signal.θ j
  let m : ℕ := S.card
  let U : FactorModel Ω μ := M.unitScaleModel
  let mU : ℕ := (Finset.univ.filter fun j : Fin U.signal.r => 1 < U.signal.θ j).card
  have hmU : mU = m := by
    dsimp [mU, m, S]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 : 1 < (M.noise.σ)⁻¹ * M.signal.θ j := by
        simpa [U, FactorModel.unitScaleModel, FactorModel.unitScaleSignal] using h
      have h2 := mul_lt_mul_of_pos_left h1 M.noise.σ_pos
      have hσc : M.noise.σ * (M.noise.σ)⁻¹ = 1 := mul_inv_cancel₀ M.noise.σ_pos.ne'
      have hleft : M.noise.σ * ((M.noise.σ)⁻¹ * M.signal.θ j) = M.signal.θ j := by
        rw [← mul_assoc, hσc, one_mul]
      rw [hleft] at h2
      simpa using h2
    · intro h
      have hcpos : 0 < (M.noise.σ)⁻¹ := inv_pos.mpr M.noise.σ_pos
      have h2 := mul_lt_mul_of_pos_left h hcpos
      have hleft : (M.noise.σ)⁻¹ * M.noise.σ = 1 := inv_mul_cancel₀ M.noise.σ_pos.ne'
      rw [hleft] at h2
      simpa [U, FactorModel.unitScaleModel, FactorModel.unitScaleSignal] using h2
  have hScaled := U.normalized_outliers_and_edge_of_fourth (FactorModel.unitScaleModel_sigma M)
  have hScaled' : ∀ᵐ ω ∂μ,
      (∀ j : Fin U.signal.r, 1 < U.signal.θ j →
        Tendsto (fun n => U.lam n ω (j.val + 1)) atTop
          (𝓝 (rhoReal (U.signal.θ j)))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n => U.lam n ω (mU + k)) atTop (𝓝 2)) := by
    simpa [mU] using hScaled
  filter_upwards [hScaled'] with ω hω
  constructor
  · intro j hj
    have hUj : 1 < U.signal.θ j := by
      have hcpos : 0 < (M.noise.σ)⁻¹ := inv_pos.mpr M.noise.σ_pos
      have hmul := mul_lt_mul_of_pos_left hj hcpos
      have hleft : (M.noise.σ)⁻¹ * M.noise.σ = 1 := inv_mul_cancel₀ M.noise.σ_pos.ne'
      rw [hleft] at hmul
      simpa [U, FactorModel.unitScaleModel, FactorModel.unitScaleSignal] using hmul
    have hLimitU := hω.1 j hUj
    have hEqEv : ∀ᶠ n : ℕ in atTop,
        U.lam n ω (j.val + 1) =
          (M.noise.σ)⁻¹ * M.lam n ω (j.val + 1) := by
      filter_upwards [eventually_ge_atTop (j.val + 1)] with n hn
      have hjn : j.val + 1 - 1 < n := by omega
      simpa using FactorModel.unitScale_lam M n ω (j.val + 1) hjn
    have hMul : Tendsto
        (fun n => (M.noise.σ)⁻¹ * M.lam n ω (j.val + 1)) atTop
        (𝓝 (rhoReal (U.signal.θ j))) :=
      Tendsto.congr' hEqEv hLimitU
    have hOrigMul := hMul.const_mul M.noise.σ
    have hEqOrig : ∀ᶠ n : ℕ in atTop,
        M.noise.σ * ((M.noise.σ)⁻¹ * M.lam n ω (j.val + 1)) =
          M.lam n ω (j.val + 1) := by
      filter_upwards with n
      rw [← mul_assoc, mul_inv_cancel₀ M.noise.σ_pos.ne', one_mul]
    have hOrig := Tendsto.congr' hEqOrig hOrigMul
    have hθ0 : 0 < M.signal.θ j := lt_trans M.noise.σ_pos hj
    have hAlgebra : M.noise.σ * rhoReal (U.signal.θ j) =
        M.signal.θ j + M.noise.σ ^ 2 / M.signal.θ j := by
      simp only [rhoReal, U, FactorModel.unitScaleModel, FactorModel.unitScaleSignal]
      field_simp [M.noise.σ_pos.ne', hθ0.ne']
    rw [hAlgebra] at hOrig
    exact hOrig
  · intro k hk
    have hLimitU : Tendsto (fun n => U.lam n ω (mU + k)) atTop (𝓝 2) := hω.2 k hk
    rw [hmU] at hLimitU
    have hEqEv : ∀ᶠ n : ℕ in atTop,
        U.lam n ω (m + k) = (M.noise.σ)⁻¹ * M.lam n ω (m + k) := by
      filter_upwards [eventually_ge_atTop (m + k)] with n hn
      have hq : m + k - 1 < n := by omega
      have hEq := FactorModel.unitScale_lam M n ω (m + k) hq
      simpa [U] using hEq
    have hMul : Tendsto
        (fun n => (M.noise.σ)⁻¹ * M.lam n ω (m + k)) atTop (𝓝 2) :=
      Tendsto.congr' hEqEv hLimitU
    have hOrigMul := hMul.const_mul M.noise.σ
    have hEqOrig : ∀ᶠ n : ℕ in atTop,
        M.noise.σ * ((M.noise.σ)⁻¹ * M.lam n ω (m + k)) =
          M.lam n ω (m + k) := by
      filter_upwards with n
      rw [← mul_assoc, mul_inv_cancel₀ M.noise.σ_pos.ne', one_mul]
    have hOrig := Tendsto.congr' hEqOrig hOrigMul
    have hTarget : M.noise.σ * 2 = 2 * M.noise.σ := by ring
    rw [hTarget] at hOrig
    exact hOrig

#print axioms theorem_3_2

end SkewSymmetricFactors
