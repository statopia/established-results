import Mathlib

/-!
# Bayesian inference for logistic models using Pólya–Gamma latent variables

Polson, Scott and Windle, Theorem 1. The distribution is the law of
the independent gamma series in Definition 1. The proof uses the
Laplace transform in (3) and the exponential tilt in (5).
-/

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology Polynomial

noncomputable section

namespace PolyaGamma

/-- The denominator in Definition 1, using index `n = k - 1`. -/
def rate (c : ℝ) (n : ℕ) : ℝ :=
  2 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + c ^ 2 / 2

lemma rate_pos (c : ℝ) (n : ℕ) : 0 < rate c n := by
  unfold rate
  positivity

lemma summable_rate_inv (c : ℝ) : Summable (fun n ↦ 1 / rate c n) := by
  have h : Summable (fun n : ℕ ↦ (2 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    simpa [Nat.cast_add] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine h.of_nonneg_of_le (fun n ↦ one_div_nonneg.mpr (rate_pos c n).le) (fun n ↦ ?_)
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (rate_pos c n) (by positivity)]
  have hp := Real.pi_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hq : ((n : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1 / 2) ^ 2 := by
    nlinarith
  have hr : 2 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 ≤ rate c n := by
    unfold rate
    exact le_add_of_nonneg_right (by positivity)
  calc
    1 * ((n : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1 / 2) ^ 2 := by simpa using hq
    _ = 2 / Real.pi ^ 2 * (2 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2) := by
      field_simp; ring
    _ ≤ 2 / Real.pi ^ 2 * rate c n := mul_le_mul_of_nonneg_left hr (by positivity)

private lemma gamma_nonneg_ae {b : ℝ} : ∀ᵐ x ∂gammaMeasure b 1, 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le, gammaMeasure]
  exact (withDensity_apply _ measurableSet_Iio).trans
    (lintegral_gammaPDF_of_nonpos le_rfl)

private lemma integral_gamma {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure b 1 =
      ∫ x in Ioi 0, gammaPDFReal b 1 x * f x := by
  nth_rw 1 [← Measure.restrict_eq_self_of_ae_mem (s := Ici 0) (gamma_nonneg_ae (b := b))]
  change ∫ x in Ici (0 : ℝ), f x ∂volume.withDensity
      (fun x ↦ ENNReal.ofReal (gammaPDFReal b 1 x)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    ((measurable_gammaPDFReal b 1).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f measurableSet_Ici,
    integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hb one_pos x)]

/-- Laplace transform of the unit-rate gamma variables in Definition 1. -/
lemma gamma_laplace {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    (∫ x, exp (-(s * x)) ∂gammaMeasure b 1) = (1 + s) ^ (-b) := by
  rw [integral_gamma hb]
  calc
    _ = ∫ x in Ioi (0 : ℝ), (1 / Gamma b) * (x ^ (b - 1) * exp (-((1+s) * x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      simp only [gammaPDFReal, if_pos (le_of_lt hx), one_rpow, one_mul]
      rw [mul_assoc, mul_assoc, ← exp_add]
      congr 3
      ring
    _ = _ := by
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hb (by positivity),
        ← mul_assoc, mul_comm (1 / Gamma b), mul_assoc, one_div_mul_cancel
          (Gamma_pos_of_pos hb).ne', mul_one, one_div, inv_rpow (by positivity), rpow_neg
          (by positivity)]

private lemma gamma_lintegral_first {b : ℝ} (hb : 0 < b) :
    (∫⁻ x, ENNReal.ofReal x ∂gammaMeasure b 1) = ENNReal.ofReal b := by
  change (∫⁻ x, ENNReal.ofReal x ∂volume.withDensity
      (fun x ↦ ENNReal.ofReal (gammaPDFReal b 1 x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
      ((measurable_gammaPDFReal b 1).ennreal_ofReal) (by fun_prop)]
  calc
    _ = ∫⁻ x : ℝ, ENNReal.ofReal b * gammaPDF (b + 1) 1 x := by
      apply lintegral_congr_ae
      have hzero : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
        simpa using (countable_singleton (0 : ℝ)).ae_notMem volume
      filter_upwards [hzero] with x hx
      change gammaPDF b 1 x * ENNReal.ofReal x = _
      rcases lt_or_gt_of_ne hx with hx | hx
      · simp [gammaPDF_of_neg hx]
      · simp only [gammaPDF_of_nonneg hx.le, one_rpow, one_mul,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Gamma b * x ^ (b - 1) * exp (-x)),
          ← ENNReal.ofReal_mul hb.le, Gamma_add_one hb.ne', add_sub_cancel_right]
        congr 1
        have hpow : x ^ (b - 1) * x = x ^ b := by
          rw [← rpow_add_one hx.ne', sub_add_cancel]
        calc
          _ = (1 / Gamma b) * (x ^ (b - 1) * x) * exp (-x) := by ring
          _ = _ := by rw [hpow]; field_simp [hb.ne', (Gamma_pos_of_pos hb).ne']
    _ = _ := by
      have hm : Measurable (gammaPDF (b + 1) 1) :=
        (measurable_gammaPDFReal _ _).ennreal_ofReal
      rw [lintegral_const_mul _ hm,
        lintegral_gammaPDF_eq_one (by positivity) one_pos, mul_one]

/-- Canonical probability space for the independent gamma sequence. -/
def gammaSequence (b : ℝ) : Measure (ℕ → ℝ) :=
  infinitePi (fun _ : ℕ ↦ gammaMeasure b 1)

private lemma gammaCoordinate_indep {b : ℝ} (hb : 0 < b) :
    iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i) (gammaSequence b) := by
  letI : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ gammaMeasure b 1)
    (X := fun _ ↦ id) (fun _ ↦ measurable_id)

private lemma gammaCoordinate_map {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (gammaSequence b).map (fun x ↦ x n) = gammaMeasure b 1 := by
  letI : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  exact infinitePi_map_eval (fun _ : ℕ ↦ gammaMeasure b 1) n

private lemma gammaSequence_probability {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (gammaSequence b) :=
  (gammaCoordinate_indep hb).isProbabilityMeasure

/-- A nonnegative representative of the gamma series in Definition 1. -/
def series (c : ℝ) (x : ℕ → ℝ) : ℝ :=
  (∑' n, ENNReal.ofReal (x n / rate c n)).toReal

@[fun_prop] lemma measurable_series (c : ℝ) : Measurable (series c) :=
  (Measurable.ennreal_tsum (fun n ↦ by fun_prop)).ennreal_toReal

/-- The law of the gamma series of Definition 1. -/
def pg (b c : ℝ) : Measure ℝ := (gammaSequence b).map (series c)

lemma pg_probability {b : ℝ} (hb : 0 < b) (c : ℝ) : IsProbabilityMeasure (pg b c) := by
  letI := gammaSequence_probability hb
  exact isProbabilityMeasure_map (measurable_series c).aemeasurable

lemma pg_nonneg (b c : ℝ) : ∀ᵐ x ∂pg b c, 0 ≤ x := by
  rw [pg, ae_map_iff (measurable_series c).aemeasurable measurableSet_Ici]
  exact ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg

private lemma gammaSeries_finite_ae {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∀ᵐ x ∂gammaSequence b, (∑' n, ENNReal.ofReal (x n / rate c n)) < ∞ := by
  have hm (n : ℕ) : Measurable (fun x : ℕ → ℝ ↦ ENNReal.ofReal (x n / rate c n)) := by
    fun_prop
  have hfinite : (∫⁻ x, ∑' n, ENNReal.ofReal (x n / rate c n) ∂gammaSequence b) ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (hm n).aemeasurable)]
    have hi (n : ℕ) :
        (∫⁻ x, ENNReal.ofReal (x n / rate c n) ∂gammaSequence b) =
          ENNReal.ofReal (b * (1 / rate c n)) := by
      rw [← lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal (y / rate c n))
        (by fun_prop) (measurable_pi_apply n), gammaCoordinate_map hb]
      simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (rate_pos c n).le)]
      rw [lintegral_const_mul _ (by fun_prop), gamma_lintegral_first hb,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (rate_pos c n).le), mul_one, mul_comm]
    simpa only [hi] using ((summable_rate_inv c).mul_left b).tsum_ofReal_ne_top
  exact ae_lt_top (Measurable.ennreal_tsum hm) hfinite

private lemma gammaCoordinates_nonneg_ae {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂gammaSequence b, ∀ n : ℕ, 0 ≤ x n := by
  rw [ae_all_iff]
  intro n
  rw [← ae_map_iff (measurable_pi_apply n).aemeasurable measurableSet_Ici, gammaCoordinate_map hb]
  exact gamma_nonneg_ae

/-- The series converges almost surely to the real sum in Definition 1. -/
lemma gammaSeries_hasSum {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∀ᵐ x ∂gammaSequence b, HasSum (fun n ↦ x n / rate c n) (series c x) := by
  filter_upwards [gammaSeries_finite_ae hb c, gammaCoordinates_nonneg_ae hb] with x hx hn
  rw [series, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simpa only [ENNReal.toReal_ofReal (div_nonneg (hn _) (rate_pos c _).le)]
    using ENNReal.hasSum_toReal hx.ne

/-- Laplace transform of a measure on the nonnegative half line. -/
def laplace (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, exp (-(t * x)) ∂μ

private lemma partial_laplace {b : ℝ} (hb : 0 < b) (c : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (N : ℕ) :
    (∫ x, exp (-(t * ∑ n ∈ Finset.range N, x n / rate c n)) ∂gammaSequence b) =
      ∏ n ∈ Finset.range N, (1 + t / rate c n) ^ (-b) := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp_rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  have hi : iIndepFun (fun (i : Fin N) (x : ℕ → ℝ) ↦ x i.val) (gammaSequence b) :=
    iIndepFun.precomp (g := (Fin.val : Fin N → ℕ)) Fin.val_injective (gammaCoordinate_indep hb)
  have hprod := hi.integral_fun_prod_comp
    (f := fun (i : Fin N) (x : ℝ) ↦ exp (-(t * (x / rate c i.val))))
    (fun i ↦ (measurable_pi_apply i.val).aemeasurable)
    (fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
  rw [hprod]
  congr with i
  rw [← integral_map (φ := fun x : ℕ → ℝ ↦ x i)
    (f := fun x : ℝ ↦ exp (-(t * (x / rate c i))))
    (measurable_pi_apply i.val).aemeasurable (by fun_prop), gammaCoordinate_map hb]
  have heq (x : ℝ) : t * (x / rate c i) = (t / rate c i) * x := by ring
  simp_rw [heq]
  exact gamma_laplace hb (div_nonneg ht (rate_pos c i).le)

/-- The product of the independent gamma Laplace factors converges to the
Laplace transform of the series. -/
lemma laplace_product {b : ℝ} (hb : 0 < b) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, (1 + t / rate c n) ^ (-b))
      atTop (𝓝 (laplace (pg b c) t)) := by
  letI := gammaSequence_probability hb
  simp_rw [← partial_laplace hb c ht]
  rw [laplace, pg, integral_map (measurable_series c).aemeasurable (by fun_prop)]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
  · intro N
    apply Measurable.aestronglyMeasurable
    have hm (i : ℕ) : Measurable (fun x : ℕ → ℝ ↦ x i / rate c i) := by fun_prop
    exact ((Finset.measurable_sum _ (fun i _ ↦ hm i)).const_mul t).neg.exp
  · exact integrable_const _
  · intro N
    filter_upwards [gammaCoordinates_nonneg_ae hb] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ht (Finset.sum_nonneg fun i _ ↦
      div_nonneg (hx i) (rate_pos c i).le))
  · filter_upwards [gammaSeries_hasSum hb c] with x hx
    exact (hx.tendsto_sum_nat.const_mul t).neg.rexp

private def sineFactor (u : ℝ) (n : ℕ) : ℂ :=
  1 + sineTerm (((u / Real.pi : ℝ) : ℂ) * Complex.I) n

private lemma sineFactor_eq (u : ℝ) (n : ℕ) :
    sineFactor u n = ((1 + (u / Real.pi) ^ 2 / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
  unfold sineFactor sineTerm
  push_cast
  rw [mul_pow, Complex.I_sq]
  ring

private lemma sineFactor_tprod {u : ℝ} (hu : u ≠ 0) :
    (∏' n, sineFactor u n) = ((Real.sinh u / u : ℝ) : ℂ) := by
  have harg : (((u / Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hu Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul :
      (Real.pi : ℂ) * (((u / Real.pi : ℝ) : ℂ) * Complex.I) = (u : ℂ) * Complex.I := by
    push_cast
    rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  have hlim := tendsto_euler_sin_prod' harg
  rw [hmul, Complex.sin_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero] at hlim
  push_cast
  exact tendsto_nhds_unique (multipliable_sineTerm _).tendsto_prod_tprod_nat hlim

private lemma sineFactor_odd (u : ℝ) (n : ℕ) :
    sineFactor (2 * u) (2 * n + 1) = sineFactor u n := by
  rw [sineFactor_eq, sineFactor_eq]
  apply congrArg Complex.ofReal
  push_cast
  rw [show 2 * (n : ℝ) + 1 + 1 = 2 * (↑n + 1) by ring,
    show 2 * u / Real.pi = 2 * (u / Real.pi) by ring, mul_pow, mul_pow,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ^ 2 ≠ 0)]

private lemma sineFactor_prod_split (u : ℝ) (N : ℕ) :
    (∏ n ∈ Finset.range (2 * N), sineFactor (2 * u) n) =
      (∏ n ∈ Finset.range N, sineFactor (2 * u) (2 * n)) *
        (∏ n ∈ Finset.range N, sineFactor u n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, ih, sineFactor_odd,
      Finset.prod_range_succ, Finset.prod_range_succ]
    ring

/-- Weierstrass product in (3). Split Euler's sine product at an imaginary
argument into its even and odd denominator factors. -/
lemma cosh_product {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N,
      (1 + (2 * u / Real.pi) ^ 2 / (2 * (n : ℝ) + 1) ^ 2)) atTop (𝓝 (cosh u)) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  have hSine (v : ℝ) (hv : v ≠ 0) :
      Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, sineFactor v n) atTop
        (𝓝 ((sinh v / v : ℝ) : ℂ)) := by
    rw [← sineFactor_tprod hv]
    exact (multipliable_sineTerm _).tendsto_prod_tprod_nat
  have hN : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by change N ≤ 2 * N; omega) tendsto_id
  have hp : 0 < sinh u / u := div_pos (Real.sinh_pos_iff.mpr hu) hu
  have hratio := ((hSine (2 * u) (by positivity)).comp hN).div
    (hSine u hu.ne') (Complex.ofReal_ne_zero.mpr hp.ne')
  have hc : (((sinh (2 * u) / (2 * u) : ℝ) : ℂ) / ((sinh u / u : ℝ) : ℂ)) =
      (cosh u : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_inj, sinh_two_mul]
    field_simp [hu.ne', (Real.sinh_pos_iff.mpr hu).ne']
  rw [hc] at hratio
  have hlim : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, sineFactor (2 * u) (2 * n))
      atTop (𝓝 (cosh u : ℂ)) := by
    refine hratio.congr (fun N ↦ ?_)
    change (∏ n ∈ Finset.range (2 * N), sineFactor (2 * u) n) /
      (∏ n ∈ Finset.range N, sineFactor u n) = _
    rw [sineFactor_prod_split, mul_div_cancel_right₀]
    exact Finset.prod_ne_zero_iff.mpr (fun n _ ↦ by
      rw [sineFactor_eq]
      exact Complex.ofReal_ne_zero.mpr (by positivity))
  have hreal := (Complex.continuous_re.tendsto (cosh u : ℂ)).comp hlim
  simpa only [Function.comp_apply, sineFactor_eq, Nat.cast_mul, Nat.cast_ofNat,
    ← Complex.ofReal_prod, Complex.ofReal_re] using hreal

private lemma rate_product {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N, (1 + t / rate 0 n)) atTop
      (𝓝 (cosh (sqrt (t / 2)))) := by
  have h := cosh_product (sqrt_nonneg (t / 2))
  refine h.congr (fun N ↦ Finset.prod_congr rfl (fun n _ ↦ ?_))
  have hs := sq_sqrt (show 0 ≤ t / 2 by positivity)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold rate
  rw [div_pow, mul_pow, hs]
  field_simp
  ring

/-- Equations (3) and (6), with both laws defined by the gamma series. -/
lemma pg_laplace {b : ℝ} (hb : 0 < b) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    laplace (pg b c) t =
      (cosh (sqrt ((c ^ 2 / 2 + t) / 2)) / cosh (sqrt ((c ^ 2 / 2) / 2))) ^ (-b) := by
  have h₁ := rate_product (show 0 ≤ c ^ 2 / 2 + t by positivity)
  have h₂ := rate_product (show 0 ≤ c ^ 2 / 2 by positivity)
  have hratio := h₁.div h₂ (cosh_pos _).ne'
  have hpos : 0 < cosh (sqrt ((c ^ 2 / 2 + t) / 2)) / cosh (sqrt ((c ^ 2 / 2) / 2)) :=
    div_pos (cosh_pos _) (cosh_pos _)
  refine tendsto_nhds_unique (laplace_product hb c ht)
    (((continuousAt_rpow_const _ (-b) (.inl hpos.ne')).tendsto.comp hratio).congr ?_)
  intro N
  change ((∏ n ∈ Finset.range N, (1 + (c ^ 2 / 2 + t) / rate 0 n)) /
    (∏ n ∈ Finset.range N, (1 + c ^ 2 / 2 / rate 0 n))) ^ (-b) = _
  rw [← Finset.prod_div_distrib, ← finset_prod_rpow _ _
    (fun n _ ↦ div_nonneg (by have := rate_pos 0 n; positivity)
      (by have := rate_pos 0 n; positivity))]
  apply Finset.prod_congr rfl
  intro n _
  congr 1
  have hr := rate_pos 0 n
  have hc := rate_pos c n
  have hrate : rate c n = rate 0 n + c ^ 2 / 2 := by simp [rate]
  rw [hrate]
  field_simp
  ring

private abbrev UnitInterval := Set.Icc (0 : ℝ) 1

private lemma continuous_average (μ : Measure UnitInterval) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(UnitInterval, ℝ) ↦ ∫ x, f x ∂μ) := by
  apply (show LipschitzWith 1 (fun f : C(UnitInterval, ℝ) ↦ ∫ x, f x ∂μ) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hi (k : C(UnitInterval, ℝ)) : Integrable k μ :=
    k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace k)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← integral_sub (hi f) (hi g)]
  simpa using norm_integral_le_of_norm_le_const
    (μ := μ) (ae_of_all μ (fun x ↦ ContinuousMap.norm_coe_le_norm (f - g) x))

private lemma measure_eq_of_unitInterval_moments {μ ν : Measure UnitInterval}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, (∫ x, (x : ℝ) ^ n ∂μ) = ∫ x, (x : ℝ) ^ n ∂ν) : μ = ν := by
  have hp (p : ℝ[X]) :
      (∫ x : UnitInterval, p.eval (x : ℝ) ∂μ) = ∫ x : UnitInterval, p.eval (x : ℝ) ∂ν := by
    have hi (σ : Measure UnitInterval) [IsFiniteMeasure σ] (n : ℕ) :
        Integrable (fun x : UnitInterval ↦ p.coeff n * (x : ℝ) ^ n) σ :=
      ((continuous_const : Continuous (fun _ : UnitInterval ↦ p.coeff n)).mul
        (continuous_subtype_val.pow n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [Polynomial.eval_eq_sum_range, integral_finset_sum _ (fun i _ ↦ hi _ i),
      integral_const_mul, h]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let E : Set C(UnitInterval, ℝ) := {g | (∫ x, g x ∂μ) = ∫ x, g x ∂ν}
  have hclosed : IsClosed E := isClosed_eq (continuous_average μ) (continuous_average ν)
  have hsub : (polynomialFunctions (Icc (0 : ℝ) 1) : Set C(UnitInterval, ℝ)) ⊆ E := by
    rw [polynomialFunctions_coe]
    rintro g ⟨p, rfl⟩
    exact hp p
  have hmem : f.toContinuousMap ∈
      closure (polynomialFunctions (Icc (0 : ℝ) 1) : Set C(UnitInterval, ℝ)) :=
    continuousMap_mem_polynomialFunctions_closure 0 1 _
  exact closure_minimal hsub hclosed hmem

private def expCoordinate (x : ℝ) : UnitInterval :=
  ⟨exp (-max x 0), (exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private lemma measurable_expCoordinate : Measurable expCoordinate := by
  apply Measurable.subtype_mk
  fun_prop

private def undoExp (x : UnitInterval) : ℝ := -log x

private lemma measurable_undoExp : Measurable undoExp := by
  exact (Real.measurable_log.comp measurable_subtype_coe).neg

/-- Uniqueness used when inverting the Laplace transforms of the gamma
convolution and the exponential tilt. -/
lemma measure_eq_of_laplace {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ t ≥ 0, laplace μ t = laplace ν t) : μ = ν := by
  letI : IsProbabilityMeasure (μ.map expCoordinate) :=
    isProbabilityMeasure_map measurable_expCoordinate.aemeasurable
  letI : IsProbabilityMeasure (ν.map expCoordinate) :=
    isProbabilityMeasure_map measurable_expCoordinate.aemeasurable
  have hm (σ : Measure ℝ) (hs : ∀ᵐ x ∂σ, 0 ≤ x) (n : ℕ) :
      (∫ x : UnitInterval, (x : ℝ) ^ n ∂σ.map expCoordinate) = laplace σ n := by
    rw [integral_map measurable_expCoordinate.aemeasurable (by fun_prop), laplace]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    simp only [expCoordinate, max_eq_left hx, ← exp_nat_mul, mul_neg]
  have heq : μ.map expCoordinate = ν.map expCoordinate := by
    apply measure_eq_of_unitInterval_moments
    intro n
    rw [hm μ hμ, hm ν hν, h _ (Nat.cast_nonneg n)]
  have hundo (σ : Measure ℝ) (hs : ∀ᵐ x ∂σ, 0 ≤ x) :
      (σ.map expCoordinate).map undoExp = σ := by
    rw [map_map measurable_undoExp measurable_expCoordinate]
    nth_rw 2 [← map_id (μ := σ)]
    apply Measure.map_congr
    filter_upwards [hs] with x hx
    simp [undoExp, expCoordinate, max_eq_left hx]
  rw [← hundo μ hμ, heq, hundo ν hν]

/-- The last equality in (3). -/
lemma pg_zero_laplace {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    laplace (pg b 0) t = (cosh (sqrt (t / 2))) ^ (-b) := by
  simpa using pg_laplace hb 0 ht

private lemma cosh_sqrt_tilt (c : ℝ) :
    cosh (sqrt ((c ^ 2 / 2) / 2)) = cosh (c / 2) := by
  rw [show c ^ 2 / 2 / 2 = (c / 2) ^ 2 by ring, sqrt_sq_eq_abs]
  exact cosh_abs _

/-- The normalizing constant of the exponential tilt in (5). -/
lemma tilt_normalizer {b : ℝ} (hb : 0 < b) (c : ℝ) :
    laplace (pg b 0) (c ^ 2 / 2) = cosh (c / 2) ^ (-b) := by
  rw [pg_zero_laplace hb (by positivity), cosh_sqrt_tilt]

private lemma integrable_laplace_kernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ exp (-(t * x))) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht hx)

/-- The normalized exponential tilt in (5), expressed as a density with
respect to the base law. -/
def tiltedPG (b c : ℝ) : Measure ℝ :=
  (pg b 0).withDensity
    (fun x ↦ ENNReal.ofReal (exp (-(c ^ 2 / 2 * x)) / laplace (pg b 0) (c ^ 2 / 2)))

private lemma tiltedPG_probability {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IsProbabilityMeasure (tiltedPG b c) := by
  letI := pg_probability hb 0
  have hpos : 0 < laplace (pg b 0) (c ^ 2 / 2) := by
    rw [tilt_normalizer hb]
    exact rpow_pos_of_pos (cosh_pos _) _
  refine ⟨?_⟩
  rw [tiltedPG, withDensity_apply _ MeasurableSet.univ, restrict_univ]
  have hi := integrable_laplace_kernel (pg_nonneg b 0) (show 0 ≤ c ^ 2 / 2 by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
    (ae_of_all _ fun _ ↦ div_nonneg (exp_pos _).le hpos.le), integral_div]
  change ENNReal.ofReal (laplace (pg b 0) (c ^ 2 / 2) / laplace (pg b 0) (c ^ 2 / 2)) = 1
  rw [div_self hpos.ne', ENNReal.ofReal_one]

private lemma tiltedPG_laplace {b : ℝ} (hb : 0 < b) (c : ℝ) (t : ℝ) :
    laplace (tiltedPG b c) t =
      laplace (pg b 0) (c ^ 2 / 2 + t) / laplace (pg b 0) (c ^ 2 / 2) := by
  have hpos : 0 < laplace (pg b 0) (c ^ 2 / 2) := by
    rw [tilt_normalizer hb]
    exact rpow_pos_of_pos (cosh_pos _) _
  rw [laplace, tiltedPG, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  change (∫ x, _ ∂pg b 0) =
    (∫ x, exp (-((c ^ 2 / 2 + t) * x)) ∂pg b 0) / laplace (pg b 0) (c ^ 2 / 2)
  rw [← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hpos.le), smul_eq_mul,
    div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

/-- Equation (5) identifies the tilted measure with Definition 1. -/
lemma exponential_tilt {b : ℝ} (hb : 0 < b) (c : ℝ) : tiltedPG b c = pg b c := by
  letI := tiltedPG_probability hb c
  letI := pg_probability hb c
  apply measure_eq_of_laplace
  · exact (withDensity_absolutelyContinuous _ _).ae_le (pg_nonneg b 0)
  · exact pg_nonneg b c
  · intro t ht
    rw [tiltedPG_laplace hb, pg_zero_laplace hb (by positivity),
      pg_zero_laplace hb (by positivity), pg_laplace hb c ht, div_rpow (cosh_pos _).le (cosh_pos _).le]

private abbrev positiveVolume : Measure ℝ := volume.restrict (Ioi 0)

/-- A version of the Lebesgue density on the positive half-line. -/
structure IsPositiveDensity (p : ℝ → ℝ) (μ : Measure ℝ) : Prop where
  measurable : Measurable p
  nonneg : ∀ᵐ x ∂positiveVolume, 0 ≤ p x
  withDensity_eq : positiveVolume.withDensity (fun x ↦ ENNReal.ofReal (p x)) = μ

private def seriesTail (c : ℝ) (y : ℕ → ℝ) : ℝ :=
  (∑' n, ENNReal.ofReal (y n / rate c (n + 1))).toReal

private lemma measurable_seriesTail (c : ℝ) : Measurable (seriesTail c) :=
  (Measurable.ennreal_tsum (fun n ↦ by fun_prop)).ennreal_toReal

private lemma head_indep_tail {b : ℝ} (hb : 0 < b) :
    IndepFun (fun x : ℕ → ℝ ↦ x 0) (fun x n ↦ x (n + 1)) (gammaSequence b) := by
  letI := gammaSequence_probability hb
  apply IndepFun.indepFun_process (measurable_pi_apply 0).aemeasurable
    (fun n ↦ measurable_pi_apply (n + 1))
  intro I
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let J := I.map e
  have hd : Disjoint ({0} : Finset ℕ) J := by
    rw [Finset.disjoint_singleton_left]
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact Nat.succ_ne_zero i hi
  let j (i : I) : J := ⟨i.val + 1, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩
  exact (iIndepFun.indepFun_finset {0} J hd (gammaCoordinate_indep hb)
    (fun n ↦ measurable_pi_apply n)).comp
      (measurable_pi_apply ⟨0, Finset.mem_singleton_self _⟩)
      (measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (j i)))

/-- The independent first gamma summand gives absolute continuity of the series. -/
lemma pg_absolutelyContinuous {b : ℝ} (hb : 0 < b) (c : ℝ) : pg b c ≪ volume := by
  letI := gammaSequence_probability hb
  let X (x : ℕ → ℝ) := x 0 * (rate c 0)⁻¹
  let Y (x : ℕ → ℝ) := seriesTail c (fun n ↦ x (n + 1))
  have hX : Measurable X := by unfold X; fun_prop
  have hY : Measurable Y := (measurable_seriesTail c).comp
    (measurable_pi_iff.mpr (fun n ↦ measurable_pi_apply (n + 1)))
  have hi : IndepFun Y X (gammaSequence b) :=
    ((head_indep_tail hb).comp
      (by fun_prop : Measurable (fun z : ℝ ↦ z * (rate c 0)⁻¹)) (measurable_seriesTail c)).symm
  have hsum : series c =ᵐ[gammaSequence b] Y + X := by
    filter_upwards [gammaSeries_finite_ae hb c, gammaCoordinates_nonneg_ae hb] with x hx hn
    rw [tsum_eq_zero_add' ENNReal.summable] at hx
    have htail : (∑' n, ENNReal.ofReal (x (n + 1) / rate c (n + 1))) ≠ ∞ :=
      ENNReal.add_ne_top.mp hx.ne |>.2
    simp only [series, X, Y, seriesTail, Pi.add_apply]
    rw [tsum_eq_zero_add' ENNReal.summable, ENNReal.toReal_add ENNReal.ofReal_ne_top htail,
      ENNReal.toReal_ofReal (div_nonneg (hn 0) (rate_pos c 0).le), div_eq_mul_inv, add_comm]
  rw [pg, Measure.map_congr hsum, hi.map_add_eq_map_conv_map hY hX]
  letI : IsProbabilityMeasure ((gammaSequence b).map X) := isProbabilityMeasure_map hX.aemeasurable
  apply conv_absolutelyContinuous
  have hscale : Measurable (fun z : ℝ ↦ z * (rate c 0)⁻¹) := by fun_prop
  have h₀ : (gammaSequence b).map X =
      (gammaMeasure b 1).map (fun z ↦ z * (rate c 0)⁻¹) := by
    rw [← gammaCoordinate_map hb 0, map_map hscale (measurable_pi_apply 0)]
    rfl
  rw [h₀]
  have hn := inv_ne_zero (rate_pos c 0).ne'
  have ha := (measurableEmbedding_mulRight₀ hn).absolutelyContinuous_map
    (withDensity_absolutelyContinuous volume (gammaPDF b 1))
  rw [Real.map_volume_mul_right hn] at ha
  refine ha.trans ?_
  intro s hs
  simp [Measure.smul_apply, hs]

/-- The gamma-series law admits a real density on the positive half-line. -/
lemma pg_exists_density {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∃ p, IsPositiveDensity p (pg b c) := by
  letI := pg_probability hb c
  have ha := pg_absolutelyContinuous hb c
  have hpos : ∀ᵐ x ∂pg b c, x ∈ Ioi (0 : ℝ) := by
    filter_upwards [pg_nonneg b c, ha.ae_le (volume.ae_ne (0 : ℝ))] with x hx hn
    exact lt_of_le_of_ne hx hn.symm
  have hac : pg b c ≪ positiveVolume := by
    simpa only [Measure.restrict_eq_self_of_ae_mem hpos] using ha.restrict (Ioi 0)
  let f := (pg b c).rnDeriv positiveVolume
  refine ⟨fun x ↦ (f x).toReal, (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    ae_of_all _ (fun _ ↦ ENNReal.toReal_nonneg), ?_⟩
  rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top (pg b c) positiveVolume] with x hx
  exact ENNReal.ofReal_toReal hx.ne

/-- The integral in (7), also used as the denominator of the conditional density. -/
def mixtureIntegral (p : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  ∫ ω in Ioi 0, exp (-(ω * ψ ^ 2 / 2)) * p ω

/-- The conditional density displayed in Theorem 1. -/
def conditionalDensity (p : ℝ → ℝ) (ψ ω : ℝ) : ℝ :=
  exp (-(ω * ψ ^ 2 / 2)) * p ω / mixtureIntegral p ψ

lemma mixtureIntegral_eq_laplace {p : ℝ → ℝ} {b : ℝ}
    (hp : IsPositiveDensity p (pg b 0)) (ψ : ℝ) :
    mixtureIntegral p ψ = laplace (pg b 0) (ψ ^ 2 / 2) := by
  rw [laplace, ← hp.withDensity_eq, integral_withDensity_eq_integral_toReal_smul
    hp.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp.nonneg] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm (p x)]
  congr 2
  ring

/-- The hyperbolic-cosine rewrite at the start of the proof of (7). -/
lemma logistic_cosh (a b ψ : ℝ) :
    exp ψ ^ a / (1 + exp ψ) ^ b =
      2 ^ (-b) * exp ((a - b / 2) * ψ) * cosh (ψ / 2) ^ (-b) := by
  have h : 1 + exp ψ = 2 * exp (ψ / 2) * cosh (ψ / 2) := by
    rw [cosh_eq]
    calc
      1 + exp ψ = exp (ψ / 2) * (exp (ψ / 2) + exp (-(ψ / 2))) := by
        rw [mul_add, ← exp_add, ← exp_add]
        rw [show ψ / 2 + ψ / 2 = ψ by ring, add_neg_cancel, exp_zero, add_comm]
      _ = _ := by ring
  rw [h, mul_rpow (by positivity) (cosh_pos _).le, mul_rpow (by positivity) (exp_pos _).le,
    ← exp_mul, ← exp_mul, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    rpow_neg (cosh_pos _).le]
  have hexp : exp (ψ * a) = exp ((a - b / 2) * ψ) * exp (ψ / 2 * b) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hexp]
  have h₂ := rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b
  have hc := rpow_pos_of_pos (cosh_pos (ψ / 2)) b
  field_simp [h₂.ne', hc.ne', (exp_pos (ψ / 2 * b)).ne']

private lemma conditional_is_tilt {p : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hp : IsPositiveDensity p (pg b 0)) (ψ : ℝ) :
    IsPositiveDensity (conditionalDensity p ψ) (tiltedPG b ψ) := by
  have hpos : 0 < mixtureIntegral p ψ := by
    rw [mixtureIntegral_eq_laplace hp, tilt_normalizer hb]
    exact rpow_pos_of_pos (cosh_pos _) _
  have hmeas := hp.measurable
  refine ⟨by unfold conditionalDensity; fun_prop, ?_, ?_⟩
  · filter_upwards [hp.nonneg] with x hx
    exact div_nonneg (mul_nonneg (exp_pos _).le hx) hpos.le
  · unfold tiltedPG
    rw [← mixtureIntegral_eq_laplace hp, ← hp.withDensity_eq]
    rw [← withDensity_mul positiveVolume hp.measurable.ennreal_ofReal
      (g := fun x ↦ ENNReal.ofReal (exp (-(ψ ^ 2 / 2 * x)) / mixtureIntegral p ψ))
      (by fun_prop)]
    apply withDensity_congr_ae
    apply ae_of_all
    intro x
    change ENNReal.ofReal (conditionalDensity p ψ x) =
      ENNReal.ofReal (p x) * ENNReal.ofReal (exp (-(ψ ^ 2 / 2 * x)) / mixtureIntegral p ψ)
    rw [conditionalDensity,
      show -(x * ψ ^ 2 / 2) = -(ψ ^ 2 / 2 * x) by ring, mul_comm (exp _), mul_div_assoc,
      ENNReal.ofReal_mul' (div_nonneg (exp_pos _).le hpos.le)]

/-- Polson, Scott and Windle, Theorem 1. The logistic likelihood has the
Pólya–Gamma mixture representation (7), and the normalized conditional
density is that of PG(b, ψ) from Definition 1. -/
theorem theorem1 {b : ℝ} (hb : 0 < b) {p : ℝ → ℝ}
    (hp : IsPositiveDensity p (pg b 0)) (a ψ : ℝ) :
    exp ψ ^ a / (1 + exp ψ) ^ b =
        2 ^ (-b) * exp ((a - b / 2) * ψ) * mixtureIntegral p ψ ∧
      IsPositiveDensity (conditionalDensity p ψ) (pg b ψ) := by
  constructor
  · rw [logistic_cosh, mixtureIntegral_eq_laplace hp, tilt_normalizer hb]
  · rw [← exponential_tilt hb ψ]
    exact conditional_is_tilt hb hp ψ

#print axioms pg_exists_density
#print axioms theorem1

end PolyaGamma
