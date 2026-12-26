import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import LocalPolyDensity

open MeasureTheory Measure ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

namespace CLT

set_option maxHeartbeats 1000000

/-- Cubic Taylor bound for `exp` with an explicit constant on the ball of radius one. -/
lemma exists_exp_taylor_three_bound :
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ δ →
      ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ C * ‖z‖ ^ 3 := by
  refine ⟨(1 : ℝ) / 3, by norm_num, 1, by norm_num, ?_⟩
  intro z hz
  have hbound := Complex.exp_bound' (x := z) (n := 3) (by
    have hz' : ‖z‖ / (4 : ℝ) ≤ (1 : ℝ) / 4 := by
      nlinarith [norm_nonneg z]
    norm_num at hz'
    exact hz'.trans (by norm_num))
  have hsum : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) =
      1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hbound
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have hnorm : ‖z ^ 3‖ = ‖z‖ ^ 3 := norm_pow z 3
  calc
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
        ≤ ‖z‖ ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) * 2 := hbound
    _ = (1 / 3 : ℝ) * ‖z‖ ^ 3 := by rw [hfac]; ring

lemma charFun_map_eq_integral_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ} (hg : Measurable g) (t : ℝ) :
    charFun (μ.map g) t = ∫ x, Complex.exp (((t * g x : ℝ) : ℂ) * Complex.I) ∂μ := by
  calc
    charFun (μ.map g) t
        = ∫ y, Complex.exp (t * y * Complex.I) ∂(μ.map g) := by
            exact charFun_apply_real t
    _ = ∫ x, Complex.exp (t * g x * Complex.I) ∂μ := by
            exact integral_map hg.aemeasurable (by fun_prop)
    _ = ∫ x, Complex.exp (((t * g x : ℝ) : ℂ) * Complex.I) ∂μ := by
            apply integral_congr_ae
            filter_upwards with x
            congr 1
            push_cast
            ring

/-- Taylor expansion of the characteristic function of a centered bounded real random
variable, with an explicit cubic remainder. -/
lemma charFun_sub_quadratic_bound
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hmean : ∫ x, g x ∂μ = 0)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) (hB0 : 0 ≤ B)
    {C δ u : ℝ} (hC0 : 0 ≤ C) (hδpos : 0 < δ)
    (hTaylor : ∀ z : ℂ, ‖z‖ ≤ δ →
      ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ C * ‖z‖ ^ 3)
    (hu : |u| * B ≤ δ) :
    ‖charFun (μ.map g) u - (1 - (u ^ 2 / 2) * variance g μ)‖ ≤
      C * |u| ^ 3 * (B * variance g μ) := by
  let z : ℝ → ℂ := fun x => ((u * g x : ℝ) : ℂ) * Complex.I
  let R : ℝ → ℂ := fun x =>
    Complex.exp (z x) - (1 + z x + z x ^ 2 / (2 : ℂ))
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable B (Eventually.of_forall ?_)
    intro x
    simpa [Real.norm_eq_abs] using hB x
  have hg2_meas : Measurable (fun x => g x ^ 2) := hg_meas.pow_const 2
  have hg2_int : Integrable (fun x => g x ^ 2) μ := by
    refine Integrable.of_bound hg2_meas.aestronglyMeasurable (B ^ 2) (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx : |g x| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    simpa [sq_abs] using hx
  have hreal_meas : Measurable (fun x => ((u * g x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hg_meas.const_mul u)
  have hz_meas : Measurable z := hreal_meas.mul measurable_const
  have hz_int : Integrable z μ := by
    refine Integrable.of_bound hz_meas.aestronglyMeasurable (|u| * B) (Eventually.of_forall ?_)
    intro x
    dsimp [z]
    rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg u)
  have hz2_int : Integrable (fun x => z x ^ 2) μ := by
    refine Integrable.of_bound (hz_meas.pow_const 2).aestronglyMeasurable
      ((|u| * B) ^ 2) (Eventually.of_forall ?_)
    intro x
    rw [norm_pow]
    have hzn : ‖z x‖ ≤ |u| * B := by
      dsimp [z]
      rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg u)
    exact pow_le_pow_left₀ (norm_nonneg _) hzn 2
  have hzq_int : Integrable (fun x => z x ^ 2 / (2 : ℂ)) μ := by
    have hhalf : Integrable (fun x => (1 / 2 : ℂ) * z x ^ 2) μ :=
      hz2_int.const_mul (1 / 2 : ℂ)
    refine hhalf.congr (Eventually.of_forall ?_)
    intro x
    ring
  have hexp_meas : Measurable (fun x : ℝ => Complex.exp (z x)) :=
    Complex.continuous_exp.measurable.comp hz_meas
  have hexp_int : Integrable (fun x : ℝ => Complex.exp (z x)) μ := by
    refine Integrable.of_bound hexp_meas.aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro x
    have hz_eq : z x = (↑(u * g x) : ℂ) * Complex.I := rfl
    rw [hz_eq, Complex.norm_exp_ofReal_mul_I]
  have hpoly_int : Integrable (fun x : ℝ => ((1 : ℂ) + z x) + z x ^ 2 / (2 : ℂ)) μ :=
    ((integrable_const (1 : ℂ)).add hz_int).add hzq_int
  have hR_int : Integrable R μ := by
    have hsub : Integrable (fun x => Complex.exp (z x) -
        ((1 : ℂ) + z x + z x ^ 2 / (2 : ℂ))) μ := hexp_int.sub hpoly_int
    simpa [R, add_assoc] using hsub
  have hR_eq : charFun (μ.map g) u =
      ∫ x, (((1 : ℂ) + z x) + z x ^ 2 / (2 : ℂ)) ∂μ + ∫ x, R x ∂μ := by
    rw [charFun_map_eq_integral_exp hg_meas]
    have hpt : (fun x : ℝ => Complex.exp (((u * g x : ℝ) : ℂ) * Complex.I)) =
        fun x => (((1 : ℂ) + z x) + z x ^ 2 / (2 : ℂ)) + R x := by
      funext x
      dsimp [R, z]
      ring
    rw [hpt]
    exact integral_add hpoly_int hR_int
  have hvar_eq : variance g μ = ∫ x, g x ^ 2 ∂μ := by
    rw [variance_eq_integral hg_meas.aemeasurable, hmean]
    simp
  have hlin_int : ∫ x, z x ∂μ = 0 := by
    have h1 : ∫ x, z x ∂μ = ∫ x, ((u : ℂ) * Complex.I) * (g x : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [z]
      rw [Complex.ofReal_mul]
      ring
    rw [h1, integral_const_mul, integral_complex_ofReal, hmean]
    simp
  have hsq_int : ∫ x, z x ^ 2 / (2 : ℂ) ∂μ = (((-(u ^ 2 / 2)) * variance g μ : ℝ) : ℂ) := by
    have h1 : ∫ x, z x ^ 2 / (2 : ℂ) ∂μ =
        ∫ x, (((-(u ^ 2 / 2) : ℝ) : ℂ) * (g x ^ 2 : ℂ)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [z]
      rw [mul_pow]
      simp only [Complex.I_sq]
      push_cast
      ring
    rw [h1, integral_const_mul]
    have hcast : ∫ x, (g x : ℂ) ^ 2 ∂μ = ((∫ x, g x ^ 2 ∂μ : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_pow]
      exact integral_complex_ofReal
    rw [hcast, hvar_eq]
    push_cast
    ring
  have hconst_int : ∫ _ : ℝ, (1 : ℂ) ∂μ = 1 := by simp
  have hpoly_int_eq : ∫ x, (((1 : ℂ) + z x) + z x ^ 2 / (2 : ℂ)) ∂μ =
      (((1 - (u ^ 2 / 2) * variance g μ : ℝ) : ℂ)) := by
    have h12 : ∫ x, ((1 : ℂ) + z x) ∂μ = (1 : ℂ) + ∫ x, z x ∂μ := by
      simpa using (integral_add (integrable_const (1 : ℂ)) hz_int (μ := μ))
    have hsplit : ∫ x, (((1 : ℂ) + z x) + z x ^ 2 / (2 : ℂ)) ∂μ =
        ∫ x, ((1 : ℂ) + z x) ∂μ + ∫ x, z x ^ 2 / (2 : ℂ) ∂μ := by
      simpa [Pi.add_apply] using
        (integral_add ((integrable_const (1 : ℂ)).add hz_int) hzq_int (μ := μ))
    rw [hsplit, h12, hlin_int, hsq_int]
    push_cast
    ring
  have hdiff : charFun (μ.map g) u - (1 - (u ^ 2 / 2) * variance g μ) = ∫ x, R x ∂μ := by
    rw [hR_eq, hpoly_int_eq]
    push_cast
    ring
  rw [hdiff]
  have hpoint_bound : ∀ x, ‖R x‖ ≤ C * |u| ^ 3 * (B * g x ^ 2) := by
    intro x
    have hz_norm : ‖z x‖ = |u| * |g x| := by
      dsimp [z]
      rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hz_le : ‖z x‖ ≤ δ := by
      rw [hz_norm]
      exact (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg u)).trans hu
    have ht := hTaylor (z x) hz_le
    have hz2 : |g x| ^ 2 = g x ^ 2 := by rw [sq_abs]
    have hcube : |g x| ^ 3 ≤ B * g x ^ 2 := by
      calc
        |g x| ^ 3 = |g x| * |g x| ^ 2 := by ring
        _ = |g x| * g x ^ 2 := by rw [hz2]
        _ ≤ B * g x ^ 2 := mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)
    calc
      ‖R x‖ = ‖Complex.exp (z x) - (1 + z x + z x ^ 2 / (2 : ℂ))‖ := rfl
      _ ≤ C * ‖z x‖ ^ 3 := ht
      _ = C * (|u| ^ 3 * |g x| ^ 3) := by rw [hz_norm]; ring
      _ ≤ C * (|u| ^ 3 * (B * g x ^ 2)) := by gcongr
      _ = C * |u| ^ 3 * (B * g x ^ 2) := by ring
  have hR_bound_int : ∫ x, ‖R x‖ ∂μ ≤ ∫ x, C * |u| ^ 3 * (B * g x ^ 2) ∂μ := by
    have hrhs_int : Integrable (fun x => C * |u| ^ 3 * (B * g x ^ 2)) μ :=
      (hg2_int.const_mul B).const_mul (C * |u| ^ 3)
    exact integral_mono_ae hR_int.norm hrhs_int (Eventually.of_forall hpoint_bound)
  calc
    ‖∫ x, R x ∂μ‖ ≤ ∫ x, ‖R x‖ ∂μ := norm_integral_le_integral_norm R
    _ ≤ ∫ x, C * |u| ^ 3 * (B * g x ^ 2) ∂μ := hR_bound_int
    _ = C * |u| ^ 3 * (B * ∫ x, g x ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_const_mul]
    _ = C * |u| ^ 3 * (B * variance g μ) := by rw [hvar_eq]


/-- The characteristic function of a finite sum of independent functions of real random
variables factors as the product of the individual characteristic functions. -/
lemma charFun_sum_indep
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {h : ℝ → ℝ} (hh : Measurable h)
    {X : ι → Ω → ℝ} (hInd : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    {μ₀ : Measure ℝ} (hXlaw : ∀ i, μ.map (X i) = μ₀) (t : ℝ) :
    charFun (μ.map (fun ω => ∑ i, h (X i ω))) t =
      (charFun (μ₀.map h) t) ^ Fintype.card ι := by
  have hsum_meas : Measurable (fun ω => ∑ i, h (X i ω)) :=
    Finset.measurable_sum Finset.univ (fun i _ => hh.comp (hXm i))
  have hf_meas : Measurable (fun x : ℝ => Complex.exp (((t * h x : ℝ) : ℂ) * Complex.I)) := by
    have hreal : Measurable (fun x : ℝ => ((t * h x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hh.const_mul t)
    have hz : Measurable (fun x : ℝ => ((t * h x : ℝ) : ℂ) * Complex.I) :=
      hreal.mul measurable_const
    exact Complex.continuous_exp.measurable.comp hz
  let Y : ι → Ω → ℂ := fun i ω => Complex.exp (((t * h (X i ω) : ℝ) : ℂ) * Complex.I)
  have hY_meas : ∀ i, Measurable (Y i) := by
    intro i
    have hreal : Measurable (fun ω => ((t * h (X i ω) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hh.comp (hXm i) |>.const_mul t)
    have hz : Measurable (fun ω => ((t * h (X i ω) : ℝ) : ℂ) * Complex.I) :=
      hreal.mul measurable_const
    exact Complex.continuous_exp.measurable.comp hz
  have hY_indep : iIndepFun Y μ := by
    let g : ∀ (_ : ι), ℝ → ℂ := fun _ x => Complex.exp (((t * h x : ℝ) : ℂ) * Complex.I)
    have hg : ∀ i, Measurable (g i) := by
      intro i
      exact hf_meas
    exact hInd.comp g hg
  have hpoint : (fun ω => Complex.exp (((t * ∑ i, h (X i ω) : ℝ) : ℂ) * Complex.I)) =
      fun ω => ∏ i, Y i ω := by
    funext ω
    have hinner : (((t * ∑ i, h (X i ω) : ℝ) : ℂ) * Complex.I) =
        ∑ i, (((t * h (X i ω) : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    rw [hinner, Complex.exp_sum]
  calc
    charFun (μ.map (fun ω => ∑ i, h (X i ω))) t
        = ∫ ω, Complex.exp (((t * ∑ i, h (X i ω) : ℝ) : ℂ) * Complex.I) ∂μ := by
            rw [charFun_map_eq_integral_exp hsum_meas]
    _ = ∫ ω, ∏ i, Y i ω ∂μ := by rw [hpoint]
    _ = ∏ i, ∫ ω, Y i ω ∂μ :=
          hY_indep.integral_fun_prod_eq_prod_integral
            (fun i => (hY_meas i).aestronglyMeasurable)
    _ = ∏ i, ∫ x, Complex.exp (((t * h x : ℝ) : ℂ) * Complex.I) ∂(μ.map (X i)) := by
          apply Finset.prod_congr rfl
          intro i _
          exact (integral_map (hXm i).aemeasurable hf_meas.aestronglyMeasurable).symm
    _ = ∏ i, charFun (μ₀.map h) t := by
          apply Finset.prod_congr rfl
          intro i _
          rw [hXlaw i, charFun_map_eq_integral_exp hh t]
    _ = (charFun (μ₀.map h) t) ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_univ]

/-- Characteristic function of a sum of independent observations. -/
lemma charFun_sampleSum (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {h : ℝ → ℝ} (hh : Measurable h) (n : ℕ) (t : ℝ) :
    charFun ((sampleMeasure μ₀).map (fun ω => ∑ i : Fin n, h (obs (i : ℕ) ω))) t =
      (charFun (μ₀.map h) t) ^ n := by
  haveI : IsProbabilityMeasure (sampleMeasure μ₀) := sampleMeasure_isProbability μ₀
  have hInd : iIndepFun (fun i : Fin n => fun ω => obs (i : ℕ) ω) (sampleMeasure μ₀) :=
    (obs_iIndepFun μ₀).precomp (g := fun i : Fin n => (i : ℕ)) (by
      intro a b hab
      exact Fin.ext (by simpa using hab))
  have hres := charFun_sum_indep (μ := sampleMeasure μ₀) (ι := Fin n) hh hInd
    (fun i => measurable_obs (i : ℕ)) (fun i => (obs_hasLaw μ₀ (i : ℕ)).map_eq) t
  simpa using hres


/-- Standardized sum of `g n (obs i)` with scale `s n`. -/
def standardizedSampleSum (g : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (n : ℕ) (ω : SampleSpace) : ℝ :=
  ∑ i : Fin n, (g n (obs (i : ℕ) ω) / s n) / Real.sqrt (n : ℝ)

lemma charFun_standardizedSampleSum (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n))
    (n : ℕ) (u : ℝ) :
    charFun ((sampleMeasure μ₀).map (standardizedSampleSum g s n)) u =
      (charFun (μ₀.map (fun t => g n t / s n)) (u / Real.sqrt (n : ℝ))) ^ n := by
  let h : ℝ → ℝ := fun t => g n t / s n
  have hh : Measurable h := by
    simpa [h, div_eq_mul_inv] using (hg n).mul measurable_const
  let S : SampleSpace → ℝ := fun ω => ∑ i : Fin n, h (obs (i : ℕ) ω)
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ
    (fun i _ => hh.comp (measurable_obs (i : ℕ)))
  have hsum : standardizedSampleSum g s n =
      fun ω => (Real.sqrt (n : ℝ))⁻¹ * S ω := by
    funext ω
    simp only [standardizedSampleSum, S, h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmap : (sampleMeasure μ₀).map (standardizedSampleSum g s n) =
      ((sampleMeasure μ₀).map S).map (fun x : ℝ => (Real.sqrt (n : ℝ))⁻¹ * x) := by
    rw [hsum]
    change Measure.map ((fun x : ℝ => (Real.sqrt (n : ℝ))⁻¹ * x) ∘ S) (sampleMeasure μ₀) = _
    rw [Measure.map_map (g := fun x : ℝ => (Real.sqrt (n : ℝ))⁻¹ * x) (f := S)
      (by fun_prop) hS_meas]
  rw [hmap, charFun_map_mul]
  rw [charFun_sampleSum μ₀ hh n ((Real.sqrt (n : ℝ))⁻¹ * u)]
  congr 1
  have harg : (Real.sqrt (n : ℝ))⁻¹ * u = u / Real.sqrt (n : ℝ) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [harg]

lemma norm_pow_sub_pow_le_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsplit : a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) := by
        ring
      rw [hsplit]
      calc
        ‖(a ^ n - b ^ n) * a + b ^ n * (a - b)‖
            ≤ ‖(a ^ n - b ^ n) * a‖ + ‖b ^ n * (a - b)‖ := norm_add_le _ _
        _ = ‖a ^ n - b ^ n‖ * ‖a‖ + ‖b‖ ^ n * ‖a - b‖ := by
              rw [norm_mul, norm_mul, norm_pow]
        _ ≤ ((n : ℝ) * ‖a - b‖) * 1 + 1 * ‖a - b‖ := by
              have hb' : ‖b‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg b) hb
              have h1 : ‖a ^ n - b ^ n‖ * ‖a‖ ≤ ((n : ℝ) * ‖a - b‖) * 1 :=
                mul_le_mul ih ha (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))
              have h2 : ‖b‖ ^ n * ‖a - b‖ ≤ 1 * ‖a - b‖ :=
                mul_le_mul_of_nonneg_right hb' (norm_nonneg _)
              exact add_le_add h1 h2
        _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

lemma variance_div_const (μ : Measure ℝ) (g : ℝ → ℝ) (s : ℝ) :
    variance (fun x => g x / s) μ = variance g μ / s ^ 2 := by
  rw [show (fun x => g x / s) = fun x => s⁻¹ * g x by
    funext x; rw [div_eq_mul_inv, mul_comm]]
  rw [variance_const_mul]
  simp [div_eq_mul_inv]
  ring

lemma standardizedSampleSum_eq_sampleMean (g : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (n : ℕ) :
    standardizedSampleSum g s n =
      fun ω => (Real.sqrt (n : ℝ) / s n) * sampleMean n (g n) ω := by
  funext ω
  by_cases hn : n = 0
  · subst hn
    simp [standardizedSampleSum, sampleMean]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  by_cases hs : s n = 0
  · simp [standardizedSampleSum, sampleMean, hs]
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hcoef : Real.sqrt (n : ℝ) / s n * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ / s n := by
    have hroot : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      nth_rw 2 [← hsq]
      field_simp [hsqrt]
    rw [div_mul_eq_mul_div, hroot]
  calc
    (∑ i : Fin n, g n (obs (i : ℕ) ω) / s n / Real.sqrt (n : ℝ))
        = (∑ i : Fin n, g n (obs (i : ℕ) ω) / s n) * (Real.sqrt (n : ℝ))⁻¹ := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            ring
    _ = ((∑ i : Fin n, g n (obs (i : ℕ) ω)) / s n) * (Real.sqrt (n : ℝ))⁻¹ := by
            rw [Finset.sum_div]
    _ = ((Real.sqrt (n : ℝ) / s n) * (n : ℝ)⁻¹) * ∑ i : Fin n, g n (obs (i : ℕ) ω) := by
            rw [hcoef]
            ring
    _ = (Real.sqrt (n : ℝ) / s n) * ((n : ℝ)⁻¹ * ∑ i : Fin n, g n (obs (i : ℕ) ω)) := by
            ring

lemma integrable_comp_of_measurable_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    MemLp g 2 μ :=
  MemLp.of_bound hg.aestronglyMeasurable B (Eventually.of_forall (by
    intro x
    simpa [Real.norm_eq_abs] using hB x))

lemma variance_standardizedSampleSum (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n))
    (hB : ∃ B : ℕ → ℝ, ∀ n, 0 ≤ B n ∧ ∀ x, |g n x| ≤ B n)
    (s : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    variance (standardizedSampleSum g s n) (sampleMeasure μ₀) =
      variance (g n) μ₀ / (s n) ^ 2 := by
  letI := sampleMeasure_isProbability μ₀
  have hLp : MemLp (g n) 2 μ₀ := by
    obtain ⟨B, hB⟩ := hB
    exact integrable_comp_of_measurable_bound (hg n) (hB n).2
  have hvarMean := variance_sampleMean μ₀ (hg n) hLp n
  rw [standardizedSampleSum_eq_sampleMean]
  rw [variance_const_mul, hvarMean]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsqrt_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [div_pow, hsqrt_sq]
  field_simp [hnR]

lemma triangular_charFun_tendsto
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} {B s : ℕ → ℝ}
    (hg : ∀ n, Measurable (g n))
    (hB0 : ∀ n, 0 ≤ B n) (hB : ∀ n x, |g n x| ≤ B n)
    (hmean : ∀ n, ∫ x, g n x ∂μ₀ = 0)
    (hs_pos : ∀ᶠ n in atTop, 0 < s n)
    (hvar : Tendsto (fun n => variance (g n) μ₀ / (s n) ^ 2) atTop (𝓝 1))
    (hsmall : Tendsto (fun n => B n / s n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (u : ℝ) :
    Tendsto (fun n => charFun ((sampleMeasure μ₀).map (standardizedSampleSum g s n)) u)
      atTop (𝓝 (Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) := by
  letI := sampleMeasure_isProbability μ₀
  obtain ⟨C, hC0, δ, hδ0, hTaylor⟩ := exists_exp_taylor_three_bound
  let h : ℕ → ℝ → ℝ := fun n x => g n x / s n
  let v : ℕ → ℝ := fun n => variance (g n) μ₀ / (s n) ^ 2
  let a : ℕ → ℂ := fun n => charFun (μ₀.map (h n)) (u / Real.sqrt (n : ℝ))
  let b : ℕ → ℝ := fun n => 1 - ((u / Real.sqrt (n : ℝ)) ^ 2 / 2) * v n
  have hh_meas : ∀ n, Measurable (h n) := by
    intro n
    simpa [h, div_eq_mul_inv] using (hg n).mul measurable_const
  have hmean_h : ∀ n, ∫ x, h n x ∂μ₀ = 0 := by
    intro n
    have hEq : (fun x => h n x) = fun x => (s n)⁻¹ * g n x := by
      funext x
      simp [h, div_eq_mul_inv, mul_comm]
    rw [hEq, integral_const_mul, hmean n, mul_zero]
  have hvar_h : ∀ n, variance (h n) μ₀ = v n := by
    intro n
    exact variance_div_const μ₀ (g n) (s n)
  have hvar_h' : Tendsto (fun n => variance (h n) μ₀) atTop (𝓝 1) := by
    simpa [hvar_h] using hvar
  have hsmall_abs : Tendsto (fun n => |u| * (B n / s n / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hsmall)
  have hu_event : ∀ᶠ n : ℕ in atTop, |u / Real.sqrt (n : ℝ)| * (B n / s n) ≤ δ := by
    filter_upwards [hs_pos, hsmall_abs.eventually (Iio_mem_nhds hδ0)] with n hsn hsmalln
    have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hBdiv0 : 0 ≤ B n / s n := div_nonneg (hB0 n) hsn.le
    have hrewrite : |u / Real.sqrt (n : ℝ)| * (B n / s n) =
        |u| * (B n / s n / Real.sqrt (n : ℝ)) := by
      rw [abs_div, abs_of_nonneg hsqrt_nonneg]
      ring
    rw [hrewrite]
    exact hsmalln.le
  have hbounded_h : ∀ᶠ n : ℕ in atTop, ∀ x, |h n x| ≤ B n / s n := by
    filter_upwards [hs_pos] with n hsn x
    simp only [h, abs_div, abs_of_pos hsn]
    exact div_le_div_of_nonneg_right (hB n x) hsn.le
  have hTaylor_bound : ∀ᶠ n : ℕ in atTop,
      ‖a n - (b n : ℂ)‖ ≤
        C * |u / Real.sqrt (n : ℝ)| ^ 3 * ((B n / s n) * v n) := by
    filter_upwards [hu_event, hbounded_h, hs_pos] with n hun hbn hsn
    have hmain := charFun_sub_quadratic_bound (μ := μ₀) (g := h n) (hh_meas n)
      (hmean_h n) (B := B n / s n) (hbn) (div_nonneg (hB0 n) hsn.le) hC0 hδ0 hTaylor hun
    simpa [a, b, hvar_h n, v] using hmain

  have hb_eq : ∀ᶠ n : ℕ in atTop, b n = 1 + (-(u ^ 2 / 2) * v n) / (n : ℝ) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    dsimp [b]
    rw [div_pow, hsq]
    field_simp [hnR]
    ring
  have htv : Tendsto (fun n : ℕ => -(u ^ 2 / 2) * v n) atTop (𝓝 (-(u ^ 2 / 2))) := by
    simpa using (tendsto_const_nhds.mul hvar)
  have htg : Tendsto (fun n : ℕ => (n : ℝ) * ((-(u ^ 2 / 2) * v n) / (n : ℝ)))
      atTop (𝓝 (-(u ^ 2 / 2))) := by
    refine htv.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp [hnR]
  have hb_pow_real : Tendsto (fun n : ℕ => (b n) ^ n) atTop
      (𝓝 (Real.exp (-(u ^ 2 / 2)))) := by
    have hp := Real.tendsto_one_add_pow_exp_of_tendsto
      (g := fun n : ℕ => (-(u ^ 2 / 2) * v n) / (n : ℝ)) (t := -(u ^ 2 / 2)) htg
    refine hp.congr' ?_
    filter_upwards [hb_eq] with n hn
    rw [hn]
  have hb_pow_complex : Tendsto (fun n : ℕ => (b n : ℂ) ^ n) atTop
      (𝓝 (Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) := by
    have hc := hb_pow_real.ofReal
    simpa [Complex.ofReal_pow, Complex.ofReal_exp] using hc
  -- Eventually `|b n| ≤ 1`; together with `‖a n‖ ≤ 1` this controls powers.
  have hx_tendsto : Tendsto (fun n : ℕ => (u / Real.sqrt (n : ℝ)) ^ 2 / 2) atTop (𝓝 0) := by
    have hconst := tendsto_const_div_atTop_nhds_zero_nat (u ^ 2 / 2 : ℝ)
    refine hconst.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [div_pow, hsq]
    field_simp [hnR]
  have hprod_tendsto : Tendsto
      (fun n : ℕ => ((u / Real.sqrt (n : ℝ)) ^ 2 / 2) * v n) atTop (𝓝 0) := by
    simpa using hx_tendsto.mul hvar
  have hv_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ v n :=
    hvar.eventually (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hb_norm_le_one : ∀ᶠ n : ℕ in atTop, ‖(b n : ℂ)‖ ≤ 1 := by
    filter_upwards [hprod_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)),
      hv_nonneg, hs_pos] with n hprod hv0 hsn
    have hx0 : 0 ≤ (u / Real.sqrt (n : ℝ)) ^ 2 / 2 := by positivity
    have hprod0 : 0 ≤ ((u / Real.sqrt (n : ℝ)) ^ 2 / 2) * v n := mul_nonneg hx0 hv0
    have hb_abs : |b n| ≤ 1 := by
      rw [abs_le]
      dsimp [b]
      constructor <;> linarith
    simpa [Complex.norm_real, Real.norm_eq_abs] using hb_abs
  have hpow_abs : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * |u / Real.sqrt (n : ℝ)| ^ 3 = |u| ^ 3 / Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsqrt0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsqrt3 : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
      calc
        (Real.sqrt (n : ℝ)) ^ 3 = (Real.sqrt (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ) := by ring
        _ = (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hsq]
    rw [abs_div, abs_of_nonneg hsqrt0, div_pow, hsqrt3]
    field_simp [hnR, hsqrt_ne]
  have hbound_tendsto : Tendsto
      (fun n : ℕ => C * |u| ^ 3 * (B n / s n / Real.sqrt (n : ℝ)) * v n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C * |u| ^ 3 * (B n / s n / Real.sqrt (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hsmall)
    simpa using h1.mul hvar
  have hpow_diff_tendsto : Tendsto (fun n : ℕ => (a n) ^ n - (b n : ℂ) ^ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hbound_tendsto
    filter_upwards [hTaylor_bound, hb_norm_le_one, hpow_abs] with n hT hb1 hpw
    haveI : IsProbabilityMeasure (μ₀.map (h n)) :=
      Measure.isProbabilityMeasure_map (hh_meas n).aemeasurable
    have ha1 : ‖a n‖ ≤ 1 := norm_charFun_le_one _
    calc
      ‖(a n) ^ n - (b n : ℂ) ^ n‖
          ≤ (n : ℝ) * ‖a n - (b n : ℂ)‖ :=
            norm_pow_sub_pow_le_of_norm_le_one ha1 hb1 n
      _ ≤ (n : ℝ) * (C * |u / Real.sqrt (n : ℝ)| ^ 3 * ((B n / s n) * v n)) :=
            mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n)
      _ = C * |u| ^ 3 * (B n / s n / Real.sqrt (n : ℝ)) * v n := by
            calc
              (n : ℝ) * (C * |u / Real.sqrt (n : ℝ)| ^ 3 * ((B n / s n) * v n))
                  = C * ((n : ℝ) * |u / Real.sqrt (n : ℝ)| ^ 3) * ((B n / s n) * v n) := by ring
              _ = C * (|u| ^ 3 / Real.sqrt (n : ℝ)) * ((B n / s n) * v n) := by rw [hpw]
              _ = C * |u| ^ 3 * (B n / s n / Real.sqrt (n : ℝ)) * v n := by ring
  have ha_pow_tendsto : Tendsto (fun n : ℕ => (a n) ^ n) atTop
      (𝓝 (Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)))) := by
    have hsum := hb_pow_complex.add hpow_diff_tendsto
    simpa [sub_eq_add_neg, add_assoc] using hsum
  have hchar_eq : ∀ n, charFun ((sampleMeasure μ₀).map (standardizedSampleSum g s n)) u = (a n) ^ n := by
    intro n
    rw [charFun_standardizedSampleSum μ₀ hg n u]
  exact ha_pow_tendsto.congr' (Eventually.of_forall fun n => (hchar_eq n).symm)

lemma measurable_standardizedSampleSum
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n)) (s : ℕ → ℝ) (n : ℕ) :
    Measurable (standardizedSampleSum g s n) := by
  unfold standardizedSampleSum
  exact Finset.measurable_sum Finset.univ (fun i _ =>
    (((hg n).comp (measurable_obs (i : ℕ))).div_const (s n)).div_const (Real.sqrt (n : ℝ)))

lemma memLp_standardizedSampleSum
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n))
    {B : ℕ → ℝ} (hB : ∀ n, 0 ≤ B n) (hBg : ∀ n x, |g n x| ≤ B n)
    (s : ℕ → ℝ) (n : ℕ) :
    MemLp (standardizedSampleSum g s n) 2 (sampleMeasure μ₀) := by
  letI := sampleMeasure_isProbability μ₀
  have hgLp : MemLp (g n) 2 μ₀ :=
    integrable_comp_of_measurable_bound (hg n) (hBg n)
  have hterm : ∀ i : Fin n,
      MemLp (fun ω : SampleSpace => (g n (obs (i : ℕ) ω) / s n) / Real.sqrt (n : ℝ)) 2
        (sampleMeasure μ₀) := by
    intro i
    have hobs := hgLp.comp_measurePreserving (obs_measurePreserving μ₀ (i : ℕ))
    have hEq : (fun ω : SampleSpace => (g n (obs (i : ℕ) ω) / s n) / Real.sqrt (n : ℝ)) =
        fun ω => ((s n)⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * g n (obs (i : ℕ) ω) := by
      funext ω
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hEq]
    exact hobs.const_mul (((s n)⁻¹ * (Real.sqrt (n : ℝ))⁻¹))
  have hsum : MemLp (fun ω : SampleSpace =>
      ∑ i : Fin n, (g n (obs (i : ℕ) ω) / s n) / Real.sqrt (n : ℝ)) 2 (sampleMeasure μ₀) := by
    simpa using memLp_finset_sum (Finset.univ : Finset (Fin n)) (fun i _ => hterm i)
  simpa [standardizedSampleSum] using hsum

lemma integral_standardizedSampleSum_zero
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n))
    {B : ℕ → ℝ} (hB : ∀ n, 0 ≤ B n) (hBg : ∀ n x, |g n x| ≤ B n)
    (hmean : ∀ n, ∫ x, g n x ∂μ₀ = 0)
    (s : ℕ → ℝ) (n : ℕ) :
    ∫ ω, standardizedSampleSum g s n ω ∂(sampleMeasure μ₀) = 0 := by
  letI := sampleMeasure_isProbability μ₀
  rw [standardizedSampleSum_eq_sampleMean]
  by_cases hn : n = 0
  · subst hn
    simp [sampleMean]
  have hgLp : MemLp (g n) 2 μ₀ :=
    integrable_comp_of_measurable_bound (hg n) (hBg n)
  rw [integral_const_mul, integral_sampleMean μ₀ (hg n) hgLp hn, hmean n, mul_zero]

lemma variance_standardizedSampleSum_le
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n))
    {B : ℕ → ℝ} (hB : ∀ n, 0 ≤ B n) (hBg : ∀ n x, |g n x| ≤ B n)
    {s : ℕ → ℝ} {N : ℕ} (hvar_bound : ∀ n, N ≤ n → variance (g n) μ₀ / (s n) ^ 2 ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, variance (standardizedSampleSum g s n) (sampleMeasure μ₀) ≤ C := by
  letI := sampleMeasure_isProbability μ₀
  let X : ℕ → SampleSpace → ℝ := fun n => standardizedSampleSum g s n
  let C : ℝ := 2 + ∑ k ∈ Finset.range N, variance (X k) (sampleMeasure μ₀)
  have hX_var_nonneg : ∀ n, 0 ≤ variance (X n) (sampleMeasure μ₀) :=
    fun n => variance_nonneg (X n) (sampleMeasure μ₀)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ => hX_var_nonneg k))
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range N, variance (X k) (sampleMeasure μ₀) :=
    Finset.sum_nonneg (fun k _ => hX_var_nonneg k)
  refine ⟨C, hC0, ?_⟩
  intro n
  by_cases hnN : n < N
  · have hle : variance (X n) (sampleMeasure μ₀) ≤
        ∑ k ∈ Finset.range N, variance (X k) (sampleMeasure μ₀) :=
      Finset.single_le_sum (fun k _ => hX_var_nonneg k) (Finset.mem_range.mpr hnN)
    dsimp [C]
    linarith
  · have hNn : N ≤ n := le_of_not_gt hnN
    by_cases hn0 : n = 0
    · subst hn0
      have hzero : X 0 = fun _ => (0 : ℝ) := by
        funext ω
        simp [X, standardizedSampleSum]
      change variance (X 0) (sampleMeasure μ₀) ≤ C
      rw [hzero]
      change variance (0 : SampleSpace → ℝ) (sampleMeasure μ₀) ≤ C
      rw [variance_zero]
      exact hC0
    · have hvar_eq := variance_standardizedSampleSum μ₀ hg
        (⟨B, fun k => ⟨hB k, hBg k⟩⟩) s hn0
      have hbound := hvar_bound n hNn
      have hle : variance (X n) (sampleMeasure μ₀) ≤ 2 := by
        simpa [X, hvar_eq] using hbound
      change variance (X n) (sampleMeasure μ₀) ≤ C
      dsimp [C]
      nlinarith [hle, hsum0]

noncomputable def standardizedLaw (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (g : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (hg : ∀ n, Measurable (g n)) (n : ℕ) : ProbabilityMeasure ℝ :=
  letI := sampleMeasure_isProbability μ₀
  ⟨(sampleMeasure μ₀).map (standardizedSampleSum g s n),
    Measure.isProbabilityMeasure_map (measurable_standardizedSampleSum hg s n).aemeasurable⟩

lemma tight_standardizedSampleSum
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} {B s : ℕ → ℝ}
    (hg : ∀ n, Measurable (g n))
    (hB0 : ∀ n, 0 ≤ B n) (hBg : ∀ n x, |g n x| ≤ B n)
    (hmean : ∀ n, ∫ x, g n x ∂μ₀ = 0)
    (hvar : Tendsto (fun n => variance (g n) μ₀ / (s n) ^ 2) atTop (𝓝 1)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) |
      μ ∈ Set.range (standardizedLaw μ₀ g s hg)} := by
  letI := sampleMeasure_isProbability μ₀
  have hvar_event : ∀ᶠ n : ℕ in atTop, variance (g n) μ₀ / (s n) ^ 2 ≤ 2 :=
    hvar.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  rw [eventually_atTop] at hvar_event
  obtain ⟨N, hN⟩ := hvar_event
  obtain ⟨C, hC0, hvarC⟩ := variance_standardizedSampleSum_le μ₀ hg hB0 hBg hN
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ⊤
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro μ hμ
    simp [htop]
  have hε0 : ε ≠ 0 := hε.ne'
  have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε0 htop
  let R : ℝ := max 1 (C / ε.toReal + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRge : C / ε.toReal + 1 ≤ R := le_max_right _ _
  have hR2 : R ≤ R ^ 2 := by nlinarith [hR1]
  have hdiv1 : C / R ^ 2 ≤ C / R := div_le_div_of_nonneg_left hC0 hRpos hR2
  have hleR : C / ε.toReal ≤ R := by linarith [hRge]
  have hC_le : C ≤ R * ε.toReal := (div_le_iff₀ hεpos).mp hleR
  have hdiv2 : C / R ≤ ε.toReal := (div_le_iff₀ hRpos).mpr (by linarith [hC_le])
  have hCR2 : C / R ^ 2 ≤ ε.toReal := hdiv1.trans hdiv2
  refine ⟨Metric.closedBall (0 : ℝ) R, isCompact_closedBall (0 : ℝ) R, ?_⟩
  intro μ hμ
  rcases hμ with ⟨ν, ⟨n, rfl⟩, rfl⟩
  change (sampleMeasure μ₀).map (standardizedSampleSum g s n) (Metric.closedBall (0 : ℝ) R)ᶜ ≤ ε
  let X : SampleSpace → ℝ := standardizedSampleSum g s n
  have hX_meas : Measurable X := measurable_standardizedSampleSum hg s n
  have hX_Lp : MemLp X 2 (sampleMeasure μ₀) :=
    memLp_standardizedSampleSum μ₀ hg hB0 hBg s n
  have hX_mean : ∫ ω, X ω ∂(sampleMeasure μ₀) = 0 :=
    integral_standardizedSampleSum_zero μ₀ hg hB0 hBg hmean s n
  have hmapK : (sampleMeasure μ₀).map X (Metric.closedBall (0 : ℝ) R)ᶜ =
      sampleMeasure μ₀ (X ⁻¹' (Metric.closedBall (0 : ℝ) R)ᶜ) := by
    rw [Measure.map_apply hX_meas (Metric.isClosed_closedBall.measurableSet.compl)]
  have hsubset : X ⁻¹' (Metric.closedBall (0 : ℝ) R)ᶜ ⊆
      {ω | R ≤ |X ω - ∫ ω', X ω' ∂(sampleMeasure μ₀)|} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs] at hω
    have hRlt : R < |X ω| := lt_of_not_ge hω
    simpa [hX_mean] using hRlt.le
  have hchev := meas_ge_le_variance_div_sq (μ := sampleMeasure μ₀) hX_Lp (c := R) hRpos
  calc
    (sampleMeasure μ₀).map X (Metric.closedBall (0 : ℝ) R)ᶜ
        = sampleMeasure μ₀ (X ⁻¹' (Metric.closedBall (0 : ℝ) R)ᶜ) := by
          simpa [X] using hmapK
    _ ≤ sampleMeasure μ₀ {ω | R ≤ |X ω - ∫ ω', X ω' ∂(sampleMeasure μ₀)|} :=
          measure_mono hsubset
    _ ≤ ENNReal.ofReal (variance X (sampleMeasure μ₀) / R ^ 2) := hchev
    _ ≤ ENNReal.ofReal (C / R ^ 2) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hvarC n) (sq_nonneg R))
    _ ≤ ε := (ENNReal.ofReal_le_iff_le_toReal htop).mpr hCR2

lemma continuous_charFun_probabilityMeasure (u : ℝ) :
    Continuous (fun μ : ProbabilityMeasure ℝ => charFun (μ : Measure ℝ) u) := by
  let φ : ℝ → ℂ := fun x => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_bound : ∀ x, ‖φ x‖ ≤ 1 := by
    intro x
    dsimp [φ]
    rw [Complex.norm_exp_ofReal_mul_I]
  let φb : BoundedContinuousFunction ℝ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_cont 1 hφ_bound
  have hcont_int : Continuous (fun μ : ProbabilityMeasure ℝ => ∫ x, φb x ∂(μ : Measure ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro μ
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := ℝ) (𝕜 := ℂ)).mp
      (tendsto_id : Tendsto (id : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ) (𝓝 μ) (𝓝 μ))
    exact h φb
  simpa [φb, φ, charFun_apply_real] using hcont_int

instance instIsProbabilityMeasureSampleMeasure (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (sampleMeasure μ₀) :=
  sampleMeasure_isProbability μ₀

lemma triangular_clt
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} {B s : ℕ → ℝ}
    (hg : ∀ n, Measurable (g n))
    (hB0 : ∀ n, 0 ≤ B n) (hBg : ∀ n x, |g n x| ≤ B n)
    (hmean : ∀ n, ∫ x, g n x ∂μ₀ = 0)
    (hs_pos : ∀ᶠ n in atTop, 0 < s n)
    (hvar : Tendsto (fun n => variance (g n) μ₀ / (s n) ^ 2) atTop (𝓝 1))
    (hsmall : Tendsto (fun n => B n / s n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution (standardizedSampleSum g s) atTop standardNormal (sampleMeasure μ₀) := by
  letI := sampleMeasure_isProbability μ₀
  let μs : ℕ → ProbabilityMeasure ℝ := standardizedLaw μ₀ g s hg
  let target : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hchar : ∀ u : ℝ, Tendsto (fun n => charFun (μs n : Measure ℝ) u) atTop
      (𝓝 (charFun (target : Measure ℝ) u)) := by
    intro u
    have h := triangular_charFun_tendsto μ₀ hg hB0 hBg hmean hs_pos hvar hsmall u
    have htarget : charFun (target : Measure ℝ) u = Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
      dsimp [target]
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      ring
    simpa [μs, standardizedLaw, htarget] using h
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) |
      μ ∈ Set.range μs} := by
    simpa [μs] using tight_standardizedSampleSum μ₀ hg hB0 hBg hmean hvar
  have hcomp : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet htight
  have hlaw : Tendsto μs atTop (𝓝 target) := by
    refine hcomp.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)) ?_
    intro x _ hcluster
    rw [mapClusterPt_iff_ultrafilter] at hcluster
    obtain ⟨U, hUle, hUtend⟩ := hcluster
    apply Subtype.ext
    change (x : Measure ℝ) = (target : Measure ℝ)
    haveI : IsProbabilityMeasure (x : Measure ℝ) := x.prop
    haveI : IsProbabilityMeasure (target : Measure ℝ) := target.prop
    haveI : IsFiniteMeasure (x : Measure ℝ) :=
      ⟨by rw [IsProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top⟩
    haveI : IsFiniteMeasure (target : Measure ℝ) :=
      ⟨by rw [IsProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top⟩
    apply Measure.ext_of_charFun
    funext u
    have hx : Tendsto (fun n : ℕ => charFun (μs n : Measure ℝ) u) U
        (𝓝 (charFun (x : Measure ℝ) u)) :=
      ((continuous_charFun_probabilityMeasure u).tendsto x).comp hUtend
    have hgauss : Tendsto (fun n : ℕ => charFun (μs n : Measure ℝ) u) U
        (𝓝 (charFun (target : Measure ℝ) u)) :=
      (hchar u).mono_left hUle
    exact tendsto_nhds_unique hx hgauss
  have htarget_eq : (⟨(sampleMeasure μ₀).map standardNormal,
      Measure.isProbabilityMeasure_map (standardNormal_hasLaw μ₀).aemeasurable⟩ :
        ProbabilityMeasure ℝ) = target := by
    apply Subtype.ext
    exact (standardNormal_hasLaw μ₀).map_eq
  refine ⟨fun n => (measurable_standardizedSampleSum hg s n).aemeasurable,
    (standardNormal_hasLaw μ₀).aemeasurable, ?_⟩
  simpa [μs, standardizedLaw, htarget_eq] using hlaw

end CLT

end

end LocalPolyDensity
