import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Vocabulary
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] theorem1RegressionMeasurableSpace
universe u

set_option autoImplicit false in
theorem clean_gaussian_noise_event_8d62f9ee : ∀ (d : ℕ) (PX : ProbabilityMeasure (Theorem1Design d))
    (f0 : Theorem1Regression d) (sigma : ℝ) (hsigma : 0 < sigma)
    (n : ℕ) (hn : 2 ≤ n),
    let B : Set (Theorem1Sample d n) :=
      {z : Theorem1Sample d n | ∀ i : Fin n,
        |((z i).2 - f0 (z i).1) / sigma| ≤ Real.sqrt (3 * Real.log (n : ℝ))}
    theorem1SampleLaw (PX : Measure (Theorem1Design d)) sigma f0 n (Bᶜ) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.rpow (n : ℝ) (-(1 : ℝ) / 2) /
        Real.sqrt (3 * Real.log (n : ℝ))) := by
  /- @proof-region region.target-node.session.bbf8de049aa15380 begin -/
  classical
  intro d PX f0 sigma hsigma n hn
  let t : ℝ := Real.sqrt (3 * Real.log (n : ℝ))
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have ht : 0 < t := by dsimp [t]; positivity
  let T : Set ℝ := {x | t < |x|}
  let r : Theorem1Observation d → ℝ := fun z => (z.2 - f0 z.1) / sigma
  let obs : Theorem1Observation d → Theorem1Observation d :=
    fun z => (z.1, f0 z.1 + sigma * z.2)
  let P : Measure (Theorem1Observation d) := theorem1ObservationLaw (PX : Measure _) sigma f0
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  have hr : Measurable r := by
    exact (measurable_snd.sub (f0.continuous.measurable.comp measurable_fst)).div_const _
  have hobs : Measurable obs :=
    measurable_fst.prodMk ((f0.continuous.measurable.comp measurable_fst).add
      (measurable_const.mul measurable_snd))
  have hP : P = ((PX : Measure (Theorem1Design d)).prod (gaussianReal 0 1)).map obs := rfl
  letI : IsProbabilityMeasure P := by
    rw [hP]
    exact Measure.isProbabilityMeasure_map hobs.aemeasurable
  have hres : P (r ⁻¹' T) = gaussianReal 0 1 T := by
    rw [hP, Measure.map_apply hobs (hr hT)]
    have heq : obs ⁻¹' (r ⁻¹' T) = Set.univ ×ˢ T := by
      ext z
      have hz : r (obs z) = z.2 := by
        change (f0 z.1 + sigma * z.2 - f0 z.1) / sigma = z.2
        rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ hsigma.ne']
      simp [hz]
    rw [heq, Measure.prod_prod, measure_univ, one_mul]
  let U : Fin n → Set (Theorem1Sample d n) := fun i => Function.eval i ⁻¹' (r ⁻¹' T)
  change (Measure.pi (fun _ : Fin n => P))
    ({z : Theorem1Sample d n | ∀ i : Fin n, |r (z i)| ≤ t}ᶜ) ≤ _
  have hUc : {z : Theorem1Sample d n | ∀ i : Fin n, |r (z i)| ≤ t}ᶜ = ⋃ i, U i := by
    ext z
    simp [U, T, not_le]
  have hcoord (i : Fin n) : (Measure.pi (fun _ : Fin n => P)) (U i) = gaussianReal 0 1 T := by
    rw [(measurePreserving_eval (fun _ : Fin n => P) i).measure_preimage
      (hr hT).nullMeasurableSet, hres]
  rw [hUc]
  refine (measure_iUnion_le U).trans ?_
  simp only [hcoord, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htail : gaussianReal 0 1 T ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.exp (-(t ^ 2) / 2) / t) := by
    let g : ℝ → ℝ := fun x => Real.exp (-(1 / 2 : ℝ) * x ^ 2)
    let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hpdf (x : ℝ) : gaussianPDFReal 0 1 x = c * g x := by
      simp [gaussianPDFReal, c, g]
      <;> ring_nf
      <;> simp
    have hEven (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
      rw [hpdf, hpdf]
      simp [g]
    have hsplit : T = Set.Ioi t ∪ Set.Iio (-t) := by
      ext x
      change (t < |x|) ↔ (t < x ∨ x < -t)
      rw [lt_abs]
      constructor <;> rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hsym : gaussianReal 0 1 (Set.Iio (-t)) = gaussianReal 0 1 (Set.Ioi t) := by
      rw [gaussianReal_apply_eq_integral 0 (by norm_num),
        gaussianReal_apply_eq_integral 0 (by norm_num), ← integral_Iic_eq_integral_Iio,
        ← integral_comp_neg_Ioi t (gaussianPDFReal 0 1)]
      simp only [hEven]
    have hg' : Integrable (fun x => x * g x) := by
      simpa only [g] using integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    have hderiv (x : ℝ) : HasDerivAt (fun y => -g y) (x * g x) x := by
      convert (((hasDerivAt_id x).pow 2).const_mul (-(1 / 2 : ℝ))).exp.neg using 1
      simp [g]
      <;> ring
    have hlimPow : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * x ^ 2) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)).2
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    have hlim : Tendsto (fun x => -g x) atTop (𝓝 (0 : ℝ)) := by
      simpa [g] using (Real.tendsto_exp_atBot.comp hlimPow).neg
    have hInt : ∫ x in Set.Ioi t, x * g x = g t := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv t).continuousAt.continuousWithinAt
        (fun x _ => hderiv x) hg'.integrableOn hlim, sub_neg_eq_add, zero_add]
    have hmono : (∫ x in Set.Ioi t, gaussianPDFReal 0 1 x) ≤ c / t * g t := by
      rw [← hInt, ← integral_const_mul]
      apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (hg'.const_mul (c / t)).integrableOn measurableSet_Ioi
      intro x hx
      rw [hpdf]
      have hxt : t ≤ x := (show t < x from hx).le
      have hfac : c ≤ (c / t) * x := by
        calc
          c = (c / t) * t := by field_simp
          _ ≤ (c / t) * x := mul_le_mul_of_nonneg_left hxt (div_nonneg hc ht.le)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    have hposTail : gaussianReal 0 1 (Set.Ioi t) ≤ ENNReal.ofReal (c / t * g t) := by
      rw [gaussianReal_apply_eq_integral 0 (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hmono
    rw [hsplit]
    calc
      gaussianReal 0 1 (Set.Ioi t ∪ Set.Iio (-t)) ≤
          gaussianReal 0 1 (Set.Ioi t) + gaussianReal 0 1 (Set.Iio (-t)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (c / t * g t) + ENNReal.ofReal (c / t * g t) := by
        rw [hsym]
        exact add_le_add hposTail hposTail
      _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.exp (-(t ^ 2) / 2) / t) := by
        have hnonneg : 0 ≤ c / t * g t := by dsimp [g]; positivity
        rw [← ENNReal.ofReal_add hnonneg hnonneg]
        congr 1
        have hc2 : 2 * c = Real.sqrt (2 / Real.pi) := by
          rw [Real.sqrt_div (by norm_num), show c = (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ by
            simp [c, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]]
          have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp
          nlinarith
        have hgt : g t = Real.exp (-(t ^ 2) / 2) := by
          dsimp [g]
          congr 1
          ring
        calc
          c / t * g t + c / t * g t = (2 * c) * g t / t := by ring
          _ = _ := by rw [hc2, hgt]
  refine (mul_le_mul_right htail (n : ℝ≥0∞)).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnpos.le]
  congr 1
  have hnexp : Real.exp (Real.log (n : ℝ)) = (n : ℝ) := Real.exp_log hnpos
  have htsq : t ^ 2 = 3 * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  change (n : ℝ) * (Real.sqrt (2 / Real.pi) * Real.exp (-(t ^ 2) / 2) / t) =
    Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (-(1 : ℝ) / 2) / t
  rw [htsq, Real.rpow_def_of_pos hnpos (-(1 : ℝ) / 2)]
  conv_lhs =>
    lhs
    rw [← hnexp]
  rw [show Real.exp (Real.log (n : ℝ)) *
      (Real.sqrt (2 / Real.pi) * Real.exp (-(3 * Real.log (n : ℝ)) / 2) / t) =
      Real.sqrt (2 / Real.pi) *
        (Real.exp (Real.log (n : ℝ)) * Real.exp (-(3 * Real.log (n : ℝ)) / 2)) / t by ring,
      ← Real.exp_add]
  congr 3
  ring
  /- @proof-region region.target-node.session.bbf8de049aa15380 end -/

end

end Statlib.Imported
