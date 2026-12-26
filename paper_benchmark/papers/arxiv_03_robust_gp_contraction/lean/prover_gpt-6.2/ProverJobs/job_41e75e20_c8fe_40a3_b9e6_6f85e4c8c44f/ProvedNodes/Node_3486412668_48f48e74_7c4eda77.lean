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
theorem retained_gaussian_likelihood_ratio_48f48e74 : ∀ (d n : ℕ) (PX : ProbabilityMeasure (Theorem1Design d))
    (sigma : ℝ) (hsigma : 0 < sigma) (H : Finset (Fin n))
    (f g : Theorem1Regression d),
    let mu : Theorem1Regression d → Measure (↥H → Theorem1Observation d) :=
      fun h => Measure.pi (fun _ : ↥H =>
        theorem1ObservationLaw (PX : Measure (Theorem1Design d)) sigma h)
    let R : (↥H → Theorem1Observation d) → ℝ := fun z =>
      Real.exp ((1 / (2 * sigma ^ 2)) *
        ∑ i : ↥H, (((z i).2 - g (z i).1) ^ 2 - ((z i).2 - f (z i).1) ^ 2))
    mu f = (mu g).withDensity (fun z => ENNReal.ofReal (R z)) ∧
      (∀ z : ↥H → Theorem1Observation d, 0 < R z) ∧
      (H = ∅ → ∀ z : ↥H → Theorem1Observation d, R z = 1) := by
  /- @proof-region region.target-node.session.0c72489afe836ffe begin -/
  intro d n PX sigma hsigma H f g
  dsimp only
  refine ⟨?_, fun z => Real.exp_pos _, ?_⟩
  · let v : ℝ≥0 := ⟨sigma ^ 2, sq_nonneg sigma⟩
    have hv : v ≠ 0 := by
      intro he
      have hz : sigma ^ 2 = 0 := congrArg (fun a : ℝ≥0 => (a : ℝ)) he
      exact (pow_ne_zero 2 (ne_of_gt hsigma)) hz
    have haff (a : ℝ) : (gaussianReal 0 1).map (fun t : ℝ => a + sigma * t) =
        gaussianReal a v := by
      have hmul : (gaussianReal 0 1).map (fun t : ℝ => sigma * t) = gaussianReal 0 v := by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      calc
        (gaussianReal 0 1).map (fun t : ℝ => a + sigma * t) =
            ((gaussianReal 0 1).map (fun t : ℝ => sigma * t)).map (fun t : ℝ => t + a) := by
              rw [Measure.map_map (by fun_prop) (by fun_prop)]
              congr 1
              funext t
              exact add_comm _ _
        _ = gaussianReal a v := by rw [hmul, gaussianReal_map_add_const, zero_add]
    let P : Measure (Theorem1Observation d) :=
      (PX : Measure (Theorem1Design d)).prod volume
    let p (h : Theorem1Regression d) (z : Theorem1Observation d) : ℝ≥0∞ :=
      gaussianPDF (h z.1) v z.2
    have hp (h : Theorem1Regression d) : Measurable (p h) := by
      simp only [p, gaussianPDF_def, gaussianPDFReal_def]
      fun_prop
    have hlaw (h : Theorem1Regression d) :
        theorem1ObservationLaw (PX : Measure (Theorem1Design d)) sigma h =
          P.withDensity (p h) := by
      apply Measure.ext_of_lintegral
      intro F hF
      have hmap : Measurable (fun z : Theorem1Observation d => (z.1, h z.1 + sigma * z.2)) := by
        fun_prop
      have hFm : Measurable (fun z : Theorem1Observation d => F (z.1, h z.1 + sigma * z.2)) :=
        hF.comp hmap
      rw [theorem1ObservationLaw, lintegral_map hF hmap, lintegral_prod _ hFm.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul P (hp h) hF]
      unfold P
      rw [lintegral_prod (p h * F) (show Measurable (p h * F) from (hp h).mul hF).aemeasurable]
      apply lintegral_congr
      intro x
      have hs : Measurable (fun y : ℝ => F (x, y)) := by fun_prop
      rw [← lintegral_map hs (by fun_prop : Measurable (fun t : ℝ => h x + sigma * t)),
        haff, gaussianReal_of_var_ne_zero _ hv,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hs]
      rfl
    let L (h : Theorem1Regression d) :=
      theorem1ObservationLaw (PX : Measure (Theorem1Design d)) sigma h
    haveI (h : Theorem1Regression d) : IsProbabilityMeasure (L h) := by
      unfold L theorem1ObservationLaw
      apply Measure.isProbabilityMeasure_map
      exact (show Measurable (fun z : Theorem1Observation d => (z.1, h z.1 + sigma * z.2)) by
        fun_prop).aemeasurable
    let r (z : Theorem1Observation d) : ℝ≥0∞ := ENNReal.ofReal
      (Real.exp ((1 / (2 * sigma ^ 2)) * ((z.2 - g z.1)^2 - (z.2 - f z.1)^2)))
    have hr : Measurable r := by
      unfold r
      fun_prop
    have hpr : p f = p g * r := by
      funext z
      change gaussianPDF (f z.1) v z.2 = gaussianPDF (g z.1) v z.2 * r z
      simp only [r, gaussianPDF_def, gaussianPDFReal_def]
      change ENNReal.ofReal ((√(2 * Real.pi * sigma ^ 2))⁻¹ *
          Real.exp (-(z.2 - f z.1)^2 / (2 * sigma ^ 2))) = _
      rw [← ENNReal.ofReal_mul (by positivity)]
      simp only [mul_assoc, ← Real.exp_add]
      have he : -(z.2 - f z.1)^2 / (2 * sigma ^ 2) =
          -(z.2 - g z.1)^2 / (2 * (v : ℝ)) +
            1 / (2 * sigma ^ 2) * ((z.2 - g z.1)^2 - (z.2 - f z.1)^2) := by
        change _ = -(z.2 - g z.1)^2 / (2 * sigma ^ 2) + _
        ring
      rw [he]
      rfl
    have hsingle : L f = (L g).withDensity r := by
      change theorem1ObservationLaw _ _ f = (theorem1ObservationLaw _ _ g).withDensity r
      rw [hlaw f, hlaw g, ← withDensity_mul P (hp g) hr, hpr]
    let Mg := Measure.pi (fun _ : ↥H => L g)
    let D (z : ↥H → Theorem1Observation d) := ∏ i : ↥H, r (z i)
    have hD (z : ↥H → Theorem1Observation d) :
        ENNReal.ofReal (Real.exp ((1 / (2 * sigma ^ 2)) *
          ∑ i : ↥H, (((z i).2 - g (z i).1)^2 - ((z i).2 - f (z i).1)^2))) = D z := by
      rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    change Measure.pi (fun _ : ↥H => L f) = Mg.withDensity _
    simp only [hD]
    apply Measure.pi_eq (μ := fun _ : ↥H => L f)
    intro s hs
    classical
    let k (i : ↥H) := (s i).indicator r
    have hk (i : ↥H) : Measurable (k i) := hr.indicator (hs i)
    have hbox (z : ↥H → Theorem1Observation d) :
        (Set.univ.pi s).indicator D z = ∏ i : ↥H, k i (z i) := by
      by_cases hz : ∀ i : ↥H, z i ∈ s i
      · have hz' : z ∈ Set.univ.pi s := fun i _ => hz i
        simp only [Set.indicator_of_mem hz', D, k, Set.indicator_of_mem (hz _)]
      · push_neg at hz
        obtain ⟨i, hi⟩ := hz
        have hz' : z ∉ Set.univ.pi s := fun h => hi (h i trivial)
        rw [Set.indicator_of_notMem hz']
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact Set.indicator_of_notMem hi _
    have hInd : iIndepFun (fun (i : ↥H) (z : ↥H → Theorem1Observation d) => k i (z i)) Mg :=
      iIndepFun_pi (μ := fun _ : ↥H => L g) (fun i => (hk i).aemeasurable)
    rw [withDensity_apply D (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    simp only [hbox]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hInd
      (fun i => (hk i).comp (measurable_pi_apply i))]
    apply Finset.prod_congr rfl
    intro i _
    calc
      (∫⁻ z, k i (z i) ∂Mg) = ∫⁻ y, k i y ∂L g :=
        (measurePreserving_eval (fun _ : ↥H => L g) i).lintegral_comp (hk i)
      _ = L f (s i) := by
        rw [hsingle, withDensity_apply r (hs i), ← lintegral_indicator (hs i)]
  · intro hH z
    haveI : IsEmpty ↥H := ⟨fun i => by simpa [hH] using i.property⟩
    simp
  /- @proof-region region.target-node.session.0c72489afe836ffe end -/

end

end Statlib.Imported
