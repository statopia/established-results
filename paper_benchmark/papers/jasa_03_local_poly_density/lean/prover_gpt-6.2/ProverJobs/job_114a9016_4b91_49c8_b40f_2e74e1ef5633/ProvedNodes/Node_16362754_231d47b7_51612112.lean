import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base

open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem bounded_weighted_cdf_covariance_231d47b7 : ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (m T : ℝ → ℝ) (hm : Measurable m) (hT : Measurable T)
    (hBound : ∃ L : ℝ, 0 ≤ L ∧ ∀ u : ℝ, |m u| ≤ L),
    let C : ℝ → ℝ := fun t => cdf ν t
    let q : ℝ → ℝ → ℝ := fun y u => (if y ≤ T u then (1 : ℝ) else 0) - C (T u)
    (∫ y, (∫ u, m u * q y u ∂μ) ^ (2 : ℕ) ∂ν) =
      (∫ u, (∫ w, m u * m w * (C (min (T u) (T w)) - C (T u) * C (T w)) ∂μ) ∂μ) := by
  /- @proof-region region.target-node.session.7324561f83470a2c begin -/
  intro μ ν hμ hν m T hm hT hBound C q
  obtain ⟨L, hL, hmL⟩ := hBound
  have hC : Measurable C := (monotone_cdf ν).measurable
  let I : ℝ → ℝ → ℝ := fun t y => if y ≤ t then 1 else 0
  have hI : ∀ t, Measurable (I t) := fun t =>
    Measurable.ite (measurableSet_le (f := fun y : ℝ => y) measurable_id measurable_const)
      measurable_const measurable_const
  have hII : ∀ t, Integrable (I t) ν := by
    intro t
    apply Integrable.of_bound (hI t).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun y => by by_cases h : y ≤ t <;> simp [I, h])
  have hIint : ∀ t, (∫ y, I t y ∂ν) = C t := by
    intro t
    have heq : I t = (Set.Iic t).indicator (fun _ => (1 : ℝ)) := by
      funext y
      by_cases h : y ≤ t <;> simp [I, Set.indicator, h]
    have hc : C t = ν.real (Set.Iic t) := cdf_eq_real ν t
    rw [heq, integral_indicator measurableSet_Iic, integral_const, hc]
    simp [Measure.real]
  let a : ℝ × ℝ → ℝ := fun p => m p.2 * q p.1 p.2
  have ha : Measurable a := by
    have hTs : Measurable (fun p : ℝ × ℝ => T p.2) := hT.comp measurable_snd
    have hstep : Measurable (fun p : ℝ × ℝ => if p.1 ≤ T p.2 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_fst hTs) measurable_const measurable_const
    exact (hm.comp measurable_snd).mul (hstep.sub (hC.comp hTs))
  have haL : ∀ p, ‖a p‖ ≤ L := by
    intro ⟨y, u⟩
    have hq : |q y u| ≤ 1 := by
      have h0 : 0 ≤ C (T u) := cdf_nonneg ν _
      have h1 : C (T u) ≤ 1 := cdf_le_one ν _
      change |(if y ≤ T u then (1 : ℝ) else 0) - C (T u)| ≤ 1
      by_cases h : y ≤ T u <;> simp only [h, if_true, if_false, abs_le] <;> constructor <;> linarith
    change |m u * q y u| ≤ L
    rw [abs_mul]
    calc
      |m u| * |q y u| ≤ |m u| * 1 := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ ≤ L := by simpa using hmL u
  let F : ℝ → ℝ × ℝ → ℝ := fun y p => a (y, p.1) * a (y, p.2)
  have hF : Integrable (Function.uncurry F) (ν.prod (μ.prod μ)) := by
    have hmeas : Measurable (Function.uncurry F) :=
      (ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (ha.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    apply Integrable.of_bound hmeas.aestronglyMeasurable (L * L)
    exact Filter.Eventually.of_forall (fun z => by
      change ‖a (z.1, z.2.1) * a (z.1, z.2.2)‖ ≤ L * L
      rw [norm_mul]
      exact mul_le_mul (haL _) (haL _) (norm_nonneg _) hL)
  have hFy : ∀ y, Integrable (F y) (μ.prod μ) := by
    intro y
    have hmeas : Measurable (F y) :=
      (ha.comp (measurable_const.prodMk measurable_fst)).mul
        (ha.comp (measurable_const.prodMk measurable_snd))
    apply Integrable.of_bound hmeas.aestronglyMeasurable (L * L)
    exact Filter.Eventually.of_forall (fun p => by
      change ‖a (y, p.1) * a (y, p.2)‖ ≤ L * L
      rw [norm_mul]
      exact mul_le_mul (haL _) (haL _) (norm_nonneg _) hL)
  have hqc : ∀ u w, (∫ y, q y u * q y w ∂ν) =
      C (min (T u) (T w)) - C (T u) * C (T w) := by
    intro u w
    have hstep : ∀ y, I (T u) y * I (T w) y = I (min (T u) (T w)) y := by
      intro y
      by_cases hu : y ≤ T u <;> by_cases hw : y ≤ T w <;>
        simp [I, hu, hw]
    calc
      (∫ y, q y u * q y w ∂ν) = ∫ y,
          I (min (T u) (T w)) y - C (T w) * I (T u) y -
            C (T u) * I (T w) y + C (T u) * C (T w) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => by
          change (I (T u) y - C (T u)) * (I (T w) y - C (T w)) =
            I (min (T u) (T w)) y - C (T w) * I (T u) y -
              C (T u) * I (T w) y + C (T u) * C (T w)
          rw [← hstep y]
          ring)
      _ = C (min (T u) (T w)) - C (T u) * C (T w) := by
        have hu : Integrable (fun y => C (T w) * I (T u) y) ν := (hII _).const_mul _
        have hw : Integrable (fun y => C (T u) * I (T w) y) ν := (hII _).const_mul _
        have hfirst : Integrable (fun y => I (min (T u) (T w)) y - C (T w) * I (T u) y) ν :=
          (hII _).sub hu
        have hleft : Integrable (fun y => I (min (T u) (T w)) y -
            C (T w) * I (T u) y - C (T u) * I (T w) y) ν := hfirst.sub hw
        rw [integral_add hleft (integrable_const _), integral_sub hfirst hw,
          integral_sub (hII (min (T u) (T w))) hu]
        simp only [integral_const_mul, hIint, integral_const, measureReal_univ_eq_one, one_smul]
        ring
  have hsq : ∀ y, (∫ p, F y p ∂μ.prod μ) = (∫ u, a (y, u) ∂μ) ^ (2 : ℕ) := by
    intro y
    rw [integral_prod _ (hFy y)]
    change (∫ u, (∫ w, a (y, u) * a (y, w) ∂μ) ∂μ) = _
    simp only [integral_const_mul, integral_mul_const, pow_two]
  have hFeval : ∀ u w, (∫ y, F y (u, w) ∂ν) =
      m u * m w * (C (min (T u) (T w)) - C (T u) * C (T w)) := by
    intro u w
    calc
      (∫ y, F y (u, w) ∂ν) = ∫ y, (m u * m w) * (q y u * q y w) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => by
          change (m u * q y u) * (m w * q y w) = _
          ring)
      _ = _ := by rw [integral_const_mul, hqc]
  change (∫ y, (∫ u, a (y, u) ∂μ) ^ (2 : ℕ) ∂ν) = _
  calc
    _ = ∫ y, (∫ p, F y p ∂μ.prod μ) ∂ν := by simp only [hsq]
    _ = ∫ p, (∫ y, F y p ∂ν) ∂μ.prod μ := integral_integral_swap hF
    _ = ∫ u, (∫ w, (∫ y, F y (u, w) ∂ν) ∂μ) ∂μ :=
      integral_prod _ hF.integral_prod_right
    _ = _ := by simp only [hFeval]
  /- @proof-region region.target-node.session.7324561f83470a2c end -/

end Statlib.Imported
