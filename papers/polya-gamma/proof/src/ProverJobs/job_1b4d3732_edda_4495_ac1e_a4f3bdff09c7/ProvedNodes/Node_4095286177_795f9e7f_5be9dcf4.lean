import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Vocabulary
import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Base

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported

set_option autoImplicit false in
theorem gamma_unit_rate_laplace_795f9e7f : ∀ (b : ℝ) (hb : 0 < b) (s : ℝ) (hs : 0 ≤ s),
    (∫ x : ℝ, Real.exp (-s * x) ∂(gammaMeasure b 1)) = Real.rpow (1 + s) (-b) := by
  /- @proof-region region.target-node.session.584264ab4cb813ce begin -/
  intro b hb s hs
  have hr : 0 < 1 + s := by linarith
  have hc : 0 ≤ (1 + s) ^ (-b) := (Real.rpow_pos_of_pos hr _).le
  have hpow : (1 + s) ^ (-b) * (1 + s) ^ b = 1 := by
    rw [← Real.rpow_add hr]
    simp
  have hdens (x : ℝ) :
      gammaPDF b 1 x * ENNReal.ofReal (Real.exp (-s * x)) =
        ENNReal.ofReal ((1 + s) ^ (-b)) * gammaPDF b (1 + s) x := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx]
      have hpdf : 0 ≤ (1 : ℝ) ^ b / Real.Gamma b * x ^ (b - 1) * Real.exp (-(1 * x)) := by
        exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.Gamma_pos_of_pos hb).le) (Real.rpow_nonneg hx _)) (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul hpdf, ← ENNReal.ofReal_mul hc]
      congr 1
      have he : Real.exp (-(1 * x)) * Real.exp (-s * x) =
          Real.exp (-((1 + s) * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = (1 / Real.Gamma b * x ^ (b - 1)) *
            (Real.exp (-(1 * x)) * Real.exp (-s * x)) := by simp; ring
        _ = ((1 + s) ^ (-b) * (1 + s) ^ b) / Real.Gamma b *
            x ^ (b - 1) * Real.exp (-((1 + s) * x)) := by rw [he, hpow]
        _ = _ := by ring
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [gammaPDF_of_neg hx', gammaPDF_of_neg hx', zero_mul, mul_zero]
  have hmeas : Measurable (fun x : ℝ => Real.exp (-s * x)) := by fun_prop
  have hgamma (r : ℝ) : Measurable (gammaPDF b r) := by
    exact (measurable_gammaPDFReal b r).ennreal_ofReal
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos (-s * x)).le))
    hmeas.aestronglyMeasurable]
  unfold gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (hgamma 1) hmeas.ennreal_ofReal]
  change (∫⁻ x : ℝ, gammaPDF b 1 x * ENNReal.ofReal (Real.exp (-s * x))).toReal = _
  simp_rw [hdens]
  rw [lintegral_const_mul _ (hgamma (1 + s)), lintegral_gammaPDF_eq_one hb hr, mul_one,
    ENNReal.toReal_ofReal hc]
  rfl
  /- @proof-region region.target-node.session.584264ab4cb813ce end -/

end Statlib.Imported
