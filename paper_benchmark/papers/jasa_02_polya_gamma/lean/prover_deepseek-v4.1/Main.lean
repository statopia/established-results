import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem jasa02_polya_gamma_theorem_1
    (b psi a : ℝ) (hb : 0 < b) :
    Real.rpow (Real.exp psi) a / Real.rpow (1 + Real.exp psi) b =
      Real.rpow (2 : ℝ) (-b) * Real.exp ((a - b / 2) * psi) *
        polyaGammaTiltIntegral b psi
    ∧ polyaGammaConditionalMeasure b psi = polyaGammaMeasure b psi
:= by
  /- @proof-region region.root.15884793de8c begin -/
  have hI : polyaGammaTiltIntegral b psi = Real.rpow (Real.cosh (psi / 2)) (-b) :=
    polya_gamma_tilt_integral_eq_cosh_rpow_a4533328 b psi hb
  have hlogistic :
      Real.rpow (Real.exp psi) a / Real.rpow (1 + Real.exp psi) b =
        Real.rpow (2 : ℝ) (-b) * Real.exp ((a - b / 2) * psi) *
          Real.rpow (Real.cosh (psi / 2)) (-b) := by
    change (Real.exp psi) ^ a / (1 + Real.exp psi) ^ b =
      (2 : ℝ) ^ (-b) * Real.exp ((a - b / 2) * psi) *
        (Real.cosh (psi / 2)) ^ (-b)
    have hnum : (Real.exp psi) ^ a = Real.exp (a * psi) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos psi), Real.log_exp]
      rw [show psi * a = a * psi by ring]
    have hden : 1 + Real.exp psi = 2 * Real.exp (psi / 2) * Real.cosh (psi / 2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (psi / 2) * Real.exp (psi / 2) = Real.exp psi := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 : Real.exp (psi / 2) * Real.exp (-(psi / 2)) = 1 := by
        rw [← Real.exp_add]
        simp
      rw [← h1, ← h2]
      ring
    have he1 : (Real.exp (psi / 2)) ^ b = Real.exp ((psi / 2) * b) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos (psi / 2)), Real.log_exp]
    have hdenpow :
        (1 + Real.exp psi) ^ b =
          (2 : ℝ) ^ b * Real.exp ((psi / 2) * b) *
            (Real.cosh (psi / 2)) ^ b := by
      rw [hden]
      have h2 : (0 : ℝ) ≤ 2 := by norm_num
      have he : 0 ≤ Real.exp (psi / 2) := le_of_lt (Real.exp_pos _)
      have hc : 0 ≤ Real.cosh (psi / 2) := le_of_lt (Real.cosh_pos _)
      rw [show 2 * Real.exp (psi / 2) * Real.cosh (psi / 2) =
          (2 * Real.exp (psi / 2)) * Real.cosh (psi / 2) by ring,
        Real.mul_rpow (mul_nonneg h2 he) hc,
        Real.mul_rpow h2 he, he1]
    rw [hnum, hdenpow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (le_of_lt (Real.cosh_pos (psi / 2)))]
    rw [show (a - b / 2) * psi = a * psi - (b / 2) * psi by ring, Real.exp_sub]
    rw [show (psi / 2) * b = (b / 2) * psi by ring]
    have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
    have hcb : (Real.cosh (psi / 2)) ^ b ≠ 0 := by positivity
    have heb : Real.exp ((b / 2) * psi) ≠ 0 := by positivity
    field_simp
  constructor
  · rw [hI]
    exact hlogistic
  · exact polya_gamma_conditional_measure_eq_measure_fd7c87ab b psi hb
  /- @proof-region region.root.15884793de8c end -/

end Statlib.Imported
