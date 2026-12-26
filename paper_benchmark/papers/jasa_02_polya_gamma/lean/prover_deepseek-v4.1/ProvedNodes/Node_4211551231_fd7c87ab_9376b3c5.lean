import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1155299227_710199d0_26980392
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_128691519_a4533328_c15d0028
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_2731262110_a95c2bf9_e6b41098
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_3326508896_892378d2_567ca17a


open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_conditional_measure_eq_measure_fd7c87ab : ∀ (b psi : ℝ) (hb : 0 < b),
    polyaGammaConditionalMeasure b psi = polyaGammaMeasure b psi := by
  /- @proof-region region.target-node.session.7e06cc17633335c2 begin -/
  intro b psi hb
  have hIpos : 0 < polyaGammaTiltIntegral b psi := by
    rw [polya_gamma_tilt_integral_eq_cosh_rpow_a4533328 b psi hb]
    exact Real.rpow_pos_of_pos (Real.cosh_pos (psi / 2)) (-b)
  have hpt : ∀ omega : ℝ,
      ENNReal.ofReal
          (Real.exp (-(omega * psi ^ 2 / 2)) * polyaGammaZeroDensity b omega /
            polyaGammaTiltIntegral b psi)
        = ENNReal.ofReal (polyaGammaZeroDensity b omega) *
          ENNReal.ofReal
            (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi) := by
    intro omega
    have hphi : 0 ≤ Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hIpos)
    calc
      ENNReal.ofReal
          (Real.exp (-(omega * psi ^ 2 / 2)) * polyaGammaZeroDensity b omega /
            polyaGammaTiltIntegral b psi)
          = ENNReal.ofReal
              ((Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi) *
                polyaGammaZeroDensity b omega) := by ring_nf
      _ = ENNReal.ofReal
              (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi) *
            ENNReal.ofReal (polyaGammaZeroDensity b omega) := ENNReal.ofReal_mul hphi
      _ = ENNReal.ofReal (polyaGammaZeroDensity b omega) *
            ENNReal.ofReal
              (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi) :=
            mul_comm _ _
  have hf : Measurable
      (fun omega : ℝ => ENNReal.ofReal (polyaGammaZeroDensity b omega)) := by
    unfold polyaGammaZeroDensity
    measurability
  have hg : Measurable
      (fun omega : ℝ => ENNReal.ofReal
        (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi)) := by
    measurability
  calc
    polyaGammaConditionalMeasure b psi
        = volume.withDensity
            (fun omega : ℝ => ENNReal.ofReal
              (Real.exp (-(omega * psi ^ 2 / 2)) * polyaGammaZeroDensity b omega /
                polyaGammaTiltIntegral b psi)) := rfl
    _ = volume.withDensity
          (fun omega : ℝ => ENNReal.ofReal (polyaGammaZeroDensity b omega) *
            ENNReal.ofReal
              (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi)) := by
        rw [funext hpt]
    _ = (volume.withDensity
            (fun omega : ℝ => ENNReal.ofReal (polyaGammaZeroDensity b omega))).withDensity
          (fun omega : ℝ => ENNReal.ofReal
            (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi)) := by
        exact MeasureTheory.withDensity_mul (volume : Measure ℝ) hf hg
    _ = (polyaGammaMeasure b 0).withDensity
          (fun omega : ℝ => ENNReal.ofReal
            (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi)) := by
        rw [polya_gamma_zero_measure_with_density_892378d2 b hb]
    _ = polyaGammaMeasure b psi :=
        polya_gamma_measure_exponential_tilt_eq_a95c2bf9 b psi hb
  /- @proof-region region.target-node.session.7e06cc17633335c2 end -/

end Statlib.Imported
