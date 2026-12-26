import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1075298956_9ea22e91_2bfdadcb
open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_zero_measure_with_density_892378d2 : ∀ (b : ℝ) (hb : 0 < b),
    polyaGammaMeasure b 0 =
      volume.withDensity (fun omega : ℝ => ENNReal.ofReal (polyaGammaZeroDensity b omega)) := by
  /- @proof-region region.target-node.session.83136e9cc40f913a begin -/
  intro b hb
  have hAC : polyaGammaMeasure b 0 ≪ (volume : Measure ℝ) :=
    polya_gamma_zero_absolutely_continuous_volume_9ea22e91 b hb
  haveI : IsFiniteMeasure (polyaGammaMeasure b 0) := by
    unfold polyaGammaMeasure
    rw [dif_pos hb]
    letI : IsProbabilityMeasure (gammaMeasure b 1) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
    infer_instance
  have hμfin : (polyaGammaMeasure b 0) Set.univ < ⊤ := measure_lt_top _ _
  have hfint :
      ∫⁻ ω : ℝ, Measure.rnDeriv (polyaGammaMeasure b 0) volume ω ∂volume < ⊤ :=
    Measure.lintegral_rnDeriv_lt_top (polyaGammaMeasure b 0) volume
  have hf_ne_top :
      ∀ᵐ ω : ℝ ∂volume, Measure.rnDeriv (polyaGammaMeasure b 0) volume ω ≠ ⊤ := by
    filter_upwards [ae_lt_top
      (Measure.measurable_rnDeriv (polyaGammaMeasure b 0) volume) (ne_of_lt hfint)] with ω hω
    exact ne_of_lt hω
  have hdens :
      (fun ω : ℝ => Measure.rnDeriv (polyaGammaMeasure b 0) volume ω) =ᵐ[volume]
        (fun ω : ℝ => ENNReal.ofReal (polyaGammaZeroDensity b ω)) := by
    filter_upwards [hf_ne_top] with ω hω
    unfold polyaGammaZeroDensity
    exact (ENNReal.ofReal_toReal hω).symm
  calc
    polyaGammaMeasure b 0
        = volume.withDensity (Measure.rnDeriv (polyaGammaMeasure b 0) volume) :=
          (Measure.withDensity_rnDeriv_eq (polyaGammaMeasure b 0) volume hAC).symm
    _ = volume.withDensity (fun ω : ℝ => ENNReal.ofReal (polyaGammaZeroDensity b ω)) :=
          withDensity_congr_ae hdens
  /- @proof-region region.target-node.session.83136e9cc40f913a end -/

end Statlib.Imported
