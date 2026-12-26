import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1401575542_7e062edf_1b860db7
open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem zero_tilt_integral_as_mg_expectation_710199d0 : ∀ (b psi : ℝ) (hb : 0 < b),
    polyaGammaTiltIntegral b psi =
      ∫ omega : ℝ, Real.exp (-(omega * psi ^ 2 / 2)) ∂(polyaGammaMeasure b 0) := by
  /- @proof-region region.target-node.session.e39ba5028bed508e begin -/
  intro b psi hb
  haveI hgamma : IsProbabilityMeasure (gammaMeasure b 1) :=
    isProbabilityMeasure_gammaMeasure hb (by norm_num)
  have hmain := polya_gamma_absolutely_continuous_and_support_7e062edf b hb
  have hac : polyaGammaMeasure b 0 ≪ volume := hmain.1
  have hsupp : polyaGammaMeasure b 0 (Set.Iic (0 : ℝ)) = 0 := hmain.2
  haveI hfinite : IsFiniteMeasure (polyaGammaMeasure b 0) := by
    constructor
    rw [polyaGammaMeasure, dif_pos hb]
    by_cases hf : AEMeasurable
        (fun g : ℕ → ℝ => (1 / (2 * Real.pi ^ 2)) *
          ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 / (4 * Real.pi ^ 2)))
        (Measure.infinitePi (fun _ : ℕ => gammaMeasure b 1))
    · rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]
      simp
    · rw [Measure.map_of_not_aemeasurable hf]
      simp
  haveI hdec : (polyaGammaMeasure b 0).HaveLebesgueDecomposition volume := by infer_instance
  have hdecomp :
      volume.withDensity (Measure.rnDeriv (polyaGammaMeasure b 0) volume) =
        polyaGammaMeasure b 0 := by
    exact (Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq).mp hac
  let D : ℝ → ENNReal := Measure.rnDeriv (polyaGammaMeasure b 0) volume
  let f : ℝ → ℝ := fun omega => Real.exp (-(omega * psi ^ 2 / 2))
  let g : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator f
  have hDmeas : Measurable D := Measure.measurable_rnDeriv _ _
  have hDlt : ∀ᵐ omega ∂volume, D omega < ⊤ := Measure.rnDeriv_lt_top _ _
  have hμ_ae : ∀ᵐ omega ∂(polyaGammaMeasure b 0), omega ∈ Set.Ioi (0 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    simpa using hsupp
  have hfg : f =ᵐ[polyaGammaMeasure b 0] g := by
    filter_upwards [hμ_ae] with omega hω
    simp [g, hω]
  have hmain_int :
      ∫ omega, f omega ∂(polyaGammaMeasure b 0) =
        ∫ omega, g omega ∂(polyaGammaMeasure b 0) :=
    integral_congr_ae hfg
  have hwith :
      ∫ omega, g omega ∂(polyaGammaMeasure b 0) =
        ∫ omega, g omega ∂(volume.withDensity D) := by
    rw [show volume.withDensity D = polyaGammaMeasure b 0 from hdecomp]
  have hdens :
      ∫ omega, g omega ∂(volume.withDensity D) =
        ∫ omega, (D omega).toReal • g omega ∂volume :=
    integral_withDensity_eq_integral_toReal_smul hDmeas hDlt g
  have hindicator :
      (fun omega : ℝ => (D omega).toReal • g omega) =
        (Set.Ioi (0 : ℝ)).indicator (fun omega => f omega * (D omega).toReal) := by
    funext omega
    by_cases hω : omega ∈ Set.Ioi (0 : ℝ)
    · simp [g, hω, smul_eq_mul, mul_comm]
    · simp [g, hω]
  have hrestrict :
      ∫ omega, (D omega).toReal • g omega ∂volume =
        ∫ omega in Set.Ioi (0 : ℝ), f omega * (D omega).toReal ∂volume := by
    rw [hindicator, integral_indicator measurableSet_Ioi]
  calc
    polyaGammaTiltIntegral b psi
        = ∫ omega in Set.Ioi (0 : ℝ), f omega * (D omega).toReal ∂volume := by
          simp [polyaGammaTiltIntegral, polyaGammaZeroDensity, f, D]
    _ = ∫ omega, (D omega).toReal • g omega ∂volume := hrestrict.symm
    _ = ∫ omega, g omega ∂(volume.withDensity D) := hdens.symm
    _ = ∫ omega, g omega ∂(polyaGammaMeasure b 0) := hwith.symm
    _ = ∫ omega, f omega ∂(polyaGammaMeasure b 0) := hmain_int.symm
  /- @proof-region region.target-node.session.e39ba5028bed508e end -/

end Statlib.Imported
