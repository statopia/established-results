import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1047023018_1bb7dc07_6a9d2b65
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1155299227_710199d0_26980392
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_128691519_a4533328_c15d0028
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_332249879_fb7e4909_784dfc8b
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_3726740889_c2e0704d_f7dd81f2


open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_tilted_product_measure_4dfbbf2d : ∀ (b psi : ℝ) (hb : 0 < b),
    (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b (1 : ℝ))).withDensity
      (fun g : ℕ → ℝ =>
        ENNReal.ofReal
          (Real.exp (-((∑' k : ℕ,
              (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) * g k) * psi ^ 2 / 2))
            / polyaGammaTiltIntegral b psi))
    = Measure.infinitePi
      (fun k : ℕ =>
        ProbabilityTheory.gammaMeasure b
          (1 + (psi ^ 2 / 2) * (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)))) := by
  /- @proof-region region.target-node.session.08f888bae22e37be begin -/
  intro b psi hb
  let a : ℕ → ℝ := fun k =>
    1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
  let t : ℕ → ℝ := fun k => (psi ^ 2 / 2) * a k
  let ν : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  have ht_nonneg (k : ℕ) : 0 ≤ t k := by
    dsimp [t, a]
    positivity
  have ht_pos (k : ℕ) : 0 < 1 + t k := by
    linarith [ht_nonneg k]
  haveI : ∀ k : ℕ,
      IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b (1 + t k)) :=
    fun k => ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (ht_pos k)
  let dens₁ : (ℕ → ℝ) → ENNReal := fun g =>
    ENNReal.ofReal
      (Real.exp (-((∑' k : ℕ, a k * g k) * psi ^ 2 / 2)) /
        polyaGammaTiltIntegral b psi)
  let dens₂ : (ℕ → ℝ) → ENNReal := fun g =>
    ENNReal.ofReal
      (Real.exp (-(∑' k : ℕ, t k * g k)) /
        polyaGammaTiltIntegral b psi)
  have hdens_ae : dens₁ =ᵐ[ν] dens₂ := by
    filter_upwards [polya_gamma_density_exponent_ae_eq_1bb7dc07 b psi hb] with g hg
    simpa [dens₁, dens₂, a, t, ν] using hg.2.2.2.2
  have hmu : ν.withDensity dens₁ = ν.withDensity dens₂ :=
    MeasureTheory.withDensity_congr_ae hdens_ae
  change ν.withDensity dens₁ =
    Measure.infinitePi (fun k : ℕ => ProbabilityTheory.gammaMeasure b (1 + t k))
  rw [hmu]
  apply Measure.eq_infinitePi
  intro s A hA
  have hcyl :=
    polya_gamma_tilted_cylinder_lintegral_fb7e4909 b psi hb s A hA
  simpa [a, t, ν, dens₂, Set.pi] using hcyl
  /- @proof-region region.target-node.session.08f888bae22e37be end -/

end Statlib.Imported
