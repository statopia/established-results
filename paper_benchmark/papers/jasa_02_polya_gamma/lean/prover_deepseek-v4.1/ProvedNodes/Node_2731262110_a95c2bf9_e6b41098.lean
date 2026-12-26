import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1155299227_710199d0_26980392
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_128691519_a4533328_c15d0028
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1972081414_4dfbbf2d_5f8c4631
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_3748615306_71863ae9_26dfed82


open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_measure_exponential_tilt_eq_a95c2bf9 : ∀ (b psi : ℝ) (hb : 0 < b),
    (polyaGammaMeasure b 0).withDensity
      (fun omega : ℝ =>
        ENNReal.ofReal
          (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi))
      = polyaGammaMeasure b psi := by
  /- @proof-region region.target-node.session.9f170ef79db09e6d begin -/
  intro b psi hb
  have hIpos : 0 < polyaGammaTiltIntegral b psi := by
    rw [polya_gamma_tilt_integral_eq_cosh_rpow_a4533328 b psi hb]
    exact Real.rpow_pos_of_pos (Real.cosh_pos _) _
  have hprod := polya_gamma_tilted_product_measure_4dfbbf2d b psi hb
  have hmap := polya_gamma_tilted_product_pushforward_71863ae9 b psi hb
  have hS0_ae_meas :
      AEMeasurable
        (fun g : ℕ → ℝ =>
          (1 / (2 * Real.pi ^ 2)) *
            ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2))
        (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) := by
    let ν : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
    haveI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
    have hgamma_nonneg :
        ∀ᵐ x ∂(ProbabilityTheory.gammaMeasure b 1), 0 ≤ x := by
      rw [MeasureTheory.ae_iff]
      have hzero : ProbabilityTheory.gammaMeasure b 1 (Set.Iio (0 : ℝ)) = 0 := by
        rw [ProbabilityTheory.gammaMeasure]
        rw [MeasureTheory.withDensity_apply (ProbabilityTheory.gammaPDF b 1) measurableSet_Iio]
        exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos (a := b) (r := 1) (x := 0) le_rfl
      have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio (0 : ℝ) := by
        ext x
        simp [not_le]
      rw [hset]
      exact hzero
    have hcoord (k : ℕ) : ∀ᵐ g ∂ν, 0 ≤ g k := by
      have hmp :=
        measurePreserving_eval_infinitePi
          (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) k
      exact hmp.quasiMeasurePreserving.ae hgamma_nonneg
    have hcoords : ∀ᵐ g ∂ν, ∀ k : ℕ, 0 ≤ g k :=
      MeasureTheory.ae_all_iff.mpr hcoord
    have hf (k : ℕ) :
        Measurable (fun g : ℕ → ℝ =>
          ENNReal.ofReal
            ((1 / (2 * Real.pi ^ 2)) *
              (g k / (((k : ℝ) + 1 / 2) ^ 2)))) := by
      have hdiv : Measurable (fun g : ℕ → ℝ =>
          g k / (((k : ℝ) + 1 / 2) ^ 2)) :=
        (measurable_pi_apply k).div_const _
      exact (hdiv.const_mul (1 / (2 * Real.pi ^ 2))).ennreal_ofReal
    have hsum_meas :
        Measurable (fun g : ℕ → ℝ =>
          ∑' k : ℕ,
            ENNReal.ofReal
              ((1 / (2 * Real.pi ^ 2)) *
                (g k / (((k : ℝ) + 1 / 2) ^ 2)))) :=
      Measurable.ennreal_tsum hf
    have hT_meas :
        Measurable (fun g : ℕ → ℝ =>
          (∑' k : ℕ,
            ENNReal.ofReal
              ((1 / (2 * Real.pi ^ 2)) *
                (g k / (((k : ℝ) + 1 / 2) ^ 2)))).toReal) :=
      hsum_meas.ennreal_toReal
    refine hT_meas.aemeasurable.congr ?_
    filter_upwards [hcoords] with g hg
    have hden (k : ℕ) : 0 < (((k : ℝ) + 1 / 2) ^ 2) := by positivity
    calc
      (∑' k : ℕ,
          ENNReal.ofReal
            ((1 / (2 * Real.pi ^ 2)) *
              (g k / (((k : ℝ) + 1 / 2) ^ 2)))).toReal
          = ∑' k : ℕ,
              (ENNReal.ofReal
                ((1 / (2 * Real.pi ^ 2)) *
                  (g k / (((k : ℝ) + 1 / 2) ^ 2)))).toReal := by
            rw [ENNReal.tsum_toReal_eq]
            intro k
            exact ENNReal.ofReal_ne_top
      _ = ∑' k : ℕ,
            (1 / (2 * Real.pi ^ 2)) *
              (g k / (((k : ℝ) + 1 / 2) ^ 2)) := by
            congr with k
            have hk : 0 ≤ (1 / (2 * Real.pi ^ 2)) *
                (g k / (((k : ℝ) + 1 / 2) ^ 2)) := by
              apply mul_nonneg (by positivity)
              exact div_nonneg (hg k) (le_of_lt (hden k))
            exact ENNReal.toReal_ofReal hk
      _ = (1 / (2 * Real.pi ^ 2)) *
            ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2) := by
            rw [tsum_mul_left]
  let S0 : (ℕ → ℝ) → ℝ := fun g =>
    (1 / (2 * Real.pi ^ 2)) *
      ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2)
  let φ : ℝ → ENNReal := fun omega =>
    ENNReal.ofReal
      (Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi)
  let ν : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  let ρ : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun k : ℕ =>
      ProbabilityTheory.gammaMeasure b
        (1 + (psi ^ 2 / 2) *
          (1 / (2 * Real.pi ^ 2 * (((k : ℝ) + 1 / 2) ^ 2)))))
  let dA : (ℕ → ℝ) → ENNReal := fun g =>
    ENNReal.ofReal
      (Real.exp (-((∑' k : ℕ,
          (1 / (2 * Real.pi ^ 2 * (((k : ℝ) + 1 / 2) ^ 2))) * g k) *
            psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi)
  have hφ_meas : Measurable φ := by
    apply Measurable.ennreal_ofReal
    have hcont : Continuous (fun omega : ℝ =>
        Real.exp (-(omega * psi ^ 2 / 2)) / polyaGammaTiltIntegral b psi) := by
      fun_prop
    exact hcont.measurable
  have hνS0 : AEMeasurable S0 ν := hS0_ae_meas
  have hprod' : ν.withDensity dA = ρ := hprod
  have hmap' : Measure.map S0 ρ = polyaGammaMeasure b psi := hmap
  rcases hνS0 with ⟨h, hh_meas, hS0_eq_h⟩
  have hcomm_h :
      Measure.map h (ν.withDensity (fun g => φ (h g))) =
        (Measure.map h ν).withDensity φ := by
    refine Measure.ext ?_
    intro s hs
    rw [Measure.map_apply hh_meas hs]
    rw [MeasureTheory.withDensity_apply (fun g => φ (h g)) (hh_meas hs)]
    rw [MeasureTheory.withDensity_apply φ hs]
    rw [MeasureTheory.setLIntegral_map hs hφ_meas hh_meas]
  have hdens_S0_h :
      (fun g : ℕ → ℝ => φ (S0 g)) =ᵐ[ν] (fun g => φ (h g)) := by
    filter_upwards [hS0_eq_h] with g hg
    rw [hg]
  have hS0_eq_h_density :
      S0 =ᵐ[ν.withDensity (fun g => φ (h g))] h :=
    Filter.Eventually.filter_mono
      (MeasureTheory.withDensity_absolutelyContinuous ν
        (fun g => φ (h g))).ae_le hS0_eq_h
  have hcomm_S0 :
      Measure.map S0 (ν.withDensity (fun g => φ (S0 g))) =
        (Measure.map S0 ν).withDensity φ := by
    have hmap_eq : Measure.map S0 ν = Measure.map h ν :=
      Measure.map_congr hS0_eq_h
    calc
      Measure.map S0 (ν.withDensity (fun g => φ (S0 g)))
          = Measure.map S0 (ν.withDensity (fun g => φ (h g))) := by
              rw [MeasureTheory.withDensity_congr_ae hdens_S0_h]
      _ = Measure.map h (ν.withDensity (fun g => φ (h g))) := by
              exact Measure.map_congr hS0_eq_h_density
      _ = (Measure.map h ν).withDensity φ := hcomm_h
      _ = (Measure.map S0 ν).withDensity φ := by
              rw [hmap_eq]
  have hdens_A : (fun g : ℕ → ℝ => φ (S0 g)) = dA := by
    funext g
    have hsum_eq :
        (1 / (2 * Real.pi ^ 2)) *
            (∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2))
          = ∑' k : ℕ,
              (1 / (2 * Real.pi ^ 2 * (((k : ℝ) + 1 / 2) ^ 2))) * g k := by
      calc
        (1 / (2 * Real.pi ^ 2)) *
            (∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2))
            = ∑' k : ℕ,
                (1 / (2 * Real.pi ^ 2)) *
                  (g k / (((k : ℝ) + 1 / 2) ^ 2)) := by
                rw [tsum_mul_left]
        _ = ∑' k : ℕ,
                (1 / (2 * Real.pi ^ 2 * (((k : ℝ) + 1 / 2) ^ 2))) * g k := by
                congr with k
                have hden : (((k : ℝ) + 1 / 2) ^ 2) ≠ 0 := by positivity
                field_simp [Real.pi_ne_zero, hden]
    dsimp [φ, S0, dA]
    rw [hsum_eq]
  have hdensity_eq :
      ν.withDensity (fun g : ℕ → ℝ => φ (S0 g)) = ν.withDensity dA := by
    rw [hdens_A]
  have hμ0 : polyaGammaMeasure b 0 = Measure.map S0 ν := by
    unfold polyaGammaMeasure
    simp only [dif_pos hb]
    dsimp [S0, ν]
    simp
  change (polyaGammaMeasure b 0).withDensity φ = polyaGammaMeasure b psi
  rw [hμ0]
  rw [← hcomm_S0]
  rw [hdensity_eq]
  rw [hprod']
  exact hmap'
  /- @proof-region region.target-node.session.9f170ef79db09e6d end -/

end Statlib.Imported
