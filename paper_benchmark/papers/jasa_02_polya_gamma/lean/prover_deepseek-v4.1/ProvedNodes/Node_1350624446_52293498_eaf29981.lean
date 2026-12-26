import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_zero_pushforward_integral_52293498 : ∀ (b psi : ℝ) (hb : 0 < b),
    ∫ omega : ℝ, Real.exp (-(omega * psi ^ 2 / 2)) ∂(polyaGammaMeasure b 0) =
      ∫ g : ℕ → ℝ,
          Real.exp (-(((1 / (2 * Real.pi ^ 2)) *
              ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2)) * psi ^ 2 / 2))
            ∂(Measure.infinitePi (fun _ : ℕ => gammaMeasure b 1)) := by
  /- @proof-region region.target-node.session.9d393f2b927fe56f begin -/
  intro b psi hb
  let ν : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  let F : (ℕ → ℝ) → ℝ := fun g =>
    (1 / (2 * Real.pi ^ 2)) *
      ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2)
  letI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  have hF : AEMeasurable F ν := by
    have hcoord : ∀ k : ℕ,
        Measurable (fun g : ℕ → ℝ => g k / (((k : ℝ) + 1 / 2) ^ 2)) := by
      intro k
      exact (measurable_pi_apply k).div_const _
    have hgamma_eq : ProbabilityTheory.gammaMeasure b 1 =
        volume.withDensity
          (fun x : ℝ => ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 x)) := by
      rfl
    have hgamma_nonneg : ProbabilityTheory.gammaMeasure b 1 (Set.Iio 0) = 0 := by
      rw [hgamma_eq, MeasureTheory.withDensity_apply _ measurableSet_Iio]
      apply MeasureTheory.setLIntegral_eq_zero measurableSet_Iio
      intro a ha
      have hneg : ¬ (0 : ℝ) ≤ a := not_le.mpr ha
      simp [ProbabilityTheory.gammaPDFReal, hneg]
    have hmap_eval : ∀ k : ℕ,
        Measure.map (fun g : ℕ → ℝ => g k) ν =
          ProbabilityTheory.gammaMeasure b 1 := by
      intro k
      simpa [ν] using
        Measure.infinitePi_map_eval
          (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) k
    have hcoord_nonneg : ∀ k : ℕ, ∀ᵐ g ∂ν, 0 ≤ g k := by
      intro k
      have hmp := hmap_eval k
      have hpre : ν {g : ℕ → ℝ | ¬ 0 ≤ g k} = 0 := by
        have hmap_apply := Measure.map_apply (μ := ν)
          (f := fun g : ℕ → ℝ => g k) (s := Set.Iio 0)
          (measurable_pi_apply k) measurableSet_Iio
        calc
          ν {g : ℕ → ℝ | ¬ 0 ≤ g k}
              = ν ((fun g : ℕ → ℝ => g k) ⁻¹' Set.Iio 0) := by
                congr 1
                ext g
                exact not_le
          _ = (Measure.map (fun g : ℕ → ℝ => g k) ν) (Set.Iio 0) :=
                hmap_apply.symm
          _ = ProbabilityTheory.gammaMeasure b 1 (Set.Iio 0) := by rw [hmp]
          _ = 0 := hgamma_nonneg
      exact hpre
    have hall_nonneg : ∀ᵐ g ∂ν, ∀ k : ℕ, 0 ≤ g k := by
      rw [MeasureTheory.ae_all_iff]
      exact hcoord_nonneg
    have hpdf_integrable :
        IntegrableOn (fun x : ℝ => ProbabilityTheory.gammaPDFReal b 1 x * x)
          (Set.Ioi 0) volume := by
      have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ b)
          (Set.Ioi 0) volume := by
        simpa using Real.GammaIntegral_convergent (s := b + 1) (by linarith)
      have hconst : IntegrableOn
          (fun x : ℝ => (Real.Gamma b)⁻¹ * (Real.exp (-x) * x ^ b))
          (Set.Ioi 0) volume := hbase.const_mul (Real.Gamma b)⁻¹
      refine hconst.congr_fun ?_ measurableSet_Ioi
      intro x hx
      symm
      have hxpos : 0 < x := hx
      have hxpow : x ^ (b - 1) * x = x ^ b := by
        calc
          x ^ (b - 1) * x = x ^ (b - 1) * x ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = x ^ ((b - 1) + 1) := (Real.rpow_add hxpos (b - 1) 1).symm
          _ = x ^ b := by congr 1; ring
      calc
        ProbabilityTheory.gammaPDFReal b 1 x * x
            = ((Real.Gamma b)⁻¹ * x ^ (b - 1) * Real.exp (-x)) * x := by
              simp [ProbabilityTheory.gammaPDFReal, le_of_lt hxpos]
        _ = (Real.Gamma b)⁻¹ * (Real.exp (-x) * (x ^ (b - 1) * x)) := by
              ring
        _ = (Real.Gamma b)⁻¹ * (Real.exp (-x) * x ^ b) := by rw [hxpow]
    have hgamma_moment_fin :
        ∫⁻ x : ℝ, ENNReal.ofReal x ∂(ProbabilityTheory.gammaMeasure b 1) < ⊤ := by
      rw [hgamma_eq, MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume
        (by measurability) (by measurability)]
      have hpoint :
          (fun a : ℝ => ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 a) *
              ENNReal.ofReal a) =
            Set.indicator (Set.Ioi 0)
              (fun a : ℝ => ENNReal.ofReal
                (ProbabilityTheory.gammaPDFReal b 1 a * a)) := by
        funext a
        by_cases ha : 0 < a
        · simp only [Set.indicator, Set.mem_Ioi, ha, if_true]
          rw [ENNReal.ofReal_mul
            (ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) a)]
        · simp [Set.indicator, Set.mem_Ioi, ha,
            ENNReal.ofReal_of_nonpos (not_lt.mp ha)]
      change ∫⁻ a : ℝ, ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 a) *
          ENNReal.ofReal a ∂volume < ⊤
      rw [hpoint, MeasureTheory.lintegral_indicator measurableSet_Ioi]
      exact MeasureTheory.IntegrableOn.setLIntegral_lt_top hpdf_integrable
    let W : ℕ → ℝ := fun k => ((k : ℝ) + 1 / 2) ^ 2
    have hW_pos : ∀ k : ℕ, 0 < W k := by
      intro k
      dsimp [W]
      positivity
    have hcoord_lintegral (k : ℕ) :
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g k / W k) ∂ν =
          ENNReal.ofReal (W k)⁻¹ *
            ∫⁻ x : ℝ, ENNReal.ofReal x ∂(ProbabilityTheory.gammaMeasure b 1) := by
      have hfac : ∀ x : ℝ, ENNReal.ofReal (x / W k) =
          ENNReal.ofReal (W k)⁻¹ * ENNReal.ofReal x := by
        intro x
        rw [div_eq_mul_inv, mul_comm x (W k)⁻¹,
          ENNReal.ofReal_mul (inv_nonneg.mpr (hW_pos k).le)]
      calc
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g k / W k) ∂ν
            = ∫⁻ x : ℝ, ENNReal.ofReal (x / W k)
                ∂(Measure.map (fun g : ℕ → ℝ => g k) ν) := by
              rw [MeasureTheory.lintegral_map
                (by measurability : Measurable (fun x : ℝ => ENNReal.ofReal (x / W k)))
                (measurable_pi_apply k)]
        _ = ∫⁻ x : ℝ, ENNReal.ofReal (x / W k)
                ∂(ProbabilityTheory.gammaMeasure b 1) := by rw [hmap_eval k]
        _ = ∫⁻ x : ℝ, ENNReal.ofReal (W k)⁻¹ * ENNReal.ofReal x
                ∂(ProbabilityTheory.gammaMeasure b 1) := by simp_rw [hfac]
        _ = ENNReal.ofReal (W k)⁻¹ *
              ∫⁻ x : ℝ, ENNReal.ofReal x ∂(ProbabilityTheory.gammaMeasure b 1) := by
              rw [MeasureTheory.lintegral_const_mul _ (by measurability)]
    have hcoord_lintegral_fin (k : ℕ) :
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g k / W k) ∂ν < ⊤ := by
      rw [hcoord_lintegral k]
      exact ENNReal.mul_lt_top (by simp) hgamma_moment_fin
    have hW_inv_summable : Summable (fun k : ℕ => (W k)⁻¹) := by
      have h := (Real.summable_one_div_nat_add_rpow (1 / 2 : ℝ) 2).mpr
        (by norm_num)
      refine h.congr ?_
      intro k
      dsimp [W]
      rw [abs_of_pos (show (0 : ℝ) < (k : ℝ) + 1 / 2 by positivity), one_div,
        Real.rpow_two]
    have hW_inv_nonneg : ∀ k : ℕ, 0 ≤ (W k)⁻¹ := fun k =>
      inv_nonneg.mpr (hW_pos k).le
    have hW_tsum_enn_fin :
        (∑' k : ℕ, ENNReal.ofReal ((W k)⁻¹)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hW_inv_nonneg hW_inv_summable]
      exact ENNReal.ofReal_lt_top
    have hlintegral_tsum_fin :
        ∫⁻ g : ℕ → ℝ, ∑' k : ℕ, ENNReal.ofReal (g k / W k) ∂ν < ⊤ := by
      rw [MeasureTheory.lintegral_tsum (fun k : ℕ =>
        (((measurable_pi_apply k).div_const (W k)).ennreal_ofReal).aemeasurable)]
      simp_rw [hcoord_lintegral]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top hW_tsum_enn_fin hgamma_moment_fin
    have hseries : AEMeasurable
        (fun g : ℕ → ℝ => ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2)) ν := by
      let S : (ℕ → ℝ) → ENNReal := fun g =>
        ∑' k : ℕ, ENNReal.ofReal (g k / W k)
      have hS_meas : Measurable S := by
        dsimp [S]
        exact Measurable.ennreal_tsum (f := fun (k : ℕ) (g : ℕ → ℝ) =>
          ENNReal.ofReal (g k / W k)) (fun k : ℕ => (hcoord k).ennreal_ofReal)
      have htoReal_ae : (fun g : ℕ → ℝ => (S g).toReal) =ᵐ[ν]
          (fun g : ℕ → ℝ =>
            ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2)) := by
        filter_upwards [hall_nonneg] with g hg
        dsimp [S]
        rw [ENNReal.tsum_toReal_eq (fun k : ℕ => ENNReal.ofReal_ne_top)]
        have hfun : (fun k : ℕ =>
              (ENNReal.ofReal (g k / W k)).toReal) =
            (fun k : ℕ => g k / (((k : ℝ) + 1 / 2) ^ 2)) := by
          funext k
          exact ENNReal.toReal_ofReal (div_nonneg (hg k) (hW_pos k).le)
        rw [hfun]
      exact hS_meas.aemeasurable.ennreal_toReal.congr htoReal_ae
    simpa only [F] using hseries.const_mul (1 / (2 * Real.pi ^ 2))
  have hexp : AEStronglyMeasurable
      (fun omega : ℝ => Real.exp (-(omega * psi ^ 2 / 2)))
      (Measure.map F ν) := by
    exact (by fun_prop : Continuous fun omega : ℝ =>
      Real.exp (-(omega * psi ^ 2 / 2))).aestronglyMeasurable
  rw [polyaGammaMeasure, dif_pos hb]
  have hz : (0 : ℝ) ^ 2 / (4 * Real.pi ^ 2) = 0 := by norm_num
  simp only [hz, add_zero]
  change ∫ omega : ℝ, Real.exp (-(omega * psi ^ 2 / 2)) ∂(Measure.map F ν) = _
  rw [MeasureTheory.integral_map hF hexp]
  /- @proof-region region.target-node.session.9d393f2b927fe56f end -/

end Statlib.Imported
