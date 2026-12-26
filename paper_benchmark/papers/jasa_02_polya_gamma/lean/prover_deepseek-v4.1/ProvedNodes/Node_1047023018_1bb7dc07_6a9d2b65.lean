import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_density_exponent_ae_eq_1bb7dc07 : ∀ (b psi : ℝ) (hb : 0 < b),
    let nu : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
    let a : ℕ → ℝ := fun k =>
      1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
    let t : ℕ → ℝ := fun k => (psi ^ 2 / 2) * a k
    ∀ᵐ g ∂nu,
      Summable (fun k : ℕ => a k * g k) ∧
      Summable (fun k : ℕ => t k * g k) ∧
      (∀ k : ℕ, 0 ≤ a k * g k) ∧
      (∑' k : ℕ, t k * g k = (∑' k : ℕ, a k * g k) * (psi ^ 2 / 2)) ∧
      ENNReal.ofReal
          (Real.exp (-((∑' k : ℕ, a k * g k) * psi ^ 2 / 2)) /
            polyaGammaTiltIntegral b psi) =
        ENNReal.ofReal
          (Real.exp (-(∑' k : ℕ, t k * g k)) /
            polyaGammaTiltIntegral b psi) := by
  /- @proof-region region.target-node.session.97af46ddf361d5ef begin -/
  intro b psi hb
  dsimp only
  haveI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  have hgamma_support : ProbabilityTheory.gammaMeasure b 1 (Set.Iio 0) = 0 := by
    rw [ProbabilityTheory.gammaMeasure, MeasureTheory.withDensity_apply _ measurableSet_Iio]
    exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos (le_refl (0 : ℝ))
  have hgamma_pdf_meas : ∀ a : ℝ,
      Measurable (ProbabilityTheory.gammaPDF a 1) := by
    intro a
    change Measurable (fun x : ℝ =>
      ENNReal.ofReal (ProbabilityTheory.gammaPDFReal a 1 x))
    exact (ProbabilityTheory.measurable_gammaPDFReal a 1).ennreal_ofReal
  have hgamma_moment_ne_top :
      (∫⁻ x : ℝ, ENNReal.ofReal (max x 0)
        ∂ProbabilityTheory.gammaMeasure b 1) ≠ ⊤ := by
    have hmoment_meas : Measurable (fun x : ℝ => ENNReal.ofReal (max x 0)) :=
      (measurable_id.max (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))).ennreal_ofReal
    have hpdf_mul : ∀ x : ℝ,
        ProbabilityTheory.gammaPDF b 1 x * ENNReal.ofReal (max x 0) =
          ENNReal.ofReal b * ProbabilityTheory.gammaPDF (b + 1) 1 x := by
      intro x
      by_cases hxneg : x < 0
      · rw [ProbabilityTheory.gammaPDF_of_neg hxneg,
          ProbabilityTheory.gammaPDF_of_neg (a := b + 1) hxneg]
        simp
      · have hx : 0 ≤ x := le_of_not_gt hxneg
        by_cases hxzero : x = 0
        · subst x
          rw [ProbabilityTheory.gammaPDF_eq (b + 1) 1 0]
          have hexp : (b + 1) - 1 = b := by ring
          rw [hexp]
          simp [ProbabilityTheory.gammaPDF_eq, Real.zero_rpow hb.ne']
        · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hxzero)
          rw [ProbabilityTheory.gammaPDF_eq b 1 x,
            ProbabilityTheory.gammaPDF_eq (b + 1) 1 x]
          have hmax : max x 0 = x := max_eq_left hx
          have hpow2 : (b + 1) - 1 = b := by ring
          rw [hmax, hpow2]
          simp only [if_pos hx, Real.one_rpow, one_mul]
          have hA_nonneg : 0 ≤ (1 / Real.Gamma b) * x ^ (b - 1) * Real.exp (-x) := by
            exact mul_nonneg
              (mul_nonneg (div_nonneg zero_le_one (Real.Gamma_pos_of_pos hb).le)
                (Real.rpow_pos_of_pos hxpos _).le)
              (Real.exp_pos _).le
          rw [← ENNReal.ofReal_mul hA_nonneg, ← ENNReal.ofReal_mul hb.le]
          apply congrArg ENNReal.ofReal
          have hGamma : Real.Gamma (b + 1) = b * Real.Gamma b :=
            Real.Gamma_add_one hb.ne'
          have hpow : x ^ (b - 1) * x = x ^ b := by
            have h := Real.rpow_add hxpos (b - 1) 1
            have h1 : (b - 1) + 1 = b := by ring
            rw [h1, Real.rpow_one] at h
            exact h.symm
          calc
            ((1 / Real.Gamma b) * x ^ (b - 1) * Real.exp (-x)) * x
                = (1 / Real.Gamma b) * (x ^ (b - 1) * x) * Real.exp (-x) := by ring
            _ = (1 / Real.Gamma b) * x ^ b * Real.exp (-x) := by rw [hpow]
            _ = b * ((1 / Real.Gamma (b + 1)) * x ^ b * Real.exp (-x)) := by
              rw [hGamma]
              field_simp [hb.ne', (Real.Gamma_pos_of_pos hb).ne']
    rw [ProbabilityTheory.gammaMeasure,
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ (hgamma_pdf_meas b) hmoment_meas]
    calc
      (∫⁻ x : ℝ, (ProbabilityTheory.gammaPDF b 1 * fun x =>
          ENNReal.ofReal (max x 0)) x) =
          ∫⁻ x : ℝ, ENNReal.ofReal b * ProbabilityTheory.gammaPDF (b + 1) 1 x := by
        apply MeasureTheory.lintegral_congr
        intro x
        exact hpdf_mul x
      _ = ENNReal.ofReal b * ∫⁻ x : ℝ, ProbabilityTheory.gammaPDF (b + 1) 1 x := by
        rw [MeasureTheory.lintegral_const_mul _ (hgamma_pdf_meas (b + 1))]
      _ = ENNReal.ofReal b := by
        rw [ProbabilityTheory.lintegral_gammaPDF_eq_one (by linarith) (by norm_num)]
        simp
      _ ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_coord : ∀ᵐ g ∂Measure.infinitePi
      (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1), ∀ k : ℕ, 0 ≤ g k := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    rw [MeasureTheory.ae_iff]
    have hmeas : Measurable (fun g : ℕ → ℝ => g k) := measurable_pi_apply k
    have hset : {g : ℕ → ℝ | ¬ 0 ≤ g k} =
        (fun g : ℕ → ℝ => g k) ⁻¹' Set.Iio (0 : ℝ) := by
      ext g
      simp [Set.Iio]
    rw [hset, ← Measure.map_apply hmeas measurableSet_Iio]
    rw [Measure.infinitePi_map_eval]
    exact hgamma_support
  have ha_nonneg : ∀ k : ℕ,
      0 ≤ 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) := by
    intro k
    positivity
  have hbase_summable : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have hpow : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)
      (k := 1)).mpr hpow
    simpa [Nat.cast_add, Nat.cast_one] using hshift
  have ha_summable : Summable (fun k : ℕ =>
      1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) := by
    refine Summable.of_nonneg_of_le ha_nonneg ?_ hbase_summable
    intro k
    have hpi2 : (4 : ℝ) ≤ 2 * Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three]
    have hden : ((k : ℝ) + 1) ^ 2 ≤
        2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 := by
      have hsquare : 0 ≤ ((k : ℝ) + 1 / 2) ^ 2 := sq_nonneg _
      have hratio : ((k : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1 / 2) ^ 2 := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [sq_nonneg (k : ℝ)]
      calc
        ((k : ℝ) + 1) ^ 2
            ≤ 4 * ((k : ℝ) + 1 / 2) ^ 2 := hratio
        _ ≤ (2 * Real.pi ^ 2) * ((k : ℝ) + 1 / 2) ^ 2 :=
              mul_le_mul_of_nonneg_right hpi2 hsquare
        _ = 2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 := by ring
    exact one_div_le_one_div_of_le (by positivity) hden
  have h_summ : ∀ᵐ g ∂Measure.infinitePi
      (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1),
      Summable (fun k : ℕ =>
        1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k) := by
    have hcoeff_ne_top :
        (∑' k : ℕ, ENNReal.ofReal
          (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2))) ≠ ⊤ :=
      Summable.tsum_ofReal_ne_top ha_summable
    have hterm_aemeas : ∀ k : ℕ, AEMeasurable (fun g : ℕ → ℝ =>
        ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
          ENNReal.ofReal (max (g k) (0 : ℝ))) (Measure.infinitePi
            (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) := by
      intro k
      have hk_meas : Measurable (fun g : ℕ → ℝ => g k) := measurable_pi_apply k
      have hmax_meas : Measurable (fun g : ℕ → ℝ => max (g k) (0 : ℝ)) :=
        hk_meas.max measurable_const
      have hof_meas : Measurable (fun g : ℕ → ℝ =>
          ENNReal.ofReal (max (g k) (0 : ℝ))) := hmax_meas.ennreal_ofReal
      exact (measurable_const.mul hof_meas).aemeasurable
    have hF_aemeas : AEMeasurable (fun g : ℕ → ℝ =>
        ∑' k : ℕ,
          ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
            ENNReal.ofReal (max (g k) (0 : ℝ)))
        (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) :=
      AEMeasurable.ennreal_tsum hterm_aemeas
    have hcoord_integral (k : ℕ) :
        (∫⁻ g : ℕ → ℝ,
          ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
            ENNReal.ofReal (max (g k) (0 : ℝ)) ∂Measure.infinitePi
              (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) =
          ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
            ∫⁻ x : ℝ, ENNReal.ofReal (max x (0 : ℝ))
              ∂ProbabilityTheory.gammaMeasure b 1 := by
      have hmeas_eval : Measurable (fun g : ℕ → ℝ => g k) := measurable_pi_apply k
      have hmeas_max : Measurable (fun x : ℝ => ENNReal.ofReal (max x (0 : ℝ))) :=
        (measurable_id.max
          (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))).ennreal_ofReal
      have hmeas_coord : Measurable (fun x : ℝ =>
          ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
            ENNReal.ofReal (max x (0 : ℝ))) :=
        measurable_const.mul hmeas_max
      calc
        (∫⁻ g : ℕ → ℝ,
          ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
            ENNReal.ofReal (max (g k) (0 : ℝ)) ∂Measure.infinitePi
              (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1))
            = ∫⁻ x : ℝ,
                ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
                  ENNReal.ofReal (max x (0 : ℝ))
                ∂Measure.map (fun g : ℕ → ℝ => g k)
                  (Measure.infinitePi
                    (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) := by
              rw [← MeasureTheory.lintegral_map hmeas_coord hmeas_eval]
        _ = ∫⁻ x : ℝ,
                ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
                  ENNReal.ofReal (max x (0 : ℝ))
                ∂ProbabilityTheory.gammaMeasure b 1 := by
              rw [Measure.infinitePi_map_eval]
        _ = ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
              ∫⁻ x : ℝ, ENNReal.ofReal (max x (0 : ℝ))
                ∂ProbabilityTheory.gammaMeasure b 1 := by
              rw [MeasureTheory.lintegral_const_mul _ hmeas_max]
    have h_total_ne_top :
        (∫⁻ g : ℕ → ℝ,
          (∑' k : ℕ,
            ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
              ENNReal.ofReal (max (g k) (0 : ℝ)))
          ∂Measure.infinitePi
            (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) ≠ ⊤ := by
      rw [MeasureTheory.lintegral_tsum hterm_aemeas]
      simp_rw [hcoord_integral]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top hcoeff_ne_top hgamma_moment_ne_top
    have hF_lt : ∀ᵐ g ∂Measure.infinitePi
        (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1),
        (∑' k : ℕ,
          ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
            ENNReal.ofReal (max (g k) (0 : ℝ))) < ⊤ :=
      MeasureTheory.ae_lt_top' hF_aemeas h_total_ne_top
    filter_upwards [h_coord, hF_lt] with g hg_nonneg hFg_lt
    have hreal_nonneg : ∀ k : ℕ,
        0 ≤ (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) * g k := by
      intro k
      exact mul_nonneg (ha_nonneg k) (hg_nonneg k)
    have htsum_eq :
        (∑' k : ℕ, ENNReal.ofReal
          ((1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) * g k)) =
          ∑' k : ℕ,
            ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) *
              ENNReal.ofReal (max (g k) (0 : ℝ)) := by
      apply tsum_congr
      intro k
      rw [show max (g k) (0 : ℝ) = g k from max_eq_left (hg_nonneg k)]
      exact ENNReal.ofReal_mul (ha_nonneg k)
    have htsum_lt : (∑' k : ℕ, ENNReal.ofReal
        ((1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) * g k)) < ⊤ := by
      rwa [htsum_eq]
    refine summable_of_sum_le (f := fun k : ℕ =>
        1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k)
      (c := (∑' k : ℕ, ENNReal.ofReal
        ((1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) * g k)).toReal)
      hreal_nonneg ?_
    intro s
    have hsum_nonneg : 0 ≤ ∑ k ∈ s,
        1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k :=
      Finset.sum_nonneg (fun k _ => hreal_nonneg k)
    have hsum_ofReal :
        ENNReal.ofReal (∑ k ∈ s,
          1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k) =
          ∑ k ∈ s, ENNReal.ofReal
            (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k) :=
      ENNReal.ofReal_sum_of_nonneg (fun k _ => hreal_nonneg k)
    have hle_enn :
        ENNReal.ofReal (∑ k ∈ s,
          1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k) ≤
          ∑' k : ℕ, ENNReal.ofReal
            (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k) := by
      rw [hsum_ofReal]
      exact ENNReal.sum_le_tsum s
    have htoReal := ENNReal.toReal_mono (ne_of_lt htsum_lt) hle_enn
    rw [ENNReal.toReal_ofReal hsum_nonneg] at htoReal
    exact htoReal
  filter_upwards [h_coord, h_summ] with g hg_nonneg hg_summ
  have ht_summ : Summable (fun k : ℕ =>
      ((psi ^ 2 / 2) *
        (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2))) * g k) := by
    simpa only [mul_assoc] using hg_summ.mul_left (psi ^ 2 / 2)
  have ht_nonneg : ∀ k : ℕ,
      0 ≤ ((psi ^ 2 / 2) *
        (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2))) * g k := by
    intro k
    exact mul_nonneg (mul_nonneg (by positivity) (ha_nonneg k)) (hg_nonneg k)
  have ht_sum :
      (∑' k : ℕ,
        ((psi ^ 2 / 2) *
          (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2))) * g k) =
      (∑' k : ℕ,
        1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k) *
        (psi ^ 2 / 2) := by
    have hfun : (fun k : ℕ =>
        ((psi ^ 2 / 2) *
          (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2))) * g k) =
        fun k : ℕ => (psi ^ 2 / 2) *
          (1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2) * g k) := by
      funext k
      ring
    rw [hfun, tsum_mul_left, mul_comm]
  refine ⟨hg_summ, ht_summ, ?_, ht_sum, ?_⟩
  · intro k
    exact mul_nonneg (ha_nonneg k) (hg_nonneg k)
  · rw [ht_sum]
    apply congrArg ENNReal.ofReal
    apply congrArg (fun y : ℝ => y / polyaGammaTiltIntegral b psi)
    apply congrArg Real.exp
    ring
  /- @proof-region region.target-node.session.97af46ddf361d5ef end -/

end Statlib.Imported
