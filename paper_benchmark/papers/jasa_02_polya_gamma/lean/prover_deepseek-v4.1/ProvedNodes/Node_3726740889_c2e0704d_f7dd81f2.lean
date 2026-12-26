import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1155299227_710199d0_26980392
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_1727508963_5ceee722_4c177b92

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open Filter Topology
open scoped ENNReal BigOperators

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_tilt_integral_infinite_product_c2e0704d : ∀ (b psi : ℝ) (hb : 0 < b),
    let c : ℕ → ℝ := fun k => 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
    let t : ℕ → ℝ := fun k => (psi ^ 2 / 2) * c k
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, Real.rpow (1 + t k) (-b))
        atTop (𝓝 (polyaGammaTiltIntegral b psi)) ∧
      Summable t ∧
      polyaGammaTiltIntegral b psi ≥ Real.exp (-b * (∑' k : ℕ, t k)) ∧
      0 < Real.exp (-b * (∑' k : ℕ, t k)) := by
  /- @proof-region region.target-node.session.fc9776ae89df1724 begin -/
  intro b psi hb
  let c : ℕ → ℝ := fun k => 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
  let t : ℕ → ℝ := fun k => (psi ^ 2 / 2) * c k
  change
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, Real.rpow (1 + t k) (-b))
        atTop (𝓝 (polyaGammaTiltIntegral b psi)) ∧
      Summable t ∧
      polyaGammaTiltIntegral b psi ≥ Real.exp (-b * (∑' k : ℕ, t k)) ∧
      0 < Real.exp (-b * (∑' k : ℕ, t k))
  have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow).2 (by norm_num)
  have hbase' : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 hbase
  have hbase'' : Summable (fun k : ℕ => (2 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) :=
    hbase'.mul_left (2 / Real.pi ^ 2)
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := by
    intro k
    unfold c
    positivity
  have hc_le : ∀ k : ℕ, c k ≤ (2 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hden1 : 0 < 2 * Real.pi ^ 2 * (((k : ℝ) + 1 / 2) ^ 2) := by positivity
    have hden2 : 0 < Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 := by positivity
    have hsq : ((k : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1 / 2) ^ 2 := by
      nlinarith [sq_nonneg (k : ℝ)]
    unfold c
    rw [div_le_iff₀ hden1]
    have hcalc : (2 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) *
        (2 * Real.pi ^ 2 * (((k : ℝ) + 1 / 2) ^ 2)) =
        4 * ((k : ℝ) + 1 / 2) ^ 2 / ((k : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt (Real.pi_pos), ne_of_gt hden2]
      norm_num
    rw [hcalc]
    have hden3 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [one_le_div hden3]
    exact hsq
  have hc_summable : Summable c :=
    Summable.of_nonneg_of_le hc_nonneg hc_le hbase''
  have ht_summable : Summable t := by
    simpa [t] using hc_summable.mul_left (psi ^ 2 / 2)
  letI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  let ν : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  haveI : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hGamma_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hgamma_mean :
      ∫ x : ℝ, x ∂(ProbabilityTheory.gammaMeasure b 1) = b := by
    have hgpdf_meas : Measurable (ProbabilityTheory.gammaPDF b 1) := by
      unfold ProbabilityTheory.gammaPDF
      exact (ProbabilityTheory.measurable_gammaPDFReal b 1).ennreal_ofReal
    have htop :
        ∀ᵐ x : ℝ ∂(volume : Measure ℝ), ProbabilityTheory.gammaPDF b 1 x < ⊤ := by
      filter_upwards with x
      rw [ProbabilityTheory.gammaPDF_eq]
      exact ENNReal.ofReal_lt_top
    have hmeasure :
        ProbabilityTheory.gammaMeasure b 1 =
          (volume : Measure ℝ).withDensity (ProbabilityTheory.gammaPDF b 1) := by
      unfold ProbabilityTheory.gammaMeasure
      simp
    have htoReal : ∀ x : ℝ, (ProbabilityTheory.gammaPDF b 1 x).toReal =
        ProbabilityTheory.gammaPDFReal b 1 x := by
      intro x
      rw [ProbabilityTheory.gammaPDF_eq]
      by_cases hx : 0 ≤ x
      · simp [hx, ProbabilityTheory.gammaPDFReal]
        positivity
      · simp [hx, ProbabilityTheory.gammaPDFReal]
    rw [hmeasure, integral_withDensity_eq_integral_toReal_smul hgpdf_meas htop]
    simp_rw [smul_eq_mul, htoReal]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ => ProbabilityTheory.gammaPDFReal b 1 x * x)]
    · calc
        ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal b 1 x * x
            = ∫ x in Set.Ioi (0 : ℝ),
                (1 / Real.Gamma b) *
                  (x ^ ((b + 1) - 1) * Real.exp (-(1 * x))) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
          intro x hx
          have hxpos : 0 < x := hx
          have hxle : 0 ≤ x := le_of_lt hxpos
          have hpow : x ^ (-1 + b) * x = x ^ b := by
            calc
              x ^ (-1 + b) * x = x ^ (-1 + b) * x ^ (1 : ℝ) := by
                rw [Real.rpow_one]
              _ = x ^ ((-1 + b) + 1) := by rw [← Real.rpow_add hxpos]
              _ = x ^ b := by rw [show (-1 + b) + 1 = b by ring]
          have hexp : (b + 1) - 1 = b := by ring
          simp only [ProbabilityTheory.gammaPDFReal, hxle, if_true]
          rw [Real.one_rpow, hexp, show b - 1 = -1 + b by ring]
          simp only [one_mul]
          calc
            1 / Real.Gamma b * x ^ (-1 + b) * Real.exp (-x) * x
                = 1 / Real.Gamma b * (x ^ (-1 + b) * x) * Real.exp (-x) := by ring
            _ = 1 / Real.Gamma b * x ^ b * Real.exp (-x) := by rw [hpow]
            _ = (1 / Real.Gamma b) * (x ^ b * Real.exp (-x)) := by ring
        _ = (1 / Real.Gamma b) *
              ((1 / (1 : ℝ)) ^ (b + 1) * Real.Gamma (b + 1)) := by
          rw [MeasureTheory.integral_const_mul]
          congr 1
          simpa using
            (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := b + 1) (r := 1)
              (by linarith) (by norm_num))
        _ = b := by
          rw [Real.Gamma_add_one hb.ne']
          norm_num
          field_simp [ne_of_gt hGamma_pos]
    · intro x hx
      have hxle : x ≤ 0 := le_of_not_gt (by simpa using hx)
      by_cases hx0 : x = 0
      · subst x
        simp
      · have hxneg : x < 0 := lt_of_le_of_ne hxle hx0
        have hle : ¬ (0 ≤ x) := not_le.mpr hxneg
        simp [ProbabilityTheory.gammaPDFReal, hle]
  have hgamma_laplace : ∀ s : ℝ, 0 ≤ s →
      ∫ x : ℝ, Real.exp (-s * x) ∂(ProbabilityTheory.gammaMeasure b 1) =
        Real.rpow (1 + s) (-b) := by
    intro s hs
    have hgpdf_meas : Measurable (ProbabilityTheory.gammaPDF b 1) := by
      unfold ProbabilityTheory.gammaPDF
      exact (ProbabilityTheory.measurable_gammaPDFReal b 1).ennreal_ofReal
    have htop :
        ∀ᵐ x : ℝ ∂(volume : Measure ℝ), ProbabilityTheory.gammaPDF b 1 x < ⊤ := by
      filter_upwards with x
      rw [ProbabilityTheory.gammaPDF_eq]
      exact ENNReal.ofReal_lt_top
    have hmeasure :
        ProbabilityTheory.gammaMeasure b 1 =
          (volume : Measure ℝ).withDensity (ProbabilityTheory.gammaPDF b 1) := by
      unfold ProbabilityTheory.gammaMeasure
      simp
    have htoReal : ∀ x : ℝ, (ProbabilityTheory.gammaPDF b 1 x).toReal =
        ProbabilityTheory.gammaPDFReal b 1 x := by
      intro x
      rw [ProbabilityTheory.gammaPDF_eq]
      by_cases hx : 0 ≤ x
      · simp [hx, ProbabilityTheory.gammaPDFReal]
        positivity
      · simp [hx, ProbabilityTheory.gammaPDFReal]
    rw [hmeasure, integral_withDensity_eq_integral_toReal_smul hgpdf_meas htop]
    simp_rw [smul_eq_mul, htoReal]
    have hae0 : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simp
    rw [← MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
      (s := Set.Ioi (0 : ℝ))
      (f := fun x : ℝ => ProbabilityTheory.gammaPDFReal b 1 x * Real.exp (-s * x))]
    · calc
        ∫ x in Set.Ioi (0 : ℝ),
              ProbabilityTheory.gammaPDFReal b 1 x * Real.exp (-s * x)
            = ∫ x in Set.Ioi (0 : ℝ),
                (1 / Real.Gamma b) *
                  (x ^ (b - 1) * Real.exp (-((1 + s) * x))) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
          intro x hx
          have hxpos : 0 < x := hx
          have hxle : 0 ≤ x := le_of_lt hxpos
          simp only [ProbabilityTheory.gammaPDFReal, hxle, if_true, Real.one_rpow, one_mul]
          calc
            1 / Real.Gamma b * x ^ (b - 1) * Real.exp (-x) *
                Real.exp (-s * x)
                = 1 / Real.Gamma b * x ^ (b - 1) *
                    (Real.exp (-x) * Real.exp (-s * x)) := by ring
            _ = 1 / Real.Gamma b * x ^ (b - 1) * Real.exp (-((1 + s) * x)) := by
              rw [← Real.exp_add]
              rw [show -x + -s * x = -((1 + s) * x) by ring]
            _ = (1 / Real.Gamma b) *
                  (x ^ (b - 1) * Real.exp (-((1 + s) * x))) := by ring
        _ = (1 / Real.Gamma b) *
              ((1 / (1 + s)) ^ b * Real.Gamma b) := by
          rw [MeasureTheory.integral_const_mul]
          congr 1
          simpa using
            (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := b) (r := 1 + s)
              hb (by linarith))
        _ = Real.rpow (1 + s) (-b) := by
          have h1s : 0 < 1 + s := by linarith
          have hinv : (1 / (1 + s)) ^ b = Real.rpow (1 + s) (-b) := by
            rw [one_div, Real.inv_rpow (le_of_lt h1s)]
            exact (Real.rpow_neg (le_of_lt h1s) b).symm
          rw [hinv]
          field_simp [ne_of_gt hGamma_pos]
    · filter_upwards [hae0] with x hx0 hx
      have hxle : x ≤ 0 := le_of_not_gt (by simpa using hx)
      have hxneg : x < 0 := lt_of_le_of_ne hxle hx0
      have hle : ¬ (0 ≤ x) := not_le.mpr hxneg
      simp [ProbabilityTheory.gammaPDFReal, hle]
  let S0 : (ℕ → ℝ) → ℝ := fun g =>
    (1 / (2 * Real.pi ^ 2)) *
      ∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2
  have hchild := infinite_pi_gamma_truncated_exp_integral_5ceee722 b psi hb
  dsimp only at hchild
  obtain ⟨hsum_ae, hconv, hfac⟩ := hchild
  have hμ : polyaGammaMeasure b 0 = Measure.map S0 ν := by
    unfold polyaGammaMeasure
    dsimp only [S0, ν]
    simp [hb]
  have hcg_summable_ae :
      ∀ᵐ g : ℕ → ℝ ∂ν, Summable (fun k : ℕ => c k * g k) := by
    filter_upwards [hsum_ae] with g hg
    exact (summable_abs_iff).1 hg.1
  have hpart_meas :
      ∀ n : ℕ, AEMeasurable (fun g : ℕ → ℝ => ∑ k ∈ Finset.range n, c k * g k) ν := by
    intro n
    have hm : Measurable
        (fun g : ℕ → ℝ => ∑ k ∈ Finset.range n, c k * g k) :=
      Finset.measurable_sum (s := Finset.range n)
        (fun k _ => measurable_const.mul (measurable_pi_apply k))
    exact hm.aemeasurable
  have htsum_aemeas :
      AEMeasurable (fun g : ℕ → ℝ => ∑' k : ℕ, c k * g k) ν := by
    refine aemeasurable_of_tendsto_metrizable_ae'
      (f := fun n (g : ℕ → ℝ) => ∑ k ∈ Finset.range n, c k * g k) ?_ ?_
    · exact hpart_meas
    · filter_upwards [hcg_summable_ae] with g hg
      exact hg.hasSum.tendsto_sum_nat
  have hS0_eq_tsum : ∀ g : ℕ → ℝ, S0 g = ∑' k : ℕ, c k * g k := by
    intro g
    unfold S0 c
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have hd : ((k : ℝ) + 1 / 2) ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', hd]
  have hS0_aemeas : AEMeasurable S0 ν := by
    have hS0_fun : S0 = fun g : ℕ → ℝ => ∑' k : ℕ, c k * g k := by
      funext g
      exact hS0_eq_tsum g
    rw [hS0_fun]
    exact htsum_aemeas
  have hI_push : polyaGammaTiltIntegral b psi =
      ∫ g : ℕ → ℝ, Real.exp (-(S0 g * psi ^ 2 / 2)) ∂ν := by
    rw [zero_tilt_integral_as_mg_expectation_710199d0 b psi hb, hμ]
    have hf : AEStronglyMeasurable
        (fun ω : ℝ => Real.exp (-(ω * psi ^ 2 / 2))) (Measure.map S0 ν) := by
      measurability
    rw [MeasureTheory.integral_map hS0_aemeas hf]
  have ht_tsum_a_e (g : ℕ → ℝ) :
      ∑' k : ℕ, t k * g k = (psi ^ 2 / 2) * ∑' k : ℕ, c k * g k := by
    have : (fun k : ℕ => t k * g k) = fun k : ℕ => (psi ^ 2 / 2) * (c k * g k) := by
      funext k
      unfold t
      ring
    rw [this]
    exact tsum_mul_left
  have hI_full : polyaGammaTiltIntegral b psi =
      ∫ g : ℕ → ℝ, Real.exp (-(∑' k : ℕ, t k * g k)) ∂ν := by
    rw [hI_push]
    refine integral_congr_ae ?_
    filter_upwards [hcg_summable_ae] with g hg
    have harg : S0 g * psi ^ 2 / 2 = ∑' k : ℕ, t k * g k := by
      rw [hS0_eq_tsum g, ht_tsum_a_e g]
      ring
    rw [harg]
  have hprod_tend_int : Tendsto
      (fun n : ℕ => ∏ k ∈ Finset.range n, Real.rpow (1 + t k) (-b))
      atTop (𝓝 (∫ g : ℕ → ℝ, Real.exp (-(∑' k : ℕ, t k * g k)) ∂ν)) := by
    simpa only [hfac] using hconv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hI_full] using hprod_tend_int
  · exact ht_summable
  · have ht_nonneg : ∀ k : ℕ, 0 ≤ t k := by
      intro k
      unfold t c
      positivity
    have hfactor_ge : ∀ k : ℕ,
        Real.exp (-b * t k) ≤ Real.rpow (1 + t k) (-b) := by
      intro k
      have ht0 : 0 ≤ t k := ht_nonneg k
      have h1pos : 0 < 1 + t k := by linarith
      have hlog : Real.log (1 + t k) ≤ t k := by
        simpa using Real.log_le_sub_one_of_pos h1pos
      have hmul : t k * (-b) ≤ Real.log (1 + t k) * (-b) :=
        mul_le_mul_of_nonpos_right hlog (by linarith : -b ≤ 0)
      have hle : -b * t k ≤ Real.log (1 + t k) * (-b) := by
        simpa [mul_comm] using hmul
      calc
        Real.exp (-b * t k) ≤ Real.exp (Real.log (1 + t k) * (-b)) :=
          Real.exp_le_exp.mpr hle
        _ = Real.rpow (1 + t k) (-b) :=
          (Real.rpow_def_of_pos h1pos (-b)).symm
    have hprod_ge : ∀ n : ℕ,
        Real.exp (-b * (∑ k ∈ Finset.range n, t k)) ≤
          ∏ k ∈ Finset.range n, Real.rpow (1 + t k) (-b) := by
      intro n
      calc
        Real.exp (-b * (∑ k ∈ Finset.range n, t k))
            = ∏ k ∈ Finset.range n, Real.exp (-b * t k) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum]
        _ ≤ ∏ k ∈ Finset.range n, Real.rpow (1 + t k) (-b) := by
          apply Finset.prod_le_prod
          · intro k _
            exact le_of_lt (Real.exp_pos (-b * t k))
          · intro k _
            exact hfactor_ge k
    have hsum_tend :
        Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, t k) atTop (𝓝 (∑' k : ℕ, t k)) :=
      ht_summable.hasSum.tendsto_sum_nat
    have harg_tend :
        Tendsto (fun n : ℕ => -b * (∑ k ∈ Finset.range n, t k))
          atTop (𝓝 (-b * (∑' k : ℕ, t k))) :=
      hsum_tend.const_mul (-b)
    have hR_tend :
        Tendsto (fun n : ℕ => Real.exp (-b * (∑ k ∈ Finset.range n, t k)))
          atTop (𝓝 (Real.exp (-b * (∑' k : ℕ, t k)))) :=
      (Real.continuous_exp.tendsto (-b * (∑' k : ℕ, t k))).comp harg_tend
    have hlimit := le_of_tendsto_of_tendsto hR_tend hprod_tend_int
      (Filter.Eventually.of_forall hprod_ge)
    rw [hI_full]
    exact hlimit
  · exact Real.exp_pos (-b * (∑' k : ℕ, t k))
  /- @proof-region region.target-node.session.fc9776ae89df1724 end -/

end Statlib.Imported
