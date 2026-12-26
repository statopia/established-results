import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem infinite_pi_gamma_truncated_exp_integral_5ceee722 : ∀ (b psi : ℝ) (hb : 0 < b),
    let c : ℕ → ℝ := fun k =>
      1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
    let t : ℕ → ℝ := fun k => (psi ^ 2 / 2) * c k
    let ν : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
    (∀ᵐ g ∂ν,
      Summable (fun k : ℕ => |c k * g k|) ∧
      Summable (fun k : ℕ => |t k * g k|)) ∧
    Filter.Tendsto
      (fun n : ℕ =>
        ∫ g : ℕ → ℝ,
          Real.exp (-(∑ k ∈ Finset.range n, t k * g k)) ∂ν)
      Filter.atTop
      (nhds
        (∫ g : ℕ → ℝ,
          Real.exp (-(∑' k : ℕ, t k * g k)) ∂ν)) ∧
    (∀ n : ℕ,
      (∫ g : ℕ → ℝ,
          Real.exp (-(∑ k ∈ Finset.range n, t k * g k)) ∂ν) =
        ∏ k ∈ Finset.range n, Real.rpow (1 + t k) (-b)) := by
  /- @proof-region region.target-node.session.97b92cafe126eae4 begin -/
  intro b psi hb
  dsimp only
  letI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  let c : ℕ → ℝ := fun k =>
    1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
  let t : ℕ → ℝ := fun k => (psi ^ 2 / 2) * c k
  let ν : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  have hc_pos : ∀ k : ℕ, 0 < c k := by
    intro k
    dsimp [c]
    positivity
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k => (hc_pos k).le
  have ht_nonneg : ∀ k : ℕ, 0 ≤ t k := by
    intro k
    dsimp [t]
    positivity
  have hmu_neg : (ProbabilityTheory.gammaMeasure b 1) (Set.Iio 0) = 0 := by
    rw [ProbabilityTheory.gammaMeasure,
      MeasureTheory.withDensity_apply (ProbabilityTheory.gammaPDF b 1) measurableSet_Iio]
    have hcongr :
        (∫⁻ x in Set.Iio (0 : ℝ), ProbabilityTheory.gammaPDF b 1 x ∂volume) =
          ∫⁻ x in Set.Iio (0 : ℝ), (0 : ENNReal) ∂volume := by
      exact MeasureTheory.setLIntegral_congr_fun measurableSet_Iio
        (fun x hx => ProbabilityTheory.gammaPDF_of_neg hx)
    rw [hcongr]
    simp
  have hmu_ae_nonneg : ∀ᵐ x ∂(ProbabilityTheory.gammaMeasure b 1), 0 ≤ x := by
    rw [MeasureTheory.ae_iff]
    convert hmu_neg using 2
    ext x
    exact not_le
  have hcoord_each : ∀ k : ℕ, ∀ᵐ g ∂ν, 0 ≤ g k := by
    intro k
    rw [MeasureTheory.ae_iff]
    rw [show {g : ℕ → ℝ | ¬ 0 ≤ g k} = (fun g : ℕ → ℝ => g k) ⁻¹' Set.Iio 0 by
      ext g
      exact not_le]
    rw [← MeasureTheory.Measure.map_apply (measurable_pi_apply k) measurableSet_Iio]
    have hmap : ν.map (fun g : ℕ → ℝ => g k) = ProbabilityTheory.gammaMeasure b 1 := by
      dsimp [ν]
      exact MeasureTheory.Measure.infinitePi_map_eval _ k
    rw [hmap]
    exact hmu_neg
  have hcoord_ae_nonneg : ∀ᵐ g ∂ν, ∀ k : ℕ, 0 ≤ g k := by
    rw [MeasureTheory.ae_iff]
    rw [show {g : ℕ → ℝ | ¬ ∀ k : ℕ, 0 ≤ g k} =
        ⋃ k : ℕ, {g : ℕ → ℝ | ¬ 0 ≤ g k} by
      ext g
      simp]
    rw [MeasureTheory.measure_iUnion_null_iff]
    intro k
    exact (MeasureTheory.ae_iff).mp (hcoord_each k)
  let gden : ℝ → NNReal := fun x =>
    ⟨ProbabilityTheory.gammaPDFReal b 1 x,
      ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) x⟩
  have hgamma_density :
      ProbabilityTheory.gammaMeasure b 1 =
        volume.withDensity (fun x => (gden x : ENNReal)) := by
    unfold ProbabilityTheory.gammaMeasure ProbabilityTheory.gammaPDF
    congr 1
    ext x
    exact ENNReal.ofReal_eq_coe_nnreal
      (ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) x)
  have hgamma_laplace : ∀ s : ℝ, 0 ≤ s →
      (∫ x : ℝ, Real.exp (-(s * x))
        ∂(ProbabilityTheory.gammaMeasure b 1)) =
        Real.rpow (1 + s) (-b) := by
    intro s hs
    have hs1 : 0 < 1 + s := by linarith
    have hgden_meas : AEMeasurable gden volume := by
      apply Measurable.aemeasurable
      measurability
    rw [hgamma_density]
    rw [integral_withDensity_eq_integral_smul₀ hgden_meas]
    have hzero_compl : ∀ᵐ x ∂volume, x ∉ Set.Ioi (0 : ℝ) →
        gden x • Real.exp (-(s * x)) = 0 := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx hxnot
      have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxnot) hx
      have hpdf : ProbabilityTheory.gammaPDF b 1 x = 0 :=
        ProbabilityTheory.gammaPDF_of_neg hxneg
      have hof : ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 x) = 0 := by
        simpa [ProbabilityTheory.gammaPDF] using hpdf
      have hreal : ProbabilityTheory.gammaPDFReal b 1 x = 0 := by
        have hle : ProbabilityTheory.gammaPDFReal b 1 x ≤ 0 :=
          ENNReal.ofReal_eq_zero.mp hof
        exact le_antisymm hle
          (ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) x)
      change (gden x : ℝ) * Real.exp (-(s * x)) = 0
      rw [show (gden x : ℝ) = ProbabilityTheory.gammaPDFReal b 1 x from rfl,
        hreal, zero_mul]
    rw [← MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero
      (s := Set.Ioi (0 : ℝ)) hzero_compl]
    have hcongr_set :
        (∫ x in Set.Ioi (0 : ℝ), gden x • Real.exp (-(s * x)) ∂volume) =
          ∫ x in Set.Ioi (0 : ℝ),
            (1 / Real.Gamma b) *
              (x ^ (b - 1) * Real.exp (-((1 + s) * x))) ∂volume := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change ProbabilityTheory.gammaPDFReal b 1 x * Real.exp (-(s * x)) = _
      unfold ProbabilityTheory.gammaPDFReal
      rw [if_pos (le_of_lt hx)]
      rw [Real.one_rpow]
      have hexp : Real.exp (-(1 * x)) * Real.exp (-(s * x)) =
          Real.exp (-((1 + s) * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        1 / Real.Gamma b * x ^ (b - 1) * Real.exp (-(1 * x)) *
              Real.exp (-(s * x)) =
            (1 / Real.Gamma b * x ^ (b - 1)) *
              (Real.exp (-(1 * x)) * Real.exp (-(s * x))) := by ring
        _ = (1 / Real.Gamma b * x ^ (b - 1)) *
              Real.exp (-((1 + s) * x)) := by rw [hexp]
        _ = (fun x => 1 / Real.Gamma b *
              (x ^ (b - 1) * Real.exp (-((1 + s) * x)))) x := by ring
    rw [hcongr_set]
    rw [MeasureTheory.integral_const_mul]
    let J : ℝ :=
      ∫ x in Set.Ioi (0 : ℝ), x ^ (b - 1) * Real.exp (-((1 + s) * x)) ∂volume
    have hGamma_int :
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (b - 1) ∂volume) =
          Real.Gamma b := (Real.Gamma_eq_integral hb).symm
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ => Real.exp (-y) * y ^ (b - 1)) (0 : ℝ) hs1
    have hsub' :
        (∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-((1 + s) * x)) * ((1 + s) * x) ^ (b - 1) ∂volume) =
          (1 + s)⁻¹ * Real.Gamma b := by
      simpa [mul_zero, hGamma_int, smul_eq_mul] using hsub
    have hscale :
        (∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-((1 + s) * x)) * ((1 + s) * x) ^ (b - 1) ∂volume) =
          (1 + s) ^ (b - 1) * J := by
      calc
        (∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-((1 + s) * x)) * ((1 + s) * x) ^ (b - 1) ∂volume) =
            ∫ x in Set.Ioi (0 : ℝ),
              (1 + s) ^ (b - 1) *
                (x ^ (b - 1) * Real.exp (-((1 + s) * x))) ∂volume := by
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          change Real.exp (-((1 + s) * x)) * ((1 + s) * x) ^ (b - 1) =
            (1 + s) ^ (b - 1) *
              (x ^ (b - 1) * Real.exp (-((1 + s) * x)))
          rw [Real.mul_rpow (le_of_lt hs1) (le_of_lt hx)]
          ring
        _ = (1 + s) ^ (b - 1) * J := by
          rw [MeasureTheory.integral_const_mul]
    have hmul : (1 + s) ^ (b - 1) * J =
        (1 + s)⁻¹ * Real.Gamma b := by
      rw [← hscale, hsub']
    have hpow_pos : 0 < (1 + s) ^ (b - 1) :=
      Real.rpow_pos_of_pos hs1 (b - 1)
    have hJ : J = (1 + s) ^ (-b) * Real.Gamma b := by
      calc
        J = ((1 + s) ^ (b - 1))⁻¹ * ((1 + s) ^ (b - 1) * J) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow_pos), one_mul]
        _ = ((1 + s) ^ (b - 1))⁻¹ * ((1 + s)⁻¹ * Real.Gamma b) := by
          rw [hmul]
        _ = (1 + s) ^ (-(b - 1) : ℝ) * ((1 + s) ^ (-1 : ℝ) * Real.Gamma b) := by
          rw [← Real.rpow_neg (le_of_lt hs1) (b - 1), ← Real.rpow_neg_one (1 + s)]
        _ = (1 + s) ^ (-b) * Real.Gamma b := by
          have hcombine : (1 + s) ^ (-(b - 1) : ℝ) * (1 + s) ^ (-1 : ℝ) =
              (1 + s) ^ ((-(b - 1) : ℝ) + (-1 : ℝ)) := by
            rw [Real.rpow_add hs1]
          rw [← mul_assoc, hcombine]
          have hExp : (-(b - 1) : ℝ) + (-1 : ℝ) = -b := by ring
          rw [hExp]
    change 1 / Real.Gamma b * J = (1 + s).rpow (-b)
    rw [hJ]
    have hGamma_ne : Real.Gamma b ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hb)
    field_simp [hGamma_ne]
    rfl
  have hgden_enn_meas : Measurable (fun x : ℝ => (gden x : ENNReal)) := by
    unfold gden
    measurability
  have hgamma_lintegral_id_lt_top :
      (∫⁻ x : ℝ, ENNReal.ofReal x
        ∂(ProbabilityTheory.gammaMeasure b 1)) < ⊤ := by
    rw [hgamma_density]
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hgden_enn_meas
      (by measurability)]
    let F : ℝ → ENNReal := fun x => (gden x : ENNReal) * ENNReal.ofReal x
    change (∫⁻ x : ℝ, F x ∂volume) < ⊤
    have hzero_compl : ∀ x ∉ Set.Ioi (0 : ℝ), F x = 0 := by
      intro x hxnot
      have hxle : x ≤ 0 := le_of_not_gt hxnot
      have hof : ENNReal.ofReal x = 0 := ENNReal.ofReal_eq_zero.mpr hxle
      simp [F, hof]
    have hfun : F = (Set.Ioi (0 : ℝ)).indicator F := by
      funext x
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · simp [hx]
      · simp [hx, hzero_compl x hx]
    rw [hfun, MeasureTheory.lintegral_indicator measurableSet_Ioi]
    change (∫⁻ x in Set.Ioi (0 : ℝ), F x ∂volume) < ⊤
    have hF_eq : Set.EqOn F
        (fun x : ℝ => ENNReal.ofReal
          ((1 / Real.Gamma b) * (x ^ b * Real.exp (-x))))
        (Set.Ioi (0 : ℝ)) := by
      intro x hx
      have hxpos : 0 < x := hx
      have hgd_val : ProbabilityTheory.gammaPDFReal b 1 x =
          1 / Real.Gamma b * x ^ (b - 1) * Real.exp (-x) := by
        unfold ProbabilityTheory.gammaPDFReal
        rw [if_pos (le_of_lt hxpos)]
        rw [Real.one_rpow]
        ring_nf
      have hcoeeq : (gden x : ENNReal) =
          ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 x) := by
        exact (ENNReal.ofReal_eq_coe_nnreal
          (ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) x)).symm
      have hmul :
          ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 x) *
              ENNReal.ofReal x =
            ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 x * x) := by
        rw [ENNReal.ofReal_mul
          (ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) x)]
      change (gden x : ENNReal) * ENNReal.ofReal x = _
      rw [hcoeeq, hmul]
      congr 1
      rw [hgd_val]
      have hxrpow : x ^ (b - 1) * x = x ^ b := by
        calc
          x ^ (b - 1) * x = x ^ (b - 1) * x ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = x ^ ((b - 1) + (1 : ℝ)) := by
            rw [← Real.rpow_add hxpos (b - 1) 1]
          _ = x ^ b := by
            congr 1
            ring
      calc
        1 / Real.Gamma b * x ^ (b - 1) * Real.exp (-x) * x =
            (1 / Real.Gamma b) * ((x ^ (b - 1) * x) * Real.exp (-x)) := by ring
        _ = (1 / Real.Gamma b) * (x ^ b * Real.exp (-x)) := by rw [hxrpow]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hF_eq]
    let f : ℝ → ℝ := fun x => (1 / Real.Gamma b) * (x ^ b * Real.exp (-x))
    have hint_g : IntegrableOn (fun x : ℝ => x ^ b * Real.exp (-x))
        (Set.Ioi (0 : ℝ)) := by
      simpa [Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := b)
          (by linarith) (by norm_num))
    have hint_f : Integrable f (volume.restrict (Set.Ioi (0 : ℝ))) := by
      exact hint_g.const_mul (1 / Real.Gamma b)
    have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      dsimp [f]
      have hΓpos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
      exact mul_nonneg (div_nonneg zero_le_one hΓpos.le)
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) b) (Real.exp_pos _).le)
    have hofReal_eq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) hint_f hf_nonneg
    change (∫⁻ x : ℝ, ENNReal.ofReal (f x)
      ∂(volume.restrict (Set.Ioi (0 : ℝ)))) < ⊤
    rw [← hofReal_eq]
    exact ENNReal.ofReal_lt_top
  let M : ENNReal :=
    ∫⁻ x : ℝ, ENNReal.ofReal x ∂(ProbabilityTheory.gammaMeasure b 1)
  have hcoord_lintegral_eq : ∀ k : ℕ,
      (∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g k) ∂ν) = M := by
    intro k
    have hmap : ν.map (fun g : ℕ → ℝ => g k) =
        ProbabilityTheory.gammaMeasure b 1 := by
      dsimp [ν]
      exact MeasureTheory.Measure.infinitePi_map_eval _ k
    rw [← MeasureTheory.lintegral_map
      (μ := ν) (f := fun x : ℝ => ENNReal.ofReal x)
      (g := fun g : ℕ → ℝ => g k)
      (by measurability) (measurable_pi_apply k)]
    rw [hmap]
  have hcoord_lintegral_lt_top : ∀ k : ℕ,
      (∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g k) ∂ν) < ⊤ := by
    intro k
    rw [hcoord_lintegral_eq k]
    exact hgamma_lintegral_id_lt_top
  have hc_summable : Summable c := by
    have hbase : Summable (fun k : ℕ => 1 / |(k : ℝ) + 1 / 2| ^ (2 : ℝ)) :=
      (Real.summable_one_div_nat_add_rpow (1 / 2) 2).mpr (by norm_num)
    have hscaled := hbase.mul_left (1 / (2 * Real.pi ^ 2))
    have hfun : (fun k : ℕ => (1 / (2 * Real.pi ^ 2)) *
        (1 / |(k : ℝ) + 1 / 2| ^ (2 : ℝ))) = c := by
      funext k
      dsimp [c]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)]
      norm_num [Real.rpow_two]
      ring
    rwa [hfun] at hscaled
  have hterm_meas : ∀ k : ℕ,
      Measurable (fun g : ℕ → ℝ => ENNReal.ofReal (c k * g k)) := by
    intro k
    measurability
  have hS_meas : Measurable (fun g : ℕ → ℝ =>
      ∑' k : ℕ, ENNReal.ofReal (c k * g k)) :=
    Measurable.ennreal_tsum hterm_meas
  have hterm_int : ∀ k : ℕ,
      (∫⁻ g : ℕ → ℝ, ENNReal.ofReal (c k * g k) ∂ν) =
        ENNReal.ofReal (c k) * M := by
    intro k
    simp_rw [ENNReal.ofReal_mul (hc_nonneg k)]
    rw [MeasureTheory.lintegral_const_mul (ENNReal.ofReal (c k))
      (by measurability)]
    rw [hcoord_lintegral_eq k]
  have hc_tsum_nonneg : 0 ≤ ∑' k : ℕ, c k := by
    exact tsum_nonneg hc_nonneg
  have hcg_lintegral_lt_top :
      (∫⁻ g : ℕ → ℝ,
        ∑' k : ℕ, ENNReal.ofReal (c k * g k) ∂ν) < ⊤ := by
    rw [MeasureTheory.lintegral_tsum (fun k => (hterm_meas k).aemeasurable)]
    calc
      (∑' k : ℕ, ∫⁻ g : ℕ → ℝ,
          ENNReal.ofReal (c k * g k) ∂ν) =
          ∑' k : ℕ, ENNReal.ofReal (c k) * M := by
        apply tsum_congr
        intro k
        exact hterm_int k
      _ = ENNReal.ofReal (∑' k : ℕ, c k) * M := by
        rw [ENNReal.tsum_mul_right]
        congr 1
        exact (ENNReal.ofReal_tsum_of_nonneg hc_nonneg hc_summable).symm
      _ = ENNReal.ofReal (∑' k : ℕ, c k) *
            ENNReal.ofReal M.toReal := by
        rw [ENNReal.ofReal_toReal (ne_of_lt hgamma_lintegral_id_lt_top)]
      _ = ENNReal.ofReal ((∑' k : ℕ, c k) * M.toReal) := by
        exact (ENNReal.ofReal_mul hc_tsum_nonneg).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hS_ae : ∀ᵐ g : ℕ → ℝ ∂ν,
      (∑' k : ℕ, ENNReal.ofReal (c k * g k)) < ⊤ := by
    exact MeasureTheory.ae_lt_top hS_meas
      (ne_of_lt hcg_lintegral_lt_top)
  have hsum_c_abs_ae : ∀ᵐ g : ℕ → ℝ ∂ν,
      Summable (fun k : ℕ => |c k * g k|) := by
    filter_upwards [hS_ae, hcoord_ae_nonneg] with g hS hnn
    have hsum_toReal :
        Summable (fun k : ℕ => (ENNReal.ofReal (c k * g k)).toReal) :=
      ENNReal.summable_toReal (ne_of_lt hS)
    have hnonneg_cg : ∀ k : ℕ, 0 ≤ c k * g k := fun k =>
      mul_nonneg (hc_nonneg k) (hnn k)
    have hsum_cg : Summable (fun k : ℕ => c k * g k) := by
      have hEq : (fun k : ℕ => (ENNReal.ofReal (c k * g k)).toReal) =
          fun k : ℕ => c k * g k := by
        funext k
        exact ENNReal.toReal_ofReal (hnonneg_cg k)
      rwa [hEq] at hsum_toReal
    have hEq : (fun k : ℕ => |c k * g k|) =
        fun k : ℕ => c k * g k := by
      funext k
      exact abs_of_nonneg (hnonneg_cg k)
    rwa [hEq]
  have hsum_t_abs_ae : ∀ᵐ g : ℕ → ℝ ∂ν,
      Summable (fun k : ℕ => |t k * g k|) := by
    filter_upwards [hsum_c_abs_ae] with g hC
    have hEq : (fun k : ℕ => |t k * g k|) =
        fun k : ℕ => (psi ^ 2 / 2) * |c k * g k| := by
      funext k
      dsimp [t]
      rw [show ((psi ^ 2 / 2) * c k) * g k =
          (psi ^ 2 / 2) * (c k * g k) by ring]
      rw [abs_mul]
      have hpsi : |psi ^ 2 / 2| = psi ^ 2 / 2 :=
        abs_of_nonneg (by positivity)
      rw [hpsi]
    have hmul := hC.mul_left (psi ^ 2 / 2)
    rwa [← hEq] at hmul
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsum_c_abs_ae, hsum_t_abs_ae] with g hc ht
    exact ⟨hc, ht⟩
  · have hpartial_ae : ∀ᵐ g : ℕ → ℝ ∂ν,
        Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, t k * g k)
          Filter.atTop (nhds (∑' k : ℕ, t k * g k)) := by
      filter_upwards [hsum_t_abs_ae, hcoord_ae_nonneg] with g hT hnn
      have hnonneg_terms : ∀ k : ℕ, 0 ≤ t k * g k := fun k =>
        mul_nonneg (ht_nonneg k) (hnn k)
      have hEq : (fun k : ℕ => |t k * g k|) =
          fun k : ℕ => t k * g k := by
        funext k
        exact abs_of_nonneg (hnonneg_terms k)
      have hsum_t : Summable (fun k : ℕ => t k * g k) := by
        rwa [hEq] at hT
      exact hsum_t.hasSum.tendsto_sum_nat
    apply MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ => fun g : ℕ → ℝ =>
        Real.exp (-(∑ k ∈ Finset.range n, t k * g k)))
      (f := fun g : ℕ → ℝ =>
        Real.exp (-(∑' k : ℕ, t k * g k)))
      (bound := fun _ : ℕ → ℝ => (1 : ℝ))
    · intro n
      apply Measurable.aestronglyMeasurable
      measurability
    · exact MeasureTheory.integrable_const (1 : ℝ)
    · intro n
      filter_upwards [hcoord_ae_nonneg] with g hnn
      have hsum_nn :
          0 ≤ ∑ k ∈ Finset.range n, t k * g k := by
        exact Finset.sum_nonneg (fun k _ => mul_nonneg (ht_nonneg k) (hnn k))
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      linarith
    · filter_upwards [hpartial_ae] with g hpartial
      have hneg := hpartial.neg
      exact (Real.continuous_exp.tendsto
        (-(∑' k : ℕ, t k * g k))).comp hneg
  · intro n
    let s : Finset ℕ := Finset.range n
    let gfin : ((i : ↥s) → ℝ) → ℝ := fun y =>
      Real.exp (-(∑ i : ↥s, t (i : ℕ) * y i))
    change (∫ g : ℕ → ℝ,
        Real.exp (-(∑ k ∈ s, t k * g k)) ∂ν) =
      ∏ k ∈ Finset.range n, Real.rpow (1 + t k) (-b)
    have hgfin : AEStronglyMeasurable gfin
        (Measure.pi (fun i : ↥s =>
          ProbabilityTheory.gammaMeasure b 1)) := by
      apply Measurable.aestronglyMeasurable
      dsimp [gfin]
      measurability
    have hpi := MeasureTheory.integral_restrict_infinitePi
      (ι := ℕ) (X := fun _ : ℕ => ℝ) (s := s)
      (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) hgfin
    have hpoint : ∀ g : ℕ → ℝ,
        Real.exp (-(∑ k ∈ s, t k * g k)) = gfin (s.restrict g) := by
      intro g
      dsimp [gfin]
      congr 2
      symm
      simpa using (Finset.sum_attach s (fun k : ℕ => t k * g k))
    have hexp_prod : ∀ y : (i : ↥s) → ℝ,
        Real.exp (-(∑ i : ↥s, t (i : ℕ) * y i)) =
          ∏ i : ↥s, Real.exp (-(t (i : ℕ) * y i)) := by
      intro y
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_neg_distrib]
    have hprod_int :
        (∫ y : (i : ↥s) → ℝ,
          ∏ i : ↥s, Real.exp (-(t (i : ℕ) * y i))
            ∂Measure.pi (fun i : ↥s =>
              ProbabilityTheory.gammaMeasure b 1)) =
        ∏ i : ↥s,
          (∫ x : ℝ, Real.exp (-(t (i : ℕ) * x))
            ∂ProbabilityTheory.gammaMeasure b 1) := by
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (fun (i : ↥s) (x : ℝ) => Real.exp (-(t (i : ℕ) * x)))
    have hsingle : ∀ i : ↥s,
        (∫ x : ℝ, Real.exp (-(t (i : ℕ) * x))
          ∂ProbabilityTheory.gammaMeasure b 1) =
          Real.rpow (1 + t (i : ℕ)) (-b) := by
      intro i
      exact hgamma_laplace (t (i : ℕ)) (ht_nonneg (i : ℕ))
    calc
      (∫ g : ℕ → ℝ,
          Real.exp (-(∑ k ∈ s, t k * g k)) ∂ν) =
          ∫ g : ℕ → ℝ, gfin (s.restrict g) ∂ν := by
        simp_rw [hpoint]
      _ = ∫ y : (i : ↥s) → ℝ,
            gfin y
              ∂Measure.pi (fun i : ↥s =>
                ProbabilityTheory.gammaMeasure b 1) := by
        simpa [ν] using hpi
      _ = ∫ y : (i : ↥s) → ℝ,
            Real.exp (-(∑ i : ↥s, t (i : ℕ) * y i))
              ∂Measure.pi (fun i : ↥s =>
                ProbabilityTheory.gammaMeasure b 1) := by
        rfl
      _ = ∫ y : (i : ↥s) → ℝ,
            ∏ i : ↥s, Real.exp (-(t (i : ℕ) * y i))
              ∂Measure.pi (fun i : ↥s =>
                ProbabilityTheory.gammaMeasure b 1) := by
        simp_rw [hexp_prod]
      _ = ∏ i : ↥s,
            (∫ x : ℝ, Real.exp (-(t (i : ℕ) * x))
              ∂ProbabilityTheory.gammaMeasure b 1) := hprod_int
      _ = ∏ i : ↥s, Real.rpow (1 + t (i : ℕ)) (-b) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hsingle i
      _ = ∏ k ∈ Finset.range n, Real.rpow (1 + t k) (-b) := by
        rw [Finset.prod_coe_sort s (fun k : ℕ =>
          Real.rpow (1 + t k) (-b))]
  /- @proof-region region.target-node.session.97b92cafe126eae4 end -/

end Statlib.Imported
