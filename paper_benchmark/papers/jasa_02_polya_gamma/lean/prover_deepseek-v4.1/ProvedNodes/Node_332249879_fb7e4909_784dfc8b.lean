import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_3726740889_c2e0704d_f7dd81f2

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_tilted_cylinder_lintegral_fb7e4909 : ∀ (b psi : ℝ) (hb : 0 < b),
    let a : ℕ → ℝ := fun k => 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
    let t : ℕ → ℝ := fun k => (psi ^ 2 / 2) * a k
    let nu : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
    let mu : Measure (ℕ → ℝ) :=
      nu.withDensity (fun g : ℕ → ℝ =>
        ENNReal.ofReal
          (Real.exp (-(∑' k : ℕ, t k * g k)) / polyaGammaTiltIntegral b psi))
    ∀ (s : Finset ℕ) (A : ℕ → Set ℝ), (∀ k : ℕ, MeasurableSet (A k)) →
      mu {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k} =
        ∏ k ∈ s, ProbabilityTheory.gammaMeasure b (1 + t k) (A k) := by
  /- @proof-region region.target-node.session.4c9d3e48c8d0fc9a begin -/
  intro b psi hb
  dsimp only
  intro s A hA
  let a : ℕ → ℝ := fun k => 1 / (2 * Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)
  let t : ℕ → ℝ := fun k => (psi ^ 2 / 2) * a k
  let nu : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  let I : ℝ := polyaGammaTiltIntegral b psi
  have hprod := polya_gamma_tilt_integral_infinite_product_c2e0704d b psi hb
  have hsum : Summable t := hprod.2.1
  have ht_nonneg : ∀ k : ℕ, 0 ≤ t k := by
    intro k
    have hapos : 0 < a k := by
      dsimp [a]
      positivity
    dsimp [t]
    positivity
  have hIpos : 0 < I := lt_of_lt_of_le hprod.2.2.2 hprod.2.2.1
  haveI hgamma_one : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  haveI hgamma_inf : ∀ _ : ℕ, IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    fun _ => hgamma_one
  have hCmeas : MeasurableSet {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k} := by
    change MeasurableSet ((s : Set ℕ).pi A)
    exact MeasurableSet.pi s.countable_toSet (fun k hk => hA k)
  have hgamma_def : ProbabilityTheory.gammaMeasure b 1 =
      MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1) := rfl
  have hgamma_neg (a r : ℝ) :
      ProbabilityTheory.gammaMeasure a r (Set.Iio (0 : ℝ)) = 0 := by
    rw [ProbabilityTheory.gammaMeasure, MeasureTheory.withDensity_apply _ measurableSet_Iio]
    exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos (le_refl (0 : ℝ))
  have hcoord_neg (k : ℕ) : nu {g : ℕ → ℝ | g k < 0} = 0 := by
    let B : ℕ → Set ℝ := fun j => if j = k then Set.Iio (0 : ℝ) else Set.univ
    have hset : ((({k} : Finset ℕ) : Set ℕ).pi B) = {g : ℕ → ℝ | g k < 0} := by
      ext g
      simp only [Set.mem_pi, Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · intro hg
        simpa [B] using hg k rfl
      · intro hg i hi
        subst hi
        simpa [B] using hg
    dsimp only [nu]
    rw [← hset]
    rw [MeasureTheory.Measure.infinitePi_pi
      (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
      (s := {k}) (t := B)]
    · simp [B, hgamma_neg]
    · intro i hi
      dsimp [B]
      split_ifs <;> simp [measurableSet_Iio]
  have hν_nonneg : ∀ᵐ g : ℕ → ℝ ∂nu, ∀ k : ℕ, 0 ≤ g k := by
    rw [MeasureTheory.ae_iff]
    have hcomp : {g : ℕ → ℝ | ¬ ∀ k : ℕ, 0 ≤ g k} =
        ⋃ k : ℕ, {g : ℕ → ℝ | g k < 0} := by
      ext g
      simp [not_forall, not_le]
    rw [hcomp]
    exact MeasureTheory.measure_iUnion_null hcoord_neg
  have hGamma_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hgammaPDF_ratio (k : ℕ) :
      ∀ x : ℝ, ProbabilityTheory.gammaPDF b (1 + t k) x =
        ENNReal.ofReal ((1 + t k) ^ b * Real.exp (-(t k * x))) *
          ProbabilityTheory.gammaPDF b 1 x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [ProbabilityTheory.gammaPDF_of_nonneg hx,
        ProbabilityTheory.gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul]
      · congr 1
        have h_exp : Real.exp (-((1 + t k) * x)) =
            Real.exp (-(t k * x)) * Real.exp (-x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h_exp, Real.one_rpow]
        ring
      · exact mul_nonneg (Real.rpow_nonneg (by linarith [ht_nonneg k]) _)
          (le_of_lt (Real.exp_pos _))
    · have hxlt : x < 0 := lt_of_not_ge hx
      simp [ProbabilityTheory.gammaPDF_of_neg hxlt]
  have hgamma_tilt_set (k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
      ∫⁻ x in B,
          ENNReal.ofReal (Real.exp (-(t k * x))) ∂
            (ProbabilityTheory.gammaMeasure b 1) =
        ENNReal.ofReal ((1 + t k) ^ (-b)) *
          ProbabilityTheory.gammaMeasure b (1 + t k) B := by
    have htpos : 0 < 1 + t k := by linarith [ht_nonneg k]
    let ratio : ℝ → ENNReal := fun x =>
      ENNReal.ofReal ((1 + t k) ^ b * Real.exp (-(t k * x)))
    have hratio_meas : Measurable ratio := by
      dsimp [ratio]
      measurability
    have hp_meas : Measurable (ProbabilityTheory.gammaPDF b 1) :=
      (ProbabilityTheory.measurable_gammaPDFReal b 1).ennreal_ofReal
    have hnew_eq :
        ProbabilityTheory.gammaMeasure b (1 + t k) B =
          ∫⁻ x in B, ratio x ∂(ProbabilityTheory.gammaMeasure b 1) := by
      rw [ProbabilityTheory.gammaMeasure,
        MeasureTheory.withDensity_apply _ hB]
      calc
        ∫⁻ x in B,
            ProbabilityTheory.gammaPDF b (1 + t k) x ∂MeasureTheory.volume
            = ∫⁻ x in B,
                (fun y => ProbabilityTheory.gammaPDF b 1 y * ratio y) x
                  ∂MeasureTheory.volume := by
              apply MeasureTheory.setLIntegral_congr_fun hB
              intro x hx
              rw [hgammaPDF_ratio k x, mul_comm]
        _ = ∫⁻ x in B, ratio x ∂
              (MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1)) := by
              exact (MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul
                MeasureTheory.volume hp_meas hratio_meas hB).symm
        _ = ∫⁻ x in B, ratio x ∂(ProbabilityTheory.gammaMeasure b 1) := rfl
    have hconst :
        ∫⁻ x in B, ratio x ∂(ProbabilityTheory.gammaMeasure b 1) =
          ENNReal.ofReal ((1 + t k) ^ b) *
            ∫⁻ x in B,
              ENNReal.ofReal (Real.exp (-(t k * x))) ∂
                (ProbabilityTheory.gammaMeasure b 1) := by
      have hfun : ratio = fun x =>
          ENNReal.ofReal ((1 + t k) ^ b) *
            ENNReal.ofReal (Real.exp (-(t k * x))) := by
        funext x
        dsimp [ratio]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt htpos) _)]
      rw [hfun]
      rw [MeasureTheory.lintegral_const_mul]
      measurability
    have hinv :
        ENNReal.ofReal ((1 + t k) ^ (-b)) *
            ENNReal.ofReal ((1 + t k) ^ b) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt htpos) _),
        ← ENNReal.ofReal_one]
      congr 1
      rw [← Real.rpow_add htpos, show -b + b = 0 by ring, Real.rpow_zero]
    rw [hnew_eq, hconst, ← mul_assoc, hinv, one_mul]
  have hgammaPDF_meas (a r : ℝ) : Measurable (ProbabilityTheory.gammaPDF a r) :=
    (ProbabilityTheory.measurable_gammaPDFReal a r).ennreal_ofReal
  have hgammaPDF_lt_top (μ : Measure ℝ) (a r : ℝ) :
      ∀ᵐ x : ℝ ∂μ, ProbabilityTheory.gammaPDF a r x < ⊤ := by
    filter_upwards with x
    dsimp [ProbabilityTheory.gammaPDF]
    exact ENNReal.ofReal_lt_top
  have hgamma_tilt_real (k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
      ∫ x in B, Real.exp (-(t k * x)) ∂
          (ProbabilityTheory.gammaMeasure b 1) =
        (1 + t k) ^ (-b) *
          (ProbabilityTheory.gammaMeasure b (1 + t k) B).toReal := by
    have htpos : 0 < 1 + t k := by linarith [ht_nonneg k]
    have hpowinv : (1 + t k) ^ (-b) * (1 + t k) ^ b = 1 := by
      rw [← Real.rpow_add htpos, show -b + b = 0 by ring, Real.rpow_zero]
    have hp1_meas : Measurable (ProbabilityTheory.gammaPDF b 1) :=
      hgammaPDF_meas b 1
    have hp2_meas : Measurable (ProbabilityTheory.gammaPDF b (1 + t k)) :=
      hgammaPDF_meas b (1 + t k)
    have hp1_lt : ∀ᵐ x : ℝ ∂(MeasureTheory.volume.restrict B),
        ProbabilityTheory.gammaPDF b 1 x < ⊤ :=
      hgammaPDF_lt_top (MeasureTheory.volume.restrict B) b 1
    have hp2_lt : ∀ᵐ x : ℝ ∂(MeasureTheory.volume.restrict B),
        ProbabilityTheory.gammaPDF b (1 + t k) x < ⊤ :=
      hgammaPDF_lt_top (MeasureTheory.volume.restrict B) b (1 + t k)
    have hstep1 :
        ∫ x in B, Real.exp (-(t k * x)) ∂
            (ProbabilityTheory.gammaMeasure b 1) =
          ∫ x in B,
            (ProbabilityTheory.gammaPDF b 1 x).toReal *
              Real.exp (-(t k * x)) ∂MeasureTheory.volume := by
      rw [show ProbabilityTheory.gammaMeasure b 1 =
          MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1) from rfl]
      exact setIntegral_withDensity_eq_setIntegral_toReal_smul
        hp1_meas hp1_lt (fun x : ℝ => Real.exp (-(t k * x))) hB
    have hstep2 :
        ∫ x in B, ((1 + t k) ^ (-b) : ℝ) ∂
            (ProbabilityTheory.gammaMeasure b (1 + t k)) =
          ∫ x in B,
            (ProbabilityTheory.gammaPDF b (1 + t k) x).toReal *
              ((1 + t k) ^ (-b)) ∂MeasureTheory.volume := by
      rw [show ProbabilityTheory.gammaMeasure b (1 + t k) =
          MeasureTheory.volume.withDensity
            (ProbabilityTheory.gammaPDF b (1 + t k)) from rfl]
      exact setIntegral_withDensity_eq_setIntegral_toReal_smul
        hp2_meas hp2_lt (fun _ : ℝ => ((1 + t k) ^ (-b) : ℝ)) hB
    have hpt : ∀ x ∈ B,
        (ProbabilityTheory.gammaPDF b 1 x).toReal *
            Real.exp (-(t k * x)) =
          (ProbabilityTheory.gammaPDF b (1 + t k) x).toReal *
            ((1 + t k) ^ (-b)) := by
      intro x hx
      rw [hgammaPDF_ratio k x, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg
          (Real.rpow_nonneg (le_of_lt htpos) _)
          (le_of_lt (Real.exp_pos _)))]
      rw [show (1 + t k) ^ (-b) = ((1 + t k) ^ b)⁻¹ by
        rw [Real.rpow_neg (le_of_lt htpos)]]
      have hbne : (1 + t k) ^ b ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos htpos b)
      field_simp [hbne]
    have hinter_eq :
        ∫ x in B,
            (ProbabilityTheory.gammaPDF b 1 x).toReal *
              Real.exp (-(t k * x)) ∂MeasureTheory.volume =
          ∫ x in B,
            (ProbabilityTheory.gammaPDF b (1 + t k) x).toReal *
              ((1 + t k) ^ (-b)) ∂MeasureTheory.volume := by
      apply MeasureTheory.setIntegral_congr_fun hB
      exact hpt
    rw [hstep1, hinter_eq, ← hstep2]
    rw [integral_const]
    simp [MeasureTheory.Measure.real, smul_eq_mul, mul_comm]
  have hgamma_mean : ∫ x : ℝ, x ∂(ProbabilityTheory.gammaMeasure b 1) = b := by
    have hp_meas : Measurable (ProbabilityTheory.gammaPDF b 1) :=
      hgammaPDF_meas b 1
    have hp_lt : ∀ᵐ x : ℝ ∂MeasureTheory.volume,
        ProbabilityTheory.gammaPDF b 1 x < ⊤ :=
      hgammaPDF_lt_top MeasureTheory.volume b 1
    have hp_toReal : ∀ x : ℝ,
        (ProbabilityTheory.gammaPDF b 1 x).toReal =
          ProbabilityTheory.gammaPDFReal b 1 x := by
      intro x
      dsimp [ProbabilityTheory.gammaPDF]
      exact ENNReal.toReal_ofReal
        (ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) x)
    rw [show ProbabilityTheory.gammaMeasure b 1 =
        MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1) from rfl]
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas hp_lt
      (fun x : ℝ => x)]
    have hfun : (fun x : ℝ =>
        (ProbabilityTheory.gammaPDF b 1 x).toReal • x) =
        fun x : ℝ => ProbabilityTheory.gammaPDFReal b 1 x * x := by
      funext x
      rw [hp_toReal x, smul_eq_mul]
    rw [hfun]
    have hae : (fun x : ℝ => ProbabilityTheory.gammaPDFReal b 1 x * x) =ᵐ[
        MeasureTheory.volume]
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun x : ℝ => (1 / Real.Gamma b) * (x ^ b * Real.exp (-x))) := by
      have hne : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        have hset : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
        rw [hset]
        simp
      filter_upwards [hne] with x hx
      by_cases hpos : 0 < x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hpos)]
        dsimp [ProbabilityTheory.gammaPDFReal]
        rw [if_pos (le_of_lt hpos), Real.one_rpow]
        have hpow : x ^ (b - 1) * x = x ^ b := by
          calc
            x ^ (b - 1) * x = x ^ (b - 1) * x ^ (1 : ℝ) := by
              rw [Real.rpow_one]
            _ = x ^ ((b - 1) + 1) := (Real.rpow_add hpos (b - 1) 1).symm
            _ = x ^ b := by
              congr 1
              ring
        rw [← hpow]
        ring
      · have hxlt : x < 0 := by
          have hxle : x ≤ 0 := le_of_not_gt hpos
          exact lt_of_le_of_ne hxle hx
        have hxnot : x ∉ Set.Ioi (0 : ℝ) :=
          not_lt.mpr (le_of_lt hxlt)
        simp [Set.indicator, hxnot, ProbabilityTheory.gammaPDFReal, not_le.mpr hxlt]
    rw [MeasureTheory.integral_congr_ae hae]
    rw [MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [MeasureTheory.integral_const_mul]
    have hint :
        ∫ x in Set.Ioi (0 : ℝ), x ^ b * Real.exp (-x) ∂MeasureTheory.volume =
          Real.Gamma (b + 1) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := b + 1) (r := 1) (by linarith) zero_lt_one
      simpa using h
    rw [hint, Real.Gamma_add_one (ne_of_gt hb)]
    field_simp [ne_of_gt hGamma_pos]
  have hgamma_coord_lintegral (k : ℕ) :
      ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g k) ∂nu = ENNReal.ofReal b := by
    have hnonneg : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[
        ProbabilityTheory.gammaMeasure b 1] id := by
      change ∀ᵐ x : ℝ ∂ProbabilityTheory.gammaMeasure b 1, (0 : ℝ) ≤ x
      rw [MeasureTheory.ae_iff]
      have hset : {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio (0 : ℝ) := by
        ext x
        simp [not_le]
      rw [hset]
      exact hgamma_neg b 1
    have hintγ : Integrable (fun x : ℝ => x)
        (ProbabilityTheory.gammaMeasure b 1) := by
      by_contra h
      have h0 : ∫ x : ℝ, x ∂(ProbabilityTheory.gammaMeasure b 1) = 0 :=
        MeasureTheory.integral_undef h
      rw [hgamma_mean] at h0
      linarith
    have hconv := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintγ hnonneg
    rw [hgamma_mean] at hconv
    have hmap := MeasureTheory.lintegral_map
      (μ := nu)
      (f := fun x : ℝ => ENNReal.ofReal x)
      (g := fun g : ℕ → ℝ => g k)
      ENNReal.measurable_ofReal (measurable_pi_apply k)
    rw [show Measure.map (fun g : ℕ → ℝ => g k) nu =
        ProbabilityTheory.gammaMeasure b 1 by
      dsimp [nu]
      exact MeasureTheory.Measure.infinitePi_map_eval
        (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) k] at hmap
    rw [← hmap, hconv]
  have hS_ae_sum : ∀ᵐ g : ℕ → ℝ ∂nu, Summable (fun k : ℕ => t k * g k) := by
    have hterm_meas (k : ℕ) :
        Measurable (fun g : ℕ → ℝ => ENNReal.ofReal (t k * g k)) := by
      measurability
    have hterm_int (k : ℕ) :
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (t k * g k) ∂nu =
          ENNReal.ofReal (t k) * ENNReal.ofReal b := by
      calc
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (t k * g k) ∂nu
            = ∫⁻ g : ℕ → ℝ,
                ENNReal.ofReal (t k) * ENNReal.ofReal (g k) ∂nu := by
              apply MeasureTheory.lintegral_congr
              intro g
              rw [ENNReal.ofReal_mul (ht_nonneg k)]
        _ = ENNReal.ofReal (t k) *
              ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g k) ∂nu := by
              rw [MeasureTheory.lintegral_const_mul]
              measurability
        _ = ENNReal.ofReal (t k) * ENNReal.ofReal b := by
              rw [hgamma_coord_lintegral k]
    let F : (ℕ → ℝ) → ENNReal :=
      fun g => ∑' k : ℕ, ENNReal.ofReal (t k * g k)
    have hFmeas : Measurable F := by
      dsimp [F]
      measurability
    have htonelli :
        ∫⁻ g : ℕ → ℝ, F g ∂nu =
          ∑' k : ℕ, ∫⁻ g : ℕ → ℝ,
            ENNReal.ofReal (t k * g k) ∂nu := by
      dsimp [F]
      exact MeasureTheory.lintegral_tsum
        (fun k => (hterm_meas k).aemeasurable)
    have htsum_bound :
        (∑' k : ℕ, ENNReal.ofReal (t k) * ENNReal.ofReal b) < ⊤ := by
      have hbt : Summable (fun k : ℕ => b * t k) := hsum.mul_left b
      have hlt := Summable.tsum_ofReal_lt_top hbt
      calc
        (∑' k : ℕ, ENNReal.ofReal (t k) * ENNReal.ofReal b)
            = ∑' k : ℕ, ENNReal.ofReal (t k * b) := by
              apply tsum_congr
              intro k
              rw [ENNReal.ofReal_mul (ht_nonneg k)]
        _ = ∑' k : ℕ, ENNReal.ofReal (b * t k) := by
              apply tsum_congr
              intro k
              rw [mul_comm]
        _ < ⊤ := hlt
    have htotal_ne_top : ∫⁻ g : ℕ → ℝ, F g ∂nu ≠ ⊤ := by
      rw [htonelli]
      simp_rw [hterm_int]
      exact ne_of_lt htsum_bound
    have hF_ae_lt : ∀ᵐ g : ℕ → ℝ ∂nu, F g < ⊤ :=
      MeasureTheory.ae_lt_top hFmeas htotal_ne_top
    filter_upwards [hF_ae_lt, hν_nonneg] with g hg_lt hg_nonneg
    apply summable_of_sum_range_le (c := (F g).toReal)
    · intro k
      exact mul_nonneg (ht_nonneg k) (hg_nonneg k)
    · intro n
      have hpart_nonneg :
          ∀ k ∈ Finset.range n, 0 ≤ t k * g k := by
        intro k hk
        exact mul_nonneg (ht_nonneg k) (hg_nonneg k)
      have hofreal_sum :
          ENNReal.ofReal (∑ k ∈ Finset.range n, t k * g k) =
            ∑ k ∈ Finset.range n, ENNReal.ofReal (t k * g k) :=
        ENNReal.ofReal_sum_of_nonneg hpart_nonneg
      have hle_enn :
          ENNReal.ofReal (∑ k ∈ Finset.range n, t k * g k) ≤ F g := by
        rw [hofreal_sum]
        exact ENNReal.sum_le_tsum (Finset.range n)
      have hreal_le :=
        ENNReal.toReal_mono (ne_of_lt hg_lt) hle_enn
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n, t k * g k :=
        Finset.sum_nonneg hpart_nonneg
      rwa [ENNReal.toReal_ofReal hsum_nonneg] at hreal_le
  have hSn_tendsto :
      ∀ᵐ g : ℕ → ℝ ∂nu,
        Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, t k * g k) Filter.atTop
          (nhds (∑' k : ℕ, t k * g k)) := by
    filter_upwards [hS_ae_sum] with g hg
    exact hg.hasSum.tendsto_sum_nat
  have hfinite_integral (n : ℕ) (hsn : s ⊆ Finset.range n) :
      ∫ g in {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k},
          Real.exp (-(∑ k ∈ Finset.range n, t k * g k)) ∂nu =
        (∏ k ∈ Finset.range n, (1 + t k) ^ (-b)) *
          ∏ k ∈ s,
            (ProbabilityTheory.gammaMeasure b (1 + t k) (A k)).toReal := by
    let N : Finset ℕ := Finset.range n
    let B : ℕ → Set ℝ := fun k => if k ∈ s then A k else Set.univ
    let f : (i : ↥N) → ℝ → ℝ := fun i x =>
      (B (i : ℕ)).indicator (fun _ : ℝ => (1 : ℝ)) x *
        Real.exp (-(t (i : ℕ) * x))
    let F : ((i : ↥N) → ℝ) → ℝ := fun y => ∏ i : ↥N, f i (y i)
    have hBmeas : ∀ k : ℕ, MeasurableSet (B k) := by
      intro k
      dsimp [B]
      split_ifs
      · exact hA k
      · exact MeasurableSet.univ
    have hfmeas : ∀ i : ↥N, Measurable (f i) := by
      intro i
      dsimp [f]
      measurability
    have hFmeas : Measurable F := by
      dsimp [F]
      measurability
    have hF_ae : AEStronglyMeasurable F
        (Measure.pi fun _ : ↥N => ProbabilityTheory.gammaMeasure b 1) :=
      hFmeas.aestronglyMeasurable
    have hrestrict :
        (fun g : ℕ → ℝ => Set.indicator
          {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k}
          (fun g : ℕ → ℝ =>
            Real.exp (-(∑ k ∈ N, t k * g k))) g) =
        fun g : ℕ → ℝ => F (N.restrict g) := by
      funext g
      classical
      change Set.indicator {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k}
          (fun g : ℕ → ℝ =>
            Real.exp (-(∑ k ∈ N, t k * g k))) g =
        ∏ i : ↥N,
          ((B (i : ℕ)).indicator (fun _ : ℝ => (1 : ℝ)) (g (i : ℕ)) *
            Real.exp (-(t (i : ℕ) * g (i : ℕ))))
      rw [Finset.prod_mul_distrib]
      have hp_all :
          (∀ i : ↥N, g (i : ℕ) ∈ B (i : ℕ)) ↔
            ∀ k ∈ s, g k ∈ A k := by
        constructor
        · intro h k hk
          have hkN : k ∈ N := by
            dsimp [N]
            exact hsn hk
          have hk' := h ⟨k, hkN⟩
          simpa [B, hk] using hk'
        · intro h i
          by_cases hi : (i : ℕ) ∈ s
          · simpa [B, hi] using h (i : ℕ) hi
          · simp [B, hi]
      have hind :
          (∏ i : ↥N,
              (B (i : ℕ)).indicator (fun _ : ℝ => (1 : ℝ)) (g (i : ℕ))) =
            if g ∈ {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k} then (1 : ℝ) else 0 := by
        by_cases hC : g ∈ {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k}
        · have hB : ∀ i : ↥N, g (i : ℕ) ∈ B (i : ℕ) := hp_all.mpr hC
          rw [if_pos hC]
          apply Finset.prod_eq_one
          intro i hi
          simp [Set.indicator, hB i]
        · have hnotB : ¬ ∀ i : ↥N, g (i : ℕ) ∈ B (i : ℕ) := by
            intro hB
            exact hC (hp_all.mp hB)
          rw [if_neg hC]
          push_neg at hnotB
          obtain ⟨i, hi⟩ := hnotB
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator, hi])
      have hexp :
          (∏ i : ↥N, Real.exp (-(t (i : ℕ) * g (i : ℕ)))) =
            Real.exp (-(∑ k ∈ N, t k * g k)) := by
        rw [← Real.exp_sum]
        congr 1
        simpa using (Finset.sum_attach N (fun k => t k * g k))
      rw [hind, hexp]
      by_cases hg : g ∈ {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k}
      · simp [Set.indicator, hg]
      · simp [Set.indicator, hg]
    have hgamma_new_inf :
        ∀ k : ℕ, IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b (1 + t k)) :=
      fun k => ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb
        (by linarith [ht_nonneg k])
    have hfi (i : ↥N) :
        ∫ x : ℝ, f i x ∂(ProbabilityTheory.gammaMeasure b 1) =
          (1 + t (i : ℕ)) ^ (-b) *
            (if (i : ℕ) ∈ s then
              (ProbabilityTheory.gammaMeasure b (1 + t (i : ℕ)) (A (i : ℕ))).toReal
            else 1) := by
      dsimp [f, B]
      by_cases hi : (i : ℕ) ∈ s
      · simp only [hi, if_true]
        have hind_eq :
            (fun x : ℝ =>
              (A (i : ℕ)).indicator (fun _ : ℝ => (1 : ℝ)) x *
                Real.exp (-(t (i : ℕ) * x))) =
              (A (i : ℕ)).indicator
                (fun x : ℝ => Real.exp (-(t (i : ℕ) * x))) := by
          funext x
          by_cases hx : x ∈ A (i : ℕ) <;> simp [Set.indicator, hx]
        rw [hind_eq, MeasureTheory.integral_indicator (hA (i : ℕ))]
        exact hgamma_tilt_real (i : ℕ) (hA (i : ℕ))
      · simp only [hi, if_false]
        have hind_eq :
            (fun x : ℝ =>
              (Set.univ : Set ℝ).indicator (fun _ : ℝ => (1 : ℝ)) x *
                Real.exp (-(t (i : ℕ) * x))) =
              fun x : ℝ => Real.exp (-(t (i : ℕ) * x)) := by
          funext x
          simp [Set.indicator]
        rw [hind_eq]
        have hfull := hgamma_tilt_real (i : ℕ) MeasurableSet.univ
        rw [setIntegral_univ] at hfull
        haveI : IsProbabilityMeasure
            (ProbabilityTheory.gammaMeasure b (1 + t (i : ℕ))) :=
          hgamma_new_inf (i : ℕ)
        rw [hfull, measure_univ]
        simp
    have hprod_eval :
        (∏ i : ↥N,
            ∫ x : ℝ, f i x ∂(ProbabilityTheory.gammaMeasure b 1)) =
          (∏ k ∈ N, (1 + t k) ^ (-b)) *
            ∏ k ∈ s,
              (ProbabilityTheory.gammaMeasure b (1 + t k) (A k)).toReal := by
      calc
        (∏ i : ↥N,
            ∫ x : ℝ, f i x ∂(ProbabilityTheory.gammaMeasure b 1))
            = ∏ i : ↥N,
                ((1 + t (i : ℕ)) ^ (-b) *
                  (if (i : ℕ) ∈ s then
                    (ProbabilityTheory.gammaMeasure b
                      (1 + t (i : ℕ)) (A (i : ℕ))).toReal
                  else 1)) := by
              apply Finset.prod_congr rfl
              intro i hi
              exact hfi i
        _ = (∏ i : ↥N, (1 + t (i : ℕ)) ^ (-b)) *
              ∏ i : ↥N,
                (if (i : ℕ) ∈ s then
                  (ProbabilityTheory.gammaMeasure b
                    (1 + t (i : ℕ)) (A (i : ℕ))).toReal
                else 1) := by
              rw [Finset.prod_mul_distrib]
        _ = (∏ k ∈ N, (1 + t k) ^ (-b)) *
              ∏ k ∈ s,
                (ProbabilityTheory.gammaMeasure b (1 + t k) (A k)).toReal := by
              have hfirst :
                  (∏ i : ↥N, (1 + t (i : ℕ)) ^ (-b)) =
                    ∏ k ∈ N, (1 + t k) ^ (-b) := by
                simpa using
                  (Finset.prod_attach N (fun k => (1 + t k) ^ (-b)))
              have hsecond :
                  (∏ i : ↥N,
                    if (i : ℕ) ∈ s then
                      (ProbabilityTheory.gammaMeasure b
                        (1 + t (i : ℕ)) (A (i : ℕ))).toReal
                    else 1) =
                  ∏ k ∈ s,
                    (ProbabilityTheory.gammaMeasure b (1 + t k) (A k)).toReal := by
                have h1 :
                    (∏ i : ↥N,
                      if (i : ℕ) ∈ s then
                        (ProbabilityTheory.gammaMeasure b
                          (1 + t (i : ℕ)) (A (i : ℕ))).toReal
                      else 1) =
                    ∏ k ∈ N,
                      if k ∈ s then
                        (ProbabilityTheory.gammaMeasure b (1 + t k) (A k)).toReal
                      else 1 := by
                  simpa using
                    (Finset.prod_attach N
                      (fun k => if k ∈ s then
                        (ProbabilityTheory.gammaMeasure b (1 + t k) (A k)).toReal
                      else (1 : ℝ)))
                rw [h1, ← Finset.prod_filter]
                apply Finset.prod_congr
                · ext k
                  simp only [Finset.mem_filter]
                  constructor
                  · intro h
                    exact h.2
                  · intro hk
                    exact ⟨hsn hk, hk⟩
                · intro k hk
                  rfl
              rw [hfirst, hsecond]
    calc
      ∫ g in {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k},
          Real.exp (-(∑ k ∈ N, t k * g k)) ∂nu
          = ∫ g : ℕ → ℝ, Set.indicator
              {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k}
              (fun g : ℕ → ℝ =>
                Real.exp (-(∑ k ∈ N, t k * g k))) g ∂nu :=
            (MeasureTheory.integral_indicator hCmeas).symm
      _ = ∫ g : ℕ → ℝ, F (N.restrict g) ∂nu := by
            rw [hrestrict]
      _ = ∫ y : (i : ↥N) → ℝ, F y ∂
            (Measure.pi fun _ : ↥N => ProbabilityTheory.gammaMeasure b 1) := by
            simpa [nu] using
              (MeasureTheory.integral_restrict_infinitePi
                (μ := fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
                (s := N) (f := F) hF_ae)
      _ = ∏ i : ↥N,
            ∫ x : ℝ, f i x ∂(ProbabilityTheory.gammaMeasure b 1) :=
            MeasureTheory.integral_fintype_prod_eq_prod
              (μ := fun _ : ↥N => ProbabilityTheory.gammaMeasure b 1)
              (fun i x => f i x)
      _ = (∏ k ∈ Finset.range n, (1 + t k) ^ (-b)) *
            ∏ k ∈ s,
              (ProbabilityTheory.gammaMeasure b (1 + t k) (A k)).toReal := by
            simpa [N] using hprod_eval
  let C : Set (ℕ → ℝ) := {g : ℕ → ℝ | ∀ k ∈ s, g k ∈ A k}
  let S : (ℕ → ℝ) → ℝ := fun g => ∑' k : ℕ, t k * g k
  let Sn : ℕ → (ℕ → ℝ) → ℝ := fun n g =>
    ∑ k ∈ Finset.range n, t k * g k
  let φ : (ℕ → ℝ) → ℝ := fun g =>
    Set.indicator C (fun g => Real.exp (-(S g))) g
  let P_real : ℝ := ∏ k ∈ s,
    (ProbabilityTheory.gammaMeasure b (1 + t k) (A k)).toReal
  have hpartial_meas (n : ℕ) :
      Measurable (fun g : ℕ → ℝ => Sn n g) := by
    dsimp [Sn]
    measurability
  have hexp_meas (n : ℕ) :
      Measurable (fun g : ℕ → ℝ => Real.exp (-(Sn n g))) :=
    Real.measurable_exp.comp (hpartial_meas n).neg
  have hS_aes : AEStronglyMeasurable S nu :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun n => (hpartial_meas n).aestronglyMeasurable) hSn_tendsto
  have hexpS_aes :
      AEStronglyMeasurable (fun g : ℕ → ℝ => Real.exp (-(S g))) nu := by
    apply aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun n => (hexp_meas n).aestronglyMeasurable)
    filter_upwards [hSn_tendsto] with g hg
    exact (Real.continuous_exp.tendsto (-(S g))).comp hg.neg
  have hFn_meas (n : ℕ) :
      Measurable (fun g : ℕ → ℝ =>
        Set.indicator C (fun g => Real.exp (-(Sn n g))) g) := by
    exact (hexp_meas n).indicator hCmeas
  have hphi_aes : AEStronglyMeasurable φ nu := by
    dsimp [φ]
    exact hexpS_aes.indicator hCmeas
  have hbound_ae (n : ℕ) :
      ∀ᵐ g : ℕ → ℝ ∂nu,
        ‖Set.indicator C (fun g => Real.exp (-(Sn n g))) g‖ ≤ (1 : ℝ) := by
    filter_upwards [hν_nonneg] with g hg
    by_cases hgC : g ∈ C
    · rw [Set.indicator_of_mem hgC, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      have hSn_nonneg : 0 ≤ Sn n g := by
        dsimp [Sn]
        exact Finset.sum_nonneg
          (fun k hk => mul_nonneg (ht_nonneg k) (hg k))
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    · simp [Set.indicator, hgC]
  have hconv_ae :
      ∀ᵐ g : ℕ → ℝ ∂nu,
        Filter.Tendsto
          (fun n : ℕ =>
            Set.indicator C (fun g => Real.exp (-(Sn n g))) g)
          Filter.atTop (nhds (φ g)) := by
    filter_upwards [hSn_tendsto] with g hg
    by_cases hgC : g ∈ C
    · have hexp_tend :
          Filter.Tendsto (fun n : ℕ => Real.exp (-(Sn n g))) Filter.atTop
            (nhds (Real.exp (-(S g)))) := by
        have hneg :
            Filter.Tendsto (fun n : ℕ => -(Sn n g)) Filter.atTop
              (nhds (-(S g))) := hg.neg
        exact (Real.continuous_exp.tendsto (-(S g))).comp hneg
      simpa [φ, Set.indicator, hgC] using hexp_tend
    · have hφ0 : φ g = 0 := by
        dsimp [φ]
        simp [Set.indicator, hgC]
      rw [hφ0]
      simpa [Set.indicator, hgC] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ))
          Filter.atTop (nhds (0 : ℝ)))

  have hlim_int := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun n : ℕ => fun g : ℕ → ℝ =>
      Set.indicator C (fun g => Real.exp (-(Sn n g))) g)
    (f := φ)
    (bound := fun _ : ℕ → ℝ => (1 : ℝ))
    (fun n => (hFn_meas n).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    hbound_ae hconv_ae
  have hlim_set :
      Filter.Tendsto
        (fun n : ℕ =>
          ∫ g in C, Real.exp (-(Sn n g)) ∂nu)
        Filter.atTop (nhds (∫ g in C, Real.exp (-(S g)) ∂nu)) := by
    have hFn_int (n : ℕ) :
        ∫ g : ℕ → ℝ,
            Set.indicator C (fun g => Real.exp (-(Sn n g))) g ∂nu =
          ∫ g in C, Real.exp (-(Sn n g)) ∂nu :=
      MeasureTheory.integral_indicator hCmeas
    have hphi_int :
        ∫ g : ℕ → ℝ, φ g ∂nu =
          ∫ g in C, Real.exp (-(S g)) ∂nu := by
      dsimp [φ]
      exact MeasureTheory.integral_indicator hCmeas
    simp_rw [hFn_int, hphi_int] at hlim_int
    exact hlim_int
  have hev_hsn : ∀ᶠ n : ℕ in Filter.atTop, s ⊆ Finset.range n := by
    rw [Filter.eventually_atTop]
    refine ⟨s.sup id + 1, ?_⟩
    intro n hn k hk
    rw [Finset.mem_range]
    have hk_le : k ≤ s.sup id := Finset.le_sup (f := id) hk
    omega
  have hprod_mul :
      Filter.Tendsto
        (fun n : ℕ =>
          (∏ k ∈ Finset.range n, (1 + t k) ^ (-b)) * P_real)
        Filter.atTop (nhds (I * P_real)) :=
    hprod.1.mul_const P_real
  have hlim_prod :
      Filter.Tendsto
        (fun n : ℕ =>
          ∫ g in C, Real.exp (-(Sn n g)) ∂nu)
        Filter.atTop (nhds (I * P_real)) := by
    refine hprod_mul.congr' ?_
    exact hev_hsn.mono (fun n hn => (hfinite_integral n hn).symm)
  have hU : ∫ g in C, Real.exp (-(S g)) ∂nu = I * P_real :=
    tendsto_nhds_unique hlim_set hlim_prod
  have hφ_bound :
      ∀ᵐ g : ℕ → ℝ ∂nu, ‖φ g‖ ≤ (1 : ℝ) := by
    filter_upwards [hν_nonneg] with g hg
    by_cases hgC : g ∈ C
    · dsimp [φ]
      rw [Set.indicator_of_mem hgC,
        abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      have hS_nonneg : 0 ≤ S g := by
        dsimp [S]
        exact tsum_nonneg (fun k => mul_nonneg (ht_nonneg k) (hg k))
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    · dsimp [φ]
      simp [Set.indicator, hgC]
  have hint_phi : Integrable φ nu :=
    MeasureTheory.Integrable.of_bound hphi_aes 1 hφ_bound
  have hφ_nonneg : ∀ᵐ g : ℕ → ℝ ∂nu, (0 : ℝ) ≤ φ g := by
    filter_upwards with g
    by_cases hgC : g ∈ C
    · dsimp [φ]
      rw [Set.indicator_of_mem hgC]
      exact le_of_lt (Real.exp_pos _)
    · dsimp [φ]
      simp [Set.indicator, hgC]
  have hconv_phi :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_phi hφ_nonneg
  have hint_phi_eq : ∫ g : ℕ → ℝ, φ g ∂nu = I * P_real := by
    dsimp [φ]
    rw [MeasureTheory.integral_indicator hCmeas]
    exact hU
  have hlin_exp :
      ∫⁻ g in C, ENNReal.ofReal (Real.exp (-(S g))) ∂nu =
        ENNReal.ofReal (I * P_real) := by
    have h1 :
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (φ g) ∂nu =
          ∫⁻ g in C, ENNReal.ofReal (Real.exp (-(S g))) ∂nu := by
      calc
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (φ g) ∂nu
            = ∫⁻ g : ℕ → ℝ,
                Set.indicator C
                  (fun g => ENNReal.ofReal (Real.exp (-(S g)))) g ∂nu := by
              apply MeasureTheory.lintegral_congr
              intro g
              by_cases hgC : g ∈ C <;> simp [φ, Set.indicator, hgC]
        _ = ∫⁻ g in C, ENNReal.ofReal (Real.exp (-(S g))) ∂nu :=
              MeasureTheory.lintegral_indicator hCmeas
                (fun g => ENNReal.ofReal (Real.exp (-(S g))))
    rw [← h1, ← hconv_phi, hint_phi_eq]
  have hdensity_eq :
      ∫⁻ g in C,
          ENNReal.ofReal (Real.exp (-(S g)) / I) ∂nu =
        ENNReal.ofReal (1 / I) *
          ∫⁻ g in C, ENNReal.ofReal (Real.exp (-(S g))) ∂nu := by
    calc
      ∫⁻ g in C, ENNReal.ofReal (Real.exp (-(S g)) / I) ∂nu
          = ∫⁻ g in C,
              ENNReal.ofReal (1 / I) *
                ENNReal.ofReal (Real.exp (-(S g))) ∂nu := by
            apply MeasureTheory.setLIntegral_congr_fun hCmeas
            intro g hg
            dsimp only
            rw [show Real.exp (-(S g)) / I =
                (1 / I) * Real.exp (-(S g)) by field_simp [ne_of_gt hIpos]]
            rw [ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (1 / I) *
            ∫⁻ g in C, ENNReal.ofReal (Real.exp (-(S g))) ∂nu := by
            rw [MeasureTheory.lintegral_const_mul'']
            exact ENNReal.measurable_ofReal.comp_aemeasurable
              hexpS_aes.aemeasurable.restrict
  haveI hgamma_new_inf_final :
      ∀ k : ℕ, IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b (1 + t k)) :=
    fun k => ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb
      (by linarith [ht_nonneg k])
  have hprod_ofReal :
      ENNReal.ofReal P_real =
        ∏ k ∈ s, ProbabilityTheory.gammaMeasure b (1 + t k) (A k) := by
    dsimp [P_real]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro k hk
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    · intro k hk
      exact ENNReal.toReal_nonneg
  change (nu.withDensity (fun g : ℕ → ℝ =>
      ENNReal.ofReal (Real.exp (-(S g)) / I))) C =
    ∏ k ∈ s, ProbabilityTheory.gammaMeasure b (1 + t k) (A k)
  rw [MeasureTheory.withDensity_apply _ hCmeas, hdensity_eq, hlin_exp,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / I)]
  rw [show (1 / I) * (I * P_real) = P_real by field_simp [ne_of_gt hIpos]]
  exact hprod_ofReal
  /- @proof-region region.target-node.session.4c9d3e48c8d0fc9a end -/

end Statlib.Imported
