import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_zero_support_nonpositive_d8e254c6 : ∀ (b : ℝ) (hb : 0 < b),
    polyaGammaMeasure b 0 (Set.Iic (0 : ℝ)) = 0 := by
  /- @proof-region region.target-node.session.5bcdfdd86b6759bd begin -/
  intro b hb
  rw [polyaGammaMeasure]
  simp only [dif_pos hb]
  let γ : Measure ℝ := ProbabilityTheory.gammaMeasure b 1
  letI : IsProbabilityMeasure γ :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  let ν : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => γ)
  let A : ℝ := 1 / (2 * Real.pi ^ 2)
  let d : ℕ → ℝ := fun k =>
    (((k : ℝ) + 1 / 2) ^ 2 + 0 ^ 2 / (4 * Real.pi ^ 2))
  let f : (ℕ → ℝ) → ℝ := fun g =>
    A * ∑' k : ℕ, g k / d k
  change Measure.map f ν (Set.Iic (0 : ℝ)) = 0
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have hd_pos (k : ℕ) : 0 < d k := by
    dsimp [d]
    have hk : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    positivity
  have hγ_Iio : γ (Set.Iio (0 : ℝ)) = 0 := by
    dsimp [γ]
    rw [ProbabilityTheory.gammaMeasure,
      MeasureTheory.withDensity_apply _ measurableSet_Iio]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · simp
    · intro x hx
      change x < 0 at hx
      simp [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, not_le.mpr hx]
  have hγ_zero : γ ({0} : Set ℝ) = 0 := by
    dsimp [γ]
    rw [ProbabilityTheory.gammaMeasure,
      MeasureTheory.withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
    simp
  have hγ_Iic : γ (Set.Iic (0 : ℝ)) = 0 := by
    have hsub : Set.Iic (0 : ℝ) ⊆ Set.Iio 0 ∪ {0} := by
      intro x hx
      change x ≤ 0 at hx
      rcases lt_or_eq_of_le hx with h | h
      · exact Or.inl h
      · exact Or.inr h
    exact MeasureTheory.measure_mono_null hsub
      (MeasureTheory.measure_union_null hγ_Iio hγ_zero)
  have hγ_nonneg : ∀ᵐ x ∂γ, 0 ≤ x := by
    rw [MeasureTheory.ae_iff]
    have hsub : {a : ℝ | ¬0 ≤ a} ⊆ Set.Iic (0 : ℝ) := by
      intro x hx
      exact le_of_lt (not_le.mp hx)
    exact MeasureTheory.measure_mono_null hsub hγ_Iic
  have hγ_pos : ∀ᵐ x ∂γ, 0 < x := by
    rw [MeasureTheory.ae_iff]
    have hsub : {a : ℝ | ¬0 < a} ⊆ Set.Iic (0 : ℝ) := by
      intro x hx
      exact le_of_not_gt hx
    exact MeasureTheory.measure_mono_null hsub hγ_Iic
  have hpdf_meas : Measurable (ProbabilityTheory.gammaPDF b 1) := by
    exact (ProbabilityTheory.measurable_gammaPDFReal b 1).ennreal_ofReal
  have hofreal_id_meas : Measurable (fun x : ℝ => ENNReal.ofReal x) :=
    measurable_id.ennreal_ofReal
  have hpoint (x : ℝ) :
      ProbabilityTheory.gammaPDF b 1 x * ENNReal.ofReal x =
        ENNReal.ofReal b * ProbabilityTheory.gammaPDF (b + 1) 1 x := by
    by_cases hx : x < 0
    · rw [ProbabilityTheory.gammaPDF_of_neg hx, ProbabilityTheory.gammaPDF_of_neg hx]
      simp
    · have hx0 : 0 ≤ x := le_of_not_gt hx
      rw [ProbabilityTheory.gammaPDF_of_nonneg hx0,
        ProbabilityTheory.gammaPDF_of_nonneg hx0]
      by_cases hxz : x = 0
      · subst x
        have hpow0 : (0 : ℝ) ^ b = 0 := Real.zero_rpow (ne_of_gt hb)
        simp [hpow0]
      · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
        have hDnonneg :
            0 ≤ 1 ^ b / Real.Gamma b * x ^ (b - 1) * Real.exp (-(1 * x)) := by
          have hGpos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
          positivity
        rw [← ENNReal.ofReal_mul hDnonneg, ← ENNReal.ofReal_mul hb.le]
        congr 1
        have hG : Real.Gamma (b + 1) = b * Real.Gamma b :=
          Real.Gamma_add_one (ne_of_gt hb)
        have hG_ne : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
        have hpow : x * x ^ (b - 1) = x ^ b := by
          calc
            x * x ^ (b - 1) = x ^ (1 : ℝ) * x ^ (b - 1) := by
              rw [Real.rpow_one]
            _ = x ^ ((1 : ℝ) + (b - 1)) := by
              rw [Real.rpow_add hxpos]
            _ = x ^ b := by
              congr 1
              ring
        have hpow2 : x ^ ((b + 1) - 1) = x ^ b := by
          congr 1
          ring
        rw [hG, hpow2]
        have hpow' : x ^ (b - 1) * x = x ^ b := by
          rw [mul_comm, hpow]
        have hone : (1 : ℝ) ^ b = 1 := Real.one_rpow b
        have hone2 : (1 : ℝ) ^ (b + 1) = 1 := Real.one_rpow (b + 1)
        simp only [hone, hone2]
        field_simp [hG_ne, ne_of_gt hb]
        exact hpow'
  have hγ_abs_eq : ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂γ =
      ∫⁻ x : ℝ, ENNReal.ofReal x ∂γ := by
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hγ_nonneg] with x hx
    rw [abs_of_nonneg hx]
  have hγ_first : ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂γ = ENNReal.ofReal b := by
    rw [hγ_abs_eq]
    dsimp [γ, ProbabilityTheory.gammaMeasure]
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul
      MeasureTheory.volume hpdf_meas hofreal_id_meas]
    calc
      ∫⁻ x : ℝ, (ProbabilityTheory.gammaPDF b 1 * fun x => ENNReal.ofReal x) x
          ∂MeasureTheory.volume
          = ∫⁻ x : ℝ, ENNReal.ofReal b * ProbabilityTheory.gammaPDF (b + 1) 1 x
              ∂MeasureTheory.volume := by
            exact MeasureTheory.lintegral_congr (fun x => hpoint x)
      _ = ENNReal.ofReal b *
            ∫⁻ x : ℝ, ProbabilityTheory.gammaPDF (b + 1) 1 x ∂MeasureTheory.volume := by
            rw [MeasureTheory.lintegral_const_mul]
            exact (ProbabilityTheory.measurable_gammaPDFReal (b + 1) 1).ennreal_ofReal
      _ = ENNReal.ofReal b := by
            rw [ProbabilityTheory.lintegral_gammaPDF_eq_one
              (show 0 < b + 1 by linarith) (by norm_num)]
            simp
  have hw_shift_summable : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have hbase : Summable (fun n : ℕ => (1 / ((n : ℝ) ^ 2) : ℝ)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hcomp := hbase.comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, one_div]
      using hcomp
  have hw_summable : Summable (fun k : ℕ => 1 / d k) := by
    have hbase4 : Summable (fun k : ℕ => 4 / ((k : ℝ) + 1) ^ 2) := by
      convert hw_shift_summable.mul_left 4 using 2 with k
      ring
    refine Summable.of_nonneg_of_le ?_ ?_ hbase4
    · intro k
      exact div_nonneg zero_le_one (le_of_lt (hd_pos k))
    · intro k
      have hdk : d k = ((k : ℝ) + 1 / 2) ^ 2 := by
        dsimp [d]
        simp
      rw [hdk]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hpos1 : 0 < ((k : ℝ) + 1 / 2) ^ 2 := by positivity
      have hpos2 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
      have hlin : (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1 / 2) := by linarith
      have hsq : ((k : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1 / 2) ^ 2 := by
        have := mul_self_le_mul_self (by positivity : 0 ≤ (k : ℝ) + 1) hlin
        nlinarith
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
      nlinarith [hsq]
  let φ : ℕ → (ℕ → ℝ) → ENNReal := fun k g => ENNReal.ofReal (|g k| / d k)
  have hφ_meas (k : ℕ) : Measurable (φ k) := by
    dsimp [φ]
    measurability
  have hmap_eval (k : ℕ) : Measure.map (fun g : ℕ → ℝ => g k) ν = γ := by
    dsimp [ν, γ]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) k
  have hcoord_first (k : ℕ) :
      ∫⁻ g : ℕ → ℝ, ENNReal.ofReal |g k| ∂ν = ENNReal.ofReal b := by
    calc
      ∫⁻ g : ℕ → ℝ, ENNReal.ofReal |g k| ∂ν
          = ∫⁻ g : ℕ → ℝ,
              (fun x : ℝ => ENNReal.ofReal |x|) (g k) ∂ν := rfl
      _ = ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂Measure.map (fun g : ℕ → ℝ => g k) ν := by
            exact (MeasureTheory.lintegral_map
              (f := fun x : ℝ => ENNReal.ofReal |x|)
              (g := fun g : ℕ → ℝ => g k)
              (by measurability) (measurable_pi_apply k)).symm
      _ = ENNReal.ofReal b := by
            rw [hmap_eval k]
            exact hγ_first
  have hφ_lintegral (k : ℕ) :
      ∫⁻ g : ℕ → ℝ, φ k g ∂ν =
        ENNReal.ofReal (1 / d k) * ENNReal.ofReal b := by
    calc
      ∫⁻ g : ℕ → ℝ, φ k g ∂ν
          = ∫⁻ g : ℕ → ℝ,
              ENNReal.ofReal |g k| * ENNReal.ofReal (1 / d k) ∂ν := by
            refine MeasureTheory.lintegral_congr ?_
            intro g
            dsimp [φ]
            rw [← ENNReal.ofReal_mul (abs_nonneg (g k))]
            congr 1
            ring
      _ = (∫⁻ g : ℕ → ℝ, ENNReal.ofReal |g k| ∂ν) *
            ENNReal.ofReal (1 / d k) := by
            exact MeasureTheory.lintegral_mul_const (ENNReal.ofReal (1 / d k))
              (by measurability : Measurable fun g : ℕ → ℝ => ENNReal.ofReal |g k|)
      _ = ENNReal.ofReal b * ENNReal.ofReal (1 / d k) := by
            rw [hcoord_first k]
      _ = ENNReal.ofReal (1 / d k) * ENNReal.ofReal b := by
            rw [mul_comm]
  have hS_lintegral :
      ∫⁻ g : ℕ → ℝ, (∑' k : ℕ, φ k g) ∂ν =
        ∑' k : ℕ, ENNReal.ofReal (1 / d k) * ENNReal.ofReal b := by
    rw [MeasureTheory.lintegral_tsum]
    · congr 1 with k
      exact hφ_lintegral k
    · intro k
      exact (hφ_meas k).aemeasurable
  have hweight_ne_top : (∑' k : ℕ, ENNReal.ofReal (1 / d k)) ≠ ⊤ :=
    hw_summable.tsum_ofReal_ne_top
  have hS_ne_top : ∫⁻ g : ℕ → ℝ, (∑' k : ℕ, φ k g) ∂ν ≠ ⊤ := by
    rw [hS_lintegral, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hweight_ne_top (by simp)
  have hS_meas : Measurable (fun g : ℕ → ℝ => ∑' k : ℕ, φ k g) :=
    Measurable.ennreal_tsum hφ_meas
  have hS_ae_lt_top : ∀ᵐ g ∂ν, (∑' k : ℕ, φ k g) < ⊤ := by
    rw [MeasureTheory.ae_iff]
    have hzero : ν {g : ℕ → ℝ | (∑' k : ℕ, φ k g) = ⊤} = 0 := by
      by_contra hne
      exact hS_ne_top
        (MeasureTheory.lintegral_eq_top_of_measure_eq_top_ne_zero
          hS_meas.aemeasurable hne)
    simpa using hzero
  have hae_summable_abs :
      ∀ᵐ g ∂ν, Summable (fun k : ℕ => |g k| / d k) := by
    filter_upwards [hS_ae_lt_top] with g hg
    have hnn : Summable (ENNReal.toNNReal ∘ fun k : ℕ => φ k g) :=
      ENNReal.summable_toNNReal_of_tsum_ne_top (ne_of_lt hg)
    have hreal : Summable (fun k : ℕ => ((ENNReal.toNNReal (φ k g) : NNReal) : ℝ)) :=
      NNReal.summable_coe.mpr hnn
    refine hreal.congr ?_
    intro k
    dsimp [φ]
    let r : ℝ := |g k| / d k
    change ((ENNReal.toNNReal (ENNReal.ofReal r) : NNReal) : ℝ) = r
    rw [show ENNReal.ofReal r = ((Real.toNNReal r : NNReal) : ENNReal) from rfl,
      ENNReal.toNNReal_coe]
    exact Real.coe_toNNReal r (div_nonneg (abs_nonneg (g k)) (le_of_lt (hd_pos k)))
  have hcoord_nonneg (k : ℕ) : ∀ᵐ g ∂ν, 0 ≤ g k := by
    have hmap : Measure.map (fun g : ℕ → ℝ => g k) ν = γ := by
      dsimp [ν, γ]
      exact Measure.infinitePi_map_eval (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) k
    rw [MeasureTheory.ae_iff]
    change ν ((fun g : ℕ → ℝ => g k) ⁻¹' {a : ℝ | ¬0 ≤ a}) = 0
    rw [← Measure.map_apply (measurable_pi_apply k), hmap]
    · rw [MeasureTheory.ae_iff] at hγ_nonneg
      exact hγ_nonneg
    · simpa [Set.Iio] using measurableSet_Iio (a := (0 : ℝ))
  have hcoord0_pos : ∀ᵐ g ∂ν, 0 < g 0 := by
    have hmap : Measure.map (fun g : ℕ → ℝ => g 0) ν = γ := by
      dsimp [ν, γ]
      exact Measure.infinitePi_map_eval (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) 0
    rw [MeasureTheory.ae_iff]
    change ν ((fun g : ℕ → ℝ => g 0) ⁻¹' {a : ℝ | ¬0 < a}) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0), hmap]
    · rw [MeasureTheory.ae_iff] at hγ_pos
      exact hγ_pos
    · simpa [Set.Iic] using measurableSet_Iic (a := (0 : ℝ))
  have hall_nonneg : ∀ᵐ g ∂ν, ∀ k : ℕ, 0 ≤ g k :=
    MeasureTheory.ae_all_iff.mpr hcoord_nonneg
  have hf_meas : Measurable
      (fun g : ℕ → ℝ => A * (∑' k : ℕ, φ k g).toReal) :=
    (hS_meas.ennreal_toReal).const_mul A
  have hf_ae_eq : f =ᵐ[ν]
      fun g : ℕ → ℝ => A * (∑' k : ℕ, φ k g).toReal := by
    filter_upwards [hall_nonneg] with g hnonneg
    dsimp [f]
    congr 1
    rw [ENNReal.tsum_toReal_eq]
    · congr 1 with k
      dsimp [φ]
      rw [ENNReal.toReal_ofReal
        (div_nonneg (abs_nonneg (g k)) (le_of_lt (hd_pos k)))]
      rw [abs_of_nonneg (hnonneg k)]
    · intro k
      dsimp [φ]
      exact ENNReal.ofReal_ne_top
  have hf_aemeas : AEMeasurable f ν :=
    hf_meas.aemeasurable.congr hf_ae_eq.symm
  have hsummable_g : ∀ᵐ g ∂ν, Summable (fun k : ℕ => g k / d k) := by
    filter_upwards [hae_summable_abs, hall_nonneg] with g hs hnonneg
    refine hs.congr ?_
    intro k
    rw [abs_of_nonneg (hnonneg k)]
  have hf_pos_ae : ∀ᵐ g ∂ν, 0 < f g := by
    filter_upwards [hall_nonneg, hcoord0_pos, hsummable_g] with g hnonneg hg0 hs
    have hterm_nonneg : ∀ k : ℕ, 0 ≤ g k / d k := fun k =>
      div_nonneg (hnonneg k) (le_of_lt (hd_pos k))
    have hfirst_le : g 0 / d 0 ≤ ∑' k : ℕ, g k / d k :=
      Statlib.StatFoundation.BasicAnalysis.single_le_tsum_of_nonneg
        (fun k : ℕ => g k / d k) 0 hterm_nonneg hs
    have hfirst_pos : 0 < g 0 / d 0 := div_pos hg0 (hd_pos 0)
    have hsumpos : 0 < ∑' k : ℕ, g k / d k :=
      lt_of_lt_of_le hfirst_pos hfirst_le
    dsimp [f]
    exact mul_pos hA_pos hsumpos
  have hpreimage_zero : ν (f ⁻¹' Set.Iic (0 : ℝ)) = 0 := by
    have hbad : ν {g : ℕ → ℝ | ¬0 < f g} = 0 := by
      rw [MeasureTheory.ae_iff] at hf_pos_ae
      exact hf_pos_ae
    refine MeasureTheory.measure_mono_null ?_ hbad
    intro g hg
    change f g ∈ Set.Iic (0 : ℝ) at hg
    change ¬0 < f g
    exact not_lt.mpr hg
  rw [Measure.map_apply_of_aemeasurable hf_aemeas
    (measurableSet_Iic (a := (0 : ℝ)))]
  exact hpreimage_zero
  /- @proof-region region.target-node.session.5bcdfdd86b6759bd end -/

end Statlib.Imported
