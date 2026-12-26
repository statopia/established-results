import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem weighted_gamma_series_summable_ae_79e0569a : ∀ (b : ℝ) (hb : 0 < b),
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
      {g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)} = 1 := by
  /- @proof-region region.target-node.session.c2badec7712fd7ba begin -/
  intro b hb
  letI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  let μ : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  change μ {g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)} = 1
  let F : (ℕ → ℝ) → ℝ≥0∞ := fun g =>
    ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1 / 2) ^ 2) * ENNReal.ofReal |g k|
  have hF_meas : Measurable F := by
    unfold F
    measurability
  have hF_lintegral_ne_top : ∫⁻ g, F g ∂μ ≠ ⊤ := by
    have h_weight_summable :
        Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2) ^ 2) := by
      have hps : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
      have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
        have h := (summable_nat_add_iff
          (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hps
        simpa [Nat.cast_add] using h
      refine Summable.of_nonneg_of_le (f := fun k : ℕ =>
        4 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) (fun k => by positivity) ?_
        (hshift.mul_left 4)
      intro k
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hden1 : 0 < ((k : ℝ) + 1 / 2) ^ 2 := by positivity
      have hden2 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
      dsimp only
      field_simp [hden1.ne', hden2.ne']
      ring_nf
      nlinarith [sq_nonneg (k : ℝ)]
    have h_gammaPDF_meas : Measurable (ProbabilityTheory.gammaPDF b 1) := by
      change Measurable
        (fun x : ℝ => ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 x))
      measurability
    have h_gammaPDF_succ_meas : Measurable (ProbabilityTheory.gammaPDF (b + 1) 1) := by
      change Measurable
        (fun x : ℝ => ENNReal.ofReal (ProbabilityTheory.gammaPDFReal (b + 1) 1 x))
      measurability
    have h_gamma_nonneg :
        ∀ᵐ x : ℝ ∂(ProbabilityTheory.gammaMeasure b 1), 0 ≤ x := by
      rw [MeasureTheory.ae_iff]
      have hzero : ProbabilityTheory.gammaMeasure b 1 (Set.Iio 0) = 0 := by
        change (volume.withDensity (ProbabilityTheory.gammaPDF b 1)) (Set.Iio 0) = 0
        rw [MeasureTheory.withDensity_apply _ measurableSet_Iio]
        exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos
          (x := 0) (a := b) (r := 1) le_rfl
      convert hzero using 3
      ext x
      simp
    have h_gamma_moment :
        ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂(ProbabilityTheory.gammaMeasure b 1) =
          ENNReal.ofReal b := by
      have hae_abs :
          (fun x : ℝ => ENNReal.ofReal |x|) =ᶠ[ae (ProbabilityTheory.gammaMeasure b 1)]
            (fun x : ℝ => ENNReal.ofReal x) := by
        filter_upwards [h_gamma_nonneg] with x hx
        simp [abs_of_nonneg hx]
      calc
        ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂(ProbabilityTheory.gammaMeasure b 1)
            = ∫⁻ x : ℝ, ENNReal.ofReal x ∂(ProbabilityTheory.gammaMeasure b 1) :=
                MeasureTheory.lintegral_congr_ae hae_abs
        _ = ∫⁻ x : ℝ,
              (ProbabilityTheory.gammaPDF b 1 * fun y : ℝ => ENNReal.ofReal y) x ∂volume := by
              rw [show ProbabilityTheory.gammaMeasure b 1 =
                  volume.withDensity (ProbabilityTheory.gammaPDF b 1) from rfl]
              exact MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume
                h_gammaPDF_meas (by measurability)
        _ = ∫⁻ x : ℝ,
              ENNReal.ofReal b * ProbabilityTheory.gammaPDF (b + 1) 1 x ∂volume := by
              apply MeasureTheory.lintegral_congr
              intro x
              rcases lt_trichotomy x 0 with hx | rfl | hx
              · rw [Pi.mul_apply, ProbabilityTheory.gammaPDF_of_neg hx,
                    ProbabilityTheory.gammaPDF_of_neg hx]
                simp
              · rw [Pi.mul_apply,
                    ProbabilityTheory.gammaPDF_of_nonneg (a := b) (r := 1) (x := 0) le_rfl,
                    ProbabilityTheory.gammaPDF_of_nonneg (a := b + 1) (r := 1) (x := 0) le_rfl]
                have hexp : b + 1 - 1 = b := by ring
                simp [hexp, Real.zero_rpow hb.ne']
              · rw [Pi.mul_apply, ProbabilityTheory.gammaPDF_of_nonneg hx.le,
                    ProbabilityTheory.gammaPDF_of_nonneg
                      (a := b + 1) (r := 1) (x := x) hx.le]
                have hGamma_zero : Real.Gamma b ≠ 0 := by
                  intro hzero
                  rw [Real.Gamma_eq_zero_iff] at hzero
                  rcases hzero with ⟨m, hm⟩
                  have hnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                  linarith
                have hpow : x * x ^ (b - 1) = x ^ b := by
                  calc
                    x * x ^ (b - 1) = x ^ (1 : ℝ) * x ^ (b - 1) := by
                      rw [Real.rpow_one]
                    _ = x ^ ((1 : ℝ) + (b - 1)) := by
                      rw [Real.rpow_add hx]
                    _ = x ^ b := by congr 1; ring
                rw [← ENNReal.ofReal_mul' hx.le, ← ENNReal.ofReal_mul hb.le]
                congr 1
                rw [Real.Gamma_add_one hb.ne']
                have hexp : b + 1 - 1 = b := by ring
                rw [hexp]
                simp only [Real.one_rpow, one_div, one_mul]
                calc
                  ((Real.Gamma b)⁻¹ * x ^ (b - 1) * Real.exp (-x)) * x
                      = (Real.Gamma b)⁻¹ * (x * x ^ (b - 1)) *
                          Real.exp (-x) := by ring
                  _ = (Real.Gamma b)⁻¹ * x ^ b * Real.exp (-x) := by rw [hpow]
                  _ = b * ((b * Real.Gamma b)⁻¹ * x ^ b *
                        Real.exp (-x)) := by
                      field_simp [hb.ne', hGamma_zero]
        _ = ENNReal.ofReal b *
              ∫⁻ x : ℝ, ProbabilityTheory.gammaPDF (b + 1) 1 x ∂volume := by
              rw [MeasureTheory.lintegral_const_mul _ h_gammaPDF_succ_meas]
        _ = ENNReal.ofReal b := by
              rw [ProbabilityTheory.lintegral_gammaPDF_eq_one
                (a := b + 1) (r := 1) (by linarith) (by norm_num)]
              exact mul_one _
    have h_eval_lintegral (k : ℕ) :
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal |g k| ∂μ = ENNReal.ofReal b := by
      have hmap :
          Measure.map (fun g : ℕ → ℝ => g k) μ =
            ProbabilityTheory.gammaMeasure b 1 := by
        simpa [μ] using Measure.infinitePi_map_eval
          (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) k
      calc
        ∫⁻ g : ℕ → ℝ, ENNReal.ofReal |g k| ∂μ
            = ∫⁻ x : ℝ, ENNReal.ofReal |x|
                ∂Measure.map (fun g : ℕ → ℝ => g k) μ := by
                rw [MeasureTheory.lintegral_map (by measurability) (measurable_pi_apply k)]
        _ = ENNReal.ofReal b := by
              rw [hmap]
              exact h_gamma_moment
    have h_F_lintegral :
        ∫⁻ g : ℕ → ℝ, F g ∂μ =
          (∑' k : ℕ,
            ENNReal.ofReal (1 / ((k : ℝ) + 1 / 2) ^ 2)) *
            ENNReal.ofReal b := by
      calc
        ∫⁻ g : ℕ → ℝ, F g ∂μ
            = ∑' k : ℕ, ∫⁻ g : ℕ → ℝ,
                ENNReal.ofReal (1 / ((k : ℝ) + 1 / 2) ^ 2) *
                  ENNReal.ofReal |g k| ∂μ := by
                unfold F
                exact MeasureTheory.lintegral_tsum (fun k => by
                  apply Measurable.aemeasurable
                  measurability)
        _ = ∑' k : ℕ,
              ENNReal.ofReal (1 / ((k : ℝ) + 1 / 2) ^ 2) *
                ∫⁻ g : ℕ → ℝ, ENNReal.ofReal |g k| ∂μ := by
                apply tsum_congr
                intro k
                rw [MeasureTheory.lintegral_const_mul _ (by measurability)]
        _ = ∑' k : ℕ,
              ENNReal.ofReal (1 / ((k : ℝ) + 1 / 2) ^ 2) *
                ENNReal.ofReal b := by
                apply tsum_congr
                intro k
                rw [h_eval_lintegral k]
        _ = (∑' k : ℕ,
              ENNReal.ofReal (1 / ((k : ℝ) + 1 / 2) ^ 2)) *
                ENNReal.ofReal b := by
                rw [ENNReal.tsum_mul_right]
    rw [h_F_lintegral]
    exact ENNReal.mul_ne_top
      (ne_of_lt h_weight_summable.tsum_ofReal_lt_top)
      ENNReal.ofReal_lt_top.ne
  have hF_ae : ∀ᵐ g ∂μ, F g < ⊤ :=
    MeasureTheory.ae_lt_top hF_meas hF_lintegral_ne_top
  have h_ae_summable :
      ∀ᵐ g ∂μ, Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2) := by
    filter_upwards [hF_ae] with g hg
    let r : ℕ → ℝ := fun k => |g k| / ((k : ℝ) + 1 / 2) ^ 2
    have hr_nonneg : ∀ k : ℕ, 0 ≤ r k := by
      intro k
      dsimp [r]
      positivity
    have hF_eq : F g = ∑' k : ℕ, ENNReal.ofReal (r k) := by
      unfold F
      apply tsum_congr
      intro k
      dsimp [r]
      rw [← ENNReal.ofReal_mul
        (p := 1 / ((k : ℝ) + 1 / 2) ^ 2) (q := |g k|) (by positivity)]
      congr 1
      ring
    have hsum_le : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, r k ≤ (F g).toReal := by
      intro n
      have hnonneg_range : ∀ k ∈ Finset.range n, 0 ≤ r k :=
        fun k _ => hr_nonneg k
      have hof :
          ENNReal.ofReal (∑ k ∈ Finset.range n, r k) =
            ∑ k ∈ Finset.range n, ENNReal.ofReal (r k) :=
        ENNReal.ofReal_sum_of_nonneg hnonneg_range
      have hle : ENNReal.ofReal (∑ k ∈ Finset.range n, r k) ≤ F g := by
        calc
          ENNReal.ofReal (∑ k ∈ Finset.range n, r k)
              = ∑ k ∈ Finset.range n, ENNReal.ofReal (r k) := hof
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (r k) :=
                ENNReal.sum_le_tsum (Finset.range n)
          _ = F g := by rw [hF_eq]
      have hto := ENNReal.toReal_mono (ne_of_lt hg) hle
      have hnonneg_sum : 0 ≤ ∑ k ∈ Finset.range n, r k :=
        Finset.sum_nonneg hnonneg_range
      simpa [ENNReal.toReal_ofReal hnonneg_sum] using hto
    have hr_summable : Summable r :=
      summable_of_sum_range_le (fun k => hr_nonneg k) hsum_le
    apply Summable.of_norm
    have hnorm :
        (fun k : ℕ => ‖g k / ((k : ℝ) + 1 / 2) ^ 2‖) = r := by
      funext k
      have hden_nonneg : 0 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by positivity
      dsimp [r]
      rw [abs_div, abs_of_nonneg hden_nonneg]
    rw [hnorm]
    exact hr_summable
  have hcompl :
      μ {g : ℕ → ℝ | ¬ Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)} = 0 :=
    MeasureTheory.ae_iff.mp h_ae_summable
  have hcompl' :
      μ ({g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)}ᶜ) = 0 := by
    simpa [Set.compl_setOf] using hcompl
  have hge :
      1 ≤ μ {g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)} := by
    have h := MeasureTheory.measure_union_le
      (μ := μ)
      {g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)}
      {g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)}ᶜ
    have h1 :
        μ (Set.univ : Set (ℕ → ℝ)) ≤
          μ {g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)} +
          μ ({g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)}ᶜ) := by
      simpa [Set.union_compl_self] using h
    calc
      (1 : ℝ≥0∞) = μ (Set.univ : Set (ℕ → ℝ)) := by simp
      _ ≤ _ := h1
      _ = μ {g : ℕ → ℝ | Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2)} := by
        rw [hcompl', add_zero]
  apply le_antisymm
  · simpa using MeasureTheory.measure_mono (μ := μ) (Set.subset_univ _)
  · exact hge
  /- @proof-region region.target-node.session.c2badec7712fd7ba end -/

end Statlib.Imported
