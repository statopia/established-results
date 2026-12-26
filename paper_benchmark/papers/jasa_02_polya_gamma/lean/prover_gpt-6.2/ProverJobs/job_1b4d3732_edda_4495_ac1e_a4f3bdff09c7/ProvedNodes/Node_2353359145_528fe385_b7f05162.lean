import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Vocabulary
import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.Base
import ProverJobs.job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7.ProvedNodes.Node_4095286177_795f9e7f_5be9dcf4
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported

set_option autoImplicit false in
theorem pg_gamma_series_laplace_528fe385 : ∀ (b : ℝ) (hb : 0 < b) (c : ℝ),
    let mu : Measure ℝ := polyaGammaMeasure b c
    let D : ℕ → ℝ := fun n => 2 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + c ^ 2 / 2
    IsProbabilityMeasure mu ∧
      mu (Set.Iio (0 : ℝ)) = 0 ∧
      ∀ (t : ℝ), 0 ≤ t →
        Filter.Tendsto
          (fun N : ℕ => ∏ n ∈ Finset.range N, Real.rpow (1 + t / D n) (-b))
          Filter.atTop
          (nhds (∫ x : ℝ, Real.exp (-t * x) ∂mu)) := by
  /- @proof-region region.target-node.session.2d2fd34eb550b1fa begin -/
  intro b hb c
  dsimp only
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gammaMeasure b 1)
  let A : ℝ := 2 * Real.pi ^ 2
  let E : ℕ → ℝ := fun n => ((n : ℝ) + 1 / 2) ^ 2 + c ^ 2 / (4 * Real.pi ^ 2)
  let D : ℕ → ℝ := fun n => 2 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + c ^ 2 / 2
  let F : (ℕ → ℝ) → ℝ := fun g => (1 / A) * ∑' n, g n / E n
  change IsProbabilityMeasure (Measure.map F P) ∧
    Measure.map F P (Set.Iio 0) = 0 ∧
    ∀ t : ℝ, 0 ≤ t → Filter.Tendsto
      (fun N : ℕ => ∏ n ∈ Finset.range N, Real.rpow (1 + t / D n) (-b))
      Filter.atTop (nhds (∫ x : ℝ, Real.exp (-t * x) ∂Measure.map F P))
  have hprob (n : ℕ) : IsProbabilityMeasure ((fun _ : ℕ => gammaMeasure b 1) n) :=
    isProbabilityMeasure_gammaMeasure hb (by norm_num)
  letI : ∀ n : ℕ, IsProbabilityMeasure ((fun _ : ℕ => gammaMeasure b 1) n) := hprob
  letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hA : 0 < A := by dsimp [A]; positivity
  have hE (n : ℕ) : 0 < E n := by dsimp [E]; positivity
  have hD (n : ℕ) : 0 < D n := by dsimp [D]; positivity
  have hDE (n : ℕ) : D n = A * E n := by
    dsimp [D, A, E]
    field_simp [ne_of_gt Real.pi_pos]
    <;> ring
  have hmarg (n : ℕ) : MeasurePreserving (fun g : ℕ → ℝ => g n) P (gammaMeasure b 1) :=
    @measurePreserving_eval_infinitePi ℕ (fun _ => ℝ) _ (fun _ => gammaMeasure b 1) hprob n
  have hgamma : ∀ᵐ x : ℝ ∂gammaMeasure b 1, 0 ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    change (volume.withDensity (gammaPDF b 1)) (Set.Iio 0) = 0
    rw [withDensity_apply _ measurableSet_Iio]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hh : ∀ᵐ x : ℝ ∂volume.restrict (Set.Iio 0), x ∈ Set.Iio (0 : ℝ) := by
      rw [ae_iff]
      change volume.restrict (Set.Iio (0 : ℝ)) (Set.Iio (0 : ℝ))ᶜ = 0
      rw [Measure.restrict_apply (measurableSet_Iio.compl)]
      rw [show (Set.Iio (0 : ℝ))ᶜ ∩ Set.Iio 0 = ∅ by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.notMem_empty, iff_false]
        exact fun h => h.1 h.2]
      exact measure_empty
    filter_upwards [hh] with x hx using gammaPDF_of_neg hx
  have hg : ∀ᵐ g ∂P, ∀ n : ℕ, 0 ≤ g n := by
    rw [ae_all_iff]
    intro n
    exact (hmarg n).quasiMeasurePreserving.ae hgamma
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N g => ∑ n ∈ Finset.range N, g n / D n
  have hSm (N : ℕ) : Measurable (S N) := by
    apply Finset.measurable_sum
    intro n _
    exact (measurable_pi_apply n).div measurable_const
  have hcoef : Summable (fun n : ℕ => 1 / E n) := by
    have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr hbase
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ (hshift.mul_left (4 : ℝ))
    intro n
    have hcast : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1 / 2) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have he : ((n : ℝ) + 1 / 2) ^ 2 ≤ E n := by
      dsimp [E]
      have hz : 0 ≤ c ^ 2 / (4 * Real.pi ^ 2) := by positivity
      linarith
    push_cast
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (hE n) (by positivity)).2 (by linarith)
  have hmean : (∫⁻ x : ℝ, ENNReal.ofReal x ∂gammaMeasure b 1) ≠ ⊤ := by
    let K : ℝ := Real.Gamma (b + 1) / Real.Gamma b
    have hb' : 0 < b + 1 := by linarith
    have hG := Real.Gamma_pos_of_pos hb
    have hG' := Real.Gamma_pos_of_pos hb'
    have hK : 0 ≤ K := div_nonneg hG'.le hG.le
    have hpdf (a : ℝ) : Measurable (gammaPDF a 1) :=
      (measurable_gammaPDFReal a 1).ennreal_ofReal
    change (∫⁻ x : ℝ, ENNReal.ofReal x ∂volume.withDensity (gammaPDF b 1)) ≠ ⊤
    have hom : Measurable (ENNReal.ofReal : ℝ → ℝ≥0∞) := measurable_id.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ (hpdf b) hom]
    have hweight : (∫⁻ x : ℝ, (gammaPDF b 1 * ENNReal.ofReal) x) =
        ∫⁻ x : ℝ, ENNReal.ofReal K * gammaPDF (b + 1) 1 x := by
      apply lintegral_congr
      intro x
      change gammaPDF b 1 x * ENNReal.ofReal x = ENNReal.ofReal K * gammaPDF (b + 1) 1 x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [gammaPDF_of_neg hx, gammaPDF_of_neg hx, zero_mul, mul_zero]
      · rw [gammaPDF_of_nonneg (le_refl (0 : ℝ)), gammaPDF_of_nonneg (le_refl (0 : ℝ))]
        have hb0 : b + 1 - 1 = b := by ring
        simp [hb0, Real.zero_rpow (ne_of_gt hb)]
      · rw [mul_comm (gammaPDF b 1 x), gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le,
          ← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_mul hK]
        congr 1
        simp only [Real.one_rpow, one_mul]
        have hr : x * x ^ (b - 1) = x ^ b := by
          calc
            x * x ^ (b - 1) = x ^ (1 : ℝ) * x ^ (b - 1) := by rw [Real.rpow_one]
            _ = x ^ ((1 : ℝ) + (b - 1)) := (Real.rpow_add hx _ _).symm
            _ = x ^ b := by rw [show (1 : ℝ) + (b - 1) = b by ring]
        rw [show b + 1 - 1 = b by ring, ← hr]
        dsimp [K]
        field_simp [hG.ne', hG'.ne']
    rw [hweight, lintegral_const_mul _ (hpdf (b + 1)), lintegral_gammaPDF_eq_one hb' (by norm_num),
      mul_one]
    exact ENNReal.ofReal_ne_top
  let W : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n g => ENNReal.ofReal (g n / E n)
  have hWm (n : ℕ) : Measurable (W n) :=
    ((measurable_pi_apply n).div measurable_const).ennreal_ofReal
  have hWint (n : ℕ) : (∫⁻ g, W n g ∂P) =
      (∫⁻ x : ℝ, ENNReal.ofReal x ∂gammaMeasure b 1) * ENNReal.ofReal (1 / E n) := by
    have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (x / E n)) := by
      exact (measurable_id.div measurable_const).ennreal_ofReal
    change (∫⁻ g, ENNReal.ofReal (g n / E n) ∂P) = _
    rw [(hmarg n).lintegral_comp hmeas]
    calc
      (∫⁻ x : ℝ, ENNReal.ofReal (x / E n) ∂gammaMeasure b 1) =
          ∫⁻ x : ℝ, ENNReal.ofReal x * ENNReal.ofReal (1 / E n) ∂gammaMeasure b 1 := by
        apply lintegral_congr
        intro x
        rw [show x / E n = (1 / E n) * x by ring,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / E n), mul_comm]
      _ = _ := lintegral_mul_const _ measurable_id.ennreal_ofReal
  have hWfin : (∫⁻ g, ∑' n, W n g ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hWm n).aemeasurable)]
    simp_rw [hWint]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hmean hcoef.tsum_ofReal_lt_top.ne
  have hlim : ∀ᵐ g ∂P, Filter.Tendsto (fun N => S N g) Filter.atTop (nhds (F g)) := by
    filter_upwards [hg, ae_lt_top (Measurable.ennreal_tsum hWm) hWfin] with g hg' hw
    have hs : Summable (fun n => g n / E n) := by
      have hh := ENNReal.summable_toReal hw.ne
      dsimp [W] at hh
      simpa only [ENNReal.toReal_ofReal (div_nonneg (hg' _) (hE _).le)] using hh
    have heq : ∀ N, S N g = (1 / A) * ∑ n ∈ Finset.range N, g n / E n := by
      intro N
      change (∑ n ∈ Finset.range N, g n / D n) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [hDE]
      field_simp [hA.ne', (hE n).ne']
    simpa only [heq, F] using hs.hasSum.tendsto_sum_nat.const_mul (1 / A)
  have hF : AEMeasurable F P :=
    aemeasurable_of_tendsto_metrizable_ae Filter.atTop (fun N => (hSm N).aemeasurable) hlim
  refine ⟨Measure.isProbabilityMeasure_map hF, ?_, ?_⟩
  · rw [Measure.map_apply_of_aemeasurable hF measurableSet_Iio]
    have hpos : ∀ᵐ g ∂P, 0 ≤ F g := by
      filter_upwards [hg] with g hg'
      exact mul_nonneg (by positivity) (tsum_nonneg fun n => div_nonneg (hg' n) (hE n).le)
    simpa only [ae_iff, not_le] using hpos
  · intro t ht
    have hme : Measurable (fun x : ℝ => Real.exp (-t * x)) := by fun_prop
    rw [integral_map hF hme.aestronglyMeasurable]
    have hconv : Filter.Tendsto (fun N => ∫ g, Real.exp (-t * S N g) ∂P)
        Filter.atTop (nhds (∫ g, Real.exp (-t * F g) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      · exact fun N => (hme.comp (hSm N)).aestronglyMeasurable
      · exact integrable_const _
      · intro N
        filter_upwards [hg] with g hg'
        have hS : 0 ≤ S N g := Finset.sum_nonneg fun n _ => div_nonneg (hg' n) (hD n).le
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        simpa only [Real.exp_zero] using
          (Real.exp_le_exp).2 (by have := mul_nonneg ht hS; linarith : -t * S N g ≤ 0)
      · filter_upwards [hlim] with g h
        exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-t * x))).continuousAt.tendsto.comp h
    have hprefix (N : ℕ) : (∫ g, Real.exp (-t * S N g) ∂P) =
        ∏ n ∈ Finset.range N, Real.rpow (1 + t / D n) (-b) := by
      let L : ℕ → ℝ → ℝ := fun n x => Real.exp (-(t / D n) * x)
      have hL (n : ℕ) : Measurable (L n) := by dsimp [L]; fun_prop
      have hi : iIndepFun (fun n : ℕ => fun g : ℕ → ℝ => L n (g n)) P :=
        @iIndepFun_infinitePi ℕ (fun _ => ℝ) _ (fun _ => ℝ) _
          (fun _ => gammaMeasure b 1) hprob L hL
      have hiN : iIndepFun (fun n : Fin N => fun g : ℕ → ℝ => L n (g n)) P :=
        iIndepFun.precomp Fin.val_injective hi
      have hpoint (g : ℕ → ℝ) : Real.exp (-t * S N g) = ∏ n : Fin N, L n (g n) := by
        rw [Finset.prod_fin_eq_prod_range]
        dsimp only [S]
        rw [Finset.mul_sum, Real.exp_sum]
        apply Finset.prod_congr rfl
        intro n hn
        rw [dif_pos (Finset.mem_range.mp hn)]
        dsimp [L]
        congr 1
        ring
      simp_rw [hpoint]
      rw [hiN.integral_fun_prod_eq_prod_integral
        (fun n => ((hL n).comp (measurable_pi_apply (n : ℕ))).aestronglyMeasurable),
        Finset.prod_fin_eq_prod_range]
      apply Finset.prod_congr rfl
      intro n hn
      rw [dif_pos (Finset.mem_range.mp hn)]
      change (∫ g, L n (g n) ∂P) = _
      rw [← integral_map (hmarg n).measurable.aemeasurable, (hmarg n).map_eq]
      · exact gamma_unit_rate_laplace_795f9e7f b hb (t / D n) (div_nonneg ht (hD n).le)
      · exact (hL n).aestronglyMeasurable
    simpa only [hprefix] using hconv
  /- @proof-region region.target-node.session.2d2fd34eb550b1fa end -/

end Statlib.Imported
