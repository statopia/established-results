import Statlib.StatFoundation.Concentration.MomentType.jensen_inequality_prob
import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem radial_law_concentration_c35ea60f : (∀ m : ℕ, 0 < m →
      IsProbabilityMeasure (Mediation31.radialLaw m) ∧
      (∀ᵐ x ∂(Mediation31.radialLaw m), 0 < x) ∧
      Integrable (fun x : ℝ => x) (Mediation31.radialLaw m) ∧
      Integrable (fun x : ℝ => |x - 1|) (Mediation31.radialLaw m)) ∧
    (∀ p : ℕ → ℕ, (∀ k : ℕ, 0 < p k) → Tendsto p atTop atTop →
      Tendsto (fun k : ℕ => ∫ x : ℝ, |x - 1| ∂(Mediation31.radialLaw (p k)))
        atTop (𝓝 (0 : ℝ))) := by
  /- @proof-region region.target-node.session.8e44fccf2217849a begin -/
  have gpos (a r : ℝ) : ∀ᵐ x ∂(gammaMeasure a r), 0 < x := by
    rw [ae_iff]
    change (volume.withDensity (gammaPDF a r)) {x : ℝ | ¬ 0 < x} = 0
    have he : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
    rw [he, withDensity_apply _ measurableSet_Iic, ← restrict_Iio_eq_restrict_Iic]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have gmoment (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (j : ℕ) :
      Integrable (fun x : ℝ => x ^ j) (gammaMeasure a r) ∧
      (∫ x : ℝ, x ^ j ∂(gammaMeasure a r)) = Real.Gamma (a + j) / (Real.Gamma a * r ^ j) := by
    let C : ℝ := Real.Gamma (a + j) / (Real.Gamma a * r ^ j)
    have haj : 0 < a + (j : ℝ) := by positivity
    have hGa := Real.Gamma_pos_of_pos ha
    have hGaj := Real.Gamma_pos_of_pos haj
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hpdf (b : ℝ) : Measurable (gammaPDF b r) :=
      (measurable_gammaPDFReal b r).ennreal_ofReal
    have hpow : Measurable (fun x : ℝ => x ^ j) := by fun_prop
    have hd (x : ℝ) (hx : 0 < x) :
        gammaPDF a r x * ENNReal.ofReal (x ^ j) = ENNReal.ofReal C * gammaPDF (a + j) r x := by
      rw [gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg (a := a + j) hx.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
      congr 1
      have hxpow : x ^ (a + (j : ℝ) - 1) = x ^ (a - 1) * x ^ j := by
        rw [show a + (j : ℝ) - 1 = (a - 1) + j by ring, Real.rpow_add hx, Real.rpow_natCast]
      rw [Real.rpow_add hr, Real.rpow_natCast, hxpow]
      dsimp [C]
      field_simp [ne_of_gt hGa, ne_of_gt hGaj, ne_of_gt hr] <;> ring
    have he : (fun x : ℝ => gammaPDF a r x * ENNReal.ofReal (x ^ j)) =ᵐ[volume]
        (fun x : ℝ => ENNReal.ofReal C * gammaPDF (a + j) r x) := by
      have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]
        simpa only [not_ne_iff] using (NoAtoms.measure_singleton (μ := (volume : Measure ℝ)) 0)
      filter_upwards [h0] with x hx
      rcases lt_trichotomy x 0 with hn | hz | hp
      · simp [gammaPDF_of_neg hn]
      · exact (hx hz).elim
      · exact hd x hp
    have hlin : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ j) ∂(gammaMeasure a r)) = ENNReal.ofReal C := by
      unfold gammaMeasure
      rw [lintegral_withDensity_eq_lintegral_mul _ (hpdf a) hpow.ennreal_ofReal]
      calc
        _ = ∫⁻ x : ℝ, ENNReal.ofReal C * gammaPDF (a + j) r x := lintegral_congr_ae he
        _ = _ := by rw [lintegral_const_mul _ (hpdf _), lintegral_gammaPDF_eq_one haj hr, mul_one]
    have hnon : ∀ᵐ x ∂(gammaMeasure a r), 0 ≤ x ^ j := by
      filter_upwards [gpos a r] with x hx using pow_nonneg hx.le j
    refine ⟨⟨hpow.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩, ?_⟩
    · have hnorm : (fun x : ℝ => ENNReal.ofReal ‖x ^ j‖) =ᵐ[gammaMeasure a r]
          (fun x : ℝ => ENNReal.ofReal (x ^ j)) := by
        filter_upwards [hnon] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg hx]
      rw [lintegral_congr_ae hnorm, hlin]
      exact ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae hnon hpow.aestronglyMeasurable, hlin,
        ENNReal.toReal_ofReal hC]
  have radial (m : ℕ) (hm : 0 < m) :
      IsProbabilityMeasure (radialLaw m) ∧ (∀ᵐ x ∂(radialLaw m), 0 < x) ∧
      Integrable (fun x : ℝ => x) (radialLaw m) ∧
      Integrable (fun x : ℝ => x ^ 2) (radialLaw m) ∧
      (∫ x : ℝ, x ∂(radialLaw m)) = (m : ℝ) / Real.sqrt ((m : ℝ)^2 + 2 * m) ∧
      (∫ x : ℝ, x ^ 2 ∂(radialLaw m)) = 1 := by
    let a : ℝ := (m : ℝ) / 2
    let r : ℝ := 1 / 2
    let s : ℝ := Real.sqrt ((m : ℝ)^2 + 2 * m)
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have ha : 0 < a := by dsimp [a]; positivity
    have hr : 0 < r := by norm_num [r]
    have hs : 0 < s := by dsimp [s]; positivity
    letI := isProbabilityMeasure_gammaMeasure ha hr
    change IsProbabilityMeasure (Measure.map (fun x : ℝ => x / s) (gammaMeasure a r)) ∧ _
    have hf : Measurable (fun x : ℝ => x / s) := by fun_prop
    refine ⟨Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩
    · change ∀ᵐ x ∂(Measure.map (fun x : ℝ => x / s) (gammaMeasure a r)), 0 < x
      rw [ae_map_iff hf.aemeasurable (show MeasurableSet {x : ℝ | 0 < x} from measurableSet_Ioi)]
      filter_upwards [gpos a r] with x hx using div_pos hx hs
    · obtain ⟨hi1, he1⟩ := gmoment a r ha hr 1
      obtain ⟨hi2, he2⟩ := gmoment a r ha hr 2
      simp only [pow_one, Nat.cast_one] at hi1 he1
      have h1 : (∫ x : ℝ, x ∂(gammaMeasure a r)) = (m : ℝ) := by
        rw [he1, Real.Gamma_add_one (ne_of_gt ha)]
        have hGa := Real.Gamma_pos_of_pos ha
        dsimp [a, r] at *
        field_simp [ne_of_gt hGa]
        <;> ring
      have h2 : (∫ x : ℝ, x ^ 2 ∂(gammaMeasure a r)) = (m : ℝ)^2 + 2 * m := by
        rw [he2, show a + ((2 : ℕ) : ℝ) = (a + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity : 0 < a + 1).ne', Real.Gamma_add_one ha.ne']
        have hGa := Real.Gamma_pos_of_pos ha
        dsimp [a, r] at *
        field_simp [ne_of_gt hGa]
        <;> ring
      have hid : Measurable (fun x : ℝ => x) := by fun_prop
      have hsq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
      change Integrable (fun x : ℝ => x) (Measure.map (fun x : ℝ => x / s) (gammaMeasure a r)) ∧
        Integrable (fun x : ℝ => x ^ 2) (Measure.map (fun x : ℝ => x / s) (gammaMeasure a r)) ∧ _
      refine ⟨(integrable_map_measure hid.aestronglyMeasurable hf.aemeasurable).2 (hi1.div_const s),
        (integrable_map_measure hsq.aestronglyMeasurable hf.aemeasurable).2 ?_, ?_, ?_⟩
      · refine (hi2.div_const (s ^ 2)).congr (Filter.Eventually.of_forall ?_)
        intro x
        change x ^ 2 / s ^ 2 = (x / s) ^ 2
        exact (div_pow x s 2).symm
      · change (∫ x : ℝ, x ∂(Measure.map (fun x : ℝ => x / s) (gammaMeasure a r))) = (m : ℝ) / s
        rw [integral_map hf.aemeasurable hid.aestronglyMeasurable, integral_div, h1]
      · change (∫ x : ℝ, x ^ 2 ∂(Measure.map (fun x : ℝ => x / s) (gammaMeasure a r))) = 1
        rw [integral_map hf.aemeasurable hsq.aestronglyMeasurable]
        simp only [div_pow]
        rw [integral_div, h2]
        have hs2 : s ^ 2 = (m : ℝ)^2 + 2 * m := Real.sq_sqrt (by positivity)
        rw [← hs2, div_self (by positivity)]
  constructor
  · intro m hm
    obtain ⟨hp, hpos, hi, _, _, _⟩ := radial m hm
    letI := hp
    exact ⟨hp, hpos, hi, (hi.sub (integrable_const (1 : ℝ))).abs⟩
  · intro p hp hlim
    have hb (m : ℕ) (hm : 0 < m) :
        (∫ x : ℝ, |x - 1| ∂(radialLaw m)) ≤
          Real.sqrt (2 - 2 * ((m : ℝ) / Real.sqrt ((m : ℝ)^2 + 2 * m))) := by
      obtain ⟨hprob, _, hi, hisq, hone, htwo⟩ := radial m hm
      letI := hprob
      let μ := radialLaw m
      have hc : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
      have hlin : Integrable (fun x : ℝ => 2 * x) μ := hi.const_mul 2
      have he (x : ℝ) : (x - 1)^2 = (x^2 - 2 * x) + 1 := by ring
      have hsqi : Integrable (fun x : ℝ => (x - 1)^2) μ := by
        simp only [he]
        exact (hisq.sub hlin).add hc
      have hec : (∫ _ : ℝ, (1 : ℝ) ∂μ) = 1 := by simp [integral_const]
      have hmoment : (∫ x : ℝ, (x - 1)^2 ∂μ) =
          2 - 2 * ((m : ℝ) / Real.sqrt ((m : ℝ)^2 + 2 * m)) := by
        simp only [he]
        have hsub : Integrable (fun x : ℝ => x ^ 2 - 2 * x) μ := hisq.sub hlin
        have hiq : Integrable (fun x : ℝ => x ^ 2) μ := hisq
        rw [integral_add hsub hc, integral_sub hiq hlin, integral_const_mul,
          show (∫ x : ℝ, x ^ 2 ∂μ) = 1 from htwo, hec]
        rw [show (∫ x : ℝ, x ∂μ) = _ from hone]
        ring
      have habs : Integrable (fun x : ℝ => |x - 1|) μ := (hi.sub hc).abs
      have hcv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
        refine ⟨convex_univ, ?_⟩
        intro x _ y _ a b ha hb hab
        change (a*x+b*y)^2 ≤ a*x^2+b*y^2
        have heq : a*x^2+b*y^2 - (a*x+b*y)^2 = a*b*(x-y)^2 := by
          linear_combination -(a*x^2+b*y^2)*hab
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]
      have habseq (x : ℝ) : |x - 1| ^ 2 = (x - 1) ^ 2 := by
        rw [← abs_pow, abs_of_nonneg (sq_nonneg (x-1))]
      have habssq : Integrable (fun x : ℝ => |x - 1| ^ 2) μ :=
        hsqi.congr (Filter.Eventually.of_forall (fun x => (habseq x).symm))
      have hj := Statlib.StatFoundation.Concentration.MomentType.jensen_inequality_prob
        μ _ habs _ hcv habssq
      have hnon : 0 ≤ ∫ x : ℝ, |x - 1| ∂μ := integral_nonneg (fun x => abs_nonneg _)
      have hnon2 : 0 ≤ ∫ x : ℝ, (x - 1)^2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
      have hjs : (∫ x : ℝ, |x - 1| ∂μ)^2 ≤ ∫ x : ℝ, (x - 1)^2 ∂μ := by
        calc
          _ ≤ ∫ x : ℝ, |x - 1| ^ 2 ∂μ := hj
          _ = _ := integral_congr_ae (Filter.Eventually.of_forall habseq)
      rw [← hmoment]
      exact (Real.le_sqrt hnon hnon2).2 hjs
    refine squeeze_zero (fun k => integral_nonneg (fun x => abs_nonneg _))
      (fun k => hb (p k) (hp k)) ?_
    have hcast : Tendsto (fun k : ℕ => (p k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hlim
    have hinv : Tendsto (fun k : ℕ => (p k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcast
    have hsmall : Tendsto (fun k : ℕ => 2 / (p k : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (2 : ℝ)
    have hadd : Tendsto (fun k : ℕ => 1 + 2 / (p k : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
    have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (1 + 2 / (p k : ℝ))) atTop (𝓝 1) := by
      simpa using (Real.continuous_sqrt.tendsto 1).comp hadd
    have hquot : Tendsto (fun k : ℕ => (p k : ℝ) / Real.sqrt ((p k : ℝ)^2 + 2 * p k))
        atTop (𝓝 1) := by
      have hq := (tendsto_const_nhds (x := (1 : ℝ))).div hsqrt one_ne_zero
      rw [div_one] at hq
      refine hq.congr' (Filter.Eventually.of_forall ?_)
      intro k
      have hk : 0 < (p k : ℝ) := by exact_mod_cast hp k
      have he : (p k : ℝ)^2 + 2 * p k = (p k : ℝ)^2 * (1 + 2 / (p k : ℝ)) := by
        field_simp [hk.ne']
      change 1 / Real.sqrt (1 + 2 / (p k : ℝ)) = (p k : ℝ) / Real.sqrt ((p k : ℝ)^2 + 2 * p k)
      rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hk.le]
      have hpos : 0 < Real.sqrt (1 + 2 / (p k : ℝ)) := by positivity
      field_simp [hk.ne', hpos.ne']
    have hz : Tendsto (fun k : ℕ => 2 - 2 * ((p k : ℝ) / Real.sqrt ((p k : ℝ)^2 + 2 * p k)))
        atTop (𝓝 0) := by
      simpa only [mul_one, sub_self] using (tendsto_const_nhds (x := (2 : ℝ))).sub (hquot.const_mul 2)
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hz
  /- @proof-region region.target-node.session.8e44fccf2217849a end -/

end Statlib.Imported

