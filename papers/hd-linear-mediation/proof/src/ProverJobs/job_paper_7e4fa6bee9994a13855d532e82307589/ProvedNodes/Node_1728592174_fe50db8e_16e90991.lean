import Lean
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Vocabulary
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Base

namespace PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianWishartD2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianWishartD2))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem normalized_gamma_radial_weak_limit_fe50db8e : ∀ (p : ℕ → ℕ) (hp_pos : ∀ k : ℕ, 0 < p k)
    (hp_lim : Tendsto p atTop atTop),
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun k : ℕ => ∫ x : ℝ, f x ∂(GaussianWishartD2.radialLaw (p k)))
        atTop (𝓝 (f 1)) := by
  /- @proof-region region.target-node.session.8e0b38ccfb829e95 begin -/
  intro p hp_pos hp_lim f
  let d : ℕ → ℝ := fun m => Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ))
  have hd (m : ℕ) (hm : 0 < m) : 0 < d m := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    dsimp [d]
    positivity
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hp_lim
  have hinv : Tendsto (fun k => (p k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpR
  have hkernel (q : ℝ) (hq : -1 < q) :
      IntegrableOn (fun x : ℝ => x ^ q * Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q) (b := 1 / 2)
        hq le_rfl (by norm_num))
  have hkernel_int (q : ℝ) (hq : -1 < q) :
      (∫ x : ℝ in Set.Ioi 0, x ^ q * Real.exp (-(1 / 2 : ℝ) * x)) =
        (1 / 2 : ℝ) ^ (-(q + 1)) * Real.Gamma (q + 1) := by
    simpa only [Real.rpow_one, div_one, one_mul, mul_one] using
      (integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := q) (b := 1 / 2)
        (by norm_num) hq (by norm_num))
  have hgamma (a : ℝ) (ha : 0 < a) (j : ℕ) :
      Integrable (fun x : ℝ => x ^ j) (gammaMeasure a (1 / 2)) ∧
      (∫ x : ℝ, x ^ j ∂(gammaMeasure a (1 / 2))) =
        (1 / 2 : ℝ) ^ (-(j : ℝ)) * (Real.Gamma (a + j) / Real.Gamma a) := by
    let r : ℝ := 1 / 2
    have hr : 0 < r := by norm_num [r]
    let c : ℝ := r ^ a / Real.Gamma a
    let q : ℝ := a - 1 + (j : ℝ)
    have hq : -1 < q := by
      have hj : 0 ≤ (j : ℝ) := by positivity
      dsimp [q]
      linarith
    have hmeas : Measurable (gammaPDF a r) :=
      (measurable_gammaPDFReal a r).ennreal_ofReal
    have hfin : ∀ᵐ x : ℝ ∂volume, gammaPDF a r x < ⊤ :=
      Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using (NoAtoms.measure_singleton (μ := (volume : Measure ℝ)) 0)
    have hfun : (fun x : ℝ => (gammaPDF a r x).toReal • x ^ j) =ᵐ[volume]
        (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => c * (x ^ q * Real.exp (-r * x))) := by
      filter_upwards [hne] with x hx0
      rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)]
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx)]
        simp only [gammaPDFReal, if_pos hx.le, smul_eq_mul, q, Real.rpow_add hx, Real.rpow_natCast, c]
        ring
      · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx)]
        have hx' : ¬ 0 ≤ x := fun hh => hx (lt_of_le_of_ne hh (Ne.symm hx0))
        simp [gammaPDFReal, hx']
    change Integrable (fun x : ℝ => x ^ j) (volume.withDensity (gammaPDF a r)) ∧ _
    constructor
    · rw [integrable_withDensity_iff_integrable_smul' hmeas hfin]
      apply Integrable.congr _ hfun.symm
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact (hkernel q hq).const_mul c
    · change (∫ x : ℝ, x ^ j ∂volume.withDensity (gammaPDF a r)) = _
      rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin, integral_congr_ae hfun,
        integral_indicator measurableSet_Ioi, integral_const_mul, hkernel_int q hq]
      have hqa : q + 1 = a + (j : ℝ) := by dsimp [q]; ring
      rw [hqa]
      change c * (r ^ (-(a + (j : ℝ))) * Real.Gamma (a + j)) = _
      rw [neg_add, Real.rpow_add hr, Real.rpow_neg hr.le a]
      have hra : r ^ a ≠ 0 := by positivity
      dsimp [c]
      change r ^ a / Real.Gamma a * ((r ^ a)⁻¹ * r ^ (-(j : ℝ)) * Real.Gamma (a + j)) =
        r ^ (-(j : ℝ)) * (Real.Gamma (a + j) / Real.Gamma a)
      field_simp
  have hscale (m : ℕ) : Measurable (fun x : ℝ => x / d m) := by fun_prop
  have hprob (m : ℕ) (hm : 0 < m) : IsProbabilityMeasure (radialLaw m) := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    haveI := isProbabilityMeasure_gammaMeasure (a := (m : ℝ) / 2) (r := 1 / 2)
      (by positivity) (by norm_num)
    exact Measure.isProbabilityMeasure_map (hscale m).aemeasurable
  have hmoment (m : ℕ) (hm : 0 < m) (j : ℕ) :
      Integrable (fun x : ℝ => x ^ j) (radialLaw m) ∧
      (∫ x : ℝ, x ^ j ∂radialLaw m) =
        ((d m) ^ j)⁻¹ * ((1 / 2 : ℝ) ^ (-(j : ℝ)) *
          (Real.Gamma ((m : ℝ) / 2 + j) / Real.Gamma ((m : ℝ) / 2))) := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hg := hgamma ((m : ℝ) / 2) (by positivity) j
    have hmeas : Measurable (fun x : ℝ => x ^ j) := by fun_prop
    have heq (x : ℝ) : (x / d m) ^ j = ((d m) ^ j)⁻¹ * x ^ j := by
      rw [div_pow, div_eq_mul_inv, mul_comm]
    unfold radialLaw
    change Integrable (fun x : ℝ => x ^ j) (Measure.map (fun x : ℝ => x / d m) _) ∧ _
    constructor
    · rw [integrable_map_measure hmeas.aestronglyMeasurable (hscale m).aemeasurable]
      change Integrable (fun x : ℝ => (x / d m) ^ j) _
      simpa only [heq] using hg.1.const_mul (((d m) ^ j)⁻¹)
    · change (∫ x : ℝ, x ^ j ∂Measure.map (fun x : ℝ => x / d m) _) = _
      rw [integral_map (hscale m).aemeasurable hmeas.aestronglyMeasurable]
      simp only [heq, integral_const_mul, hg.2]
  have hfirst (m : ℕ) (hm : 0 < m) :
      (∫ x : ℝ, x ∂radialLaw m) = (m : ℝ) / d m := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have ha : 0 < (m : ℝ) / 2 := by positivity
    have hg : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    calc
      _ = (d m)⁻¹ * ((1 / 2 : ℝ) ^ (-(1 : ℝ)) *
          (Real.Gamma ((m : ℝ) / 2 + 1) / Real.Gamma ((m : ℝ) / 2))) := by
        simpa only [pow_one, Nat.cast_one] using (hmoment m hm 1).2
      _ = _ := by
        rw [Real.Gamma_add_one ha.ne', Real.rpow_neg (by norm_num), Real.rpow_one]
        field_simp [(hd m hm).ne', hg] <;> ring
  have hsecond (m : ℕ) (hm : 0 < m) : (∫ x : ℝ, x ^ 2 ∂radialLaw m) = 1 := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have ha : 0 < (m : ℝ) / 2 := by positivity
    have hg : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hd2 : d m ^ 2 = (m : ℝ) ^ 2 + 2 * (m : ℝ) := by
      dsimp [d]
      exact Real.sq_sqrt (by positivity)
    calc
      _ = ((d m) ^ 2)⁻¹ * ((1 / 2 : ℝ) ^ (-(2 : ℝ)) *
          (Real.Gamma ((m : ℝ) / 2 + 2) / Real.Gamma ((m : ℝ) / 2))) := by
        simpa only [Nat.cast_ofNat] using (hmoment m hm 2).2
      _ = 1 := by
        rw [show (m : ℝ) / 2 + 2 = ((m : ℝ) / 2 + 1) + 1 by ring,
          Real.Gamma_add_one (show (m : ℝ) / 2 + 1 ≠ 0 by positivity), Real.Gamma_add_one ha.ne',
          Real.rpow_neg (by norm_num), Real.rpow_two, hd2]
        have hz : (m : ℝ) ^ 2 + 2 * (m : ℝ) ≠ 0 := by positivity
        field_simp [hz, hg] <;> ring
  have hratio (m : ℕ) (hm : 0 < m) :
      (m : ℝ) / d m = 1 / Real.sqrt (1 + 2 * (m : ℝ)⁻¹) := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have heq : (m : ℝ) ^ 2 + 2 * (m : ℝ) =
        (m : ℝ) ^ 2 * (1 + 2 * (m : ℝ)⁻¹) := by
      field_simp [hm'.ne'] <;> ring
    dsimp [d]
    rw [heq, Real.sqrt_mul (sq_nonneg (m : ℝ)), Real.sqrt_sq_eq_abs, abs_of_pos hm']
    have hs : 0 < Real.sqrt (1 + 2 * (m : ℝ)⁻¹) := by positivity
    field_simp [hm'.ne', hs.ne']
  have hratio_lim : Tendsto (fun k => (p k : ℝ) / d (p k)) atTop (𝓝 1) := by
    have ht : Tendsto (fun k => 1 + 2 * (p k : ℝ)⁻¹) atTop (𝓝 (1 + 2 * (0 : ℝ))) :=
      tendsto_const_nhds.add (hinv.const_mul 2)
    have ht' : Tendsto (fun k => Real.sqrt (1 + 2 * (p k : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using ht.sqrt
    have hv := (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).div ht' one_ne_zero
    have he : (fun k => (p k : ℝ) / d (p k)) =
        (fun k => 1 / Real.sqrt (1 + 2 * (p k : ℝ)⁻¹)) := by
      funext k
      exact hratio _ (hp_pos k)
    rw [he]
    simpa only [one_div_one] using hv
  have hcenter (m : ℕ) (hm : 0 < m) :
      Integrable (fun x : ℝ => (x - 1) ^ 2) (radialLaw m) ∧
      (∫ x : ℝ, (x - 1) ^ 2 ∂radialLaw m) = 2 * (1 - (m : ℝ) / d m) := by
    letI := hprob m hm
    have h1 : Integrable (fun x : ℝ => x) (radialLaw m) := by
      simpa only [pow_one] using (hmoment m hm 1).1
    have h2 := (hmoment m hm 2).1
    have hlin := h1.const_mul 2
    have hp : (fun x : ℝ => (x - 1) ^ 2) = fun x : ℝ => x ^ 2 - 2 * x + 1 := by
      funext x
      ring
    rw [hp]
    constructor
    · exact (h2.sub hlin).add (integrable_const 1)
    · have ha := integral_add (h2.sub hlin) (integrable_const (μ := radialLaw m) (1 : ℝ))
      have hs := integral_sub h2 hlin
      dsimp only [Pi.sub_apply] at ha hs
      rw [ha, hs, integral_const_mul, hfirst m hm, hsecond m hm,
        integral_const, measureReal_univ_eq_one]
      simp only [one_smul]
      ring
  have hcenter_lim : Tendsto (fun k => ∫ x : ℝ, (x - 1) ^ 2 ∂radialLaw (p k)) atTop (𝓝 0) := by
    simp only [(hcenter _ (hp_pos _)).2]
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hratio_lim
    simpa only [sub_self, mul_zero] using ht.const_mul 2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := (Metric.continuousAt_iff.mp f.continuous.continuousAt)
    (ε / 2) (by positivity)
  let C : ℝ := (2 * ‖f‖) / δ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (x : ℝ) : ‖f x - f 1‖ ≤ ε / 2 + C * (x - 1) ^ 2 := by
    by_cases hx : dist x 1 < δ
    · have hh := hδf hx
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hh
      linarith [mul_nonneg hC (sq_nonneg (x - 1))]
    · have hx' : δ ≤ |x - 1| := by simpa only [Real.dist_eq] using le_of_not_gt hx
      have hs : δ ^ 2 ≤ (x - 1) ^ 2 := by
        have h := mul_le_mul hx' hx' hδ.le (abs_nonneg (x - 1))
        rw [← pow_two, ← pow_two, sq_abs] at h
        exact h
      have hc : C * δ ^ 2 = 2 * ‖f‖ := by
        dsimp [C]
        field_simp [hδ.ne']
      have hh := mul_le_mul_of_nonneg_left hs hC
      rw [hc] at hh
      have ht := norm_sub_le (f x) (f 1)
      linarith [f.norm_coe_le_norm x, f.norm_coe_le_norm 1]
  have hlim : Tendsto (fun k => C * ∫ x : ℝ, (x - 1) ^ 2 ∂radialLaw (p k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hcenter_lim.const_mul C
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 2) (by positivity)] with k hk
  let μ := radialLaw (p k)
  letI : IsProbabilityMeasure μ := hprob _ (hp_pos k)
  have hf : Integrable (fun x : ℝ => f x) μ := f.integrable μ
  have hc : Integrable (fun _ : ℝ => f 1) μ := integrable_const _
  have hg : Integrable (fun x : ℝ => ‖f x - f 1‖) μ := (hf.sub hc).norm
  have hs : Integrable (fun x : ℝ => C * (x - 1) ^ 2) μ :=
    (hcenter _ (hp_pos k)).1.const_mul C
  have ht : Integrable (fun x : ℝ => ε / 2 + C * (x - 1) ^ 2) μ :=
    (integrable_const (ε / 2)).add hs
  have hmono := integral_mono hg ht hbound
  have hsplit := integral_add (integrable_const (μ := μ) (ε / 2)) hs
  rw [integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul] at hsplit
  rw [hsplit] at hmono
  have hnorm := norm_integral_le_integral_norm (μ := μ) (fun x : ℝ => f x - f 1)
  have hsub := integral_sub hf hc
  rw [integral_const, measureReal_univ_eq_one, one_smul] at hsub
  rw [hsub] at hnorm
  rw [Real.dist_eq, sub_zero] at hk
  change dist (∫ x : ℝ, f x ∂μ) (f 1) < ε
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  have hk' : C * (∫ x : ℝ, (x - 1) ^ 2 ∂μ) < ε / 2 := lt_of_le_of_lt (le_abs_self _) hk
  linarith
  /- @proof-region region.target-node.session.8e0b38ccfb829e95 end -/

end

end Statlib.Imported

