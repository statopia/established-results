import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base

namespace PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5

open scoped NNReal
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported
open Filter Topology

open scoped NNReal
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem lasso_gaussian_risk_calculus_a9811351 : let b : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
    let R : ℝ → ℝ := fun t => 2 * lassoH t
    Continuous lassoPhi ∧
    StrictMono lassoPhi ∧
    lassoPhi 0 = 1 / 2 ∧
    (∀ x : ℝ, 0 ≤ lassoPhi x ∧ lassoPhi x ≤ 1) ∧
    0 < lassoPhiDensity 0 ∧
    Tendsto b atTop (𝓝 0) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ R t) ∧
    StrictAntiOn R (Set.Ici (0 : ℝ)) ∧
    R 0 = 1 ∧
    Tendsto R atTop (𝓝 0) ∧
    (∀ t : ℝ, HasDerivAt R (2 * t * b t - 4 * lassoPhiDensity t) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => 2 * s * b s - 4 * lassoPhiDensity s)
      (2 * b t) t) := by
  /- @proof-region region.target-node.session.6e065534fb8ac2c9 begin -/
  dsimp only
  have hpos (x : ℝ) : 0 < lassoPhiDensity x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hint : Integrable lassoPhiDensity volume := integrable_gaussianPDFReal 0 1
  have hnorm : ∫ x, lassoPhiDensity x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hbounds (x : ℝ) : 0 ≤ lassoPhi x ∧ lassoPhi x ≤ 1 :=
    ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have hbot : Tendsto lassoPhi atBot (𝓝 0) := tendsto_cdf_atBot _
  have hb0 : Tendsto (fun t : ℝ => 2 * lassoPhi (-t)) atTop (𝓝 0) := by
    simpa using (hbot.comp tendsto_neg_atTop_atBot).const_mul (2 : ℝ)
  have hform (x : ℝ) : lassoPhiDensity x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    simp [lassoPhiDensity, gaussianPDFReal_def]
  have heven (x : ℝ) : lassoPhiDensity (-x) = lassoPhiDensity x := by
    rw [hform, hform]
    congr 2
    ring
  have hform' : lassoPhiDensity = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext hform
  have hcφ : Continuous lassoPhiDensity := by
    rw [hform']
    fun_prop
  have hφ' (x : ℝ) : HasDerivAt lassoPhiDensity (-x * lassoPhiDensity x) x := by
    have he : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      convert (((hasDerivAt_id x).pow 2).neg.div_const 2) using 1
      simp [id]
      ring
    rw [hform x, hform']
    convert he.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1 <;> ring
  have hIic (t : ℝ) : lassoPhi t = ∫ x in Set.Iic t, lassoPhiDensity x := by
    unfold lassoPhi
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
    exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ => (hpos x).le)
  have hIoi (t : ℝ) : lassoPhi (-t) = ∫ x in Set.Ioi t, lassoPhiDensity x := by
    rw [hIic, ← integral_comp_neg_Ioi]
    simp only [heven]
  have hhalf : lassoPhi 0 = 1 / 2 := by
    have h := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn hint.integrableOn
    rw [← hIic, ← hIoi, neg_zero, hnorm] at h
    linarith
  have hΦ' (t : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity t) t := by
    have heq : lassoPhi = fun u => (∫ x in (0 : ℝ)..u, lassoPhiDensity x) + lassoPhi 0 := by
      funext u
      rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn,
        ← hIic u, ← hIic 0, sub_add_cancel]
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
      hcφ.stronglyMeasurable.stronglyMeasurableAtFilter hcφ.continuousAt).add_const _
  have hΦc : Continuous lassoPhi := continuous_iff_continuousAt.mpr fun t => (hΦ' t).continuousAt
  have hΦm : StrictMono lassoPhi := strictMono_of_deriv_pos fun t => by
    rw [(hΦ' t).deriv]
    exact hpos t
  let b : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
  let R : ℝ → ℝ := fun t => 2 * lassoH t
  have hb' (t : ℝ) : HasDerivAt b (-2 * lassoPhiDensity t) t := by
    have h := ((hΦ' (-t)).comp t (hasDerivAt_id t).neg).const_mul (2 : ℝ)
    simpa [b, Function.comp_def, id, heven, mul_neg, mul_comm] using h
  have hR' (t : ℝ) : HasDerivAt R (2 * t * b t - 4 * lassoPhiDensity t) t := by
    have h := (((hasDerivAt_id t).pow 2).const_add (1 : ℝ)).mul (hb' t) |>.sub
      (((hasDerivAt_id t).const_mul (2 : ℝ)).mul (hφ' t))
    convert h using 1
    · funext u
      change 2 * lassoH u = (1 + u ^ 2) * b u - (2 * u) * lassoPhiDensity u
      simp only [lassoH, b]
      ring
    · simp [id]
      ring
  have hR'' (t : ℝ) : HasDerivAt (fun s : ℝ => 2 * s * b s - 4 * lassoPhiDensity s) (2 * b t) t := by
    have h := (((hasDerivAt_id t).const_mul (2 : ℝ)).mul (hb' t)).sub
      ((hφ' t).const_mul (4 : ℝ))
    convert h using 1 <;> simp [id] <;> ring
  have hR0 : R 0 = 1 := by norm_num [R, lassoH, hhalf]
  have hsqTop : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop := by
    have hi : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
    simpa only [pow_two] using (hi.atTop_mul_atTop₀ hi).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hd0 : Tendsto lassoPhiDensity atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsqTop).const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
    rw [hform']
    simpa [Function.comp_def, neg_div] using h
  have htail0 : Tendsto (fun t : ℝ => lassoPhi (-t)) atTop (𝓝 0) :=
    hbot.comp tendsto_neg_atTop_atBot
  have hMills (t : ℝ) : t * lassoPhi (-t) < lassoPhiDensity t := by
    let g : ℝ → ℝ := fun x => lassoPhiDensity x - t * lassoPhi (-x)
    have hg' (x : ℝ) : HasDerivAt g ((t - x) * lassoPhiDensity x) x := by
      have h := (hφ' x).sub ((((hΦ' (-x)).comp x (hasDerivAt_id x).neg)).const_mul t)
      convert h using 1 <;> simp [heven] <;> ring
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg' x).continuousAt
    have hgm : StrictAntiOn g (Set.Ici t) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici t) hgc.continuousOn
      intro x hx
      rw [interior_Ici] at hx
      rw [(hg' x).deriv]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (hpos x)
    have hg0 : Tendsto g atTop (𝓝 0) := by
      simpa [g] using hd0.sub (htail0.const_mul t)
    have hge : 0 ≤ g (t + 1) := by
      apply le_of_tendsto hg0
      filter_upwards [eventually_ge_atTop (t + 1)] with x hx
      have ht : t ≤ t + 1 := by linarith
      exact hgm.antitoneOn ht (ht.trans hx) hx
    have hgt := hgm (show t ∈ Set.Ici t from by change t ≤ t; exact le_rfl)
      (show t + 1 ∈ Set.Ici t from by change t ≤ t + 1; linarith)
      (show t < t + 1 from by linarith)
    exact sub_pos.mp (hge.trans_lt hgt)
  have hRm : StrictAntiOn R (Set.Ici (0 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hR' t).continuousAt).continuousOn
    · intro x _
      rw [(hR' x).deriv]
      dsimp only [b]
      linarith [hMills x]
  have hxd0 : Tendsto (fun t : ℝ => t * lassoPhiDensity t) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ => (t ^ 2 / 2) * lassoPhiDensity t) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsqTop).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹)
      simp only [Function.comp_def, pow_one, mul_zero] at h
      apply h.congr
      intro t
      rw [hform]
      rw [neg_div]
      ring
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg ht (hpos t).le
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      apply mul_le_mul_of_nonneg_right _ (hpos t).le
      nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr ht)]
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have hlow : Tendsto (fun t : ℝ => (-2) * (t * lassoPhiDensity t)) atTop (𝓝 0) := by
      simpa using hxd0.const_mul (-2 : ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hb0
    · filter_upwards with t
      dsimp [R, lassoH]
      nlinarith [mul_nonneg (show 0 ≤ 1 + t ^ 2 by positivity) (hbounds (-t)).1]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hm := mul_le_mul_of_nonneg_left (hMills t).le ht
      dsimp [R, lassoH]
      nlinarith
  have hRpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ R t := by
    apply le_of_tendsto hRlim
    filter_upwards [eventually_ge_atTop t] with x hx
    exact hRm.antitoneOn ht (ht.trans hx) hx
  exact ⟨hΦc, hΦm, hhalf, hbounds, hpos 0, hb0, hRpos, hRm, hR0, hRlim, hR', hR''⟩
  /- @proof-region region.target-node.session.6e065534fb8ac2c9 end -/

end

end Statlib.Imported

