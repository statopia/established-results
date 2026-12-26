import Lean
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Vocabulary
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Base

namespace PaperProofTasks.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Statlib.Imported
open ProbabilityTheory
open scoped NNReal
open MeasureTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem gaussian_tail_moment_calculus_b0c277c5 : let P : ℝ → ℝ := fun t => lassoPhi (-t)
    let H : ℝ → ℝ := fun t => (1 + t ^ 2) * P t - t * lassoPhiDensity t
    P 0 = (1 : ℝ) / 2 ∧
    H 0 = (1 : ℝ) / 2 ∧
    Filter.Tendsto P Filter.atTop (nhds (0 : ℝ)) ∧
    Filter.Tendsto H Filter.atTop (nhds (0 : ℝ)) ∧
    (∀ t : ℝ, 0 ≤ t →
      P t = (∫ x in Set.Ioi t, lassoPhiDensity x ∂volume) ∧
      0 < P t ∧
      H t = (∫ x in Set.Ioi t, (x - t) ^ 2 * lassoPhiDensity x ∂volume) ∧
      0 < H t ∧
      0 < lassoPhiDensity t ∧
      HasDerivAt lassoPhiDensity (-t * lassoPhiDensity t) t ∧
      HasDerivAt P (-lassoPhiDensity t) t ∧
      HasDerivAt H (2 * (t * P t - lassoPhiDensity t)) t ∧
      HasDerivAt (deriv H) (2 * P t) t) := by
  /- @proof-region region.target-node.session.91090270d568ba1c begin -/
  intro P H
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hφ (x : ℝ) : lassoPhiDensity x = C * Real.exp (-x ^ 2 / 2) := by
    simp [lassoPhiDensity, gaussianPDFReal_def, C]
  have hpos (x : ℝ) : 0 < lassoPhiDensity x :=
    gaussianPDFReal_pos 0 1 x (by norm_num)
  have heven (x : ℝ) : lassoPhiDensity (-x) = lassoPhiDensity x := by
    rw [hφ, hφ]
    congr 2
    ring
  have hdφ (x : ℝ) : HasDerivAt lassoPhiDensity (-x * lassoPhiDensity x) x := by
    have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul C
    rw [hφ]
    convert h using 1
    · funext y
      exact hφ y
    · change -x * (C * Real.exp (-x ^ 2 / 2)) =
        C * (Real.exp (-x ^ 2 / 2) * (-(↑(2 : ℕ) * x ^ (2 - 1) * 1) / 2))
      ring
  have hiφ : Integrable lassoPhiDensity := integrable_gaussianPDFReal 0 1
  have hCDF (u : ℝ) : lassoPhi u = ∫ x in Set.Iic u, lassoPhiDensity x := by
    unfold lassoPhi
    rw [cdf_eq_real, Measure.real_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun x => (hpos x).le)
  have hP (t : ℝ) : P t = ∫ x in Set.Ioi t, lassoPhiDensity x := by
    calc
      P t = ∫ x in Set.Iic (-t), lassoPhiDensity x := hCDF (-t)
      _ = ∫ x in Set.Ioi t, lassoPhiDensity x := by
        simpa only [heven] using integral_comp_neg_Ioi t lassoPhiDensity |>.symm
  have hP0 : P 0 = 1 / 2 := by
    have he : (∫ x in Set.Iic (0 : ℝ), lassoPhiDensity x) = P 0 := by
      simpa only [P, neg_zero] using (hCDF (- (0 : ℝ))).symm
    have ht : (∫ x : ℝ, lassoPhiDensity x) = 1 :=
      integral_gaussianPDFReal_eq_one 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
    have ha := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hiφ.integrableOn hiφ.integrableOn
    rw [he, ← hP, ht] at ha
    linarith
  have hdCDF (u : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity u) u := by
    have he : lassoPhi = fun y => (∫ x in (0 : ℝ)..y, lassoPhiDensity x) + lassoPhi 0 := by
      funext y
      rw [← intervalIntegral.integral_Iic_sub_Iic hiφ.integrableOn hiφ.integrableOn, ← hCDF, ← hCDF]
      ring
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right hiφ.intervalIntegrable
      hiφ.aestronglyMeasurable.stronglyMeasurableAtFilter (hdφ u).continuousAt).add_const _
  have hdP (t : ℝ) : HasDerivAt P (-lassoPhiDensity t) t := by
    simpa only [mul_neg, mul_one, heven] using (hdCDF (-t)).comp t (hasDerivAt_neg t)
  have hdH (t : ℝ) : HasDerivAt H (2 * (t * P t - lassoPhiDensity t)) t := by
    have h := (((((hasDerivAt_id t).pow 2).const_add 1).mul (hdP t))).sub
      ((hasDerivAt_id t).mul (hdφ t))
    convert h using 1
    change 2 * (t * P t - lassoPhiDensity t) =
      (↑(2 : ℕ) * t ^ (2 - 1) * 1 * P t + (1 + t ^ 2) * -lassoPhiDensity t) -
        (1 * lassoPhiDensity t + t * (-t * lassoPhiDensity t))
    ring
  have hd2H (t : ℝ) : HasDerivAt (deriv H) (2 * P t) t := by
    have he : deriv H = fun x => 2 * (x * P x - lassoPhiDensity x) := by
      funext x
      exact (hdH x).deriv
    rw [he]
    convert (((hasDerivAt_id t).mul (hdP t)).sub (hdφ t)).const_mul 2 using 1 <;>
      simp only [id_eq] <;> ring
  have hpow (n : ℕ) : Integrable (fun x : ℝ => x ^ n * lassoPhiDensity x) := by
    have hn : (0 : ℝ) ≤ n := by positivity
    have hi := (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := (n : ℝ)) (by linarith)).const_mul C
    convert hi using 1
    funext x
    rw [hφ, Real.rpow_natCast]
    have he : -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 := by ring
    rw [he]
    ring
  have hi1 : Integrable (fun x : ℝ => x * lassoPhiDensity x) := by
    simpa using hpow 1
  have hi2 := hpow 2
  have hweighted (n : ℕ) : Filter.Tendsto (fun x : ℝ => x ^ n * lassoPhiDensity x)
      Filter.atTop (nhds 0) := by
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hu : Filter.Tendsto (fun x : ℝ => C * (x ^ n * Real.exp (-x)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (pow_nonneg hx _) (hpos x).le
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hx0 : 0 ≤ x := by linarith
      have he : -x ^ 2 / 2 ≤ -x := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
      rw [hφ, ← mul_assoc, mul_comm (x ^ n) C, mul_assoc]
      gcongr
  have hφlim : Filter.Tendsto lassoPhiDensity Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hweighted 0
  have hxφlim : Filter.Tendsto (fun x : ℝ => x * lassoPhiDensity x) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using hweighted 1
  have hM1 (t : ℝ) : (∫ x in Set.Ioi t, x * lassoPhiDensity x) = lassoPhiDensity t := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
      (f' := fun x => -(x * lassoPhiDensity x))
      (fun x _ => by simpa only [neg_mul] using hdφ x) hi1.neg.integrableOn hφlim
    rw [integral_neg] at h
    linarith
  have hM2 (t : ℝ) : (∫ x in Set.Ioi t, x ^ 2 * lassoPhiDensity x) =
      P t + t * lassoPhiDensity t := by
    have hd (x : ℝ) : HasDerivAt (fun y => y * lassoPhiDensity y)
        (lassoPhiDensity x - x ^ 2 * lassoPhiDensity x) x := by
      convert (hasDerivAt_id x).mul (hdφ x) using 1 <;> simp only [id_eq] <;> ring
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
      (fun x _ => hd x) (hiφ.sub hi2).integrableOn hxφlim
    rw [integral_sub hiφ.integrableOn hi2.integrableOn, ← hP] at h
    linarith
  have hshift (t : ℝ) : (fun x => (x - t) ^ 2 * lassoPhiDensity x) =
      fun x => (x ^ 2 * lassoPhiDensity x - (2 * t) * (x * lassoPhiDensity x)) +
        t ^ 2 * lassoPhiDensity x := by
    funext x
    ring
  have hishift (t : ℝ) : Integrable (fun x => (x - t) ^ 2 * lassoPhiDensity x) := by
    rw [hshift]
    exact (hi2.sub (hi1.const_mul (2 * t))).add (hiφ.const_mul (t ^ 2))
  have hH (t : ℝ) : H t = ∫ x in Set.Ioi t, (x - t) ^ 2 * lassoPhiDensity x := by
    have hs : IntegrableOn (fun x => x ^ 2 * lassoPhiDensity x -
        (2 * t) * (x * lassoPhiDensity x)) (Set.Ioi t) :=
      (hi2.sub (hi1.const_mul (2 * t))).integrableOn
    rw [hshift, integral_add hs (hiφ.const_mul (t ^ 2)).integrableOn,
      integral_sub hi2.integrableOn (hi1.const_mul (2 * t)).integrableOn,
      integral_const_mul, integral_const_mul, ← hP, hM1, hM2]
    dsimp only [H]
    ring
  have hH0 : H 0 = 1 / 2 := by
    simpa [H] using hP0
  have tail_pos (f : ℝ → ℝ) (t : ℝ) (hi : Integrable f)
      (hp : ∀ x ∈ Set.Ioi t, 0 < f x) : 0 < ∫ x in Set.Ioi t, f x := by
    have hn : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi t))] f := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := t))] with x hx
      exact (hp x hx).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi.integrableOn).2
    have he : Function.support f ∩ Set.Ioi t = Set.Ioi t := by
      ext x
      change (f x ≠ 0 ∧ x ∈ Set.Ioi t) ↔ x ∈ Set.Ioi t
      exact ⟨And.right, fun hx => ⟨(hp x hx).ne', hx⟩⟩
    rw [he, Real.volume_Ioi]
    simp
  have hPpos (t : ℝ) : 0 < P t := by
    rw [hP]
    exact tail_pos _ t hiφ fun x _ => hpos x
  have hHpos (t : ℝ) : 0 < H t := by
    rw [hH]
    refine tail_pos _ t (hishift t) fun x hx => ?_
    exact mul_pos (pow_pos (sub_pos.mpr (Set.mem_Ioi.mp hx)) _) (hpos x)
  have tail_lim (f : ℝ → ℝ) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
      Filter.Tendsto (fun t : ℝ => ∫ x in Set.Ioi t, f x) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun t : ℝ => ∫ x : ℝ, (Set.Ioi t).indicator f x)
        Filter.atTop (nhds (∫ x : ℝ, (0 : ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence f
      · exact Filter.Eventually.of_forall fun t => hi.aestronglyMeasurable.indicator measurableSet_Ioi
      · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ Set.Ioi t <;>
          simp [Set.indicator, hx, Real.norm_eq_abs, abs_of_nonneg, hn x]
      · exact hi
      · refine Filter.Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop x] with t ht
        have hx : x ∉ Set.Ioi t := fun hx => (not_lt_of_ge ht) (Set.mem_Ioi.mp hx)
        simp [Set.indicator, hx]
    simpa only [integral_indicator measurableSet_Ioi, integral_zero] using h
  have hPlim : Filter.Tendsto P Filter.atTop (nhds 0) := by
    have he : P = fun t => ∫ x in Set.Ioi t, lassoPhiDensity x := funext hP
    rw [he]
    exact tail_lim _ hiφ fun x => (hpos x).le
  have hHlim : Filter.Tendsto H Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tail_lim _ hi2 fun x => mul_nonneg (sq_nonneg x) (hpos x).le)
      (Filter.Eventually.of_forall fun t => (hHpos t).le) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hH]
    refine integral_mono_ae (hishift t).integrableOn hi2.integrableOn ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := t))] with x hx
    have htx : t < x := Set.mem_Ioi.mp hx
    have hsq : (x - t) ^ 2 ≤ x ^ 2 := by nlinarith [mul_nonneg ht (show 0 ≤ 2 * x - t by linarith)]
    exact mul_le_mul_of_nonneg_right hsq (hpos x).le
  exact ⟨hP0, hH0, hPlim, hHlim, fun t _ =>
    ⟨hP t, hPpos t, hH t, hHpos t, hpos t, hdφ t, hdP t, hdH t, hd2H t⟩⟩
  /- @proof-region region.target-node.session.91090270d568ba1c end -/

end

end Statlib.Imported

