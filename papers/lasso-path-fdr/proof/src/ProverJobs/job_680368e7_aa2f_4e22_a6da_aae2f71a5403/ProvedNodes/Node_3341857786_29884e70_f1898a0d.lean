import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem lasso_gaussian_tail_calculus_29884e70 : let P : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
    let f : ℝ → ℝ := lassoPhiDensity
    P 0 = 1 ∧
      (∀ t : ℝ, 0 < f t ∧ 0 < P t ∧
        HasDerivAt P (-2 * f t) t ∧ HasDerivAt f (-t * f t) t) ∧
      (∀ t : ℝ, 0 < t → t * P t < 2 * f t) ∧
      Tendsto (fun t : ℝ => t ^ 2 * P t) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun t : ℝ => t * f t) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.e0679eaa486fced8 begin -/
  dsimp only
  let K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hf : ∀ x : ℝ, lassoPhiDensity x = K * Real.exp (-(x ^ 2) / 2) := by
    intro x
    simp [lassoPhiDensity, gaussianPDFReal_def, K]
  have hfpos (x : ℝ) : 0 < lassoPhiDensity x :=
    gaussianPDFReal_pos 0 1 x one_ne_zero
  have hfeven (x : ℝ) : lassoPhiDensity (-x) = lassoPhiDensity x := by
    rw [hf, hf]
    congr 2
    ring
  have hfcont : Continuous lassoPhiDensity := by
    have heq : lassoPhiDensity = fun x : ℝ => K * Real.exp (-(x ^ 2) / 2) :=
      funext hf
    rw [heq]
    fun_prop
  have hfint : Integrable lassoPhiDensity volume := integrable_gaussianPDFReal 0 1
  have hPhi (x : ℝ) : lassoPhi x = ∫ u in Set.Iic x, lassoPhiDensity u := by
    rw [lassoPhi, cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero]
    apply ENNReal.toReal_ofReal
    exact integral_nonneg (fun u => (hfpos u).le)
  have htail (x : ℝ) : lassoPhi (-x) = ∫ u in Set.Ioi x, lassoPhiDensity u := by
    rw [hPhi, ← integral_comp_neg_Ioi]
    simp only [hfeven]
  have hzero : 2 * lassoPhi (-0) = 1 := by
    have h := integral_add_compl (f := lassoPhiDensity) (s := Set.Iic (0 : ℝ))
      measurableSet_Iic hfint
    rw [Set.compl_Iic, ← htail, ← hPhi] at h
    have hone : ∫ u, lassoPhiDensity u = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [hone] at h
    simpa only [neg_zero, two_mul] using h
  have hfderiv (x : ℝ) : HasDerivAt lassoPhiDensity (-x * lassoPhiDensity x) x := by
    have h := ((((hasDerivAt_id x).pow 2).neg.div_const (2 : ℝ)).exp.const_mul K)
    convert h using 1
    · exact funext hf
    · rw [hf]
      simp [id]
      ring
  have hPhideriv (x : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity x) x := by
    have h := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
      (hfint.intervalIntegrable) hfcont.stronglyMeasurable.stronglyMeasurableAtFilter
      hfcont.continuousAt
    convert h.const_add (lassoPhi 0) using 1
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hfint.integrableOn hfint.integrableOn,
      ← hPhi, ← hPhi]
    ring
  have hiopos (x : ℝ) : 0 < lassoPhi (-x) := by
    rw [htail, setIntegral_pos_iff_support_of_nonneg_ae]
    · have hs : Function.support lassoPhiDensity = Set.univ := by
        ext u
        simp [Function.mem_support, (hfpos u).ne']
      simp [hs, Real.volume_Ioi]
    · exact Filter.Eventually.of_forall (fun u => (hfpos u).le)
    · exact hfint.integrableOn
  have hPderiv (x : ℝ) :
      HasDerivAt (fun t => 2 * lassoPhi (-t)) (-2 * lassoPhiDensity x) x := by
    have h := ((hPhideriv (-x)).comp x (hasDerivAt_id x).neg).const_mul 2
    convert h using 1
    simp [hfeven]
  have harg : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max 2 b)] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxb : b ≤ x := (le_max_right _ _).trans hx
    have hh := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 2 by linarith)
    nlinarith
  have hflim : Tendsto lassoPhiDensity atTop (𝓝 (0 : ℝ)) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul K
    simp only [Function.comp_def, mul_zero] at h
    convert h using 1
    funext x
    rw [hf]
    congr 2
    ring
  have hxfint : Integrable (fun x : ℝ => x * lassoPhiDensity x) volume := by
    refine ((integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul K).congr ?_
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [hf]
      have h : -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) / 2 := by ring
      rw [h]
      ring
  have hxflim : Tendsto (fun x : ℝ => x * lassoPhiDensity x) atTop (𝓝 (0 : ℝ)) := by
    have hupper : Tendsto (fun x : ℝ => x ^ 2 / 2 * lassoPhiDensity x) atTop (𝓝 (0 : ℝ)) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp harg).const_mul K
      simp only [Function.comp_def, pow_one, mul_zero] at h
      convert h using 1
      funext x
      rw [hf]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg hx (hfpos x).le
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      apply mul_le_mul_of_nonneg_right _ (hfpos x).le
      have hh := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 2 by linarith)
      nlinarith
  have hmoment (t : ℝ) : ∫ x in Set.Ioi t, x * lassoPhiDensity x = lassoPhiDensity t := by
    have hFTC (b : ℝ) : ∫ x in t..b, x * lassoPhiDensity x =
        lassoPhiDensity t - lassoPhiDensity b := by
      have hd (x : ℝ) : HasDerivAt (fun y => -lassoPhiDensity y) (x * lassoPhiDensity x) x := by
        simpa only [neg_mul, neg_neg] using (hfderiv x).neg
      simpa only [neg_sub_neg] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hd x) (hxfint.intervalIntegrable (a := t) (b := b)))
    have hA := intervalIntegral_tendsto_integral_Ioi t hxfint.integrableOn
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
    have hB : Tendsto (fun b : ℝ => ∫ x in t..b, x * lassoPhiDensity x) atTop
        (𝓝 (lassoPhiDensity t)) := by
      simpa only [hFTC, sub_zero] using
        (tendsto_const_nhds (x := lassoPhiDensity t)).sub hflim
    exact tendsto_nhds_unique hA hB
  have hmills (t : ℝ) (_ht : 0 < t) : t * (2 * lassoPhi (-t)) < 2 * lassoPhiDensity t := by
    have hdpos (x : ℝ) (hx : x ∈ Set.Ioi t) :
        0 < x * lassoPhiDensity x - t * lassoPhiDensity x :=
      sub_pos.mpr (mul_lt_mul_of_pos_right (Set.mem_Ioi.mp hx) (hfpos x))
    have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi t))]
        (fun x => x * lassoPhiDensity x - t * lassoPhiDensity x) := by
      filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (Set.Ioi t) from measurableSet_Ioi)] with x hx
      exact (hdpos x hx).le
    have hs : Function.support (fun x => x * lassoPhiDensity x - t * lassoPhiDensity x) ∩
        Set.Ioi t = Set.Ioi t := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨(hdpos x hx).ne', hx⟩⟩
    have htint := hfint.const_mul t
    have hpos : 0 < ∫ x in Set.Ioi t, (x * lassoPhiDensity x - t * lassoPhiDensity x) := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg
        (hxfint.sub htint).integrableOn).2
      rw [hs, Real.volume_Ioi]
      simp
    rw [integral_sub hxfint.integrableOn htint.integrableOn, integral_const_mul, hmoment, ← htail] at hpos
    linarith
  refine ⟨hzero, fun t => ⟨hfpos t, mul_pos (by norm_num) (hiopos t), hPderiv t, hfderiv t⟩,
    hmills, ?_, hxflim⟩
  have hupper : Tendsto (fun t : ℝ => 2 * (t * lassoPhiDensity t)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hxflim.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg t)
      (mul_nonneg (by norm_num) (hiopos t).le))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    calc
      t ^ 2 * (2 * lassoPhi (-t)) = t * (t * (2 * lassoPhi (-t))) := by ring
      _ ≤ t * (2 * lassoPhiDensity t) := mul_le_mul_of_nonneg_left (hmills t htpos).le htpos.le
      _ = 2 * (t * lassoPhiDensity t) := by ring
  /- @proof-region region.target-node.session.e0679eaa486fced8 end -/

end

end Statlib.Imported

