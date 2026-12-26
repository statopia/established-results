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
theorem lasso_gaussian_tail_profile_a72c93f7 : lassoPhi 0 = (1 : ℝ) / 2 ∧
    (∀ t : ℝ,
      0 ≤ lassoPhi (-t) ∧
      0 < lassoPhiDensity t ∧
      HasDerivAt (fun x : ℝ => lassoPhi (-x)) (-lassoPhiDensity t) t ∧
      0 < 2 * lassoH t ∧
      HasDerivAt (fun x : ℝ => 2 * lassoH x)
        (4 * (t * lassoPhi (-t) - lassoPhiDensity t)) t) ∧
    StrictAnti (fun t : ℝ => 2 * lassoH t) ∧
    Tendsto (fun t : ℝ => 2 * lassoH t) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.a5d5ffadfa9c87fa begin -/
  have hf_pos (t : ℝ) : 0 < lassoPhiDensity t := gaussianPDFReal_pos 0 1 t (by norm_num)
  have hP_nonneg (t : ℝ) : 0 ≤ lassoPhi (-t) := cdf_nonneg _ _
  have hf_formula (t : ℝ) : lassoPhiDensity t = (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    simp [lassoPhiDensity, gaussianPDFReal_def]
  have hf_deriv (t : ℝ) : HasDerivAt lassoPhiDensity (-t * lassoPhiDensity t) t := by
    have he : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      convert ((((hasDerivAt_id t).pow 2).neg).div_const (2 : ℝ)) using 1
      simp [id]
      ring
    rw [show lassoPhiDensity = (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) from funext hf_formula]
    convert he.exp.const_mul ((√(2 * Real.pi))⁻¹) using 1 <;> ring
  have hP_lim : Tendsto (fun t : ℝ => lassoPhi (-t)) atTop (𝓝 0) := by
    exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot
  have hf_int : Integrable lassoPhiDensity volume := integrable_gaussianPDFReal 0 1
  have hf_cont : Continuous lassoPhiDensity := continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt
  have hf_even (t : ℝ) : lassoPhiDensity (-t) = lassoPhiDensity t := by
    simp [hf_formula]
  have hPhi_int (t : ℝ) : lassoPhi t = ∫ x in Set.Iic t, lassoPhiDensity x := by
    rw [lassoPhi, cdf_eq_real, measureReal_def, gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (hf_pos x).le)
        hf_int.integrableOn.aestronglyMeasurable]
    congr 1
  have hP_int (t : ℝ) : lassoPhi (-t) = ∫ x in Set.Ioi t, lassoPhiDensity x := by
    rw [hPhi_int]
    simpa only [hf_even, neg_neg] using integral_comp_neg_Iic (-t) lassoPhiDensity
  have hPhi_zero : lassoPhi 0 = 1 / 2 := by
    have h := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf_int
    have hc : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := by ext x; simp
    rw [hc] at h
    rw [← hPhi_int, ← hP_int, neg_zero] at h
    have htot : (∫ x, lassoPhiDensity x) = 1 := integral_gaussianPDFReal_eq_one 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
    linarith
  have hPhi_deriv (t : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity t) t := by
    have heq : lassoPhi = fun u : ℝ => lassoPhi 0 + ∫ x in (0 : ℝ)..u, lassoPhiDensity x := by
      funext u
      rw [← intervalIntegral.integral_Iic_sub_Iic hf_int.integrableOn hf_int.integrableOn,
        ← hPhi_int, ← hPhi_int]
      ring
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right hf_int.intervalIntegrable
      hf_int.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt).const_add _
  have hP_deriv (t : ℝ) : HasDerivAt (fun x : ℝ => lassoPhi (-x)) (-lassoPhiDensity t) t := by
    simpa [Function.comp_def, id, hf_even] using (hPhi_deriv (-t)).comp t (hasDerivAt_id t).neg
  have hR_deriv (t : ℝ) : HasDerivAt (fun x : ℝ => 2 * lassoH x)
      (4 * (t * lassoPhi (-t) - lassoPhiDensity t)) t := by
    unfold lassoH
    have h := (((((hasDerivAt_id t).pow 2).const_add (1 : ℝ)).mul (hP_deriv t)).sub
      ((hasDerivAt_id t).mul (hf_deriv t))).const_mul (2 : ℝ)
    convert h using 1 <;> simp [id, Pi.pow_apply] <;> ring
  have hg_int : Integrable (fun x : ℝ => x * lassoPhiDensity x) volume := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ) / 2) (by norm_num)
      (s := (1 : ℝ)) (by norm_num)).const_mul ((√(2 * Real.pi))⁻¹)
    convert h using 1
    funext x
    rw [hf_formula, Real.rpow_one, show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
    ring
  have hdecay (s : ℝ) : Tendsto (fun x : ℝ => (√(2 * Real.pi))⁻¹ *
      (|x| ^ s * Real.exp (-((1 : ℝ) / 2) * x ^ 2))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
      (a := (1 : ℝ) / 2) (by norm_num) s).mono_left atTop_le_cocompact
    simpa only [mul_zero] using h.const_mul ((√(2 * Real.pi))⁻¹)
  have hf_lim : Tendsto lassoPhiDensity atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul, show lassoPhiDensity =
      (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) / 2) * x ^ 2)) from by
        funext x; rw [hf_formula]; ring_nf] using hdecay 0
  have hg_lim : Tendsto (fun x : ℝ => x * lassoPhiDensity x) atTop (𝓝 0) := by
    apply (hdecay 1).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_one, abs_of_nonneg hx, hf_formula,
      show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
    ring
  have hmoment (t : ℝ) : (∫ x in Set.Ioi t, x * lassoPhiDensity x) = lassoPhiDensity t := by
    simpa [neg_mul] using (integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
      (fun x _ => by simpa [neg_mul] using (hf_deriv x).neg) hg_int.integrableOn hf_lim.neg)
  have hgap (t : ℝ) : t * lassoPhi (-t) < lassoPhiDensity t := by
    let g := fun x : ℝ => (x - t) * lassoPhiDensity x
    have hg : Integrable g volume := by
      simpa only [g, sub_mul] using hg_int.sub (hf_int.const_mul t)
    have hcont : Continuous g := (continuous_id.sub continuous_const).mul hf_cont
    have hnonneg : ∀ x ∈ Set.Ioi t, 0 ≤ g x := fun x hx =>
      mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (hf_pos x).le
    have hinterval : 0 < ∫ x in t..(t+1), g x := by
      apply intervalIntegral.integral_pos (by linarith) hcont.continuousOn
      · exact fun x hx => hnonneg x hx.1
      · refine ⟨t+1, ⟨by linarith, le_rfl⟩, mul_pos (by linarith) (hf_pos (t+1))⟩
    rw [intervalIntegral.integral_of_le (by linarith : t ≤ t+1)] at hinterval
    have hle : (∫ x in Set.Ioc t (t+1), g x) ≤ ∫ x in Set.Ioi t, g x := by
      apply setIntegral_mono_set hg.integrableOn
      · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnonneg)
      · exact Eventually.of_forall fun x hx => hx.1
    have hp := hinterval.trans_le hle
    simp only [g, sub_mul] at hp
    rw [integral_sub hg_int.integrableOn (hf_int.const_mul t).integrableOn,
      integral_const_mul, hmoment, ← hP_int] at hp
    linarith
  have hanti : StrictAnti (fun t : ℝ => 2 * lassoH t) := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [(hR_deriv t).deriv]
    linarith [hgap t]
  have hR_lim : Tendsto (fun t : ℝ => 2 * lassoH t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t : ℝ => -2 * (t * lassoPhiDensity t)) (h := fun t : ℝ => 2 * lassoPhi (-t))
    · simpa using hg_lim.const_mul (-2)
    · simpa using hP_lim.const_mul 2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      unfold lassoH
      nlinarith [mul_nonneg (sq_nonneg t) (hP_nonneg t), hP_nonneg t]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      unfold lassoH
      nlinarith [mul_nonneg ht (sub_nonneg.mpr (hgap t).le)]
  have hR_nonneg (t : ℝ) : 0 ≤ 2 * lassoH t := by
    apply le_of_tendsto hR_lim
    filter_upwards [eventually_ge_atTop t] with x hx
    exact hanti.antitone hx
  refine ⟨hPhi_zero, fun t => ⟨hP_nonneg t, hf_pos t, hP_deriv t, ?_, hR_deriv t⟩, hanti, hR_lim⟩
  exact (hR_nonneg (t+1)).trans_lt (hanti (show t < t+1 by linarith))
  /- @proof-region region.target-node.session.a5d5ffadfa9c87fa end -/

end

end Statlib.Imported

