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
theorem lasso_null_risk_tendsto_zero_08aecf27 : Tendsto (fun t : ℝ => 2 * lassoH t) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.0b6c9570c14b2ea5 begin -/
  have hcdf (t : ℝ) : lassoPhi t = ∫ x in Set.Iic t, lassoPhiDensity x := by
    rw [lassoPhi, cdf_eq_real]
    change ((gaussianReal 0 1) (Set.Iic t)).toReal = _
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
    apply ENNReal.toReal_ofReal
    exact integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x)
  have hphi (x : ℝ) : 0 ≤ lassoPhiDensity x := gaussianPDFReal_nonneg 0 1 x
  have hPhi (x : ℝ) : 0 ≤ lassoPhi x := by
    rw [hcdf]
    exact integral_nonneg hphi
  suffices h : ∃ K : ℝ, ∀ t : ℝ, 1 ≤ t → |2 * lassoH t| ≤ K * t⁻¹ by
    obtain ⟨K, hK⟩ := h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      simpa only [Real.norm_eq_abs] using hK t ht
    · simpa only [mul_zero] using
        (tendsto_const_nhds (x := K)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpdf (x : ℝ) : lassoPhiDensity x = C * Real.exp (-(x ^ 2 / 2)) := by
    rw [lassoPhiDensity, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, C]
    congr 2
    ring
  have hmoment : Integrable (fun x : ℝ => x ^ 4 * lassoPhiDensity x) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := (↑(4 : ℕ) : ℝ)) (by norm_num)).mul_const C
    simp only [Real.rpow_natCast] at h
    convert h using 1
    funext x
    rw [hpdf]
    rw [show -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 by ring]
    ring
  let M : ℝ := ∫ x : ℝ, x ^ 4 * lassoPhiDensity x
  refine ⟨4 * M + 4 * C, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have htail : t ^ 4 * lassoPhi (-t) ≤ M := by
    rw [hcdf, ← integral_const_mul]
    calc
      (∫ x in Set.Iic (-t), t ^ 4 * lassoPhiDensity x) ≤
          ∫ x in Set.Iic (-t), x ^ 4 * lassoPhiDensity x := by
        apply setIntegral_mono_on
          (((integrable_gaussianPDFReal 0 1).const_mul (t ^ 4)).integrableOn)
          hmoment.integrableOn measurableSet_Iic
        intro x hx
        change x ≤ -t at hx
        have hp := pow_le_pow_left₀ ht0.le (show t ≤ -x by linarith) 4
        have hp' : t ^ 4 ≤ x ^ 4 := by
          calc
            t ^ 4 ≤ (-x) ^ 4 := hp
            _ = x ^ 4 := by ring
        exact mul_le_mul_of_nonneg_right hp' (hphi x)
      _ ≤ M := setIntegral_le_integral hmoment
        (Eventually.of_forall (fun x => mul_nonneg (by positivity) (hphi x)))
  have hpower : t * (1 + t ^ 2) ≤ 2 * t ^ 4 := by
    have htsq : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    have h1 := mul_le_mul_of_nonneg_left htsq ht0.le
    have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ t ^ 3 by positivity)
    nlinarith only [h1, h2]
  have htail' : (1 + t ^ 2) * lassoPhi (-t) * t ≤ 2 * M := by
    have h := mul_le_mul_of_nonneg_right hpower (hPhi (-t))
    linarith only [h, htail]
  have he : Real.exp (-(t ^ 2 / 2)) * (t ^ 2 / 2) ≤ 1 := by
    have he' : t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (t ^ 2 / 2)]
    have h := mul_le_mul_of_nonneg_left he' (Real.exp_pos (-(t ^ 2 / 2))).le
    have heprod : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) = 1 := by
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
    exact h.trans_eq heprod
  have hdensity : t * lassoPhiDensity t * t ≤ 2 * C := by
    rw [hpdf]
    have h := mul_le_mul_of_nonneg_left he hC
    linarith only [h]
  rw [← div_eq_mul_inv, le_div_iff₀ ht0, lassoH, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hab := abs_sub ((1 + t ^ 2) * lassoPhi (-t)) (t * lassoPhiDensity t)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (hPhi (-t))),
    abs_of_nonneg (mul_nonneg ht0.le (hphi t))] at hab
  have h := mul_le_mul_of_nonneg_right hab ht0.le
  linarith only [h, htail', hdensity]
  /- @proof-region region.target-node.session.0b6c9570c14b2ea5 end -/

end

end Statlib.Imported

