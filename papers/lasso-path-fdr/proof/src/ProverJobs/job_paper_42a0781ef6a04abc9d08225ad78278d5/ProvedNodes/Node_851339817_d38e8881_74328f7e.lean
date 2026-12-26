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
theorem gaussian_soft_threshold_null_risk_d38e8881 : ∀ (c : ℝ) (hc : 0 < c),
    (∫ w : ℝ, (lassoSoftThreshold c w) ^ 2 ∂(gaussianReal 0 1)) = 2 * lassoH c := by
  /- @proof-region region.target-node.session.87544272fd25f677 begin -/
  intro c hc
  let p := lassoPhiDensity
  let K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hp (x : ℝ) : p x = K * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    unfold p lassoPhiDensity K
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 1
    ring
  have heven (x : ℝ) : p (-x) = p x := by
    rw [hp, hp]
    simp only [neg_sq]
  have hint (n : ℕ) : Integrable (fun x : ℝ => x ^ n * p x) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := (n : ℝ)) (by
        have hn : (0 : ℝ) ≤ n := by positivity
        linarith)
    simp only [Real.rpow_natCast] at h
    convert h.const_mul K using 1
    funext x
    rw [hp]
    ring
  have hzero : Integrable p := by simpa using hint 0
  have hone : Integrable (fun x : ℝ => x * p x) := by simpa using hint 1
  have hsquare (x : ℝ) (hx : c < x) : lassoSoftThreshold c x ^ 2 = (x - c) ^ 2 := by
    have hx' : 0 < x := hc.trans hx
    simp [lassoSoftThreshold, abs_of_pos hx', max_eq_left (sub_nonneg.mpr hx.le),
      Real.sign, hx', not_lt.mpr hx'.le]
  have htwo : Integrable (fun x : ℝ => x ^ 2 * p x) := hint 2
  have hderiv (x : ℝ) : HasDerivAt p (-x * p x) x := by
    have h := (((hasDerivAt_id x).pow 2).const_mul (-(1 / 2 : ℝ))).exp.const_mul K
    convert h using 1
    · funext y
      exact hp y
    · rw [hp]
      simp only [id_eq]
      norm_num
      ring
  have hderiv₂ (x : ℝ) : HasDerivAt (fun y => y * p y) (p x - x ^ 2 * p x) x := by
    convert (hasDerivAt_id x).mul (hderiv x) using 1
    simp only [id_eq]
    ring
  have hlimit (n : ℕ) : Filter.Tendsto (fun x : ℝ => x ^ n * p x) Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 2 : ℝ))
      (by norm_num) (n : ℝ)).mono_left atTop_le_cocompact
    have h' := h.const_mul K
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [abs_of_nonneg hx, Real.rpow_natCast, hp]
    ring
  have hm₁ : (∫ x in Set.Ioi c, x * p x) = p c := by
    have hlim : Filter.Tendsto (fun x => x * p x) Filter.atTop (nhds 0) := by
      simpa using hlimit 1
    have hd (x : ℝ) : HasDerivAt (fun y => -p y) (x * p x) x := by
      simpa using (hderiv x).neg
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto
      (hd c).continuousAt.continuousWithinAt (fun x _ => hd x) hone.integrableOn
      (show Filter.Tendsto (fun x => -p x) Filter.atTop (nhds 0) by
        have hl : Filter.Tendsto p Filter.atTop (nhds 0) := by simpa using hlimit 0
        simpa using hl.neg)
  have hm₂ : (∫ x in Set.Ioi c, x ^ 2 * p x) = c * p c + ∫ x in Set.Ioi c, p x := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (hderiv₂ c).continuousAt.continuousWithinAt (fun x _ => hderiv₂ x)
      (hzero.sub htwo).integrableOn (by simpa using hlimit 1)
    rw [integral_sub hzero.integrableOn htwo.integrableOn] at h
    linarith
  have hpnonneg (x : ℝ) : 0 ≤ p x := gaussianPDFReal_nonneg 0 1 x
  have hm₀ : (∫ x in Set.Ioi c, p x) = lassoPhi (-c) := by
    calc
      (∫ x in Set.Ioi c, p x) = ∫ x in Set.Ioi c, p (-x) := by
        simp only [heven]
      _ = ∫ x in Set.Iic (-c), p x := integral_comp_neg_Ioi c p
      _ = lassoPhi (-c) := by
        unfold lassoPhi
        rw [cdf_eq_real]
        change _ = ((gaussianReal 0 1) (Set.Iic (-c))).toReal
        rw [gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
        change _ = (ENNReal.ofReal (∫ x in Set.Iic (-c), p x)).toReal
        rw [ENNReal.toReal_ofReal (integral_nonneg hpnonneg)]
  have hdensity : (∫ x, lassoSoftThreshold c x ^ 2 ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, p x * lassoSoftThreshold c x ^ 2 := by
    rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), gaussianPDF_def]
    change (∫ x, lassoSoftThreshold c x ^ 2 ∂(volume.withDensity (fun x => ENNReal.ofReal (p x)))) = _
    have hpc : Continuous p := by
      rw [show p = (fun x => K * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) from funext hp]
      fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => by simp))]
    simp only [ENNReal.toReal_ofReal (hpnonneg _), smul_eq_mul]
  let f : ℝ → ℝ := fun x => (x - c) ^ 2 * p x
  have hf (x : ℝ) : f x = (x ^ 2 * p x - (2 * c) * (x * p x)) + c ^ 2 * p x := by
    dsimp [f]
    ring
  have hi₁ : Integrable (fun x => x ^ 2 * p x - (2 * c) * (x * p x)) :=
    htwo.sub (hone.const_mul (2 * c))
  have hi₂ : Integrable (fun x => c ^ 2 * p x) := hzero.const_mul (c ^ 2)
  have hfi : Integrable f := by
    rw [show f = (fun x => (x ^ 2 * p x - (2 * c) * (x * p x)) + c ^ 2 * p x) from funext hf]
    exact hi₁.add hi₂
  have htail : (∫ x in Set.Ioi c, f x) = lassoH c := by
    simp only [hf]
    rw [integral_add hi₁.integrableOn hi₂.integrableOn,
      integral_sub htwo.integrableOn (hone.const_mul (2 * c)).integrableOn,
      integral_const_mul, integral_const_mul, hm₁, hm₂, hm₀]
    change c * p c + lassoPhi (-c) - 2 * c * p c + c ^ 2 * lassoPhi (-c) =
      (1 + c ^ 2) * lassoPhi (-c) - c * p c
    ring
  have hneg (x : ℝ) (hx : x ≤ -c) : lassoSoftThreshold c x ^ 2 = (-x - c) ^ 2 := by
    have hxn : x < 0 := by linarith
    have hs : 0 ≤ -x - c := by linarith
    simp [lassoSoftThreshold, abs_of_neg hxn, max_eq_left hs, Real.sign, hxn]
    ring
  have hsplit (x : ℝ) : p x * lassoSoftThreshold c x ^ 2 =
      (Set.Ioi c).indicator f x + (Set.Iic (-c)).indicator (fun x => f (-x)) x := by
    by_cases hx : x ∈ Set.Ioi c
    · have hxc := Set.mem_Ioi.mp hx
      have hn : x ∉ Set.Iic (-c) := by
        intro h
        have := Set.mem_Iic.mp h
        linarith
      simp [hx, hn, hsquare x hxc, f, mul_comm]
    · by_cases hn : x ∈ Set.Iic (-c)
      · simp [hx, hn, hneg x (Set.mem_Iic.mp hn), f, heven, mul_comm]
      · have hright : x ≤ c := le_of_not_gt (fun h => hx (Set.mem_Ioi.mpr h))
        have hleft : -c ≤ x := le_of_lt (lt_of_not_ge (fun h => hn (Set.mem_Iic.mpr h)))
        have hsub : |x| - c ≤ 0 := sub_nonpos.mpr (abs_le.mpr ⟨hleft, hright⟩)
        simp [hx, hn, lassoSoftThreshold, max_eq_right hsub]
  rw [hdensity]
  simp only [hsplit]
  rw [integral_add (hfi.indicator measurableSet_Ioi) (hfi.comp_neg.indicator measurableSet_Iic),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic,
    integral_comp_neg_Iic, neg_neg, htail]
  ring
  /- @proof-region region.target-node.session.87544272fd25f677 end -/

end

end Statlib.Imported

