import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_663423770_13ba7fe8_a3b5f453

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem standard_law_translated_set_cont_diff_two_785ae696 : ∀ (r : ℕ) (S : Set (Support r)) (hS : MeasurableSet S),
    ContDiff ℝ 2 (fun v : Support r =>
      (standardLaw r).real {x : Support r | x - v ∈ S}) := by
  /- @proof-region region.target-node.session.3fd837d6856245cd begin -/
  intro r S hS
  have hEvent (v : Support r) : MeasurableSet {x : Support r | x - v ∈ S} :=
    (measurable_id.sub measurable_const) hS
  obtain ⟨c, hc, hLaw⟩ := standard_law_eq_gaussian_density_13ba7fe8 r
  let E := Support r
  let p : E → ℝ := fun x => c * Real.exp (-(‖x‖ ^ 2) / 2)
  have hp : Continuous p := by fun_prop
  have hp0 (x : E) : 0 ≤ p x := by dsimp [p]; positivity
  have hIntegral (v : E) : (standardLaw r).real {x : E | x - v ∈ S} =
      ∫ x in S, p (x + v) ∂(volume : Measure E) := by
    change ((standardLaw r) {x : E | x - v ∈ S}).toReal = _
    rw [hLaw, withDensity_apply _ (hEvent v)]
    change (∫⁻ x in {x : E | x - v ∈ S}, ENNReal.ofReal (p x) ∂(volume : Measure E)).toReal = _
    rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp0) hp.aestronglyMeasurable]
    rw [← integral_indicator (hEvent v), ← integral_indicator hS]
    have ht (x : E) : ({y : E | y - v ∈ S} : Set E).indicator p x =
        S.indicator (fun y => p (y + v)) (x - v) := by
      by_cases hx : x - v ∈ S <;> simp [Set.indicator, hx]
    calc
      _ = ∫ x : E, S.indicator (fun y => p (y + v)) (x - v) :=
        congrArg (fun f : E → ℝ => ∫ x, f x ∂(volume : Measure E)) (funext ht)
      _ = _ := integral_sub_right_eq_self _ _
  rw [show (fun v : Support r => (standardLaw r).real {x : Support r | x - v ∈ S}) =
    (fun v : E => ∫ x in S, p (x + v) ∂(volume : Measure E)) from funext hIntegral]
  have hVolP : Integrable p (volume : Measure E) := by
    refine ⟨hp.aestronglyMeasurable, (hasFiniteIntegral_iff_norm p).2 ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp0 _)]
    haveI : IsFiniteMeasure (standardLaw r) := by
      unfold standardLaw
      haveI : IsFiniteMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) := by
        unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
        infer_instance
      exact Measure.isFiniteMeasure_map _ _
    have hmass := withDensity_apply (μ := (volume : Measure E))
      (fun x => ENNReal.ofReal (p x)) (s := Set.univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hmass
    rw [← hmass]
    exact hLaw ▸ measure_lt_top (standardLaw r) Set.univ
  let q : E → ℝ := fun x => Real.exp (-(‖x‖ ^ 2) / 8)
  have hq : Integrable q (volume : Measure E) := by
    have hscaled := (integrable_comp_smul_iff (volume : Measure E) p
      (R := (1 / 2 : ℝ)) (by norm_num)).2 hVolP
    have heq : (fun x : E => p ((1 / 2 : ℝ) • x)) = fun x => c * q x := by
      funext x
      simp only [p, q, norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 2
      ring
    rw [heq] at hscaled
    have hi := hscaled.const_mul c⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hi
  let D := E →L[ℝ] ℝ
  let I : E →L[ℝ] D := innerSL ℝ (E := E)
  let L : E →L[ℝ] D := -I
  have hL_apply (y x : E) : L y x = -inner ℝ y x := by
    change ((-I) y) x = _
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply]
    rfl
  let dp : E → D := fun y => p y • L y
  let ddp : E → (E →L[ℝ] D) := fun y =>
    p y • L + (dp y).smulRight (L y)
  have hdp (y : E) : HasFDerivAt p (dp y) y := by
    have hi := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    have hlog : HasFDerivAt (fun x : E => -(‖x‖ ^ 2) / 2) (L y) y := by
      have he : ((-1 / 2 : ℝ) •
          ((fderivInnerCLM ℝ (y, y)).comp
            ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)))) = L y := by
        apply ContinuousLinearMap.ext
        intro x
        rw [hL_apply]
        simp [fderivInnerCLM_apply, real_inner_comm y x]
        ring
      rw [← he]
      convert hi.const_mul (-1 / 2 : ℝ) using 1
      funext x
      simp only [id, real_inner_self_eq_norm_sq]
      ring
    simpa only [p, dp, mul_smul] using hlog.exp.const_mul c
  have hddp (y : E) : HasFDerivAt dp (ddp y) y := by
    exact (hdp y).smul (L.hasFDerivAt (x := y))
  have hdpC : Continuous dp := hp.smul L.continuous
  have hddpC : Continuous ddp := by
    change Continuous (fun y => p y • L + (ContinuousLinearMap.smulRightL ℝ E D (dp y)) (L y))
    fun_prop
  have hLn (y : E) : ‖L y‖ = ‖y‖ := by
    change ‖(-I) y‖ = _
    rw [ContinuousLinearMap.neg_apply, norm_neg]
    exact innerSL_apply_norm ℝ y
  have hdpN (y : E) : ‖dp y‖ = p y * ‖y‖ := by
    rw [show dp y = p y • L y from rfl, norm_smul, hLn, Real.norm_eq_abs,
      abs_of_nonneg (hp0 y)]
  have hddpN (y : E) : ‖ddp y‖ ≤ p y * (‖L‖ + ‖y‖ ^ 2) := by
    have ht : ‖(p y • L : E →L[ℝ] D)‖ ≤ p y * ‖L‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro h
      rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 y)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (L.le_opNorm h) (hp0 y)
    calc
      ‖ddp y‖ ≤ ‖(p y • L : E →L[ℝ] D)‖ + ‖(dp y).smulRight (L y)‖ :=
        norm_add_le (p y • L) ((dp y).smulRight (L y))
      _ ≤ p y * ‖L‖ + ‖(dp y).smulRight (L y)‖ := by gcongr
      _ = _ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, hdpN, hLn]
        ring
  let B (M : ℝ) (x : E) := (4 * c * (‖L‖ + 1) * Real.exp (M ^ 2 / 4)) * q x
  have hB (M : ℝ) : Integrable (B M) ((volume : Measure E).restrict S) :=
    (hq.const_mul _).restrict
  have hEnvelope (M : ℝ) (x v : E) (hv : ‖v‖ ≤ M) :
      p (x + v) * ((‖L‖ + 1) * (1 + ‖x + v‖ ^ 2)) ≤ B M x := by
    have hs : ‖x‖ ≤ ‖x + v‖ + M := by
      have hh := norm_sub_le (x + v) v
      rw [add_sub_cancel_right] at hh
      exact hh.trans (by gcongr)
    have hM : 0 ≤ M := (norm_nonneg v).trans hv
    have hs2 : ‖x‖ ^ 2 ≤ 2 * ‖x + v‖ ^ 2 + 2 * M ^ 2 := by
      have ht : ‖x‖ ^ 2 ≤ (‖x + v‖ + M) ^ 2 := by gcongr
      nlinarith [sq_nonneg (‖x + v‖ - M)]
    have hpow : 1 + ‖x + v‖ ^ 2 ≤ 4 * Real.exp (‖x + v‖ ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (‖x + v‖ ^ 2 / 4)]
    calc
      _ ≤ p (x + v) * ((‖L‖ + 1) * (4 * Real.exp (‖x + v‖ ^ 2 / 4))) := by
        gcongr
      _ = (4 * c * (‖L‖ + 1)) * Real.exp (-(‖x + v‖ ^ 2) / 4) := by
        dsimp only [p]
        rw [show -(‖x + v‖ ^ 2) / 4 = -(‖x + v‖ ^ 2) / 2 + ‖x + v‖ ^ 2 / 4 by ring,
          Real.exp_add]
        ring
      _ ≤ (4 * c * (‖L‖ + 1)) * Real.exp (M ^ 2 / 4 + -(‖x‖ ^ 2) / 8) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
      _ = B M x := by rw [Real.exp_add]; dsimp only [B, q]; ring
  have hBounds (M : ℝ) (x v : E) (hv : ‖v‖ ≤ M) :
      ‖p (x + v)‖ ≤ B M x ∧ ‖dp (x + v)‖ ≤ B M x ∧ ‖ddp (x + v)‖ ≤ B M x := by
    let y := x + v
    have hy := hEnvelope M x v hv
    have h0 : 1 ≤ (‖L‖ + 1) * (1 + ‖y‖ ^ 2) := by
      nlinarith [norm_nonneg L, mul_nonneg (norm_nonneg L) (sq_nonneg ‖y‖)]
    have h1 : ‖y‖ ≤ (‖L‖ + 1) * (1 + ‖y‖ ^ 2) := by
      nlinarith [norm_nonneg L, mul_nonneg (norm_nonneg L) (sq_nonneg ‖y‖),
        sq_nonneg (‖y‖ - 1)]
    have h2 : ‖L‖ + ‖y‖ ^ 2 ≤ (‖L‖ + 1) * (1 + ‖y‖ ^ 2) := by
      nlinarith [mul_nonneg (norm_nonneg L) (sq_nonneg ‖y‖)]
    change ‖p y‖ ≤ B M x ∧ ‖dp y‖ ≤ B M x ∧ ‖ddp y‖ ≤ B M x
    refine ⟨?_, ?_, (hddpN y).trans ((mul_le_mul_of_nonneg_left h2 (hp0 y)).trans hy)⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (hp0 y), ← mul_one (p y)]
      exact (mul_le_mul_of_nonneg_left h0 (hp0 y)).trans hy
    · rw [hdpN]
      exact (mul_le_mul_of_nonneg_left h1 (hp0 y)).trans hy
  have hBall (v w : E) (hw : w ∈ Metric.ball v 1) : ‖w‖ ≤ ‖v‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have ht := norm_add_le (w - v) v
    rw [sub_add_cancel] at ht
    linarith
  let μ := (volume : Measure E).restrict S
  let F (v : E) := ∫ x, p (x + v) ∂μ
  let G (v : E) := ∫ x, dp (x + v) ∂μ
  let H (v : E) := ∫ x, ddp (x + v) ∂μ
  have hpm (v : E) : AEStronglyMeasurable (fun x => p (x + v)) μ :=
    (hp.comp (by fun_prop : Continuous (fun x : E => x + v))).aestronglyMeasurable
  have hdpm (v : E) : AEStronglyMeasurable (fun x => dp (x + v)) μ :=
    (hdpC.comp (by fun_prop : Continuous (fun x : E => x + v))).aestronglyMeasurable
  have hddpm (v : E) : AEStronglyMeasurable (fun x => ddp (x + v)) μ :=
    (hddpC.comp (by fun_prop : Continuous (fun x : E => x + v))).aestronglyMeasurable
  have hAdd (x w : E) : HasFDerivAt (fun z : E => x + z) (ContinuousLinearMap.id ℝ E) w := by
    simpa only [id, add_comm] using (hasFDerivAt_id (𝕜 := ℝ) w).add_const x
  have hF (v : E) : HasFDerivAt F (G v) v := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun w x => p (x + w)) (F' := fun w x => dp (x + w))
      (s := Metric.ball v 1) (bound := B (‖v‖ + 1))
    · exact Metric.ball_mem_nhds v (by norm_num)
    · exact Filter.Eventually.of_forall hpm
    · exact (hB ‖v‖).mono' (hpm v) (Filter.Eventually.of_forall fun x =>
        (hBounds ‖v‖ x v le_rfl).1)
    · exact hdpm v
    · exact Filter.Eventually.of_forall fun x w hw => (hBounds _ x w (hBall v w hw)).2.1
    · exact hB _
    · refine Filter.Eventually.of_forall fun x w _ => ?_
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        (hdp (x + w)).comp w (hAdd x w)
  have hG (v : E) : HasFDerivAt G (H v) v := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun w x => dp (x + w)) (F' := fun w x => ddp (x + w))
      (s := Metric.ball v 1) (bound := B (‖v‖ + 1))
    · exact Metric.ball_mem_nhds v (by norm_num)
    · exact Filter.Eventually.of_forall hdpm
    · exact (hB ‖v‖).mono' (hdpm v) (Filter.Eventually.of_forall fun x =>
        (hBounds ‖v‖ x v le_rfl).2.1)
    · exact hddpm v
    · exact Filter.Eventually.of_forall fun x w hw => (hBounds _ x w (hBall v w hw)).2.2
    · exact hB _
    · refine Filter.Eventually.of_forall fun x w _ => ?_
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        (hddp (x + w)).comp w (hAdd x w)
  have hH : Continuous H := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hb : ∀ᶠ w in nhds v, w ∈ Metric.ball v 1 := Metric.ball_mem_nhds v (by norm_num)
    exact tendsto_integral_filter_of_dominated_convergence (B (‖v‖ + 1))
      (Filter.Eventually.of_forall hddpm)
      (hb.mono fun w hw =>
        Filter.Eventually.of_forall fun x => (hBounds _ x w (hBall v w hw)).2.2)
      (hB _) (Filter.Eventually.of_forall fun x =>
        (hddpC.comp (by fun_prop : Continuous (fun w : E => x + w))).tendsto v)
  have hFG : fderiv ℝ F = G := funext fun v => (hF v).fderiv
  have hGH : fderiv ℝ G = H := funext fun v => (hG v).fderiv
  have hG1 : ContDiff ℝ 1 G := by
    apply (contDiff_succ_iff_fderiv (n := 0)).2
    refine ⟨fun v => (hG v).differentiableAt, by simp, ?_⟩
    rw [hGH]
    exact contDiff_zero.mpr hH
  change ContDiff ℝ 2 F
  apply (contDiff_succ_iff_fderiv (n := 1)).2
  refine ⟨fun v => (hF v).differentiableAt, by simp, ?_⟩
  rwa [hFG]
  /- @proof-region region.target-node.session.3fd837d6856245cd end -/

end

end Statlib.Imported

