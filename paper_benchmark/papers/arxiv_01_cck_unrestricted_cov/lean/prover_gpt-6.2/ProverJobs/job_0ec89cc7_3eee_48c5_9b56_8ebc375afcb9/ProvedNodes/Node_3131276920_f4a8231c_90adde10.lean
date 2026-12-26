import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem integral_two_vector_coefficients_has_deriv_at_f4a8231c : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) (hr : 1 ≤ r)
    (S V : Ω → Fin r → ℝ)
    (hS_meas : Measurable S) (hV_meas : Measurable V)
    (hS_int : Integrable S P) (hV_int : Integrable V P)
    (g d : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Set.Ioo (0 : ℝ) 1))
    (hd : ContDiffOn ℝ 1 d (Set.Ioo (0 : ℝ) 1))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : (Fin r → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (hf_bdd : ∃ M : ℝ, ∀ x : Fin r → ℝ, ‖f x‖ ≤ M)
    (hDf_bdd : ∃ L : ℝ, ∀ x : Fin r → ℝ, ‖fderiv ℝ f x‖ ≤ L),
    let A : ℝ → Ω → Fin r → ℝ := fun u ω => g u • S ω + d u • V ω
    let F : ℝ → ℝ := fun u => ∫ ω, f (A u ω) ∂P
    HasDerivAt F
      (∫ ω, (fderiv ℝ f (A t ω)) (deriv g t • S ω + deriv d t • V ω) ∂P) t := by
  /- @proof-region region.target-node.session.479375b2ce4ce9d8 begin -/
  intro Ω _ P _ r hr S V hS_meas hV_meas hS_int hV_int g d hg hd t ht f hf hf_bdd hDf_bdd
  let A (u : ℝ) (ω : Ω) := g u • S ω + d u • V ω
  let H (u : ℝ) (ω : Ω) := f (A u ω)
  let B (u : ℝ) (ω : Ω) := deriv g u • S ω + deriv d u • V ω
  let D (u : ℝ) (ω : Ω) := fderiv ℝ f (A u ω) (B u ω)
  change HasDerivAt (fun u => ∫ ω, H u ω ∂P) (∫ ω, D t ω ∂P) t
  have hLocal (q : ℝ → ℝ) (hq : ContDiffOn ℝ 1 q (Set.Ioo (0 : ℝ) 1))
      (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : ContDiffAt ℝ 1 q u := by
    exact hq.contDiffAt (isOpen_Ioo.mem_nhds hu)
  have hPoint (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) :
      HasDerivAt (fun v => H v ω) (D u ω) u := by
    have hgu : HasDerivAt g (deriv g u) u :=
      ((hLocal g hg u hu).differentiableAt (by decide)).hasDerivAt
    have hdu : HasDerivAt d (deriv d u) u :=
      ((hLocal d hd u hu).differentiableAt (by decide)).hasDerivAt
    have hA : HasDerivAt (fun v => A v ω) (B u ω) u :=
      (hgu.smul_const (S ω)).add (hdu.smul_const (V ω))
    have hF := (hf.differentiable (by decide) (A u ω)).hasFDerivAt
    exact hF.comp_hasDerivAt u hA
  have hA_meas (u : ℝ) : Measurable (A u) := by
    exact (measurable_const.smul hS_meas).add (measurable_const.smul hV_meas)
  have hH_meas (u : ℝ) : Measurable (H u) :=
    hf.continuous.measurable.comp (hA_meas u)
  have hB_meas (u : ℝ) : Measurable (B u) := by
    exact (measurable_const.smul hS_meas).add (measurable_const.smul hV_meas)
  have hD_meas (u : ℝ) : Measurable (D u) := by
    have hEval : Continuous (fun p : ((Fin r → ℝ) →L[ℝ] ℝ) × (Fin r → ℝ) =>
        p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact hEval.measurable.comp
      (((hf.continuous_fderiv (by decide)).measurable.comp (hA_meas u)).prodMk
        (hB_meas u))
  have hDerivCont (q : ℝ → ℝ) (hq : ContDiffOn ℝ 1 q (Set.Ioo (0 : ℝ) 1)) :
      ContinuousAt (deriv q) t := by
    have hc := (hLocal q hq t ht).continuousAt_fderiv (by decide)
    have hOne : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t := continuousAt_const
    simpa only [fderiv_apply_one_eq_deriv] using hc.clm_apply hOne
  have hNear (q : ℝ → ℝ) (hq : ContDiffOn ℝ 1 q (Set.Ioo (0 : ℝ) 1)) :
      ∀ᶠ u in nhds t, ‖deriv q u‖ < ‖deriv q t‖ + 1 := by
    have hm : ‖deriv q t‖ ∈ Set.Iio (‖deriv q t‖ + 1) := by
      simp
    exact (hDerivCont q hq).norm (isOpen_Iio.mem_nhds hm)
  have hNearAll : ∀ᶠ u in nhds t, u ∈ Set.Ioo (0 : ℝ) 1 ∧
      ‖deriv g u‖ < ‖deriv g t‖ + 1 ∧ ‖deriv d u‖ < ‖deriv d t‖ + 1 :=
    (show ∀ᶠ u in nhds t, u ∈ Set.Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds ht).and
      ((hNear g hg).and (hNear d hd))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hNearAll
  let G := ‖deriv g t‖ + 1
  let K := ‖deriv d t‖ + 1
  obtain ⟨L, hL⟩ := hDf_bdd
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let bound (ω : Ω) := L * (G * ‖S ω‖ + K * ‖V ω‖)
  have hbound : Integrable bound P :=
    (((hS_int.norm.const_mul G).add (hV_int.norm.const_mul K)).const_mul L)
  have hDom (ω : Ω) (u : ℝ) (hu : u ∈ Metric.ball t ε) : ‖D u ω‖ ≤ bound ω := by
    obtain ⟨_, hgu, hdu⟩ := hball hu
    have hB : ‖B u ω‖ ≤ G * ‖S ω‖ + K * ‖V ω‖ := by
      calc
        ‖B u ω‖ ≤ ‖deriv g u • S ω‖ + ‖deriv d u • V ω‖ := norm_add_le _ _
        _ = ‖deriv g u‖ * ‖S ω‖ + ‖deriv d u‖ * ‖V ω‖ := by simp only [norm_smul]
        _ ≤ G * ‖S ω‖ + K * ‖V ω‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hgu.le (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hdu.le (norm_nonneg _))
    calc
      ‖D u ω‖ ≤ ‖fderiv ℝ f (A u ω)‖ * ‖B u ω‖ :=
        (fderiv ℝ f (A u ω)).le_opNorm (B u ω)
      _ ≤ L * ‖B u ω‖ := mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)
      _ ≤ bound ω := mul_le_mul_of_nonneg_left hB hL0
  obtain ⟨M, hM⟩ := hf_bdd
  have hHt : Integrable (H t) P :=
    (integrable_const M).mono' (hH_meas t).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => hM (A t ω)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := H) (F' := D) (s := Metric.ball t ε)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
    (Filter.Eventually.of_forall (fun u => (hH_meas u).aestronglyMeasurable))
    hHt (hD_meas t).aestronglyMeasurable (Filter.Eventually.of_forall hDom) hbound
    (Filter.Eventually.of_forall (fun ω u hu => hPoint u (hball hu).1 ω))).2
  /- @proof-region region.target-node.session.479375b2ce4ce9d8 end -/

end Statlib.Imported

