import Lean
import ProverJobs.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Vocabulary
import ProverJobs.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Base

namespace PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem semicircle_stieltjes_real_continuity_0dc0d8fd : ∀ (a0 : ℝ) (ha0 : a0 ∉ Set.Icc (-2 : ℝ) 2),
    ContinuousAt (fun a : ℝ => semicircleStieltjes (a : ℂ)) a0 := by
  /- @proof-region region.target-node.session.dfeb79547b77ef80 begin -/
  intro a0 ha0
  have ha0' : a0 < -2 ∨ 2 < a0 := by
    rw [Set.mem_Icc] at ha0
    by_cases h : a0 < -2
    · exact Or.inl h
    · right
      have hle : -2 ≤ a0 := le_of_not_gt h
      have hnot : ¬ a0 ≤ 2 := fun h2 => ha0 ⟨hle, h2⟩
      exact not_le.mp hnot
  let r : ℝ := |a0| - 2
  haveI : IsProbabilityMeasure
      _root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
    Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  have hr : 0 < r := by
    dsimp [r]
    rcases ha0' with h | h
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have h_ae_support : ∀ᵐ x : ℝ ∂_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
      x ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [_root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure]
    rw [MeasureTheory.ae_withDensity_iff]
    · filter_upwards with x hx
      by_contra hmem
      apply hx
      have hcond : ¬ (-2 ≤ x ∧ x ≤ 2) := by simpa using hmem
      simp [_root_.Statlib.RandomMatrix.Vocabulary.semicircleDensity, hcond]
    · unfold _root_.Statlib.RandomMatrix.Vocabulary.semicircleDensity
      have hbranch_cont : Continuous (fun x : ℝ =>
          Real.sqrt (4 - x ^ 2) / (2 * Real.pi)) := by
        fun_prop
      have hbranch : Measurable (fun x : ℝ =>
          if -2 ≤ x ∧ x ≤ 2 then
            Real.sqrt (4 - x ^ 2) / (2 * Real.pi)
          else 0) :=
        Measurable.ite measurableSet_Icc hbranch_cont.measurable measurable_const
      exact hbranch.ennreal_ofReal
  have h_nhds : ∀ᶠ a : ℝ in nhds a0, |a - a0| < r / 2 := by
    have hball : Metric.ball a0 (r / 2) ∈ nhds a0 :=
      Metric.ball_mem_nhds a0 (half_pos hr)
    exact Filter.mem_of_superset hball (by intro a ha; simpa [Real.dist_eq] using ha)
  change ContinuousAt
    (fun a : ℝ =>
      ∫ x : ℝ, (((x : ℂ) - (a : ℂ))⁻¹) ∂
        _root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure) a0
  apply MeasureTheory.continuousAt_of_dominated
    (μ := _root_.Statlib.RandomMatrix.Vocabulary.semicircleMeasure)
    (F := fun a x : ℝ => (((x : ℂ) - (a : ℂ))⁻¹))
    (bound := fun _ : ℝ => 2 / r)
  · exact Filter.Eventually.of_forall (fun a => by
      have hmeas : Measurable (fun x : ℝ => (((x : ℂ) - (a : ℂ))⁻¹)) := by
        measurability
      exact hmeas.aestronglyMeasurable)
  · filter_upwards [h_nhds] with a ha
    filter_upwards [h_ae_support] with x hx
    have hxabs : |x| ≤ 2 := by
      rw [Set.mem_Icc] at hx
      exact abs_le.mpr hx
    have htri : |a0| - |a - a0| ≤ |a| := by
      have h1 := abs_sub_abs_le_abs_sub a0 a
      have h2 : |a0| - |a| ≤ |a - a0| := by
        simpa [abs_sub_comm] using h1
      linarith
    have hmid : 2 + r / 2 = |a0| - r / 2 := by
      dsimp [r]
      ring
    have ha_gt : 2 + r / 2 < |a| := by
      linarith
    have hdiff : r / 2 < |x - a| := by
      have h1 := abs_sub_abs_le_abs_sub a x
      have h2 : |a| - |x| ≤ |x - a| := by
        simpa [abs_sub_comm] using h1
      linarith
    have hcast : (x : ℂ) - (a : ℂ) = ((x - a : ℝ) : ℂ) := by
      push_cast
      ring
    have hnorm : ‖(((x : ℂ) - (a : ℂ))⁻¹)‖ = |x - a|⁻¹ := by
      rw [norm_inv, hcast, Complex.norm_real, Real.norm_eq_abs]
    have hinv : |x - a|⁻¹ ≤ 2 / r := by
      have h2 : |x - a|⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (half_pos hr) hdiff.le
      have hsimp : (r / 2)⁻¹ = 2 / r := by
        field_simp [hr.ne']
      simpa [hsimp] using h2
    rw [hnorm]
    exact hinv
  · exact MeasureTheory.integrable_const (2 / r)
  · filter_upwards [h_ae_support] with x hx
    have hne : (x : ℂ) - (a0 : ℂ) ≠ 0 := by
      intro hzero
      have hreal : x = a0 := Complex.ofReal_injective (sub_eq_zero.mp hzero)
      exact ha0 (by simpa [hreal] using hx)
    have hcont : ContinuousAt (fun a : ℝ => (x : ℂ) - (a : ℂ)) a0 := by
      fun_prop
    exact hcont.inv₀ hne
  /- @proof-region region.target-node.session.dfeb79547b77ef80 end -/

end Statlib.Imported

