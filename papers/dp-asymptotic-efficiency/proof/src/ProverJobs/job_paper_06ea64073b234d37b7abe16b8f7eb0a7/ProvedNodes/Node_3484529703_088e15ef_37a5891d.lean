import Lean
import ProverJobs.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Vocabulary
import ProverJobs.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Base

namespace PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7

open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported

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
theorem private_section_expectation_088e15ef : ∀ {X : Type*} [MeasurableSpace X] (P Q : ProbabilityMeasure X)
    (alpha d : ℝ) (halpha : 1 ≤ alpha) (hd : 0 ≤ d)
    (b : X → ℝ) (hb_meas : Measurable b)
    (hb_bounds : ∀ u : X, 0 ≤ b u ∧ b u ≤ 1)
    (hb_compare : ∀ u v : X, b u ≤ alpha * b v + d),
    let t : ℝ := eventTVDist P Q
    (∫ u, b u ∂(P : Measure X)) ≤
      (1 + (alpha - 1) * t) * (∫ u, b u ∂(Q : Measure X)) + d * t := by
  /- @proof-region region.target-node.session.afc58a1d4f103061 begin -/
  intro X _ P Q alpha d halpha hd b hb_meas hb_bounds hb_compare
  classical
  let t := eventTVDist P Q
  change (∫ u, b u ∂(P : Measure X)) ≤
    (1 + (alpha - 1) * t) * (∫ u, b u ∂(Q : Measure X)) + d * t
  have hmass (R : ProbabilityMeasure X) (A : Set X) : (R : Measure X).real A ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := (R : Measure X)) (Set.subset_univ A))
  have habs (A : Set X) (hA : MeasurableSet A) :
      |(P : Measure X).real A - (Q : Measure X).real A| ≤ t := by
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r ⟨B, _, rfl⟩
      exact abs_le.mpr ⟨by linarith [hmass Q B, measureReal_nonneg (μ := (P : Measure X)) (s := B)],
        by linarith [hmass P B, measureReal_nonneg (μ := (Q : Measure X)) (s := B)]⟩
    · exact ⟨A, hA, rfl⟩
  have ht : 0 ≤ t := (abs_nonneg _).trans (habs ∅ MeasurableSet.empty)
  have htv (A : Set X) (hA : MeasurableSet A) :
      (P : Measure X).real A ≤ (Q : Measure X).real A + t := by
    linarith [(le_abs_self ((P : Measure X).real A - (Q : Measure X).real A)).trans (habs A hA)]
  letI : Nonempty X := nonempty_of_isProbabilityMeasure (P : Measure X)
  let m := sInf (Set.range b)
  let w := (alpha - 1) * m + d
  have hm (u : X) : m ≤ b u := by
    apply csInf_le _ (Set.mem_range_self u)
    refine ⟨0, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact (hb_bounds v).1
  have hw (u : X) : b u - m ≤ w := by
    have ha : 0 < alpha := by linarith
    have h : (b u - d) / alpha ≤ m := by
      apply le_csInf (Set.range_nonempty b)
      rintro _ ⟨v, rfl⟩
      apply (div_le_iff₀ ha).2
      linarith [hb_compare u v, mul_comm alpha (b v)]
    have hh := (div_le_iff₀ ha).1 h
    dsimp [w]
    linarith [mul_comm m alpha]
  have hwn : 0 ≤ w := by
    let u : X := Classical.choice inferInstance
    exact (sub_nonneg.mpr (hm u)).trans (hw u)
  have hb_int (R : ProbabilityMeasure X) : Integrable b (R : Measure X) := by
    apply (integrable_const (1 : ℝ)).mono' hb_meas.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hb_bounds x).1]
    exact (hb_bounds x).2
  have hmQ : m ≤ ∫ u, b u ∂(Q : Measure X) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono (integrable_const m) (hb_int Q) hm)
  have hdiff : (∫ u, b u ∂(P : Measure X)) ≤ (∫ u, b u ∂(Q : Measure X)) + t * w := by
    let g (u : X) := b u - m
    let tail (R : ProbabilityMeasure X) (r : ℝ) := (R : Measure X).real {u | r ≤ g u}
    let ν : Measure ℝ := volume.restrict (Set.Ioc 0 w)
    have hlayer (R : ProbabilityMeasure X) :
        (∫ u, b u ∂(R : Measure X)) - m = ∫ r, tail R r ∂ν := by
      have hg : Integrable g (R : Measure X) := (hb_int R).sub (integrable_const m)
      calc
        _ = ∫ u, g u ∂(R : Measure X) := by
          dsimp only [g]
          rw [integral_sub (hb_int R) (integrable_const m), integral_const, probReal_univ, one_smul]
        _ = _ := hg.integral_eq_integral_Ioc_meas_le
          (Filter.Eventually.of_forall fun u => sub_nonneg.mpr (hm u))
          (Filter.Eventually.of_forall hw)
    have htail (R : ProbabilityMeasure X) : Integrable (tail R) ν := by
      have hanti : Antitone (tail R) := by
        intro r s hrs
        exact measureReal_mono (fun u (hu : s ≤ g u) => hrs.trans hu)
      apply (integrable_const (1 : ℝ)).mono' hanti.measurable.aestronglyMeasurable
      filter_upwards [] with r
      exact (Real.norm_eq_abs _).trans_le
        ((abs_of_nonneg measureReal_nonneg).trans_le (hmass R _))
    have htail_le : tail P ≤ fun r => tail Q r + t := by
      intro r
      exact htv _ (measurableSet_le measurable_const (hb_meas.sub measurable_const))
    have hconst : (∫ _ : ℝ, t ∂ν) = t * w := by
      rw [integral_const]
      dsimp only [ν]
      rw [measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hwn]
      change w * t = t * w
      exact mul_comm _ _
    have hle : (∫ r, tail P r ∂ν) ≤ (∫ r, tail Q r ∂ν) + t * w := by
      calc
        _ ≤ ∫ r, tail Q r + t ∂ν :=
          integral_mono (htail P) ((htail Q).add (integrable_const t)) htail_le
        _ = _ := by rw [integral_add (htail Q) (integrable_const t), hconst]
    rw [← hlayer P, ← hlayer Q] at hle
    linarith
  have hfinal : t * w ≤ t * ((alpha - 1) * (∫ u, b u ∂(Q : Measure X)) + d) :=
    mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hmQ (sub_nonneg.mpr halpha)) d) ht
  calc
    _ ≤ (∫ u, b u ∂(Q : Measure X)) + t * w := hdiff
    _ ≤ (∫ u, b u ∂(Q : Measure X)) +
        t * ((alpha - 1) * (∫ u, b u ∂(Q : Measure X)) + d) := add_le_add_right hfinal _
    _ = _ := by ring
  /- @proof-region region.target-node.session.afc58a1d4f103061 end -/

end

end Statlib.Imported

