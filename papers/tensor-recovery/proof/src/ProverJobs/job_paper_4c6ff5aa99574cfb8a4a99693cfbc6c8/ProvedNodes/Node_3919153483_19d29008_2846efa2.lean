import Statlib.StatFoundation.Vocabulary.OrliczNorm
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_3919153483_19d29008 : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 ≤ a) (g : Ω → ℝ),
    wobPsi1Norm (fun ω => a * g ω) μ ≤ ENNReal.ofReal a * wobPsi1Norm g μ := by
  /- @proof-region region.target-node.session.c3e3220051b9b284 begin -/
  intro Ω _ μ _ a ha g
  unfold wobPsi1Norm Statlib.StatFoundation.Vocabulary.orliczNorm
  rcases lt_or_eq_of_le ha with hlt | heq
  · have harg : ∀ (ω : Ω) (t : ℝ≥0∞), (|(fun ω => a * g ω) ω| / (ENNReal.ofReal a * t).toReal) = (|g ω| / t.toReal) := by
      intro ω t
      rw [ENNReal.toReal_ofReal_mul a t ha, abs_mul, abs_of_pos hlt]
      rw [mul_div_mul_left _ _ hlt.ne']
    have hmem : ∀ t ∈ ({s : ℝ≥0∞ | 0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / s.toReal)) ∂μ ≤ 1} : Set ℝ≥0∞), ENNReal.ofReal a * t ∈ {s : ℝ≥0∞ | 0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|(fun ω => a * g ω) ω| / s.toReal)) ∂μ ≤ 1} := by
      intro t ht
      obtain ⟨ht0, htI⟩ := ht
      refine ⟨by positivity, ?_⟩
      have hfun : (fun ω : Ω => ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|(fun ω => a * g ω) ω| / (ENNReal.ofReal a * t).toReal))) = (fun ω : Ω => ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / t.toReal))) := by
        funext ω
        rw [harg ω t]
      rw [hfun]
      exact htI
    have hneT2 : Nonempty {s : ℝ≥0∞ // s ∈ {s : ℝ≥0∞ | 0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / s.toReal)) ∂μ ≤ 1}} :=
      ⟨⟨⊤, bot_lt_top, by
        have hI : (fun ω : Ω => ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / (⊤ : ℝ≥0∞).toReal))) = (fun ω : Ω => ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 0)) := by
          funext ω
          simp
        rw [hI, MeasureTheory.lintegral_const, measure_univ, mul_one]
        have hpsi : Statlib.StatFoundation.Vocabulary.psiOrlicz 1 0 ≤ 1 := by
          unfold Statlib.StatFoundation.Vocabulary.psiOrlicz
          norm_num
        exact le_trans (ENNReal.ofReal_le_ofReal hpsi) (le_of_eq ENNReal.ofReal_one)⟩⟩
    haveI := hneT2
    have hbridge : sInf {s : ℝ≥0∞ | 0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / s.toReal)) ∂μ ≤ 1} = ⨅ t : {s : ℝ≥0∞ // s ∈ {s : ℝ≥0∞ | 0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / s.toReal)) ∂μ ≤ 1}}, (t : ℝ≥0∞) := by
      apply le_antisymm
      · apply le_iInf
        intro t
        exact sInf_le t.property
      · apply le_sInf
        intro x hx
        exact iInf_le (fun t : {s : ℝ≥0∞ // s ∈ {s : ℝ≥0∞ | 0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / s.toReal)) ∂μ ≤ 1}} => (t : ℝ≥0∞)) ⟨x, hx⟩
    have hmul : ENNReal.ofReal a * (⨅ t : {s : ℝ≥0∞ // s ∈ {s : ℝ≥0∞ | 0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / s.toReal)) ∂μ ≤ 1}}, (t : ℝ≥0∞)) = ⨅ t : {s : ℝ≥0∞ // s ∈ {s : ℝ≥0∞ | 0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|g ω| / s.toReal)) ∂μ ≤ 1}}, ENNReal.ofReal a * (t : ℝ≥0∞) :=
      ENNReal.mul_iInf (fun hc _ => absurd hc (by simp))
    rw [hbridge, hmul]
    apply le_iInf
    intro t
    exact sInf_le (hmem t.val t.property)
  · subst heq
    have hpsi : Statlib.StatFoundation.Vocabulary.psiOrlicz 1 0 ≤ 1 := by
      unfold Statlib.StatFoundation.Vocabulary.psiOrlicz
      norm_num
    have hInt : ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 0) ∂μ ≤ 1 := by
      rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
      exact le_trans (ENNReal.ofReal_le_ofReal hpsi) (le_of_eq ENNReal.ofReal_one)
    have hsub : Set.Ioi (0 : ℝ≥0∞) ⊆ {t : ℝ≥0∞ | 0 < t ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|(fun ω => 0 * g ω) ω| / t.toReal)) ∂μ ≤ 1} := by
      intro t ht
      refine ⟨ht, ?_⟩
      simpa only [zero_mul, abs_zero, zero_div] using hInt
    have hIoi : sInf (Set.Ioi (0 : ℝ≥0∞)) = 0 := by
      apply le_antisymm
      · by_contra h
        rw [not_le] at h
        obtain ⟨c, hc0, hcx⟩ := exists_between h
        have hle : sInf (Set.Ioi (0 : ℝ≥0∞)) ≤ c := sInf_le hc0
        exact absurd hle (not_le.mpr hcx)
      · exact zero_le (sInf (Set.Ioi (0 : ℝ≥0∞)))
    conv_rhs => rw [ENNReal.ofReal_zero, zero_mul]
    exact le_trans (sInf_le_sInf hsub) (le_of_eq hIoi)
  /- @proof-region region.target-node.session.c3e3220051b9b284 end -/

end Statlib.Imported
end

