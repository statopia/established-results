import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_1631082534_b2c5c46b_b9e6b154

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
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
theorem semicircle_stieltjes_upper_half_plane_d129a517 : ∀ (z : UpperHalfPlane),
    let m := Statlib.RandomMatrix.Vocabulary.stieltjesTransform
      ⟨Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
        Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure⟩ z
    m + m⁻¹ + (z : ℂ) = 0 ∧ 0 < m.im := by
  /- @proof-region region.target-node.session.fcbbafac2624c7b3 begin -/
  intro z
  dsimp only
  have hz : 0 < (z : ℂ).im := z.im_pos
  have hpos : 0 < (Statlib.RandomMatrix.Vocabulary.stieltjesTransform
        ⟨Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
          Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure⟩ z).im := by
    unfold Statlib.RandomMatrix.Vocabulary.stieltjesTransform
    haveI : IsProbabilityMeasure Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
      Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
    change 0 < (∫ x : ℝ, ((x : ℂ) - (z : ℂ))⁻¹
      ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure).im
    have hne : ∀ x : ℝ, (x : ℂ) - (z : ℂ) ≠ 0 := by
      intro x h
      have him := congrArg Complex.im h
      simp at him
      exact (ne_of_gt z.im_pos) him
    have hcont : Continuous (fun x : ℝ => ((x : ℂ) - (z : ℂ))⁻¹) := by
      exact (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) - (z : ℂ))).inv₀ hne
    have hInt : Integrable (fun x : ℝ => ((x : ℂ) - (z : ℂ))⁻¹)
        (Statlib.RandomMatrix.Vocabulary.semicircleMeasure) := by
      refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable ((z : ℂ).im)⁻¹ ?_
      filter_upwards with x
      rw [norm_inv]
      have hnorm : (z : ℂ).im ≤ ‖(x : ℂ) - (z : ℂ)‖ := by
        simpa [abs_of_pos z.im_pos] using Complex.abs_im_le_norm ((x : ℂ) - (z : ℂ))
      exact inv_anti₀ hz hnorm
    have hint_im : (∫ x : ℝ, ((x : ℂ) - (z : ℂ))⁻¹
        ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure).im =
        ∫ x : ℝ, (((x : ℂ) - (z : ℂ))⁻¹).im
        ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
      simpa [RCLike.im_eq_complex_im] using (integral_im hInt).symm
    rw [hint_im]
    have hgpos : ∀ x : ℝ, 0 < (((x : ℂ) - (z : ℂ))⁻¹).im := by
      intro x
      rw [Complex.inv_im]
      have hsub_im : ((x : ℂ) - (z : ℂ)).im = -(z : ℂ).im := by simp
      rw [hsub_im]
      have hnsq : 0 < Complex.normSq ((x : ℂ) - (z : ℂ)) := by
        apply Complex.normSq_pos.mpr
        intro h
        have him := congrArg Complex.im h
        simp at him
        exact (ne_of_gt z.im_pos) him
      exact div_pos (by linarith) hnsq
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
    · have hsupport : Function.support (fun x : ℝ => (((x : ℂ) - (z : ℂ))⁻¹).im) = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        exact Function.mem_support.mpr (ne_of_gt (hgpos x))
      rw [hsupport, measure_univ]
      exact zero_lt_one
    · exact Filter.Eventually.of_forall (fun x => le_of_lt (hgpos x))
    · exact hInt.im
  constructor
  · let m : ℂ := Statlib.RandomMatrix.Vocabulary.stieltjesTransform
      ⟨Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
        Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure⟩ z
    change m + m⁻¹ + (z : ℂ) = 0
    let m_sc : ℂ → ℂ := fun w => ∫ t : ℝ, ((t : ℂ) - w)⁻¹
      ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    have hquad_sc : (m_sc (z : ℂ)) ^ 2 + (z : ℂ) * m_sc (z : ℂ) + 1 = 0 := by
      exact semicircle_stieltjes_quadratic_identity_b2c5c46b
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure
        (by
          unfold Statlib.RandomMatrix.Vocabulary.semicircleMeasure
            Statlib.RandomMatrix.Vocabulary.semicircleDensity
          congr 1
          funext x
          by_cases hx : -2 ≤ x ∧ x ≤ 2
          · have h4 : 0 ≤ 4 - x ^ 2 := by
              have hx2 : 0 ≤ x + 2 := by linarith [hx.1]
              have h2x : 0 ≤ 2 - x := by linarith [hx.2]
              have hmul := mul_nonneg h2x hx2
              nlinarith
            rw [if_pos hx, max_eq_left h4]
            congr 1
            rw [div_eq_inv_mul]
          · have h4 : 4 - x ^ 2 ≤ 0 := by
              rcases not_and_or.mp hx with hlt | hgt
              · have h1 : x + 2 < 0 := by linarith
                have h2 : x - 2 < 0 := by linarith
                have hp := mul_pos_of_neg_of_neg h1 h2
                nlinarith
              · have h1 : 0 < x + 2 := by linarith
                have h2 : 0 < x - 2 := by linarith
                have hp := mul_pos h1 h2
                nlinarith
            rw [if_neg hx, max_eq_right h4]
            simp)
        m_sc
        (by intro w hw; rfl)
        (z : ℂ) hz
    have hquad : m ^ 2 + (z : ℂ) * m + 1 = 0 := by
      simpa [m, m_sc, Statlib.RandomMatrix.Vocabulary.stieltjesTransform] using hquad_sc
    have hposm : 0 < m.im := by
      simpa [m] using hpos
    have hmne : m ≠ 0 := by
      intro hzero
      have him : m.im = 0 := by simp [hzero]
      linarith
    refine mul_left_cancel₀ hmne ?_
    calc
      m * (m + m⁻¹ + (z : ℂ)) = m ^ 2 + m * m⁻¹ + m * (z : ℂ) := by ring
      _ = m ^ 2 + 1 + m * (z : ℂ) := by rw [mul_inv_cancel₀ hmne]
      _ = m ^ 2 + (z : ℂ) * m + 1 := by ring
      _ = m * 0 := by simpa using hquad
  · exact hpos
  /- @proof-region region.target-node.session.fcbbafac2624c7b3 end -/

end Statlib.Imported

