import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2375902559_1979b8df : ∀ (phi : ℝ → ℝ) (a M gamma : ℝ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1)
    (hcont : ContinuousOn phi (Set.Icc (-a) a))
    (hdiff : ∀ t ∈ Set.Ioo (-a) a, DifferentiableAt ℝ phi t ∧ |deriv phi t| ≤ M)
    (hholder : ∀ s ∈ Set.Ioo (-a) a, ∀ t ∈ Set.Ioo (-a) a,
      |deriv phi s - deriv phi t| ≤ M * |s - t| ^ gamma),
    |phi 0 - (1 / 2) * phi (-a) - (1 / 2) * phi a| ≤ M * a ^ (1 + gamma) := by
  /- @proof-region region.target-node.session.6071ac58ebcac275 begin -/
  intro phi a M gamma ha hM hgamma hgamma1 hcont hdiff hholder
  by_cases ha0 : a = 0
  · subst ha0
    have hpow : (0 : ℝ) ^ (1 + gamma) = 0 := Real.zero_rpow (by linarith : (1 : ℝ) + gamma ≠ 0)
    have hL : phi 0 - (1 / 2) * phi (-0) - (1 / 2) * phi 0 = 0 := by
      rw [neg_zero]
      ring
    rw [hL, abs_zero, hpow, mul_zero]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have ha_ne : a ≠ 0 := ha0
    have hcont1 : ContinuousOn phi (Set.Icc 0 a) :=
      hcont.mono (by rintro x ⟨hx1, hx2⟩; exact ⟨by linarith, hx2⟩)
    have hdiff1 : DifferentiableOn ℝ phi (Set.Ioo 0 a) :=
      fun x hx => (hdiff x ⟨by linarith [hx.1], hx.2⟩).1.differentiableWithinAt
    obtain ⟨c1, hc1_mem, hc1⟩ := exists_deriv_eq_slope phi ha_pos hcont1 hdiff1
    have hcont2 : ContinuousOn phi (Set.Icc (-a) 0) :=
      hcont.mono (by rintro x ⟨hx1, hx2⟩; exact ⟨hx1, by linarith⟩)
    have hdiff2 : DifferentiableOn ℝ phi (Set.Ioo (-a) 0) :=
      fun x hx => (hdiff x ⟨hx.1, by linarith [hx.2]⟩).1.differentiableWithinAt
    obtain ⟨c2, hc2_mem, hc2⟩ :=
      exists_deriv_eq_slope phi (by linarith : -a < 0) hcont2 hdiff2
    have h1 : phi a - phi 0 = a * deriv phi c1 := by
      have hc1' : deriv phi c1 = (phi a - phi 0) / a := by simpa using hc1
      rw [hc1', mul_comm]
      exact (div_mul_cancel₀ (phi a - phi 0) ha_ne).symm
    have h2 : phi 0 - phi (-a) = a * deriv phi c2 := by
      have hc2' : deriv phi c2 = (phi 0 - phi (-a)) / a := by simpa using hc2
      rw [hc2', mul_comm]
      exact (div_mul_cancel₀ (phi 0 - phi (-a)) ha_ne).symm
    have hE : phi 0 - (1 / 2) * phi (-a) - (1 / 2) * phi a
        = (-(a / 2)) * (deriv phi c1 - deriv phi c2) := by
      have e1 : phi a = phi 0 + a * deriv phi c1 := by linarith
      have e2 : phi (-a) = phi 0 - a * deriv phi c2 := by linarith
      rw [e1, e2]
      ring
    rw [hE, abs_mul]
    have hhalf : |(-(a / 2))| = a / 2 := by
      rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a / 2)]
    rw [hhalf]
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, ha_pos⟩
    have hc1mem : c1 ∈ Set.Ioo (-a) a := ⟨by linarith [hc1_mem.1], hc1_mem.2⟩
    have hc2mem : c2 ∈ Set.Ioo (-a) a := ⟨hc2_mem.1, by linarith [hc2_mem.2]⟩
    have hb1 : |deriv phi c1 - deriv phi 0| ≤ M * a ^ gamma := by
      have h := hholder c1 hc1mem 0 h0mem
      have hz : |c1 - 0| = c1 := by rw [sub_zero, abs_of_pos hc1_mem.1]
      rw [hz] at h
      refine le_trans h (mul_le_mul_of_nonneg_left ?_ hM)
      exact Real.rpow_le_rpow (le_of_lt hc1_mem.1) (le_of_lt hc1_mem.2) (le_of_lt hgamma)
    have hb2 : |deriv phi 0 - deriv phi c2| ≤ M * a ^ gamma := by
      have h := hholder 0 h0mem c2 hc2mem
      have hz : |0 - c2| ≤ a := by
        rw [zero_sub, abs_neg, abs_of_neg hc2_mem.2]
        linarith [hc2_mem.1]
      refine le_trans h (mul_le_mul_of_nonneg_left ?_ hM)
      exact Real.rpow_le_rpow (abs_nonneg _) hz (le_of_lt hgamma)
    have hsplit : |deriv phi c1 - deriv phi c2| ≤ 2 * (M * a ^ gamma) := by
      have hab : deriv phi c1 - deriv phi c2
          = (deriv phi c1 - deriv phi 0) + (deriv phi 0 - deriv phi c2) := by ring
      calc |deriv phi c1 - deriv phi c2|
          = |(deriv phi c1 - deriv phi 0) + (deriv phi 0 - deriv phi c2)| := by rw [hab]
        _ ≤ |deriv phi c1 - deriv phi 0| + |deriv phi 0 - deriv phi c2| := abs_add_le _ _
        _ ≤ M * a ^ gamma + M * a ^ gamma := add_le_add hb1 hb2
        _ = 2 * (M * a ^ gamma) := by ring
    have hstep : (a / 2) * |deriv phi c1 - deriv phi c2| ≤ (a / 2) * (2 * (M * a ^ gamma)) :=
      mul_le_mul_of_nonneg_left hsplit (by linarith : (0 : ℝ) ≤ a / 2)
    have hrw : (a / 2) * (2 * (M * a ^ gamma)) = M * a ^ (1 + gamma) := by
      rw [Real.rpow_add ha_pos 1 gamma, Real.rpow_one]
      ring
    rw [← hrw]
    exact hstep
  /- @proof-region region.target-node.session.6071ac58ebcac275 end -/

end
end Statlib.Imported

