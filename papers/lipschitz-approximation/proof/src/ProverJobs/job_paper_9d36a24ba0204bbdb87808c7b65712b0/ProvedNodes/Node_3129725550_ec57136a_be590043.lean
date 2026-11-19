import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3129725550_ec57136a : ∀ (t : ℝ),
    let sigma : ℝ → ℝ := fun s => max s 0
    let v0 : ℝ := sigma t - sigma (t - 1)
    let v1 : ℝ := sigma (-t) - sigma (-t - 1)
    let H : ℝ := sigma (1 - sigma t - sigma (-t))
    (0 ≤ v0 ∧ v0 ≤ 1 ∧ 0 ≤ v1 ∧ v1 ≤ 1 ∧ v0 * v1 = 0 ∧ H = max (1 - |t|) 0 ∧
        0 ≤ H ∧ H ≤ 1) ∧
      (|t| ≤ 1 → v0 - v1 = t ∧ (v0 = 0 ∨ v1 = 0)) ∧
      (∀ n : ℕ, 1 ≤ n → H * t ^ n = H * (v0 ^ n + (-1 : ℝ) ^ n * v1 ^ n)) := by
  /- @proof-region region.target-node.session.116857af35458663 begin -/
  intro t
  dsimp only
  have key : max t 0 + max (-t) 0 = |t| := by
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -t), abs_of_nonpos h]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith : -t ≤ (0 : ℝ)), abs_of_nonneg h]
      ring
  have hH : max (1 - max t 0 - max (-t) 0) 0 = max (1 - |t|) 0 := by
    rw [show 1 - max t 0 - max (-t) 0 = 1 - |t| by linarith]
  rcases le_total t 0 with ht | ht
  · rcases le_total (-1) t with h1 | h1
    · have hv0 : max t 0 - max (t - 1) 0 = 0 := by
        rw [max_eq_right ht, max_eq_right (by linarith : t - 1 ≤ 0)]
        ring
      have hv1 : max (-t) 0 - max (-t - 1) 0 = -t := by
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ -t), max_eq_right (by linarith : -t - 1 ≤ 0)]
        ring
      have hval : max (1 - |t|) 0 = 1 + t := by
        rw [abs_of_nonpos ht, show (1 : ℝ) - -t = 1 + t by ring,
          max_eq_left (by linarith : (0 : ℝ) ≤ 1 + t)]
      rw [hv0, hv1, hH, hval]
      refine ⟨⟨le_refl 0, by norm_num, by linarith, by linarith, by ring, by ring,
        by linarith, by linarith⟩, ?_, ?_⟩
      · intro _
        exact ⟨by ring, Or.inl rfl⟩
      · intro n hn
        rw [zero_pow (by omega : n ≠ 0), ← mul_pow,
          show (-1 : ℝ) * (-t) = t by ring]
        ring
    · have hv0 : max t 0 - max (t - 1) 0 = 0 := by
        rw [max_eq_right ht, max_eq_right (by linarith : t - 1 ≤ 0)]
        ring
      have hv1 : max (-t) 0 - max (-t - 1) 0 = 1 := by
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ -t),
          max_eq_left (by linarith : (0 : ℝ) ≤ -t - 1)]
        ring
      have hval : max (1 - |t|) 0 = 0 := by
        rw [abs_of_nonpos ht, show (1 : ℝ) - -t = 1 + t by ring,
          max_eq_right (by linarith : 1 + t ≤ 0)]
      rw [hv0, hv1, hH, hval]
      refine ⟨⟨le_refl 0, by norm_num, by norm_num, by norm_num, by ring, by norm_num,
        by norm_num, by norm_num⟩, ?_, ?_⟩
      · intro h
        have ht1 : t = -1 := by
          rw [abs_of_nonpos ht] at h
          linarith
        rw [ht1]
        exact ⟨by norm_num, Or.inl rfl⟩
      · intro n _
        ring
  · rcases le_total t 1 with h1 | h1
    · have hv0 : max t 0 - max (t - 1) 0 = t := by
        rw [max_eq_left ht, max_eq_right (by linarith : t - 1 ≤ 0)]
        ring
      have hv1 : max (-t) 0 - max (-t - 1) 0 = 0 := by
        rw [max_eq_right (by linarith : -t ≤ (0 : ℝ)), max_eq_right (by linarith : -t - 1 ≤ 0)]
        ring
      have hval : max (1 - |t|) 0 = 1 - t := by
        rw [abs_of_nonneg ht, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t)]
      rw [hv0, hv1, hH, hval]
      refine ⟨⟨ht, h1, by norm_num, by norm_num, by ring, by ring, by linarith,
        by linarith⟩, ?_, ?_⟩
      · intro _
        exact ⟨by ring, Or.inr rfl⟩
      · intro n hn
        rw [zero_pow (by omega : n ≠ 0)]
        ring
    · have hv0 : max t 0 - max (t - 1) 0 = 1 := by
        rw [max_eq_left ht, max_eq_left (by linarith : (0 : ℝ) ≤ t - 1)]
        ring
      have hv1 : max (-t) 0 - max (-t - 1) 0 = 0 := by
        rw [max_eq_right (by linarith : -t ≤ (0 : ℝ)), max_eq_right (by linarith : -t - 1 ≤ 0)]
        ring
      have hval : max (1 - |t|) 0 = 0 := by
        rw [abs_of_nonneg ht, max_eq_right (by linarith : 1 - t ≤ 0)]
      rw [hv0, hv1, hH, hval]
      refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by rfl, by norm_num, by norm_num⟩, ?_, ?_⟩
      · intro h
        have ht2 : t = 1 := by
          rw [abs_of_nonneg ht] at h
          linarith
        rw [ht2]
        exact ⟨by norm_num, Or.inr rfl⟩
      · intro n _
        ring
  /- @proof-region region.target-node.session.116857af35458663 end -/

end Statlib.Imported

