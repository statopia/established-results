import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base

namespace PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported
open scoped Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Matrix

set_option autoImplicit false in
theorem statopia_math_node_3414639992_143d9355 : (∀ t : ℝ, relu t - relu (-t) = t ∧ relu t + relu (-t) = |t|) ∧
      (∀ t : ℝ, 0 ≤ t → relu t = t) ∧
        (∀ a : ℝ, 0 ≤ coeffPlus a ∧ 0 ≤ coeffMinus a ∧ a = coeffPlus a - coeffMinus a ∧
          coeffPlus a ^ 2 + coeffMinus a ^ 2 = a ^ 2 ∧
            1 + coeffPlus a ^ 2 + coeffMinus a ^ 2 = 1 + a ^ 2) ∧
          (∀ x m : ℝ, relu (x - m) - relu (m - x) = x - m ∧
            relu (x - m) + relu (m - x) = |x - m|) := by
  /- @proof-region region.target-node.session.19fa6e6f91c14643 begin -/
  have hpos : ∀ t : ℝ, 0 ≤ t → relu t = t := by
    intro t ht
    show max t 0 = t
    exact le_antisymm (max_le le_rfl ht) (le_max_left t 0)
  have hneg : ∀ t : ℝ, t ≤ 0 → relu t = 0 := by
    intro t ht
    show max t 0 = 0
    exact le_antisymm (max_le ht le_rfl) (le_max_right t 0)
  have hmain : ∀ t : ℝ, relu t - relu (-t) = t ∧ relu t + relu (-t) = |t| := by
    intro t
    rcases le_total 0 t with h | h
    · rw [hpos t h, hneg (-t) (by linarith)]
      exact ⟨by ring, by rw [abs_of_nonneg h]; ring⟩
    · rw [hneg t h, hpos (-t) (by linarith)]
      exact ⟨by ring, by rw [abs_of_nonpos h]; ring⟩
  refine ⟨hmain, hpos, ?_, ?_⟩
  · intro a
    show 0 ≤ relu a ∧ 0 ≤ relu (-a) ∧ a = relu a - relu (-a) ∧
      relu a ^ 2 + relu (-a) ^ 2 = a ^ 2 ∧ 1 + relu a ^ 2 + relu (-a) ^ 2 = 1 + a ^ 2
    rcases le_total 0 a with h | h
    · rw [hpos a h, hneg (-a) (by linarith)]
      exact ⟨h, le_refl 0, by ring, by ring, by ring⟩
    · rw [hneg a h, hpos (-a) (by linarith)]
      exact ⟨le_refl 0, by linarith, by ring, by ring, by ring⟩
  · intro x m
    have hsub : m - x = -(x - m) := by ring
    have h1 : relu (m - x) = relu (-(x - m)) := congrArg relu hsub
    have hx := hmain (x - m)
    exact ⟨by rw [h1]; exact hx.1, by rw [h1]; exact hx.2⟩
  /- @proof-region region.target-node.session.19fa6e6f91c14643 end -/

end Statlib.Imported

