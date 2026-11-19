import Lean
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Vocabulary
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Base
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_3314916751_d58521d5_dac70927

namespace PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1833846285_2a32ec27 : ∀ (D : ℕ) (hD : 0 < D) (f : ℝ → ℝ)
    (h_node : ∀ j : ℕ, j ≤ 2 ^ D →
      f ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) = ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) ^ 2)
    (h_lin : ∀ (j : ℕ), j < 2 ^ D → ∀ y : ℝ,
      (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ < y → y < ((j : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ →
      f y = (2 * (j : ℝ) + 1) * y * ((2 : ℝ) ^ D)⁻¹
              - (j : ℝ) * ((j : ℝ) + 1) * (((2 : ℝ) ^ D)⁻¹) ^ 2),
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      f x = (2 * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * x * ((2 : ℝ) ^ D)⁻¹
              - (Nat.floor (x * (2 : ℝ) ^ D) : ℝ)
                  * ((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * (((2 : ℝ) ^ D)⁻¹) ^ 2 := by
  /- @proof-region region.target-node.session.2616c73105c679e5 begin -/
  intro D hD f h_node h_lin x hx0 hx1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have h2ne : ((2 : ℝ) ^ D) ≠ 0 := ne_of_gt h2pos
  set k := Nat.floor (x * (2 : ℝ) ^ D) with hk
  have hb := statopia_math_node_3314916751_d58521d5 D hD x hx0 hx1
  rw [← hk] at hb
  obtain ⟨hk_le, hlow, hhigh, -, -⟩ := hb
  have hlow' : (k : ℝ) * ((2 : ℝ) ^ D)⁻¹ ≤ x := by
    rw [mul_comm]; exact hlow
  have hhigh' : x < ((k : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ := by
    rw [mul_comm]; exact hhigh
  rcases lt_or_eq_of_le hlow' with hlt | heq
  · have hk_lt : k < 2 ^ D := by
      rcases lt_or_eq_of_le hk_le with h | h
      · exact h
      · exfalso
        have h1 : (k : ℝ) * ((2 : ℝ) ^ D)⁻¹ = 1 := by
          rw [h]
          push_cast
          exact mul_inv_cancel₀ h2ne
        rw [h1] at hlt
        linarith
    exact h_lin k hk_lt x hlt hhigh'
  · rw [← heq, h_node k hk_le]
    ring
  /- @proof-region region.target-node.session.2616c73105c679e5 end -/

end Statlib.Imported

