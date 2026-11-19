import Lean
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Vocabulary
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Base

namespace PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_6ba634bafaf74eaba7c25ea022b0c3b7
    (D : ℕ) (hD : 0 < D) (f : ℝ → ℝ)
    (h_node : ∀ j : ℕ, j ≤ 2 ^ D →
      f ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) = ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) ^ 2)
    (h_lin : ∀ (j : ℕ), j < 2 ^ D → ∀ x : ℝ,
      (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ < x → x < ((j : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ →
      f x = (2 * (j : ℝ) + 1) * x * ((2 : ℝ) ^ D)⁻¹
              - (j : ℝ) * ((j : ℝ) + 1) * (((2 : ℝ) ^ D)⁻¹) ^ 2) :
    f 0 = 0 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → f a + f b ≤ f (a + b))
:= by
  /- @proof-region region.root.d620925a895c begin -/
  have h0 : f 0 = 0 := by
    have h := h_node 0 (Nat.zero_le _)
    simpa using h
  exact ⟨h0,
    statopia_math_node_3095813645_0b19ee70 D hD f h_node h_lin,
    statopia_math_node_3993978877_871e932a D hD f h_node h_lin,
    statopia_math_node_2233883161_9a67885f D hD f h_node h_lin⟩
  /- @proof-region region.root.d620925a895c end -/

end Statlib.Imported

