import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_17601390_fc1ad531_8aedc280
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3314998463_8a59d416_f967fcd4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3514953829_7ded9cf3_f82c30df
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3700780020_1a3983ba_842fdc87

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
theorem statopia_math_node_686620753_29e3d6fb : (∀ (c t h : ℝ), 0 ≤ c → 0 < h →
        ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h3 : Θ.dim 3 = 2)
          (hout : Θ.dim (Θ.depth + 1) = 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
            (∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
              (fun i : Fin 2 =>
                  Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                    (Fin.cast hout.symm i)) =
                fun i : Fin 2 =>
                  if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
              splitNormProduct Θ ≤ Real.sqrt (1 + c ^ 2)) ∧
      (∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ), 0 ≤ B → (∀ k, α k < β k) →
        ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1) (h3 : Θ.dim 3 = n + 1)
          (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
            (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → H ≤ B →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
              splitNormProduct Θ ≤
                Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2)) ∧
      (∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ), 0 ≤ c → 0 < h → (∀ k, α k < β k) →
        (∀ k, 0 ≤ M k) →
        ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h3 : Θ.dim 3 = n + 2)
          (hout : Θ.dim (Θ.depth + 1) = n + 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
            (∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 2) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                        (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
                  (max H
                    (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
                  (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) ∧
              splitNormProduct Θ ≤
                Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2)) := by
  /- @proof-region region.target-node.session.ea0be41cc2aa5eac begin -/
  refine ⟨?_, ?_, ?_⟩
  · exact statopia_math_node_3314998463_8a59d416
  · exact statopia_math_node_3700780020_1a3983ba
  · exact statopia_math_node_3514953829_7ded9cf3
  /- @proof-region region.target-node.session.ea0be41cc2aa5eac end -/

end
end Statlib.Imported

