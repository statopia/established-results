import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1950561857_42d8a209_d287998d
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3506223782_39e7e479_87806a89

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
theorem statopia_math_node_1292355002_04a03b6e : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f) (w : Fin d → ℕ) (q : ℝ)
    (hq_pos : 0 < q) (hq_lt_two : q < 2)
    (hq_s : ((∑ j : Fin d, w j : ℕ) : ℝ) + q < s)
    (k : Fin d) (t : ℝ) (ht : |t| ≤ 1) (y : Fin d → ℝ)
    (hy : y ∈ unitCube d)
    (hy_neg : (fun j : Fin d => if j = k then y j - t else y j) ∈ unitCube d)
    (hy_pos : (fun j : Fin d => if j = k then y j + t else y j) ∈ unitCube d),
    |partialDeriv w f y
        - (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j)
        - (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j)|
      ≤ |t| ^ q := by
  /- @proof-region region.target-node.session.687e7f8b75a11bd4 begin -/
  intro d hd s hs f hf w q hq_pos hq_lt_two hq_s k t ht y hy hy_neg hy_pos
  have hinc : ∀ (p : ℝ), 0 < p → p ≤ 1 → ((∑ j : Fin d, w j : ℕ) : ℝ) + p < s →
      ∀ (z z' : Fin d → ℝ), z ∈ unitCube d → z' ∈ unitCube d →
        ∀ (u : ℝ), |u| ≤ 1 → z' = (fun j : Fin d => if j = k then z j + u else z j) →
          |partialDeriv w f z' - partialDeriv w f z| ≤ |u| ^ p := by
    intro p hp_pos hp_le_one hp_s z z' hz hz' u hu hzz'
    exact statopia_math_node_1950561857_42d8a209 d hd s hs f hf w p hp_pos hp_le_one hp_s k u hu z z' hz hz' hzz'
  by_cases hq1 : q ≤ 1
  · have hA0 : |partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j) - partialDeriv w f y| ≤ |t| ^ q := by
      have h := hinc q hq_pos hq1 hq_s y (fun j : Fin d => if j = k then y j - t else y j) hy hy_neg (-t) (by simpa using ht)
        (by ext j; by_cases hjk : j = k <;> simp [hjk, sub_eq_add_neg])
      simpa only [abs_neg] using h
    have hB0 : |partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j) - partialDeriv w f y| ≤ |t| ^ q := by
      have h := hinc q hq_pos hq1 hq_s y (fun j : Fin d => if j = k then y j + t else y j) hy hy_pos t ht
        (by ext j; by_cases hjk : j = k <;> simp [hjk])
      exact h
    have hA : |partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j)| ≤ |t| ^ q := by
      rw [abs_sub_comm]; exact hA0
    have hB : |partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j)| ≤ |t| ^ q := by
      rw [abs_sub_comm]; exact hB0
    have hsplit : partialDeriv w f y - (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j) - (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j)
        = (1 / 2) * (partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j))
          + (1 / 2) * (partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j)) := by
      ring
    rw [hsplit]
    calc |(1 / 2) * (partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j)) + (1 / 2) * (partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j))|
        ≤ |(1 / 2) * (partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j))| + |(1 / 2) * (partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j))| := abs_add_le _ _
      _ = (1 / 2) * |partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j)| + (1 / 2) * |partialDeriv w f y - partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j)| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      _ ≤ (1 / 2) * |t| ^ q + (1 / 2) * |t| ^ q := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hA (by norm_num)
          · exact mul_le_mul_of_nonneg_left hB (by norm_num)
      _ = |t| ^ q := by ring
  · exact statopia_math_node_3506223782_39e7e479 d hd s hs f hf w q hq_pos (not_le.mp hq1) hq_lt_two hq_s k t ht y hy hy_neg hy_pos
  /- @proof-region region.target-node.session.687e7f8b75a11bd4 end -/

end
end Statlib.Imported

