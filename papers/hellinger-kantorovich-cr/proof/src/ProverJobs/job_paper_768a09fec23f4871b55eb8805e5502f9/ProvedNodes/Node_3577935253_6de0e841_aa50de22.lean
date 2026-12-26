import Lean
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Vocabulary
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Base

import Mathlib.Analysis.Calculus.Rademacher

namespace PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9
open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported

open MeasureTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3577935253_6de0e841 : ∀ (n : ℕ) (hn : 1 ≤ n) (f : HKSpace n → ℝ)
    (hf : ∃ C : NNReal, LipschitzWith C f),
    ∀ᵐ (x : HKSpace n) ∂volume, DifferentiableAt ℝ f x := by
  /- @proof-region region.external.df6d64b2dd8fd716e7a74bfe5ee99302 begin -/
  intro n _ f hf
  obtain ⟨C, hC⟩ := hf
  exact hC.ae_differentiableAt_of_real (μ := volume)
  /- @proof-region region.external.df6d64b2dd8fd716e7a74bfe5ee99302 end -/

end

end Statlib.Imported

