import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Vocabulary
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base

import Mathlib.Analysis.Calculus.Rademacher

namespace PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa
open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported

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
theorem statopia_math_node_3000388346_0f0f8d56 : ∀ (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (s : Set (HKSpace n)) (hs : IsOpen s)
    (f : HKSpace n → HKSpace k) (L : NNReal) (hf : LipschitzOnWith L f s),
    ∀ᵐ x : HKSpace n ∂((volume : Measure (HKSpace n)).restrict s),
      DifferentiableWithinAt ℝ f s x := by
  /- @proof-region region.external.dba36bb3f15bc2d7792dc92f1ae06363 begin -/
  intro n k hn hk s hs f L hf
  exact hf.ae_differentiableWithinAt (μ := (volume : Measure (HKSpace n))) hs.measurableSet
  /- @proof-region region.external.dba36bb3f15bc2d7792dc92f1ae06363 end -/

end

end Statlib.Imported

