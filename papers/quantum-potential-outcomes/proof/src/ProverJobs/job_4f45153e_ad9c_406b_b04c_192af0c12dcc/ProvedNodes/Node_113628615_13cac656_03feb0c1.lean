import Lean
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Vocabulary
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Base

import Mathlib.Analysis.Normed.Module.HahnBanach

namespace PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Statlib.Imported
open scoped BigOperators ComplexOrder

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

set_option autoImplicit false in
theorem statopia_math_node_113628615_13cac656 : ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (L : Submodule ℝ X) (ell : StrongDual ℝ ↥L),
    ∃ ellExt : StrongDual ℝ X,
      (∀ x : ↥L, ellExt (x : X) = ell x) ∧ ‖ellExt‖ = ‖ell‖ := by
  /- @proof-region region.external.ebe6c9367bbfd91a9f82c45a8c76eb8e begin -/
  intro X _ _ _ L ell
  exact Real.exists_extension_norm_eq L ell
  /- @proof-region region.external.ebe6c9367bbfd91a9f82c45a8c76eb8e end -/

end Statlib.Imported

