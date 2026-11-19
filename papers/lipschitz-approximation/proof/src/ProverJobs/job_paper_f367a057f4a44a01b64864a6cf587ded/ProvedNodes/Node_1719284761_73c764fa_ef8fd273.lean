import Lean
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Vocabulary
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Base
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.ProvedNodes.Node_2914585392_f144ec1f_01c17129
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.ProvedNodes.Node_3499613330_f1f52e99_27d6a4cb
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.ExternalNodes.Node_d5ef3f91a62343dfb5af

namespace PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReluNet))
open _root_.PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1719284761_73c764fa : ∀ (D : ℕ) (p : ℕ → ℕ) (d : ℕ)
    (R : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)
    (hD : 1 ≤ D) (hout : p (D + 1) = 1),
    (∀ v : Fin (p 0) → ℝ,
        (⟨R.W, R.b⟩ : ReluNet d D p).eval hout v
          = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun R v
              ⟨0, by rw [hout]; exact Nat.one_pos⟩) ∧
      (∀ k : Fin (D + 1),
        (⟨R.W, R.b⟩ : ReluNet d D p).ssnpFactor k
          = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp R k) := by
  /- @proof-region region.target-node.session.71e1a8774fa23a3e begin -/
  intro D p d R hD hout
  exact ⟨fun v => statopia_math_node_3499613330_f1f52e99 D p d R hout v,
    fun k => statopia_math_node_2914585392_f144ec1f D p d R hout k⟩
  /- @proof-region region.target-node.session.71e1a8774fa23a3e end -/

end Statlib.Imported

