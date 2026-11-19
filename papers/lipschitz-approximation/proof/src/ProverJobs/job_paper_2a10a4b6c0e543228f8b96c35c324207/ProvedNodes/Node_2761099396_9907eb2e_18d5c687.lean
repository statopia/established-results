import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2825419078_7bcd8daa_cdde6170
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2274593907_eeab0c21_95011788

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_2761099396_9907eb2e : ∀ (s : ℝ) (hs : 3 / 2 < s),
    ∃ G : ℝ, 1 ≤ G ∧
      ∀ (f : (Fin 1 → ℝ) → ℝ), LNN.holderClass 1 s 1 f →
        ∀ (J : ℕ), 1 ≤ J →
          ∃ R : LNN.FNNRep 1 (2 * 2 ^ J - 2),
            R.width ≤ W0 1 ∧ R.rho ≤ G ∧
              (∀ n : ℕ, n ≤ 2 * 2 ^ J - 2 + 1 → R.p n ≤ 10) ∧
              (∀ x ∈ unitCube 1, R.toFun x = interp0 1 (2 ^ J) f x) := by
  /- @proof-region region.target-node.session.123e386ce2478d2a begin -/
  exact statopia_math_node_2825419078_7bcd8daa
  /- @proof-region region.target-node.session.123e386ce2478d2a end -/

end

end Statlib.Imported

