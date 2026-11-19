import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_174454146_20e659b2_444488aa
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1945484223_1289af9b_954ba9df
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2549644642_708d9ccb_8cc305b8
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_4255222094_84e0ad81_715368b0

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
theorem statopia_math_node_1867995974_732b33b8 : ∀ (d m L : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (N : Fin m → LNN.FNNRep d L) (a : Fin m → ℝ),
    ∃ M : LNN.FNNRep d L,
      (∀ x ∈ LNN.cube d, M.toFun x = ∑ j : Fin m, a j * (N j).toFun x) ∧
      M.width ≤ (∑ j : Fin m, (N j).width) + m ∧
      (∀ l ∈ Finset.range (L + 1),
        M.ssnpLayer l ≤
          (∑ j : Fin m, max 1 |a j|) * (⨆ j : Fin m, (N j).ssnpLayer l)) ∧
      M.rho ≤
        (∑ j : Fin m, max 1 |a j|) *
          ∏ l ∈ Finset.range (L + 1), (⨆ j : Fin m, (N j).ssnpLayer l) := by
  /- @proof-region region.target-node.session.8db30f047e7f8c32 begin -/
  intro d m L hd hm N a
  cases L with
  | zero => exact statopia_math_node_1945484223_1289af9b d m hd hm N a
  | succ k => exact statopia_math_node_4255222094_84e0ad81 d m k hd hm N a
  /- @proof-region region.target-node.session.8db30f047e7f8c32 end -/

end

end Statlib.Imported

