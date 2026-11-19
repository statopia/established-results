import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1774825358_0002c808_5224b0a3
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3319254273_82b2305c_dc755aac
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3624257611_61e7a64f_72ed62d8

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
theorem statopia_math_node_1291357368_c290945d : ∀ (d : ℕ) (hd : 1 ≤ d)
    (f : (Fin d → ℝ) → ℝ) (A : Finset (Fin d)) (hA : A.Nonempty)
    (lev : Fin d → ℕ),
    (∀ (x : Fin d → ℝ), x ∈ unitCube d →
      ULambda d A lev f x = ∑ eps : (k : Fin d) → Fin 2,
        (if ∀ k : Fin d, k ∈ A → eps k = 0 then
          DLambda d A lev f (epsVal eps) x *
            ∏ k ∈ (Finset.univ \ A : Finset (Fin d)), rhoEndpoint (eps k) (x k)
        else 0)) ∧
    (∀ (eps : (k : Fin d) → Fin 2) (x : Fin d → ℝ), x ∈ unitCube d →
      DLambda d A lev f (epsVal eps) x = tentExpansion d A lev f (epsVal eps) x) := by
  /- @proof-region region.target-node.session.cf20ccc59be3ff91 begin -/
  intro d hd f A hA lev
  exact ⟨fun x hx => statopia_math_node_3624257611_61e7a64f d hd f A hA lev x hx,
    fun eps x hx => statopia_math_node_1774825358_0002c808 d hd f A hA lev eps x hx⟩
  /- @proof-region region.target-node.session.cf20ccc59be3ff91 end -/

end

end Statlib.Imported

