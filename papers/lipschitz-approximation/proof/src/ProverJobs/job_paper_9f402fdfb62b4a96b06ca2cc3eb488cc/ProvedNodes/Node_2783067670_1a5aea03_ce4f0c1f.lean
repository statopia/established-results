import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.SquareBridge

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2783067670_1a5aea03 : ∀ (D : ℕ) (hD : 1 ≤ D),
    ∃ Θ : Net D, ∃ (hout : Θ.dim (D + 1) = 1),
      Θ.dim 0 = 1 ∧
      (∀ l, l ≤ D + 1 → Θ.dim l ≤ 3) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Θ.eval (fun _ : Fin (Θ.dim 0) => t) (Fin.cast hout.symm (0 : Fin 1))
          = PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicSquareInterp
              D t) ∧
      rho Θ ≤ Real.sqrt (2 * Real.exp 1) := by
  /- @proof-region region.target-node.session.4d8e5f14f2e7f35c begin -/
  intro D hD
  obtain ⟨A, hH, hp0, _hp, hout, hwidth, hreal, _hG, hrho, _rest⟩ :=
    PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.paper_5a2a9ed20cb24557815b594d27203e7e D hD
  subst D
  refine ⟨SquareBridge.convert A, hout, hp0, hwidth, ?_, ?_⟩
  · intro t ht
    rw [SquareBridge.eval_eq]
    exact (hreal t ht _).trans (SquareBridge.interp_eq A.H hD t ht)
  · rw [SquareBridge.rho_eq A hout]
    exact hrho
  /- @proof-region region.target-node.session.4d8e5f14f2e7f35c end -/

end Statlib.Imported

