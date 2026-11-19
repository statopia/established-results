import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1473930285_81eec7d7_94e9f955
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1835118355_eaf04df1_8edf3f58
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_837033900_12025429_65a6a2ad

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3492451661_41f598e4 : ∀ (ns d D : ℕ) (N : Net d D) (E : ℕ)
    (cont : Net ns E) (γ P : ℝ) (hγ : 0 ≤ γ) (hrho : N.rho ≤ γ)
    (hcont : ∀ I0 : Finset (Finset (Fin ns)), cont.rhoAux I0 ≤ P) (hP : 0 ≤ P),
    ∃ (E' : ℕ) (A : Net (ns + d) E'),
      E' = E + (D + 1) ∧
      A.width ≤ max cont.width (ns + N.width) ∧
      (∀ (hns : 0 < ns) (y : Fin (ns + d) → ℝ) (v : ℝ),
        (∀ k : Fin ns, 0 ≤ y (Fin.castAdd d k)) →
        0 ≤ y (Fin.castAdd d ⟨0, hns⟩) + v →
        N.eval (fun j : Fin d => y (Fin.natAdd ns j)) = v →
        A.eval y = cont.eval (fun k : Fin ns =>
          if k = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v
          else y (Fin.castAdd d k))) ∧
      (∀ I0 : Finset (Finset (Fin (ns + d))), A.rhoAux I0 ≤ (1 + γ) * P) := by
  /- @proof-region region.target-node.session.9353d8f18969652f begin -/
  intro ns d D N E cont γ P hγ hrho hcont hP
  by_cases hpos : 0 < N.rho
  · exact statopia_math_node_837033900_12025429 ns d D N E cont γ P hγ hpos hrho hcont hP
  · exact statopia_math_node_1835118355_eaf04df1 ns d D N E cont γ P hγ
      (le_of_not_gt hpos) hcont hP
  /- @proof-region region.target-node.session.9353d8f18969652f end -/

end Statlib.Imported

