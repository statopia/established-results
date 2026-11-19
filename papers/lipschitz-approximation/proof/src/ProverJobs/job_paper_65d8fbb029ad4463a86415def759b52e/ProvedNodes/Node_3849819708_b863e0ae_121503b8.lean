import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1549661607_58b3b237_ac612b35
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_4172433444_add9eb5e_8fddf691
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e



open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3849819708_b863e0ae : ∀ (d W W0 D0 L : ℕ) (G : ℝ) (N : ReLUNet W0 D0)
    (hd : 1 ≤ d) (hW : 1 ≤ W) (hW0 : W0 ≤ W) (hD0 : 1 ≤ D0) (hD0L : D0 ≤ L)
    (hrho : N.rho d ≤ G),
    ∃ N' : ReLUNet W L,
      (∀ x ∈ unitCube d, netFun N' x = netFun N x) ∧ N'.rho d ≤ G := by
  /- @proof-region region.target-node.session.85887a22521a75fe begin -/
  intro d W W0 D0 L G N hd hW hW0 hD0 hD0L hrho
  obtain ⟨Nw, hNw_fun, hNw_rho⟩ :=
    statopia_math_node_4172433444_add9eb5e d W0 W D0 N hW0
  obtain ⟨N', hN'fun, hN'rho⟩ :=
    statopia_math_node_1549661607_58b3b237 d W D0 L Nw hd hW hD0 hD0L
  exact ⟨N', fun x hx => (hN'fun x hx).trans (hNw_fun x),
    hN'rho.trans (hNw_rho.trans hrho)⟩
  /- @proof-region region.target-node.session.85887a22521a75fe end -/

end Statlib.Imported
end

