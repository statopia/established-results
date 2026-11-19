import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_4228438019_0a001e36_a1d729ee

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_4087059092_f769c11a : ∀ (d : ℕ) (hd : 1 ≤ d),
    UniqueDiffOn ℝ (LNN.cube d) ∧
      ∀ (u : ℕ) (f : (Fin d → ℝ) → ℝ),
        ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) f (LNN.cube d) →
          ∀ (w : Fin d → ℕ), (∑ k, w k) ≤ u → ∀ x ∈ LNN.cube d,
            |LNN.multiDeriv w (LNN.cube d) f x| ≤
              LNN.supNormOn (LNN.cube d) (LNN.multiDeriv w (LNN.cube d) f) := by
  /- @proof-region region.target-node.session.dd4fddfedfa20a1f begin -/
  intro d hd
  have hU : UniqueDiffOn ℝ (LNN.cube d) := by
    have hconv : Convex ℝ (LNN.cube d) :=
      convex_pi (fun _ _ => convex_Icc (0 : ℝ) 1)
    have hint : (interior (LNN.cube d)).Nonempty := by
      have hopen : IsOpen (Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1)) :=
        isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
      have hsub : Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) ⊆ LNN.cube d := by
        intro g hg
        show g ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
        rw [Set.mem_univ_pi] at hg ⊢
        intro i
        exact Set.Ioo_subset_Icc_self (hg i)
      have hmem : (fun _ => (1 / 2 : ℝ)) ∈
          Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1) := by
        rw [Set.mem_univ_pi]
        intro i
        show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
        exact ⟨by norm_num, by norm_num⟩
      exact ⟨fun _ => (1 / 2 : ℝ), interior_maximal hsub hopen hmem⟩
    intro x hx
    exact uniqueDiffWithinAt_convex hconv hint (subset_closure hx)
  constructor
  · exact hU
  · intro u f hf w hw x hx
    have hcont : ContinuousOn (LNN.multiDeriv w (LNN.cube d) f) (LNN.cube d) :=
      statopia_math_node_4228438019_0a001e36 d u f hf hU w hw
    have hcomp : IsCompact (LNN.cube d) := by
      show IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1))
      exact isCompact_univ_pi (fun _ => isCompact_Icc)
    have hbdd : BddAbove ((fun y => |LNN.multiDeriv w (LNN.cube d) f y|) '' (LNN.cube d)) :=
      hcomp.bddAbove_image hcont.abs
    have hmem : |LNN.multiDeriv w (LNN.cube d) f x| ∈
        ((fun y => |LNN.multiDeriv w (LNN.cube d) f y|) '' (LNN.cube d)) :=
      ⟨x, hx, rfl⟩
    exact le_csSup hbdd hmem
  /- @proof-region region.target-node.session.dd4fddfedfa20a1f end -/

end Statlib.Imported

