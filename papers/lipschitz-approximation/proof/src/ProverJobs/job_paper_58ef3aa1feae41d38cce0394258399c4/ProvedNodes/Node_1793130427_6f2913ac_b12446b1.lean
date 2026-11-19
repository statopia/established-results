import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4042412331_12f7e441_b72eaba4

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
set_option maxHeartbeats 1000000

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
theorem statopia_math_node_1793130427_6f2913ac : ∀ (S : ℕ) (Θ0 : SSNN)
    (hle : Θ0.dim 0 ≤ S) (hd : Θ0.depth = 2)
    (hdim : Θ0.dim 0 = Θ0.dim (Θ0.depth + 1))
    (hw : ∀ j, j ≤ 3 → Θ0.dim j ≤ S)
    (g : Fin S ≃ Fin (Θ0.dim 0) ⊕ Fin (S - Θ0.dim 0)),
        ∃ (Θ : SSNN) (depth_eq : Θ.depth = 2) (dim0_eq : Θ.dim 0 = S)
      (dim1_eq : Θ.dim 1 = Θ0.dim 1 + (S - Θ0.dim 0))
      (dim2_eq : Θ.dim 2 = Θ0.dim 2 + (S - Θ0.dim 0))
      (dim3_eq : Θ.dim 3 = S),
      (∀ (u : Fin S → ℝ), (∀ r : Fin (S - Θ0.dim 0), 0 ≤ u (g.symm (Sum.inr r))) →
        (∀ j : Fin (Θ0.dim 0),
          Θ.eval (fun k => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inl j)))
            = Θ0.eval (fun k => u (g.symm (Sum.inl k))) (Fin.cast hdim j)) ∧
        (∀ r : Fin (S - Θ0.dim 0),
          Θ.eval (fun k => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inr r)))
            = u (g.symm (Sum.inr r)))) ∧
      splitNormProduct Θ ≤ max 1 (splitNormProduct Θ0) := by
  /- @proof-region region.target-node.session.35b9673f6a4c8ec8 begin -/
  intro S Θ0 hle hd hdim hw g
  have hw' : ∀ j, j ≤ Θ0.depth + 1 → Θ0.dim j ≤ S := by
    intro j hj; apply hw j; omega
  obtain ⟨Θ, hdepth, hi, ho, hdim', hwide, hfactor, hnorm, hv⟩ :=
    statopia_math_node_4042412331_12f7e441.2 (Θ0.dim 0) S hle Θ0 rfl hdim.symm hw' g
  have h2 : Θ.depth = 2 := hdepth.trans hd
  have h1 : Θ.dim 1 = Θ0.dim 1 + (S - Θ0.dim 0) := hdim' 1 (by omega)
  have hh2 : Θ.dim 2 = Θ0.dim 2 + (S - Θ0.dim 0) := hdim' 2 (by omega)
  have h3 : Θ.dim 3 = S := by simpa only [h2] using ho
  refine ⟨Θ, h2, hi, h1, hh2, h3, ?_, hnorm⟩
  intro u hu
  constructor
  · intro j
    simpa only [Equiv.apply_symm_apply] using hv u hu (g.symm (Sum.inl j))
  · intro r
    simpa only [Equiv.apply_symm_apply] using hv u hu (g.symm (Sum.inr r))
  /- @proof-region region.target-node.session.35b9673f6a4c8ec8 end -/

end
end Statlib.Imported

