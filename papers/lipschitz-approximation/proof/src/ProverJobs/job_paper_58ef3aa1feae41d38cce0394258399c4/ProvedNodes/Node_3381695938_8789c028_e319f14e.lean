import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_3381695938_8789c028 : ∀ (p q : ℕ) (A : Matrix (Fin p) (Fin q) ℝ),
      matOpNorm A ≤ ∑ i : Fin p, ∑ j : Fin q, |A i j| := by
  /- @proof-region region.target-node.session.4694acf6a04403fc begin -/
  intro p q A
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) ?_
  intro x
  rw [LinearMap.coe_toContinuousLinearMap']
  have key : ∀ y : EuclideanSpace ℝ (Fin p), ‖y‖ ≤ ∑ i : Fin p, ‖y.ofLp i‖ := by
    intro y
    have hnn : (0 : ℝ) ≤ ∑ i : Fin p, ‖y.ofLp i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hsq : ‖y‖ ^ 2 ≤ (∑ i : Fin p, ‖y.ofLp i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
    nlinarith [norm_nonneg y, hnn]
  have hcoord : ∀ i : Fin p,
      ‖((Matrix.toEuclideanLin A) x).ofLp i‖ ≤ ∑ j : Fin q, |A i j| * ‖x‖ := by
    intro i
    have hrow : ((Matrix.toEuclideanLin A) x).ofLp i = ∑ j : Fin q, A i j * x.ofLp j := by
      rw [Matrix.ofLp_toEuclideanLin_apply]
      rfl
    rw [hrow]
    calc ‖∑ j : Fin q, A i j * x.ofLp j‖
        ≤ ∑ j : Fin q, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin q, |A i j| * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hx : ‖x.ofLp j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
          calc ‖A i j * x.ofLp j‖ = |A i j| * ‖x.ofLp j‖ := by
                rw [norm_mul, Real.norm_eq_abs]
            _ ≤ |A i j| * ‖x‖ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  calc ‖(Matrix.toEuclideanLin A) x‖
      ≤ ∑ i : Fin p, ‖((Matrix.toEuclideanLin A) x).ofLp i‖ := key _
    _ ≤ ∑ i : Fin p, ∑ j : Fin q, |A i j| * ‖x‖ := Finset.sum_le_sum fun i _ => hcoord i
    _ = (∑ i : Fin p, ∑ j : Fin q, |A i j|) * ‖x‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
  /- @proof-region region.target-node.session.4694acf6a04403fc end -/

end
end Statlib.Imported

