import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2261038086_945f5876 : ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ),
    Statlib.Imported.opNorm A = ‖A‖ := by
  /- @proof-region region.target-node.session.290082cd4cf686d1 begin -/
  intro m n _ _ _ A
  set F : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) with hF
  have hFapply : ∀ x : EuclideanSpace ℝ n, F x = (Matrix.toEuclideanLin A) x := fun x => rfl
  have hnorm : ‖A‖ = ‖F‖ := by
    rw [Matrix.l2_opNorm_def]
    rfl
  have hop : Statlib.Imported.opNorm A
      = sSup ((fun x : EuclideanSpace ℝ n => ‖F x‖) '' Metric.sphere (0 : EuclideanSpace ℝ n) 1) := by
    simp only [Statlib.Imported.opNorm]
    congr 1
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simpa [Metric.sphere, dist_eq_norm] using hx, congrArg norm (hFapply x)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simpa [Metric.sphere, dist_eq_norm] using hx, congrArg norm (hFapply x)⟩
  rw [hop, ContinuousLinearMap.sSup_sphere_eq_norm, hnorm]

  /- @proof-region region.target-node.session.290082cd4cf686d1 end -/

end Statlib.Imported
end

