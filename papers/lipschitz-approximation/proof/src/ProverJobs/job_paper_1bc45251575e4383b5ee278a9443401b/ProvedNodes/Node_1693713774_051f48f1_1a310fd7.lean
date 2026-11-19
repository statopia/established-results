import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base

namespace PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported
open scoped Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Matrix

set_option autoImplicit false in
theorem statopia_math_node_1693713774_051f48f1 : ∀ {ι κ lam : Type*}
    [Fintype ι] [Fintype κ] [Fintype lam] [DecidableEq κ] [DecidableEq lam]
    (X : Matrix ι κ ℝ) (Y : Matrix κ lam ℝ),
    matOpNorm (X * Y) ≤ matOpNorm X * matOpNorm Y := by
  /- @proof-region region.target-node.session.b28d90070761c423 begin -/
  intro ι κ lam _ _ _ _ _ X Y
  show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) (X * Y))‖
      ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) X)‖
        * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) Y)‖
  have hmul : Matrix.toEuclideanLin (𝕜 := ℝ) (X * Y) =
      (Matrix.toEuclideanLin (𝕜 := ℝ) X).comp (Matrix.toEuclideanLin (𝕜 := ℝ) Y) := by
    ext v
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
  have hcomp :
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) (X * Y)) =
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) X)).comp
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) Y)) := by
    rw [hmul]
    ext v
    simp [LinearMap.comp_apply]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _
  /- @proof-region region.target-node.session.b28d90070761c423 end -/

end Statlib.Imported

