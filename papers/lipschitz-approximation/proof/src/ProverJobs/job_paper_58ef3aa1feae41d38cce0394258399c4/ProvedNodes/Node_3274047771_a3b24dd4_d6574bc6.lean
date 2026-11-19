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
theorem statopia_math_node_3274047771_a3b24dd4 : ∀ (m n m' n' : Type*) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = matOpNorm A := by
  /- @proof-region region.target-node.session.b8963bdb800805ba begin -/
  intro m n m' n' _ _ _ _ _ _ e e' A
  set fA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) with hfA
  set fB : EuclideanSpace ℝ n' →L[ℝ] EuclideanSpace ℝ m' :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) with hfB
  change ‖fB‖ = ‖fA‖
  set τm : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e with hτm
  set τn : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e' with hτn
  have key : fB = τm.toLinearIsometry.toContinuousLinearMap.comp
      (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap) := by
    refine ContinuousLinearMap.ext (fun y => ?_)
    refine WithLp.ofLp_injective 2 ?_
    have hy : (τn.symm y).ofLp = fun (j : n) => y.ofLp (e' j) := by
      rw [hτn, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
      rfl
    have hL : (fB y).ofLp
        = fun (i' : m') => ∑ j' : n', A (e.symm i') (e'.symm j') * y.ofLp j' := by
      show ((Matrix.toEuclideanLin fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) y).ofLp = _
      rw [Matrix.ofLp_toEuclideanLin_apply]
      funext i'
      rfl
    have hR : ((τm.toLinearIsometry.toContinuousLinearMap.comp
        (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap)) y).ofLp
        = fun (i' : m') => ∑ j' : n', A (e.symm i') (e'.symm j') * y.ofLp j' := by
      have h1 : (τm.toLinearIsometry.toContinuousLinearMap.comp
          (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap)) y
          = τm (fA (τn.symm y)) := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        rfl
      rw [h1]
      have h2 : (τm (fA (τn.symm y))).ofLp
          = fun (i' : m') => (fA (τn.symm y)).ofLp (e.symm i') := by
        rw [hτm, LinearIsometryEquiv.piLpCongrLeft_apply]
        rfl
      rw [h2]
      have h3 : (fA (τn.symm y)).ofLp = A.mulVec (fun (j : n) => y.ofLp (e' j)) := by
        show ((Matrix.toEuclideanLin A) (τn.symm y)).ofLp = _
        rw [Matrix.ofLp_toEuclideanLin_apply, hy]
      rw [h3]
      funext i'
      have hmv : (A.mulVec (fun (j : n) => y.ofLp (e' j))) (e.symm i')
          = ∑ j : n, A (e.symm i') j * y.ofLp (e' j) := by
        rfl
      rw [hmv, ← Equiv.sum_comp e'.symm (fun j : n => A (e.symm i') j * y.ofLp (e' j))]
      simp
    rw [hL, hR]
  rw [key]
  have hstat : ∀ g : EuclideanSpace ℝ n' →L[ℝ] EuclideanSpace ℝ m,
      ‖τm.toLinearIsometry.toContinuousLinearMap.comp g‖ = ‖g‖ := by
    intro g
    refine ContinuousLinearMap.opNorm_ext
      (f := τm.toLinearIsometry.toContinuousLinearMap.comp g) (g := g) (fun y => ?_)
    have h1 : τm.toLinearIsometry.toContinuousLinearMap (g y) = τm (g y) := rfl
    rw [ContinuousLinearMap.comp_apply, h1]
    exact LinearIsometryEquiv.norm_map τm (g y)
  rw [hstat]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv fA τn.symm
  /- @proof-region region.target-node.session.b8963bdb800805ba end -/

end
end Statlib.Imported

