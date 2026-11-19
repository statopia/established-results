import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_2059537268_b44fa042 : ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n ℝ) (e1 : m' ≃ m) (e2 : n' ≃ n),
    matOpNorm (A.submatrix (fun i => e1 i) (fun j => e2 j)) = matOpNorm A := by
  /- @proof-region region.target-node.session.25cc795a3c5e26c5 begin -/
  intro m n m' n' _ _ _ _ _ _ A e1 e2
  have hnorm : ∀ {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b) (w : b → ℝ),
      ‖(WithLp.toLp 2 (w ∘ ⇑e) : EuclideanSpace ℝ a)‖ =
        ‖(WithLp.toLp 2 w : EuclideanSpace ℝ b)‖ := by
    intro a b _ _ e w
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [WithLp.ofLp_toLp, Function.comp_apply]
    congr 1
    exact Fintype.sum_equiv e (fun i => ‖w (e i)‖ ^ 2) (fun j => ‖w j‖ ^ 2) (fun i => rfl)
  have key : ∀ {k l k' l' : Type} [Fintype k] [Fintype l] [DecidableEq l]
      [Fintype k'] [Fintype l'] [DecidableEq l']
      (M : Matrix k l ℝ) (f1 : k' ≃ k) (f2 : l' ≃ l),
      matOpNorm (M.submatrix ⇑f1 ⇑f2) ≤ matOpNorm M := by
    intro k l k' l' _ _ _ _ _ _ M f1 f2
    unfold matOpNorm
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
    show ‖(Matrix.toEuclideanLin (M.submatrix ⇑f1 ⇑f2)) x‖ ≤
      ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) :
        EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ k)‖ * ‖x‖
    calc ‖(Matrix.toEuclideanLin (M.submatrix ⇑f1 ⇑f2)) x‖
        = ‖(WithLp.toLp 2 (M.mulVec (x.ofLp ∘ ⇑f2.symm) ∘ ⇑f1) :
            EuclideanSpace ℝ k')‖ := by
            rw [Matrix.toEuclideanLin_apply, Matrix.submatrix_mulVec_equiv]
      _ = ‖(WithLp.toLp 2 (M.mulVec (x.ofLp ∘ ⇑f2.symm)) :
            EuclideanSpace ℝ k)‖ := hnorm f1 _
      _ = ‖(Matrix.toEuclideanLin M) (WithLp.toLp 2 (x.ofLp ∘ ⇑f2.symm))‖ := by
            rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      _ = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) :
              EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ k)
            (WithLp.toLp 2 (x.ofLp ∘ ⇑f2.symm) : EuclideanSpace ℝ l)‖ := rfl
      _ ≤ ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) :
              EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ k)‖ *
            ‖(WithLp.toLp 2 (x.ofLp ∘ ⇑f2.symm) : EuclideanSpace ℝ l)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) :
              EuclideanSpace ℝ l →L[ℝ] EuclideanSpace ℝ k)‖ * ‖x‖ := by
            rw [hnorm f2.symm x.ofLp, WithLp.toLp_ofLp]
  have hsub : (A.submatrix ⇑e1 ⇑e2).submatrix ⇑e1.symm ⇑e2.symm = A := by
    ext i j
    simp [Matrix.submatrix, Equiv.apply_symm_apply]
  refine le_antisymm (key A e1 e2) ?_
  have h2 := key (A.submatrix ⇑e1 ⇑e2) e1.symm e2.symm
  rwa [hsub] at h2
  /- @proof-region region.target-node.session.25cc795a3c5e26c5 end -/

end Imported
end Statlib

