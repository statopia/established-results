import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3857191264_3a2117c2 : ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n ℝ) (e1 : m' ≃ m) (e2 : n' ≃ n),
    Statlib.Imported.opNorm (A.submatrix (fun i => e1 i) (fun j => e2 j)) =
      Statlib.Imported.opNorm A := by
  /- @proof-region region.target-node.session.56fc02a747dbda00 begin -/
  intro m n m' n' _ _ _ _ _ _ A e1 e2
  have hkey : ∀ {α α' : Type} [Fintype α] [Fintype α'] (e : α' ≃ α) (w : α → ℝ),
      ‖(WithLp.toLp 2 (fun i => w (e i)) : EuclideanSpace ℝ α')‖ =
        ‖(WithLp.toLp 2 w : EuclideanSpace ℝ α)‖ := by
    intro α α' _ _ e w
    have h1 : ‖(WithLp.toLp 2 (fun i => w (e i)) : EuclideanSpace ℝ α')‖ ^ 2 =
        ∑ i : α', ‖w (e i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have h2 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ α)‖ ^ 2 = ∑ i : α, ‖w i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have h3 : ∑ i : α', ‖w (e i)‖ ^ 2 = ∑ i : α, ‖w i‖ ^ 2 :=
      Equiv.sum_comp e (fun i => ‖w i‖ ^ 2)
    have h4 : ‖(WithLp.toLp 2 (fun i => w (e i)) : EuclideanSpace ℝ α')‖ =
        Real.sqrt (∑ i : α, ‖w i‖ ^ 2) := by
      rw [← Real.sqrt_sq
        (norm_nonneg (WithLp.toLp 2 (fun i => w (e i)) : EuclideanSpace ℝ α')), h1, h3]
    have h5 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ α)‖ =
        Real.sqrt (∑ i : α, ‖w i‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℝ α)), h2]
    rw [h4, h5]
  have key : ∀ {β γ β' γ' : Type} [Fintype β] [Fintype γ] [DecidableEq γ]
      [Fintype β'] [Fintype γ'] [DecidableEq γ']
      (B : Matrix β γ ℝ) (f1 : β' ≃ β) (f2 : γ' ≃ γ),
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix ⇑f1 ⇑f2))‖
        ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖ := by
    intro β γ β' γ' _ _ _ _ _ _ B f1 f2
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro x
    set y : EuclideanSpace ℝ γ := WithLp.toLp 2 (x.ofLp ∘ ⇑f2.symm) with hy
    have hyofLp : y.ofLp = x.ofLp ∘ ⇑f2.symm := by rw [hy, WithLp.ofLp_toLp]
    have hFx : (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (B.submatrix ⇑f1 ⇑f2))) x =
        WithLp.toLp 2 ((B.mulVec y.ofLp) ∘ ⇑f1) := by
      rw [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
        Matrix.submatrix_mulVec_equiv, hyofLp]
    have hGy : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) y =
        WithLp.toLp 2 (B.mulVec y.ofLp) := by
      rw [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply]
    have hxx : ‖(LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (B.submatrix ⇑f1 ⇑f2))) x‖ =
        ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) y‖ := by
      rw [hFx, hGy]
      exact hkey f1 (B.mulVec y.ofLp)
    have hyy : ‖y‖ = ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ γ')‖ := by
      rw [hy]
      exact hkey f2.symm x.ofLp
    have hxw : ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ γ')‖ = ‖x‖ := by
      rw [WithLp.toLp_ofLp]
    calc ‖(LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (B.submatrix ⇑f1 ⇑f2))) x‖
        = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) y‖ := hxx
      _ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ y
      _ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖ * ‖x‖ := by
          rw [hyy, hxw]
  have hle : ‖LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (A.submatrix (fun i => e1 i) (fun j => e2 j)))‖
      ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := key A e1 e2
  have heq : (A.submatrix (fun i => e1 i) (fun j => e2 j)).submatrix
      (fun i => e1.symm i) (fun j => e2.symm j) = A := by
    ext i j
    simp [Matrix.submatrix_apply]
  have hge : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖
      ≤ ‖LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (A.submatrix (fun i => e1 i) (fun j => e2 j)))‖ := by
    have hk := key (A.submatrix (fun i => e1 i) (fun j => e2 j)) e1.symm e2.symm
    rw [heq] at hk
    exact hk
  exact le_antisymm hle hge
  /- @proof-region region.target-node.session.56fc02a747dbda00 end -/

end Statlib.Imported

