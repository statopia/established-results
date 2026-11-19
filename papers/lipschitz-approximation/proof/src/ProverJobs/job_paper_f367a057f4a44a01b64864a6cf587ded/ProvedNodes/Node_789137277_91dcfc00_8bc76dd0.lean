import Lean
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Vocabulary
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Base

namespace PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReluNet))
open _root_.PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet
open scoped Matrix.Norms.L2Operator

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
theorem statopia_math_node_789137277_91dcfc00 : ∀ (m n : ℕ) (W : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)),
    ‖W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n)‖
      = ‖W.submatrix (⇑(I.orderEmbOfFin (rfl : I.card = I.card)))
          (⇑(J.orderEmbOfFin (rfl : J.card = J.card)))‖ := by
  /- @proof-region region.target-node.session.68cb29bae6d1386c begin -/
  intro m n W I J
  have key : ∀ (α β α' β' : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
      (A : Matrix α β ℝ) (e₁ : α' ≃ α) (e₂ : β' ≃ β),
      ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
    intro α β α' β' _ _ _ _ _ _ _ _ A e₁ e₂
    have hperm : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (u : ι' → ℝ),
        ‖(WithLp.toLp 2 (u ∘ ⇑e) : EuclideanSpace ℝ ι)‖
          = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι')‖ := by
      intro ι ι' _ _ e u
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [WithLp.ofLp_toLp]
      exact Equiv.sum_comp e (fun j => ‖u j‖ ^ 2)
    let FA : EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
    let FB : EuclideanSpace ℝ β' →L[ℝ] EuclideanSpace ℝ α' :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix e₁ e₂))
    have hA : ‖A‖ = ‖FA‖ := Matrix.l2_opNorm_def A
    have hB : ‖A.submatrix e₁ e₂‖ = ‖FB‖ := Matrix.l2_opNorm_def _
    have hFA : ∀ y : EuclideanSpace ℝ β, FA y = WithLp.toLp 2 (A.mulVec y.ofLp) := by
      intro y
      show (Matrix.toEuclideanLin A) y = WithLp.toLp 2 (A.mulVec y.ofLp)
      rw [Matrix.toEuclideanLin_apply]
    have hFB : ∀ x : EuclideanSpace ℝ β',
        FB x = WithLp.toLp 2 (A.mulVec (x.ofLp ∘ ⇑(e₂.symm)) ∘ ⇑e₁) := by
      intro x
      show (Matrix.toEuclideanLin (A.submatrix e₁ e₂)) x
        = WithLp.toLp 2 (A.mulVec (x.ofLp ∘ ⇑(e₂.symm)) ∘ ⇑e₁)
      rw [Matrix.toEuclideanLin_apply, Matrix.submatrix_mulVec_equiv]
    have h1 : ‖FB‖ ≤ ‖FA‖ := by
      refine ContinuousLinearMap.opNorm_le_bound FB (norm_nonneg FA) ?_
      intro x
      have hx : ‖(WithLp.toLp 2 (x.ofLp ∘ ⇑(e₂.symm)) : EuclideanSpace ℝ β)‖ = ‖x‖ := by
        rw [hperm (e₂.symm) x.ofLp]
      calc ‖FB x‖
          = ‖(WithLp.toLp 2 (A.mulVec (x.ofLp ∘ ⇑(e₂.symm)) ∘ ⇑e₁) : EuclideanSpace ℝ α')‖ := by
              rw [hFB]
        _ = ‖(WithLp.toLp 2 (A.mulVec (x.ofLp ∘ ⇑(e₂.symm))) : EuclideanSpace ℝ α)‖ :=
              hperm e₁ (A.mulVec (x.ofLp ∘ ⇑(e₂.symm)))
        _ = ‖FA (WithLp.toLp 2 (x.ofLp ∘ ⇑(e₂.symm)))‖ := by rw [hFA]
        _ ≤ ‖FA‖ * ‖(WithLp.toLp 2 (x.ofLp ∘ ⇑(e₂.symm)) : EuclideanSpace ℝ β)‖ :=
              FA.le_opNorm _
        _ = ‖FA‖ * ‖x‖ := by rw [hx]
    have h2 : ‖FA‖ ≤ ‖FB‖ := by
      refine ContinuousLinearMap.opNorm_le_bound FA (norm_nonneg FB) ?_
      intro y
      have hcomp : (y.ofLp ∘ ⇑e₂) ∘ ⇑(e₂.symm) = y.ofLp := by
        funext b
        simp
      have hFBx : FB (WithLp.toLp 2 (y.ofLp ∘ ⇑e₂))
          = WithLp.toLp 2 (A.mulVec y.ofLp ∘ ⇑e₁) := by
        simp only [hFB, WithLp.ofLp_toLp, hcomp]
      calc ‖FA y‖
          = ‖(WithLp.toLp 2 (A.mulVec y.ofLp) : EuclideanSpace ℝ α)‖ := by rw [hFA]
        _ = ‖(WithLp.toLp 2 (A.mulVec y.ofLp ∘ ⇑e₁) : EuclideanSpace ℝ α')‖ :=
              (hperm e₁ (A.mulVec y.ofLp)).symm
        _ = ‖FB (WithLp.toLp 2 (y.ofLp ∘ ⇑e₂))‖ := by rw [hFBx]
        _ ≤ ‖FB‖ * ‖(WithLp.toLp 2 (y.ofLp ∘ ⇑e₂) : EuclideanSpace ℝ β')‖ := FB.le_opNorm _
        _ = ‖FB‖ * ‖y‖ := by rw [hperm e₂ y.ofLp]
    rw [hA, hB]
    exact le_antisymm h1 h2
  have hkey := key (↥I) (↥J) (Fin I.card) (Fin J.card)
    (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n))
    (I.orderIsoOfFin rfl).toEquiv (J.orderIsoOfFin rfl).toEquiv
  have hrow : (Subtype.val : ↥I → Fin m) ∘ ⇑((I.orderIsoOfFin rfl).toEquiv)
      = ⇑(I.orderEmbOfFin (rfl : I.card = I.card)) := by
    funext i
    simpa using Finset.coe_orderIsoOfFin_apply I rfl i
  have hcol : (Subtype.val : ↥J → Fin n) ∘ ⇑((J.orderIsoOfFin rfl).toEquiv)
      = ⇑(J.orderEmbOfFin (rfl : J.card = J.card)) := by
    funext i
    simpa using Finset.coe_orderIsoOfFin_apply J rfl i
  have hmat : (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n)).submatrix
      ⇑((I.orderIsoOfFin rfl).toEquiv) ⇑((J.orderIsoOfFin rfl).toEquiv)
      = W.submatrix ⇑(I.orderEmbOfFin (rfl : I.card = I.card))
          ⇑(J.orderEmbOfFin (rfl : J.card = J.card)) := by
    rw [Matrix.submatrix_submatrix, hrow, hcol]
  rw [← hkey, hmat]
  /- @proof-region region.target-node.session.68cb29bae6d1386c end -/

end Statlib.Imported

