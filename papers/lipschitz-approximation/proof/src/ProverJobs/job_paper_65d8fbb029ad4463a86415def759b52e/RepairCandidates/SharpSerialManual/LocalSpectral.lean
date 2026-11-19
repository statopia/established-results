import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3684823609_89cb1bf8_97707194

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
theorem euclidean_norm_eq_l2norm {n : Type} [Fintype n] (v : EuclideanSpace ℝ n) :
    ‖v‖=l2norm v.ofLp := by
  rw [EuclideanSpace.norm_eq]
  simp only [l2norm,Real.norm_eq_abs,sq_abs]

theorem local_opNorm_spectral {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : opNorm M=‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := by
  classical
  have hp := statopia_math_node_3684823609_89cb1bf8.1 M
  let L : EuclideanSpace ℝ n→L[ℝ]EuclideanSpace ℝ m := (Matrix.toEuclideanLin M).toContinuousLinearMap
  apply le_antisymm
  · change opNorm M≤‖L‖
    unfold opNorm
    apply Real.sSup_le
    · rintro r ⟨v,hv,rfl⟩
      apply (div_le_iff₀ (hp.2.2.1 v hv)).mpr
      have hh := L.le_opNorm (WithLp.toLp 2 v)
      change ‖(Matrix.toEuclideanLin M) (WithLp.toLp 2 v)‖≤‖L‖*‖(WithLp.toLp 2 v:EuclideanSpace ℝ n)‖ at hh
      simpa only [Matrix.toEuclideanLin_apply,euclidean_norm_eq_l2norm,WithLp.ofLp_toLp] using hh
    · exact norm_nonneg _
  · change ‖L‖≤opNorm M
    apply L.opNorm_le_bound hp.1
    intro v
    change ‖(Matrix.toEuclideanLin M) v‖≤opNorm M*‖v‖
    rw [Matrix.toEuclideanLin_apply,euclidean_norm_eq_l2norm,euclidean_norm_eq_l2norm]
    exact hp.2.2.2 v.ofLp

theorem local_matrix_reindex_le {α β α' β' : Type}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (er : α' ≃ α) (ec : β' ≃ β) (A : Matrix α β ℝ) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix er ec))‖ ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℝ β := WithLp.toLp 2 (fun j => x.ofLp (ec.symm j))
  have hy : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    change (∑ j : β, ‖x.ofLp (ec.symm j)‖ ^ 2) = ∑ j : β', ‖x.ofLp j‖ ^ 2
    exact ec.symm.sum_comp (fun j : β' => ‖x.ofLp j‖ ^ 2)
  have hout : ‖(Matrix.toEuclideanLin (A.submatrix er ec)) x‖ =
      ‖(Matrix.toEuclideanLin A) y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    change (∑ i : α', ‖∑ j : β', A (er i) (ec j) * x.ofLp j‖ ^ 2) =
      ∑ i : α, ‖∑ j : β, A i j * x.ofLp (ec.symm j)‖ ^ 2
    calc
      _ = ∑ i : α', ‖∑ j : β, A (er i) j * x.ofLp (ec.symm j)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        congr 2
        simpa only [Equiv.symm_apply_apply] using
          (ec.sum_comp (fun j : β => A (er i) j * x.ofLp (ec.symm j)))
      _ = _ := er.sum_comp (fun i : α => ‖∑ j : β, A i j * x.ofLp (ec.symm j)‖ ^ 2)
  change ‖(Matrix.toEuclideanLin (A.submatrix er ec)) x‖ ≤ _
  rw [hout, ← hy]
  exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) y

theorem local_matrix_reindex {α β α' β' : Type}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (er : α' ≃ α) (ec : β' ≃ β) (A : Matrix α β ℝ) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix er ec))‖ =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
  apply le_antisymm (local_matrix_reindex_le er ec A)
  have h := local_matrix_reindex_le er.symm ec.symm (A.submatrix er ec)
  simpa only [Matrix.submatrix_submatrix, Function.comp_def, Equiv.apply_symm_apply,
    Matrix.submatrix_id_id] using h


#print axioms local_opNorm_spectral
#print axioms local_matrix_reindex
end
end Statlib.Imported.SharpSerialManual

