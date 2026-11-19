import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_170812743_d2fc8c78 : ∀ (m n m' n' : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) ≤ 4)
    (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g),
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix f g))‖ ≤ 2 := by
  /- @proof-region region.target-node.session.ac5af2222ccad3ba begin -/
  classical
  intro m n m' n' A hA f g hf hg
  have hsub : (∑ i : Fin m', ∑ j : Fin n', (A (f i) (g j)) ^ 2) ≤ 4 := by
    apply le_trans ?_ hA
    calc (∑ i : Fin m', ∑ j : Fin n', (A (f i) (g j)) ^ 2)
        ≤ ∑ i : Fin m', ∑ j : Fin n, (A (f i) j) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hs : (∑ j ∈ (Finset.univ : Finset (Fin n')).image g, (A (f i) j)^2) =
              ∑ j : Fin n', (A (f i) (g j))^2 := Finset.sum_image (fun a _ b _ h => hg h)
          rw [← hs]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
          have hs : (∑ i ∈ (Finset.univ : Finset (Fin m')).image f, ∑ j : Fin n, (A i j)^2) =
              ∑ i : Fin m', ∑ j : Fin n, (A (f i) j)^2 := Finset.sum_image (fun a _ b _ h => hf h)
          rw [← hs]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
  have hx : (∑ j : Fin n', x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hmv : ∀ i : Fin m', ((A.submatrix f g).mulVec x.ofLp i) ^ 2 ≤
      (∑ j : Fin n', (A (f i) (g j)) ^ 2) * ‖x‖ ^ 2 := by
    intro i
    simpa only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, hx] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n'))
        (fun j => A (f i) (g j)) (fun j => x.ofLp j)
  have hsq : ‖(Matrix.toEuclideanLin (A.submatrix f g)) x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (∑ i : Fin m', ‖((Matrix.toEuclideanLin (A.submatrix f g)) x).ofLp i‖ ^ 2)
        ≤ ∑ i : Fin m', (∑ j : Fin n', (A (f i) (g j)) ^ 2) * ‖x‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs, sq_abs, Matrix.ofLp_toEuclideanLin_apply]
          exact hmv i
      _ = (∑ i : Fin m', ∑ j : Fin n', (A (f i) (g j)) ^ 2) * ‖x‖ ^ 2 := by
          rw [Finset.sum_mul]
      _ ≤ 4 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hsub (sq_nonneg _)
      _ = (2 * ‖x‖) ^ 2 := by ring
  have h := abs_le_of_sq_le_sq hsq (by positivity : (0 : ℝ) ≤ 2 * ‖x‖)
  simpa only [abs_of_nonneg (norm_nonneg _)] using h
  /- @proof-region region.target-node.session.ac5af2222ccad3ba end -/

end

end Statlib.Imported

