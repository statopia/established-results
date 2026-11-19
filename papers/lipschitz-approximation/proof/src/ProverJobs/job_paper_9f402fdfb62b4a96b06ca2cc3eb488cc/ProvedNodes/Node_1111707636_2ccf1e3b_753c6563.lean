import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1111707636_2ccf1e3b : ∀ (r p q : ℕ) (M : Matrix (Fin r) (Fin p) ℝ) (N : Matrix (Fin p) (Fin q) ℝ)
    (I : Finset (Fin r)) (J : Finset (Fin q)),
    subOpNorm (M * N) I J ≤
      subOpNorm M I (Finset.univ : Finset (Fin p)) *
        subOpNorm N (Finset.univ : Finset (Fin p)) J := by
  /- @proof-region region.target-node.session.647e506eb91dab7a begin -/
  intro r p q M N I J
  classical
  let hA : Matrix ↥I ↥(Finset.univ : Finset (Fin p)) ℝ := fun i j => M i j
  let hB : Matrix ↥(Finset.univ : Finset (Fin p)) ↥J ℝ := fun i j => N i j
  have hsum : ∀ (i : ↥I) (j : ↥J),
      (∑ x : ↥(Finset.univ : Finset (Fin p)), M i ↑x * N ↑x j)
        = ∑ k : Fin p, M i k * N k j := by
    intro i j
    exact (Equiv.sum_comp
      ({ toFun := fun x : ↥(Finset.univ : Finset (Fin p)) => x.1
         invFun := fun k => ⟨k, Finset.mem_univ k⟩
         left_inv := fun x => rfl
         right_inv := fun k => rfl } : ↥(Finset.univ : Finset (Fin p)) ≃ Fin p)
      (fun k : Fin p => M i k * N k j))
  have hmat : hA * hB = fun (i : ↥I) (j : ↥J) => (M * N) i j := by
    funext i j
    simp only [hA, hB, Matrix.mul_apply, hsum i j]
  have hcomp : Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => (M * N) i j)
      = Matrix.toEuclideanLin hA ∘ₗ Matrix.toEuclideanLin hB := by
    rw [← hmat]
    refine LinearMap.ext (fun v => ?_)
    refine (WithLp.ofLp_injective 2) ?_
    rw [LinearMap.comp_apply, Matrix.ofLp_toEuclideanLin_apply,
      Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply,
      Matrix.mulVec_mulVec]
  have hCLM : LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin hA ∘ₗ Matrix.toEuclideanLin hB)
      = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin hA)).comp
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin hB)) := by
    ext v
    rfl
  have h1 : subOpNorm (M * N) I J
      = ‖LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => (M * N) i j))‖ := by
    unfold subOpNorm
    rfl
  have hMs : subOpNorm M I (Finset.univ : Finset (Fin p))
      = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin hA)‖ := by
    unfold subOpNorm
    rfl
  have hNs : subOpNorm N (Finset.univ : Finset (Fin p)) J
      = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin hB)‖ := by
    unfold subOpNorm
    rfl
  calc subOpNorm (M * N) I J
      = ‖LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => (M * N) i j))‖ := h1
    _ = ‖LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin hA ∘ₗ Matrix.toEuclideanLin hB)‖ := by rw [hcomp]
    _ = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin hA)).comp
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin hB))‖ := by rw [hCLM]
    _ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin hA)‖ *
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin hB)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = subOpNorm M I (Finset.univ : Finset (Fin p)) *
        subOpNorm N (Finset.univ : Finset (Fin p)) J := by rw [hMs, hNs]
  /- @proof-region region.target-node.session.647e506eb91dab7a end -/

end Statlib.Imported

