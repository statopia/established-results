import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2337342226_c52be7b1_61c49037
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_1912291213_5faf8874 : ∀ (d : ℕ) (w : Fin d → ℝ) (b C : ℝ) (hC : 0 ≤ C) (hw : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (fun (_ : Fin 1) (j : Fin d) => w j))‖ ≤ C),
    ∃ (p : ℕ → ℕ) (T : SSNP.Representation 0 p)
      (hin : p 0=d+1) (hout : p 1=d+1),
      SSNP.width 0 p ≤ d+1 ∧ SSNP.rho T ≤ 1+C ∧
      ∀ v : Fin (d+1) → ℝ,
        (fun i => SSNP.netFun T (fun j => v (Fin.cast hin j)) (Fin.cast hout.symm i)) =
          Fin.cons (v 0 + (∑ j : Fin d, w j * v (Fin.succ j)) + b) (fun j => v (Fin.succ j)) := by
  /- @proof-region region.target-node.session.b4a0d31b1898070e begin -/
  intro d w b C hC hw
  classical
  let B : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j =>
    if i=0 then Fin.cases 0 w j else 0
  let A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := 1+B
  let Fw := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (fun (_ : Fin 1) (j : Fin d) => w j))
  let FB := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)
  have hB : ‖FB‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro x
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => x.ofLp j.succ)
    have hy : ‖y‖ ≤ ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.norm_sq_eq, y, Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hFB : ∀ i : Fin (d+1), (FB x).ofLp i =
        if i=0 then ∑ j : Fin d, w j*x.ofLp j.succ else 0 := by
      intro i
      change Matrix.mulVec B x.ofLp i = _
      simp only [Matrix.mulVec,dotProduct,B]
      by_cases hi : i=0 <;> simp [hi,Fin.sum_univ_succ]
    have hFw : ∀ i : Fin 1, (Fw y).ofLp i = ∑ j : Fin d, w j*x.ofLp j.succ := by
      intro i
      rfl
    have hout : ‖FB x‖ = ‖Fw y‖ := by
      rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      simp only [hFB,hFw,Real.norm_eq_abs,sq_abs]
      rw [Fin.sum_univ_succ]
      simp
    rw [hout]
    exact (Fw.le_opNorm y).trans (mul_le_mul hw hy (norm_nonneg _) hC)
  let FI := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ))
  have hi : FI = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d+1))) := by
    ext x i
    simp [FI,Matrix.toEuclideanLin_apply]
  have hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ 1+C := by
    have ha : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) = FI+FB := by
      ext x i
      simp [A,FI,FB,Matrix.toEuclideanLin_apply,Matrix.add_mulVec]
    rw [ha]
    exact (norm_add_le FI FB).trans (add_le_add (by rw [hi]; exact ContinuousLinearMap.norm_id_le) hB)
  let bv : Fin (d+1) → ℝ := Fin.cons b (fun _ => 0)
  obtain ⟨p,T,hin,hout,hwidth,hnorm,hval⟩ := statopia_math_node_2337342226_c52be7b1 A bv (1+C) (by linarith) hA
  refine ⟨p,T,hin,hout,?_,hnorm,?_⟩
  · simpa only [max_self] using hwidth
  · intro v
    rw [hval]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [A,B,bv,Matrix.add_mulVec,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    · simp [A,B,bv,Matrix.add_mulVec,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  /- @proof-region region.target-node.session.b4a0d31b1898070e end -/

end

end Statlib.Imported

