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
theorem statopia_math_node_3746690401_cb716de4 : ∀ (d : ℕ) (S : ℝ),
    ∃ (p : ℕ→ℕ) (T : SSNP.Representation 0 p) (hi : p 0=d) (ho : p 1=d+1),
      SSNP.width 0 p ≤ d+1 ∧ SSNP.rho T ≤ 1 ∧
      ∀ x : Fin d→ℝ, (fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i))=Fin.cons S x := by
  /- @proof-region region.target-node.session.5a78ecf5eae6171c begin -/
  intro d S
  classical
  let A : Matrix (Fin (d+1)) (Fin d) ℝ := fun i j=>Fin.cases 0 (fun k=>if k=j then 1 else 0) i
  have hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have hf : ∀i : Fin (d+1), (Matrix.toEuclideanLin A x).ofLp i=@Fin.cons d (fun _=>ℝ) 0 x.ofLp i := by
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [Matrix.toEuclideanLin_apply,A,Matrix.mulVec,dotProduct]
      · simp [Matrix.toEuclideanLin_apply,A,Matrix.mulVec,dotProduct]
    have hn : ‖Matrix.toEuclideanLin A x‖=‖x‖ := by
      rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      simp only [hf]
      rw [Fin.sum_univ_succ]
      simp
    simpa only [one_mul] using le_of_eq hn
  obtain ⟨p,T,hi,ho,hw,hn,hv⟩ := statopia_math_node_2337342226_c52be7b1 A (Fin.cons S (fun _=>0)) 1 zero_le_one hA
  refine ⟨p,T,hi,ho,hw.trans (by omega),hn,?_⟩
  intro x
  rw [hv]
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [A,Matrix.mulVec,dotProduct]
  · simp [A,Matrix.mulVec,dotProduct]
  /- @proof-region region.target-node.session.5a78ecf5eae6171c end -/

end

end Statlib.Imported

