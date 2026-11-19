import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.AffineCarrier_zero_affine_ssnp

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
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
set_option maxRecDepth 10000
theorem sharp_zero_serial_init : ∀ (d : ℕ) (S : ℝ),
    ∃ (p : ℕ→ℕ) (T : SSNP.Representation 0 p) (hi : p 0=d) (ho : p 1=d+1),
      SSNP.width 0 p ≤ d+1 ∧ SSNP.rho T ≤ 1 ∧
      ∀ x : Fin d→ℝ, (fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i))=Fin.cons S x := by
  /- @proof-region region.native.SerialEndcaps_sharp_zero_serial_init begin -/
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
  obtain ⟨p,T,hi,ho,hw,hn,hv⟩ := sharp_zero_affine_ssnp A (Fin.cons S (fun _=>0)) 1 zero_le_one hA
  refine ⟨p,T,hi,ho,hw.trans (by omega),hn,?_⟩
  intro x
  rw [hv]
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [A,Matrix.mulVec,dotProduct]
  · simp [A,Matrix.mulVec,dotProduct]
  /- @proof-region region.native.SerialEndcaps_sharp_zero_serial_init end -/
#print axioms sharp_zero_serial_init
end
end Statlib.Imported.SharpSerialManual

