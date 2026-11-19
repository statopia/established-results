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
theorem sharp_zero_serial_readout : ∀ (d : ℕ) (S : ℝ),
    ∃ (p : ℕ→ℕ) (T : SSNP.Representation 0 p) (hi : p 0=d+1) (ho : p 1=1),
      SSNP.width 0 p ≤ d+1 ∧ SSNP.rho T ≤ 1 ∧
      ∀ x : Fin (d+1)→ℝ, SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0)=x 0+S := by
  /- @proof-region region.native.SerialEndcaps_sharp_zero_serial_readout begin -/
  intro d S
  classical
  let A : Matrix (Fin 1) (Fin (d+1)) ℝ := fun _ j=>if j=0 then 1 else 0
  have hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have hn : ‖Matrix.toEuclideanLin A x‖^2 ≤ ‖x‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      simp only [Matrix.ofLp_toEuclideanLin_apply,Matrix.mulVec,dotProduct,A]
      simp
      rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j hj=>sq_nonneg _))
    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
  obtain ⟨p,T,hi,ho,hw,hn,hv⟩ := sharp_zero_affine_ssnp A (fun _=>S) 1 zero_le_one hA
  refine ⟨p,T,hi,ho,hw.trans (by omega),hn,?_⟩
  intro x
  have hh := congrFun (hv x) 0
  simpa [A,Matrix.mulVec,dotProduct] using hh
  /- @proof-region region.native.SerialEndcaps_sharp_zero_serial_readout end -/
#print axioms sharp_zero_serial_readout
end
end Statlib.Imported.SharpSerialManual

