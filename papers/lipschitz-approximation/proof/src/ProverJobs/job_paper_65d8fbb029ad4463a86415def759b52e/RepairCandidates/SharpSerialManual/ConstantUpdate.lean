import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.AffineCarrier_zero_affine_ssnp

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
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

theorem sharp_constant_update (d : ℕ) (β : ℝ) :
    ∃p : ℕ→ℕ,∃T : SSNP.Representation 0 p,∃hi : p 0=d+1,∃ho : p 1=d+1,
      SSNP.width 0 p≤d+1 ∧ SSNP.rho T≤1 ∧
      ∀v : Fin (d+1)→ℝ,∀i,
        SSNP.netFun T (fun j=>v (Fin.cast hi j)) (Fin.cast ho.symm i)=
          @Fin.cons d (fun _=>ℝ) (v 0+β) (fun k=>v k.succ) i := by
  classical
  have hid : Matrix.toEuclideanLin (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)=LinearMap.id := by
    ext x i
    simp [Matrix.ofLp_toEuclideanLin_apply]
  have hn : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ))‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(Matrix.toEuclideanLin (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)) x‖≤1*‖x‖
    simp only [hid,LinearMap.id_apply,one_mul,le_refl]
  let b : Fin (d+1)→ℝ := @Fin.cons d (fun _=>ℝ) β (fun _=>0)
  obtain ⟨p,T,hi,ho,hw,hr,hf⟩ := sharp_zero_affine_ssnp
    (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) b 1 zero_le_one hn
  refine ⟨p,T,hi,ho,by simpa only [max_self] using hw,hr,?_⟩
  intro v i
  have hh := congrFun (hf v) i
  rw [Matrix.one_mulVec] at hh
  exact hh.trans (by cases i using Fin.cases <;> simp [b])
#print axioms sharp_constant_update
end
end Statlib.Imported.SharpSerialManual

