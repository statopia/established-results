import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.AffineCarrier_ssnp_affine_rho_le
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalSpectral

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet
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
theorem sharp_zero_affine_ssnp : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : ℝ) (hc : 0≤c) (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤c),
    ∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=n) (hout : p 1=m),
      SSNP.width 0 p ≤ max m n ∧ SSNP.rho Theta ≤ c ∧
      ∀ x : Fin n→ℝ,
        (fun i : Fin m=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
          A.mulVec x+b := by
  /- @proof-region region.native.AffineCarrier_zero_affine_ssnp begin -/
  intro m n A b c hc hA
  let p : ℕ→ℕ := fun i=>if i=0 then n else m
  let Theta : SSNP.Representation 0 p :=
    {W:=Fin.cases A (fun i=>Fin.elim0 i),b:=Fin.cases b (fun i=>Fin.elim0 i)}
  refine ⟨p,Theta,rfl,rfl,?_,sharp_ssnp_affine_rho_le Theta c hc hA,?_⟩
  · apply Finset.sup_le
    intro k hk
    dsimp only [p]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  · intro x
    funext i
    change SSNP.netFun Theta x i = _
    simp [SSNP.netFun,SSNP.netFunAux,Fin.induction,Fin.induction.go,Theta,SSNP.affineMap]
  /- @proof-region region.native.AffineCarrier_zero_affine_ssnp end -/

#print axioms sharp_zero_affine_ssnp
end
end Statlib.Imported.SharpSerialManual

