import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalTrimExecution
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalTrimNorm

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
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
local notation "RNet" => PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet

theorem local_to_relu (d W D : ℕ) (hd : 1≤d) (hdW : d≤W) (hD : 1≤D)
    (N : ReLUNet W D) :
    ∃ (p : ℕ→ℕ) (hi : p 0=d) (ho : p (D+1)=1) (R : RNet d D p),
      (∀k,1≤k→k≤D→p k=W) ∧ (∀k,p k≤W) ∧
      (∀x : Fin d→ℝ,R.eval ho (fun i=>x (Fin.cast hi i))=netFun N x) ∧
      R.rho≤N.rho d := by
  obtain ⟨p,hi,ho,hp,R,hm,hval,hb,hw⟩ := local_trim_execution d W D hd hdW hD N
  exact ⟨p,hi,ho,R,hm,hp,hval,local_trim_rho d W D hd hD N p hi ho hp R hw hb⟩
#print axioms local_to_relu
end
end Statlib.Imported.SharpSerialManual

