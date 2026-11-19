import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.SSNPCrossPort
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2876086105_aa060100_2ef160ef

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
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

theorem sharp_ssnp_to_local (d D W : ℕ) (p : ℕ→ℕ) (T : SSNP.Representation D p)
    (hi : p 0=d) (ho : p (D+1)=1) (hw : SSNP.width D p≤W) :
    ∃N : ReLUNet W D,N.rho d≤SSNP.rho T ∧
      ∀x : Fin d→ℝ,netFun N x=SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0) := by
  obtain ⟨Theta,hdepth,hin,hout,hrho,hwidth,hval⟩ := sharp_ssnp_cross_transport T
  let g : (Fin d→ℝ)→ℝ := fun x=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0)
  have hg : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass d D W (SSNP.rho T) g := by
    refine ⟨Theta,hdepth,hin.trans hi,hout.trans ho,hwidth W hw,hrho.le,?_⟩
    intro x
    have hh := hval (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0)
    simpa only [g,Fin.cast_trans] using hh.symm
  obtain ⟨N,hfun,hr⟩ := statopia_math_node_2876086105_aa060100 d D W (SSNP.rho T) g hg
  exact ⟨N,hr,fun x=>congrFun hfun x⟩
#print axioms sharp_ssnp_to_local
end
end Statlib.Imported.SharpSerialManual

