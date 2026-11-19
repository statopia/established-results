import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000

theorem source_ssnp_pad_one (d D W : ℕ) (p : ℕ→ℕ) (T : SSNP.Representation D p)
    (hi : p 0=d) (ho : p (D+1)=1) (hw : SSNP.width D p ≤ W)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀x∈unitCube d,|SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0)| ≤ B) :
    ∃(q : ℕ→ℕ)(U : SSNP.Representation (D+1) q)(hin : q 0=d)(hout : q (D+2)=1),
      SSNP.width (D+1) q ≤ W ∧ SSNP.rho U ≤ SSNP.rho T ∧
      ∀x∈unitCube d,SSNP.netFun U (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm 0)=
        SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0) := by
  classical
  let K : Set (Fin (p 0)→ℝ) := {v | ∃x∈unitCube d,v=fun j=>x (Fin.cast hi j)}
  have hbounded : ∃C : Fin (p (D+1))→ℝ,∀v∈K,∀i,0 ≤ SSNP.netFun T v i+C i := by
    refine ⟨fun _=>B,?_⟩
    rintro v ⟨x,hx,rfl⟩ i
    have hii := i.isLt
    have heq : i=Fin.cast ho.symm 0 := by apply Fin.ext;simp only [Fin.val_cast,Fin.val_zero];omega
    rw [heq]
    have hh := (abs_le.mp (hb x hx)).1
    linarith
  obtain ⟨q,U,hi',ho',hqw,hqf,hqr,hqeq⟩ :=
    paper_33e631f4510547698aa6a79a62f1e3ce.2.2.2.2 D p W T K hw hbounded 1
  refine ⟨q,U,hi'.trans hi,ho'.trans ho,hqw,hqr,?_⟩
  intro x hx
  have hv : (fun j=>x (Fin.cast hi j))∈K := ⟨x,hx,rfl⟩
  have hh := congrFun (hqf _ hv) (Fin.cast (ho'.trans ho).symm 0)
  simpa only [Fin.cast_trans,Fin.cast_refl] using hh
#print axioms source_ssnp_pad_one
end
end Statlib.Imported

