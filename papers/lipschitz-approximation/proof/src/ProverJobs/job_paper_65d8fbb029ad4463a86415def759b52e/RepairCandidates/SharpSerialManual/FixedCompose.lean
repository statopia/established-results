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
theorem sharp_ssnp_fixed_compose : ∀ (m n k D1 D2 W1 W2 : ℕ) (p1 p2 : ℕ→ℕ) (T1 : SSNP.Representation D1 p1) (T2 : SSNP.Representation D2 p2) (hi1 : p1 0=m) (ho1 : p1 (D1+1)=n) (hi2 : p2 0=n) (ho2 : p2 (D2+1)=k) (hw1 : SSNP.width D1 p1≤W1) (hw2 : SSNP.width D2 p2≤W2),
    ∃ (p : ℕ→ℕ) (T : SSNP.Representation (D1+D2) p)
      (hi : p 0=m) (ho : p (D1+D2+1)=k),
      SSNP.width (D1+D2) p≤ max W1 W2 ∧
      SSNP.rho T≤SSNP.rho T2*SSNP.rho T1 ∧
      ∀x,(fun {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
      {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) =>
    fun i : Fin n=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)) T hi ho x=(fun {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
      {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) =>
    fun i : Fin n=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)) T2 hi2 ho2 ((fun {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
      {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) =>
    fun i : Fin n=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)) T1 hi1 ho1 x) := by
  /- @proof-region region.native.FixedCompose begin -/
  let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
      {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
    fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
  intro m n k D1 D2 W1 W2 p1 p2 T1 T2 hi1 ho1 hi2 ho2 hw1 hw2
  have hc : p1 (D1+1)=p2 0 := ho1.trans hi2.symm
  obtain ⟨p,T,hi',ho',hw,hv,hr⟩ :=
    (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce).2.1
      D1 D2 p1 p2 W1 W2 T1 T2 hw1 hw2 hc
  let hi : p 0=m := hi'.trans hi1
  let ho : p (D1+D2+1)=k := ho'.trans ho2
  refine ⟨p,T,hi,ho,hw,hr,?_⟩
  intro x
  funext i
  have h := congrFun (hv (fun j=>x (Fin.cast hi j))) (Fin.cast ho.symm i)
  dsimp only
  change SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)=_
  rw [h]
  apply congrArg₂ (SSNP.netFun T2)
  · funext j
    apply congrArg₂ (SSNP.netFun T1)
    · funext l
      apply congrArg x
      exact Fin.ext rfl
    · exact Fin.ext rfl
  · exact Fin.ext rfl
  /- @proof-region region.native.FixedCompose end -/
#print axioms sharp_ssnp_fixed_compose
end
end Statlib.Imported.SharpSerialManual

