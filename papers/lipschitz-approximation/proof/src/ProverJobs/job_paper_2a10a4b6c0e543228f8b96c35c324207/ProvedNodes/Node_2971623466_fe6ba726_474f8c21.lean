import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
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
theorem statopia_math_node_2971623466_fe6ba726 : ∀ (m n k D1 D2 W1 W2 : ℕ) (p1 p2 : ℕ→ℕ) (T1 : SSNP.Representation D1 p1) (T2 : SSNP.Representation D2 p2) (hi1 : p1 0=m) (ho1 : p1 (D1+1)=n) (hi2 : p2 0=n) (ho2 : p2 (D2+1)=k) (hw1 : SSNP.width D1 p1≤W1) (hw2 : SSNP.width D2 p2≤W2),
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
  /- @proof-region region.target-node.session.2553dbf8389a044f begin -/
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
  /- @proof-region region.target-node.session.2553dbf8389a044f end -/

end

end Statlib.Imported

