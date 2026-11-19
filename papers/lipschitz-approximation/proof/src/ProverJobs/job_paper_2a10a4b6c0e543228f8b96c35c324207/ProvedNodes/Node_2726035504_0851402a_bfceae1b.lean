import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1396985488_a75259a4_7f14df36
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3810702606_e7da5aa6_30fb9d76
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207



open scoped BigOperators
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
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
theorem statopia_math_node_2726035504_0851402a : ∀ (d D L W : ℕ) (hd : 1 ≤ d) (hW : 1 ≤ W)
    (p : ℕ → ℕ) (T : SSNP.Representation D p) (hin : p 0=d) (hout : p (D+1)=1)
    (hw : SSNP.width D p ≤ W) (hDL : D ≤ L),
    ∃ R : LNN.FNNRep d L,R.width ≤ W ∧ R.rho ≤ SSNP.rho T ∧
      ∀x∈LNN.cube d,R.toFun x=SSNP.netFun T (fun i=>x (Fin.cast hin i)) (Fin.cast hout.symm 0) := by
  /- @proof-region region.target-node.session.90cb6198d86dc45d begin -/
  classical
  intro d D L W hd hW p T hin hout hw hDL
  classical
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hDL
  obtain ⟨R0,hR0w,hR0r,hR0f⟩ := statopia_math_node_3810702606_e7da5aa6 d D W hd hW p T hin hout hw
  obtain ⟨B,hB,hRB⟩ := statopia_math_node_1396985488_a75259a4 d D R0
  let K : Set (Fin (p 0) → ℝ) := {v | (fun j=>v (Fin.cast hin.symm j))∈LNN.cube d}
  have hbounded : ∃ C : Fin (p (D+1)) → ℝ,∀v∈K,∀i,0 ≤ SSNP.netFun T v i+C i := by
    refine ⟨fun _=>B,?_⟩
    intro v hv i
    let x : Fin d → ℝ := fun j=>v (Fin.cast hin.symm j)
    have hx : x∈LNN.cube d := hv
    have hcast : (fun k=>x (Fin.cast hin k))=v := by funext k;simp [x,Fin.cast_trans]
    have hi : i=Fin.cast hout.symm 0 := by
      apply Fin.ext
      have hii := i.isLt
      simp only [Fin.val_cast,Fin.val_zero]
      omega
    have hh := hRB x hx
    rw [hR0f x,hcast,←hi] at hh
    linarith [(abs_le.mp hh).1]
  obtain ⟨pq,Tq,hi,ho,hqw,hqf,hqr,hqeq⟩ := paper_33e631f4510547698aa6a79a62f1e3ce.2.2.2.2 D p W T K hw hbounded q
  obtain ⟨R,hRw,hRr,hRf⟩ := statopia_math_node_3810702606_e7da5aa6 d (D+q) W hd hW pq Tq (hi.trans hin) (ho.trans hout) hqw
  refine ⟨R,hRw,hRr.trans hqr,?_⟩
  intro x hx
  rw [hRf x]
  have hv : (fun i=>x (Fin.cast hin i))∈K := by simpa [K,Fin.cast_trans] using hx
  have hh := congrFun (hqf _ hv) (Fin.cast (ho.trans hout).symm 0)
  simpa only [Fin.cast_trans,Fin.cast_refl] using hh
  /- @proof-region region.target-node.session.90cb6198d86dc45d end -/

end

end Statlib.Imported

