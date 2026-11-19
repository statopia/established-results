import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_4271470638_ce8d821d_454aa08d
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
theorem statopia_math_node_3494797940_51a67957 : ∀ (d : ℕ) (hd : 1≤d) (ι : Type) [Fintype ι] (K : ι → ℕ) (P : (i : ι) → LNN.FNNRep d (K i)) (C : ι → ℝ) (hC : ∀i,0≤C i) (hrho : ∀i,(P i).rho≤C i) (c0 : ℝ),
    ∃ (D : ℕ) (N : LNN.FNNRep d D),
      (∀x∈LNN.cube d,N.toFun x=c0+∑i : ι,(P i).toFun x) ∧
      N.width≤(Finset.univ : Finset ι).sup (fun i => (P i).width)+d+2 ∧
      D≤∑i : ι,(K i+1) ∧ N.rho≤∏i : ι,(1+2*C i) := by
  /- @proof-region region.target-node.session.1ad80191916f66a0 begin -/
  intro d hd ι _ K P C hC hrho c0
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨D,N,hf,hw,hD,hr⟩ := statopia_math_node_4271470638_ce8d821d d hd (Fintype.card ι)
    (fun i => K (e i)) (fun i => P (e i)) (fun i => C (e i))
    (fun i => hC (e i)) (fun i => hrho (e i)) c0
  have hs : ∀f : ι → ℝ,(∑i : Fin (Fintype.card ι),f (e i))=∑i : ι,f i := fun f => e.sum_comp f
  have hsn : (∑i : Fin (Fintype.card ι),(K (e i)+1))=∑i : ι,(K i+1) := by
    simpa only using (e.sum_comp (fun i : ι => K i+1))
  have hp : (∏i : Fin (Fintype.card ι),(1+2*C (e i)))=∏i : ι,(1+2*C i) := by
    simpa only using (e.prod_comp (fun i : ι => 1+2*C i))
  refine ⟨D,N,?_,hw.trans ?_,?_,?_⟩
  · intro x hx
    exact (hf x hx).trans (congrArg (fun r : ℝ => c0+r) (hs (fun i => (P i).toFun x)))
  · apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply Finset.sup_le
    intro i hi
    simpa only using (Finset.le_sup (f:=fun i : ι => (P i).width) (Finset.mem_univ (e i)))
  · simpa only [hsn] using hD
  · simpa only [hp] using hr
  /- @proof-region region.target-node.session.1ad80191916f66a0 end -/

end

end Statlib.Imported

