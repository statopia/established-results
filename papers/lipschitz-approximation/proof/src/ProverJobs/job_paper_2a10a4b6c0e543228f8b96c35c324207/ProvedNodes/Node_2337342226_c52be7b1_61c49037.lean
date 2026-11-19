import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_4115685451_54f93a09_b1222644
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
theorem statopia_math_node_2337342226_c52be7b1 : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : ℝ) (hc : 0≤c) (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤c),
    ∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=n) (hout : p 1=m),
      SSNP.width 0 p ≤ max m n ∧ SSNP.rho Theta ≤ c ∧
      ∀ x : Fin n→ℝ,
        (fun i : Fin m=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
          A.mulVec x+b := by
  /- @proof-region region.target-node.session.ebf5e53ebb67b313 begin -/
  intro m n A b c hc hA
  let p : ℕ→ℕ := fun i=>if i=0 then n else m
  let Theta : SSNP.Representation 0 p :=
    {W:=Fin.cases A (fun i=>Fin.elim0 i),b:=Fin.cases b (fun i=>Fin.elim0 i)}
  refine ⟨p,Theta,rfl,rfl,?_,statopia_math_node_4115685451_54f93a09 Theta c hc hA,?_⟩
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
  /- @proof-region region.target-node.session.ebf5e53ebb67b313 end -/

end

end Statlib.Imported

