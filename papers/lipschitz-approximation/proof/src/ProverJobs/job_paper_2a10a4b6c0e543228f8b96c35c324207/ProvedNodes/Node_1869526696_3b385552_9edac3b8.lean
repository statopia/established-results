import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1484308572_7c83426f_af9ec1ef
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3845821441_f1cb30a2_a6516f5c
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
theorem statopia_math_node_1869526696_3b385552 : ∀ (d : ℕ) (N : LNN.FNNRep d 0),
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (fun (_ : Fin 1) (j : Fin (N.p 0)) => N.W 0 (Fin.cast N.hp_last.symm 0) j))‖ = N.rho := by
  /- @proof-region region.target-node.session.b2cf4af32319bb81 begin -/
  intro d N
  classical
  have hrho : N.rho = LNN.subOpNorm (N.W 0) Finset.univ Finset.univ := by
    simp [LNN.FNNRep.rho,LNN.FNNRep.ssnpLayer,LNN.FNNRep.rowFamAbove,LNN.FNNRep.rowFam]
  rw [hrho,statopia_math_node_3845821441_f1cb30a2]
  let er : ↥(Finset.univ : Finset (Fin (N.p 1))) ≃ Fin (N.p 1) :=
    ⟨Subtype.val,(fun i => ⟨i,Finset.mem_univ i⟩),(by intro i; rfl),(by intro i; rfl)⟩
  let ec : ↥(Finset.univ : Finset (Fin (N.p 0))) ≃ Fin (N.p 0) :=
    ⟨Subtype.val,(fun i => ⟨i,Finset.mem_univ i⟩),(by intro i; rfl),(by intro i; rfl)⟩
  have hsub := statopia_math_node_1484308572_7c83426f er ec (N.W 0)
  change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (fun (_ : Fin 1) (j : Fin (N.p 0)) => N.W 0 (Fin.cast N.hp_last.symm 0) j))‖ =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin ((N.W 0).submatrix er ec))‖
  rw [hsub]
  let eo : Fin 1 ≃ Fin (N.p 1) :=
    ⟨Fin.cast N.hp_last.symm,Fin.cast N.hp_last,(by intro i; exact Fin.ext rfl),(by intro i; exact Fin.ext rfl)⟩
  have he : (fun (_ : Fin 1) (j : Fin (N.p 0)) => N.W 0 (Fin.cast N.hp_last.symm 0) j) =
      (N.W 0).submatrix eo (Equiv.refl (Fin (N.p 0))) := by
    funext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [he]
  exact statopia_math_node_1484308572_7c83426f eo (Equiv.refl (Fin (N.p 0))) (N.W 0)
  /- @proof-region region.target-node.session.b2cf4af32319bb81 end -/

end

end Statlib.Imported

