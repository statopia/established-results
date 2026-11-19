import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2266262716_db702b1a_efbfe4fa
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
theorem statopia_math_node_4115685451_54f93a09 : ∀ {p : ℕ → ℕ} (Theta : SSNP.Representation 0 p) (c : ℝ) (hc : 0≤c) (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Theta.W 0))‖≤c),
    SSNP.rho Theta ≤ c := by
  /- @proof-region region.target-node.session.fb753107c5d9385a begin -/
  intro p Theta c hc hA
  classical
  change (∏ j : Fin 1, SSNP.ssnp Theta j) ≤ c
  rw [Fin.prod_univ_one]
  unfold SSNP.ssnp
  apply Real.sSup_le _ hc
  rintro v ⟨I,hI,J,hJ,rfl⟩
  change I ∈ ({Finset.univ} : Finset (Finset (Fin (p 1)))) at hI
  change J ∈ ({Finset.univ} : Finset (Finset (Fin (p 0)))) at hJ
  simp only [Finset.mem_singleton] at hI hJ
  subst I; subst J
  let er := (Finset.univ.orderIsoOfFin (rfl : (Finset.univ : Finset (Fin (p 1))).card = _)).toEquiv
  let ec := (Finset.univ.orderIsoOfFin (rfl : (Finset.univ : Finset (Fin (p 0))).card = _)).toEquiv
  let er' : Fin (Finset.univ : Finset (Fin (p 1))).card ≃ Fin (p 1) :=
    er.trans ⟨Subtype.val,fun i=>⟨i,Finset.mem_univ i⟩,by intro i; rfl,by intro i; rfl⟩
  let ec' : Fin (Finset.univ : Finset (Fin (p 0))).card ≃ Fin (p 0) :=
    ec.trans ⟨Subtype.val,fun i=>⟨i,Finset.mem_univ i⟩,by intro i; rfl,by intro i; rfl⟩
  have h := statopia_math_node_2266262716_db702b1a er' ec' (Theta.W 0)
  exact le_trans (by simpa [Statlib.HighDim.MatrixAnalysis.opNorm,er',ec',er,ec,
    Matrix.submatrix_apply,Finset.coe_orderIsoOfFin_apply] using h) hA
  /- @proof-region region.target-node.session.fb753107c5d9385a end -/

end

end Statlib.Imported

