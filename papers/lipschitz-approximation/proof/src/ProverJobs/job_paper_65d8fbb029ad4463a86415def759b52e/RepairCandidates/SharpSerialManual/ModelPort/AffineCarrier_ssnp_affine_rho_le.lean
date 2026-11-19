import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalSpectral

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet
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
theorem sharp_ssnp_affine_rho_le : ∀ {p : ℕ → ℕ} (Theta : SSNP.Representation 0 p) (c : ℝ) (hc : 0≤c) (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Theta.W 0))‖≤c),
    SSNP.rho Theta ≤ c := by
  /- @proof-region region.native.AffineCarrier_ssnp_affine_rho_le begin -/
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
  have h := local_matrix_reindex_le er' ec' (Theta.W 0)
  exact le_trans (by simpa [Statlib.HighDim.MatrixAnalysis.opNorm,er',ec',er,ec,
    Matrix.submatrix_apply,Finset.coe_orderIsoOfFin_apply] using h) hA
  /- @proof-region region.native.AffineCarrier_ssnp_affine_rho_le end -/

#print axioms sharp_ssnp_affine_rho_le
end
end Statlib.Imported.SharpSerialManual

