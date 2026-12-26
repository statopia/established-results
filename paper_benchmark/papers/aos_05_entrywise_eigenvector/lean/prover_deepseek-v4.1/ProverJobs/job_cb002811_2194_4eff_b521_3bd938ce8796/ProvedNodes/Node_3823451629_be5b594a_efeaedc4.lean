import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_1295042084_fc42c9d2_f3a58ff1
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_1503636333_0203d6fa_f838c9ab
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_88335ef1f5214b9f876d
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_9fd2d23e1bf84b98bac4

namespace PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796


open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem leave_one_out_eigenprojection_eq_be5b594a : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (h_A : A.IsHermitian) (h_Astar : Astar.IsHermitian)
    (gamma : ℝ) (hgamma : 0 ≤ gamma),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar h_Astar
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    0 < dStar →
    twoToInfNorm Astar ≤ gamma * dStar →
    32 * kappa * gamma ≤ 1 →
    Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar →
    ∀ (m : Fin n) (U : Matrix (Fin n) (Fin r) ℝ),
      let Am : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of (fun i j => if i = m ∨ j = m then 0 else A i j)
      U.transpose * U = 1 →
      (∃ h0 : Am.IsHermitian,
        Am * U = U * eigenBlockDiag (sortedEigenvalues Am h0) hsr) →
      ∀ (h : Am.IsHermitian),
        U * U.transpose =
          eigenBlock Am h hsr * (eigenBlock Am h hsr).transpose := by
  /- @proof-region region.target-node.session.a95ad78ee05d0ef7 begin -/
  intro n r s hr hsr A Astar h_A h_Astar gamma hgamma
  dsimp only
  intro hdStar hAtInf hsmall hdist
  intro m U hUU hUeig h
  let Am : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j : Fin n => if i = m ∨ j = m then 0 else A i j)
  have hgap := leave_one_out_boundary_gap_persistence_0203d6fa
    n r s hr hsr A Astar h_A h_Astar gamma hgamma hdStar hAtInf hsmall hdist
    m Am (by intro i j; rfl) h
  rcases hUeig with ⟨h0, hU0⟩
  have h0h : h0 = h := Subsingleton.elim h0 h
  rw [h0h] at hU0
  exact selected_eigenblock_projection_eq_fc42c9d2
    n r s hr hsr Am h hgap.1 hgap.2 U hUU hU0
  /- @proof-region region.target-node.session.a95ad78ee05d0ef7 end -/

end Statlib.Imported

