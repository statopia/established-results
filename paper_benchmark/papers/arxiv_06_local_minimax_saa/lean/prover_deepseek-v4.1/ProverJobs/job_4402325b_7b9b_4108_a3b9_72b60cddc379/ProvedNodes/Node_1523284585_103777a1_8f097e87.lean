import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3649933226_ad51e6fa_1f381f62

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem bayes_risk_upper_bound_103777a1 : ∀ (d : ℕ) (H Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : H.transpose = H)
    (hH_psd : H.PosSemidef)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef)
    (M : ℝ) (hM : 0 < M),
    BayesRisk M Sigma H ≤ Matrix.trace (Sigma * H) := by
  /- @proof-region region.target-node.session.8e1cf42bdc58b145 begin -/
  intro d H Sigma hH_symm hH_psd hSigma_symm hSigma_pd M hM
  have hzero_mem : (0 : Vec d) ∈ localBall M := by
    simp [localBall, eucNorm, eucDot, hM.le]
  have hne : { r : ℝ | ∃ π : Measure (Vec d), Prior M π ∧
      r = posteriorRisk Sigma H π }.Nonempty := by
    refine ⟨posteriorRisk Sigma H (Measure.dirac (0 : Vec d)), ?_⟩
    refine ⟨Measure.dirac (0 : Vec d), ?_, rfl⟩
    exact ⟨inferInstance, Measure.dirac_apply_of_mem hzero_mem⟩
  have hupper : ∀ r ∈ { r : ℝ | ∃ π : Measure (Vec d), Prior M π ∧
      r = posteriorRisk Sigma H π }, r ≤ Matrix.trace (Sigma * H) := by
    rintro r ⟨π, hπ, rfl⟩
    exact posterior_risk_le_trace_ad51e6fa d H Sigma hH_symm hH_psd hSigma_symm
      hSigma_pd M hM π hπ
  change sSup { r : ℝ | ∃ π : Measure (Vec d), Prior M π ∧
      r = posteriorRisk Sigma H π } ≤ Matrix.trace (Sigma * H)
  exact csSup_le hne hupper
  /- @proof-region region.target-node.session.8e1cf42bdc58b145 end -/

end Statlib.Imported

