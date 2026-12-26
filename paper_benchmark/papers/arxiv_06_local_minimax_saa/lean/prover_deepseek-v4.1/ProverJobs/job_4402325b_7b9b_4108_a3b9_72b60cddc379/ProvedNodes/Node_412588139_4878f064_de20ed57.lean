import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1312855021_bd1ecdca_3a9a1e72
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1523284585_103777a1_8f097e87
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2199592628_2cf2236f_05748449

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
theorem truncated_bayes_risk_limit_4878f064 : ∀ (d : ℕ) (H Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : H.transpose = H)
    (hH_psd : H.PosSemidef)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef),
    Tendsto (fun M : ℝ => BayesRisk M Sigma H) atTop
      (𝓝 (Matrix.trace (Sigma * H))) := by
  /- @proof-region region.target-node.session.2044fb2e7beecf3a begin -/
  intro d H Sigma hH_symm hH_psd hSigma_symm hSigma_pd
  have hUpper : ∀ M : ℝ, 0 < M → BayesRisk M Sigma H ≤ Matrix.trace (Sigma * H) := by
    intro M hM
    exact bayes_risk_upper_bound_103777a1 d H Sigma hH_symm hH_psd hSigma_symm hSigma_pd M hM
  have hLower : ∀ c : ℝ, c < Matrix.trace (Sigma * H) →
      ∀ᶠ M : ℝ in atTop, c ≤ BayesRisk M Sigma H := by
    exact bayes_risk_lower_bound_bd1ecdca d H Sigma hH_symm hH_psd hSigma_symm hSigma_pd
  rw [tendsto_order]
  constructor
  · intro a ha
    let c : ℝ := (a + Matrix.trace (Sigma * H)) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hcL : c < Matrix.trace (Sigma * H) := by dsimp [c]; linarith
    filter_upwards [hLower c hcL] with M hM
    linarith
  · intro a ha
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
    have h := hUpper M hM
    linarith
  /- @proof-region region.target-node.session.2044fb2e7beecf3a end -/

end Statlib.Imported

