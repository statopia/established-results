import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1464567146_ff63e607_bf980e14
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1954291743_29758ec4_60d5512b

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem rho_pow_range_from_step_size_353b11ca : ∀ (μ L p γ : ℝ)
    (hμ_pos : 0 < μ)
    (hL_pos : 0 < L)
    (hp : 1 < p)
    (hμ_le_L : μ ≤ L)
    (hγ_pos : 0 < γ)
    (hγ_lt : γ < gammaBound p μ L),
    0 ≤ rhoPow p μ L γ ∧ rhoPow p μ L γ < 1 := by
  /- @proof-region region.target-node.session.f5a2f7b4a2579523 begin -/
  intro μ L p γ hμ_pos hL_pos hp hμ_le_L hγ_pos hγ_lt
  rcases lt_or_ge p 2 with hp_lt_two | hp_ge_two
  · exact rho_pow_range_between_one_and_two_ff63e607 μ L p γ hμ_pos hL_pos hp hp_lt_two hμ_le_L hγ_pos hγ_lt
  · exact rho_pow_range_ge_two_29758ec4 μ L p γ hμ_pos hL_pos hp_ge_two hμ_le_L hγ_pos hγ_lt
  /- @proof-region region.target-node.session.f5a2f7b4a2579523 end -/

end Statlib.Imported

