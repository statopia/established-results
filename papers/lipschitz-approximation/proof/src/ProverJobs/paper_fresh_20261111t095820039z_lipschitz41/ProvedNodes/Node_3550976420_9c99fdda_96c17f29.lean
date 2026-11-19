import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_941bf1ae4dae4d2c9a97
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_a560fb48608b4fa9877f

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3550976420_9c99fdda : ∀ (d K : ℕ) (g : (Fin d → ℝ) → ℝ),
    Continuous (fun x : Fin d → ℝ =>
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
          d K g x) ∧
      (∀ r : ℕ, Continuous (fun x : Fin d → ℝ =>
        PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
          r K g x)) ∧
      (∀ α : Fin d → ℕ, Continuous (fun x : Fin d → ℝ =>
        PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
          K g α x)) := by
  /- @proof-region region.target-node.session.ccb6d0db6bb281dd begin -/
  intro d K g
  refine ⟨?_, ?_, ?_⟩
  · simp only [PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.gridWeight]
    apply continuous_finset_sum
    intro τ hτ
    apply Continuous.mul
    · apply continuous_finset_prod
      intro j hj
      exact continuous_const.max
        (continuous_const.sub
          (((continuous_const.mul (continuous_apply j)).sub continuous_const).abs))
    · exact continuous_const
  · intro r
    simp only [PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr,
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKalpha,
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.PsiK,
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.monomial,
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.psi,
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.relu]
    apply continuous_finset_sum
    intro α₀ hα₀
    by_cases h : PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.midxNorm
        (fun j => (α₀ j : ℕ)) = r
    · simp only [if_pos h]
      apply continuous_finset_sum
      intro τ hτ
      apply Continuous.mul
      · apply Continuous.mul
        · exact continuous_const
        · apply continuous_finset_prod
          intro j hj
          exact (continuous_const.sub
            (((continuous_const.mul (continuous_apply j)).sub continuous_const).abs)).max
            continuous_const
      · apply continuous_finset_prod
        intro j hj
        exact ((continuous_apply j).sub continuous_const).pow (α₀ j)
    · simp only [if_neg h]
      exact continuous_const
  · intro α
    simp only [PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.Psi,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miPow,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.psi]
    apply continuous_finset_sum
    intro τ hτ
    apply Continuous.mul
    · apply Continuous.mul
      · exact continuous_const
      · apply continuous_finset_prod
        intro j hj
        exact (continuous_const.sub
          (((continuous_const.mul (continuous_apply j)).sub continuous_const).abs)).max
          continuous_const
    · apply continuous_finset_prod
      intro j hj
      exact ((continuous_apply j).sub continuous_const).pow (α j)
  /- @proof-region region.target-node.session.ccb6d0db6bb281dd end -/

end Statlib.Imported

