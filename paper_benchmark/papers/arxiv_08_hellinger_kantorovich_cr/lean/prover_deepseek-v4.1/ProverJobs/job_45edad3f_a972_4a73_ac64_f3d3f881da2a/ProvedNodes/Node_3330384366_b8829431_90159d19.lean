import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1199549802_285b3623_cb22c208
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_216178573_e7f665a0_ab1ba0eb
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2994789030_9f51714d_72128f92

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem compact_cutoff_approximation_weighted_energy_b8829431 : ∀ (d : ℕ) (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (μ : Measure (DataSpace d)) (hμ : IsProbabilityMeasure μ)
    (hμ_ac : μ ≪ (volume : Measure (DataSpace d)))
    (g : DataSpace d → ℝ) (hg : LocallyLipschitz g)
    (hg_int : Integrable (fun x => lam * (g x) ^ 2 + (1 - lam) * gradSq g x) μ),
    ∃ h : ℕ → DataSpace d → ℝ,
      (∀ n : ℕ, LocallyLipschitz (h n)) ∧
      (∀ n : ℕ, HasCompactSupport (h n)) ∧
      (∀ n : ℕ, Integrable (fun x => (h n x) ^ 2 + gradSq (h n) x) μ) ∧
      Tendsto (fun n : ℕ => ∫ x,
        lam * (h n x - g x) ^ 2 +
        (1 - lam) * gradSq (fun y : DataSpace d => h n y - g y) x ∂ μ) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.72eb2b36d7de0925 begin -/
  classical
  intro d lam hlam_pos hlam_le μ hμ hμ_ac g hg hg_int
  obtain ⟨χ, C, hC, hχ⟩ := exists_uniform_smooth_cutoff_sequence_e7f665a0 d
  have hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x :=
    (cutoff_product_regularity_and_integrability_9f51714d d μ hμ hμ_ac g hg (χ 0) ((hχ 0).1)).2.2.2
  refine ⟨fun n x => χ n x * g x, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (cutoff_product_regularity_and_integrability_9f51714d d μ hμ hμ_ac g hg (χ n) ((hχ n).1)).1
  · intro n
    exact (cutoff_product_regularity_and_integrability_9f51714d d μ hμ hμ_ac g hg (χ n) ((hχ n).1)).2.1
  · intro n
    exact (cutoff_product_regularity_and_integrability_9f51714d d μ hμ hμ_ac g hg (χ n) ((hχ n).1)).2.2.1
  · exact weighted_energy_convergence_of_cutoff_products_285b3623 d lam hlam_pos hlam_le μ hμ hμ_ac g hg hg_int χ C hC hχ hdiff
  /- @proof-region region.target-node.session.72eb2b36d7de0925 end -/

end Statlib.Imported

