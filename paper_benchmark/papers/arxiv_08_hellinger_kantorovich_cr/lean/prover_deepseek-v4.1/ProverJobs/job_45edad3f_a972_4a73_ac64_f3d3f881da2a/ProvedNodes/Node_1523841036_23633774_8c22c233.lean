import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1992305270_4ce3a243_4bc64c08
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1995413954_77e75067_f5774c1e
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3306134676_530d435d_05cd5e6e

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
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
theorem countable_weighted_hk_variational_23633774 : ∀ (d : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1),
    ∃ F : ℕ → DataSpace d → ℝ,
      (∀ m : ℕ, SmoothCompactSupport (F m)) ∧
        ∀ (μ : Measure (DataSpace d)),
          IsProbabilityMeasure μ →
          μ ≪ (volume : Measure (DataSpace d)) →
          ∀ g : DataSpace d → ℝ,
            LocallyLipschitz g →
            Integrable (fun x : DataSpace d =>
              lam * (g x) ^ 2 + (1 - lam) * gradSq g x) μ →
            ENNReal.ofReal
                (∫ x : DataSpace d,
                  lam * (g x) ^ 2 + (1 - lam) * gradSq g x ∂μ) =
              ⨆ m : ℕ,
                if
                    lam * (∫ x : DataSpace d, (F m x) ^ 2 ∂μ) +
                        (1 - lam) * (∫ x : DataSpace d, gradSq (F m) x ∂μ) = 0
                then 0
                else
                  ENNReal.ofReal
                    (((1 - lam) * (∫ x : DataSpace d, gradInner (F m) g x ∂μ) +
                          lam * (∫ x : DataSpace d, F m x * g x ∂μ)) ^ 2 /
                      (lam * (∫ x : DataSpace d, (F m x) ^ 2 ∂μ) +
                        (1 - lam) * (∫ x : DataSpace d, gradSq (F m) x ∂μ))) := by
  /- @proof-region region.target-node.session.87d470351cdac5b0 begin -/
  intro d lam hlam0 hlam1
  obtain ⟨F, hA, hB⟩ := countable_c1_dense_smooth_compact_77e75067 d
  refine ⟨F, hA, ?_⟩
  intro μ hμ hac g hg hint
  exact variational_supremum_countable_family_530d435d d lam hlam0 hlam1 F hA hB μ hμ hac g hg hint
  /- @proof-region region.target-node.session.87d470351cdac5b0 end -/

end Statlib.Imported

