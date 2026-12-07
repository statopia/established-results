import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3651338586_e6a81343 : ∀ {α : Type*}
    (m M : MeasurableSpace α) (hm : m ≤ M)
    (ν₁ ν₂ : @MeasureTheory.Measure α M)
    (hν : ∀ T : Set α, @MeasurableSet α m T → ν₁ T = ν₂ T)
    (G : α → ℝ≥0∞) (hG : @Measurable α ℝ≥0∞ m _ G),
    @MeasureTheory.lintegral α M ν₁ G = @MeasureTheory.lintegral α M ν₂ G := by
  /- @proof-region region.target-node.session.85b441b79d340b7d begin -/
  intro α m M hm ν₁ ν₂ hν G hG
  have hmeas_id : @Measurable α α M m id := by
    intro s hs
    exact hm s hs
  have hmap : (@MeasureTheory.Measure.map α α M m id ν₁ : @MeasureTheory.Measure α m)
      = (@MeasureTheory.Measure.map α α M m id ν₂ : @MeasureTheory.Measure α m) := by
    refine @MeasureTheory.Measure.ext α m _ _ (fun s hs => ?_)
    rw [@MeasureTheory.Measure.map_apply α α M m ν₁ id hmeas_id s hs,
      @MeasureTheory.Measure.map_apply α α M m ν₂ id hmeas_id s hs]
    simpa using hν s hs
  have h₁ : @MeasureTheory.lintegral α m (@MeasureTheory.Measure.map α α M m id ν₁) G
      = @MeasureTheory.lintegral α M ν₁ G := by
    have h := @MeasureTheory.lintegral_map α α M m ν₁ G id hG hmeas_id
    simpa using h
  have h₂ : @MeasureTheory.lintegral α m (@MeasureTheory.Measure.map α α M m id ν₂) G
      = @MeasureTheory.lintegral α M ν₂ G := by
    have h := @MeasureTheory.lintegral_map α α M m ν₂ G id hG hmeas_id
    simpa using h
  rw [← h₁, ← h₂, hmap]
  /- @proof-region region.target-node.session.85b441b79d340b7d end -/

end

end Statlib.Imported

