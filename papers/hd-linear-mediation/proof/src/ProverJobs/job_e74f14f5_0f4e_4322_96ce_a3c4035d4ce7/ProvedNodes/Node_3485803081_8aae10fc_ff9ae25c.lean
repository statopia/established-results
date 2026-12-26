import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem statopia_math_node_3485803081_8aae10fc : ∀ {OmegaSeq : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (OmegaSeq n)]
    {Omega : Type*} [MeasurableSpace Omega]
    (muSeq : (n : ℕ) → ProbabilityMeasure (OmegaSeq n))
    (mu : ProbabilityMeasure Omega)
    (USeq : (n : ℕ) → OmegaSeq n → ℝ × ℝ) (U : Omega → ℝ × ℝ)
    (hUSeq : ∀ n : ℕ, AEMeasurable (USeq n) (muSeq n : Measure (OmegaSeq n)))
    (hU : AEMeasurable U (mu : Measure Omega))
    (hConv : Tendsto (fun n : ℕ => (muSeq n).map (hUSeq n)) atTop (𝓝 (mu.map hU))),
    ∀ (T : (ℝ × ℝ) → ℝ) (hT : Continuous T),
      Tendsto (fun n : ℕ => (muSeq n).map (hT.measurable.comp_aemeasurable (hUSeq n)))
        atTop (𝓝 (mu.map (hT.measurable.comp_aemeasurable hU))) := by
  /- @proof-region region.external.196844b8b9ada73ce0b094f4289b65d8 begin -/
  intro OmegaSeq _ Omega _ muSeq mu USeq U hUSeq hU hConv T hT
  have hSeq : (fun n : ℕ => ((muSeq n).map (hUSeq n)).map hT.measurable.aemeasurable) =
      (fun n : ℕ => (muSeq n).map (hT.measurable.comp_aemeasurable (hUSeq n))) := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact hT.measurable.aemeasurable.map_map_of_aemeasurable (hUSeq n)
  have hLim : (mu.map hU).map hT.measurable.aemeasurable =
      mu.map (hT.measurable.comp_aemeasurable hU) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact hT.measurable.aemeasurable.map_map_of_aemeasurable hU
  simpa only [hSeq, hLim] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hConv hT
  /- @proof-region region.external.196844b8b9ada73ce0b094f4289b65d8 end -/

end Statlib.Imported

