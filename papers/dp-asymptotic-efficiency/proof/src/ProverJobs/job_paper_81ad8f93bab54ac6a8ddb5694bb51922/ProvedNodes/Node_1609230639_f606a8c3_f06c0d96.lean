import Lean
import ProverJobs.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Vocabulary
import ProverJobs.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Base

import Mathlib.Topology.Continuous

namespace PaperProofTasks.job_paper_81ad8f93bab54ac6a8ddb5694bb51922
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.RemovalAtInfinity then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.RemovalAtInfinity))
open _root_.PaperProofTasks.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Statlib.Imported.RemovalAtInfinity
open RemovalAtInfinity

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.RemovalAtInfinity then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.RemovalAtInfinity))
open _root_.PaperProofTasks.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Statlib.Imported.RemovalAtInfinity

set_option autoImplicit false in
theorem statopia_math_node_1609230639_f606a8c3 : ∀ {S S' : Type*} [MetricSpace S] [MetricSpace S']
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] [BorelSpace S']
    (h : S → S') (hh : Measurable h)
    (Pseq : ℕ → ProbabilityMeasure S) (P : ProbabilityMeasure S)
    (hweak : Tendsto Pseq atTop (𝓝 P))
    (hnull : (P : Measure S) {x : S | ¬ ContinuousAt h x} = 0),
    Tendsto (fun j : ℕ => (Pseq j).map hh.aemeasurable) atTop
      (𝓝 (P.map hh.aemeasurable)) := by
  /- @proof-region region.external.99e9d4f14284e31d6c3463058c2abc91 begin -/
  intro S S' _ _ _ _ _ _ h hh Pseq P hweak hnull
  have hclosed : ∀ (F : Set S'), IsClosed F →
      Filter.limsup (fun j : ℕ => ((Pseq j).map hh.aemeasurable : Measure S') F) atTop ≤
        (P.map hh.aemeasurable : Measure S') F := by
    intro F hF
    have hsub : closure (h ⁻¹' F) ⊆ (h ⁻¹' F) ∪ {x : S | ¬ ContinuousAt h x} := by
      intro x hx
      by_cases hc : ContinuousAt h x
      · left
        by_contra hn
        have hev : (h ⁻¹' F)ᶜ ∈ 𝓝 x := by
          exact hc (hF.isOpen_compl.mem_nhds hn)
        exact (mem_closure_iff_frequently.mp hx) hev
      · exact Or.inr hc
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      hweak (isClosed_closure (s := h ⁻¹' F))
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hh hF.measurableSet]
    calc
      Filter.limsup (fun j : ℕ => (Pseq j : Measure S) (h ⁻¹' F)) atTop ≤
          Filter.limsup (fun j : ℕ => (Pseq j : Measure S) (closure (h ⁻¹' F))) atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall fun j => measure_mono subset_closure)
      _ ≤ (P : Measure S) (closure (h ⁻¹' F)) := hlim
      _ ≤ (P : Measure S) (h ⁻¹' F) := by
        calc
          (P : Measure S) (closure (h ⁻¹' F)) ≤
              (P : Measure S) ((h ⁻¹' F) ∪ {x : S | ¬ ContinuousAt h x}) := measure_mono hsub
          _ ≤ (P : Measure S) (h ⁻¹' F) + (P : Measure S) {x : S | ¬ ContinuousAt h x} :=
            measure_union_le _ _
          _ = (P : Measure S) (h ⁻¹' F) := by rw [hnull, add_zero]
  apply tendsto_of_forall_isOpen_le_liminf'
  exact limsup_measure_closed_le_iff_liminf_measure_open_ge.mp hclosed
  /- @proof-region region.external.99e9d4f14284e31d6c3463058c2abc91 end -/

end

end Statlib.Imported

