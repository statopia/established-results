import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

import Mathlib.MeasureTheory.Integral.DominatedConvergence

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
theorem statopia_math_node_2199592628_2cf2236f : ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ],
    (∀ (Xseq : ℕ → α → ℝ) (X : α → ℝ),
      (∀ n : ℕ, Integrable (Xseq n) μ) →
      Integrable X μ →
      (∀ᵐ a ∂μ, Tendsto (fun n : ℕ => Xseq n a) atTop (𝓝 (X a))) →
      (∃ G : α → ℝ, Integrable G μ ∧ (∀ a : α, 0 ≤ G a) ∧
        (∀ n : ℕ, ∀ᵐ a ∂μ, |Xseq n a| ≤ G a)) →
      Tendsto (fun n : ℕ => ∫ a : α, Xseq n a ∂μ) atTop
        (𝓝 (∫ a : α, X a ∂μ))) ∧
    (∀ (Xr : ℝ → α → ℝ) (X : α → ℝ),
      (∀ r : ℝ, Integrable (Xr r) μ) →
      Integrable X μ →
      (∀ᵐ a ∂μ, Tendsto (fun r : ℝ => Xr r a) atTop (𝓝 (X a))) →
      (∃ G : α → ℝ, Integrable G μ ∧ (∀ a : α, 0 ≤ G a) ∧
        (∀ r : ℝ, ∀ᵐ a ∂μ, |Xr r a| ≤ G a)) →
      Tendsto (fun r : ℝ => ∫ a : α, Xr r a ∂μ) atTop
        (𝓝 (∫ a : α, X a ∂μ))) := by
  /- @proof-region region.external.809397b42e402830631244a0d040efbc begin -/
  intro α _ μ _
  constructor
  · intro Xseq X hInt hX hlim hdom
    rcases hdom with ⟨G, hG, hGnonneg, hle⟩
    exact tendsto_integral_of_dominated_convergence (F := Xseq) (f := X) G
      (fun n => (hInt n).aestronglyMeasurable)
      hG
      (fun n => by
        filter_upwards [hle n] with a ha
        simpa only [Real.norm_eq_abs] using ha)
      hlim
  · intro Xr X hInt hX hlim hdom
    rcases hdom with ⟨G, hG, hGnonneg, hle⟩
    exact tendsto_integral_filter_of_dominated_convergence
      (l := atTop) (F := Xr) (f := X) G
      (Filter.Eventually.of_forall fun r => (hInt r).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun r => by
        filter_upwards [hle r] with a ha
        simpa only [Real.norm_eq_abs] using ha)
      hG
      hlim
  /- @proof-region region.external.809397b42e402830631244a0d040efbc end -/

end Statlib.Imported

