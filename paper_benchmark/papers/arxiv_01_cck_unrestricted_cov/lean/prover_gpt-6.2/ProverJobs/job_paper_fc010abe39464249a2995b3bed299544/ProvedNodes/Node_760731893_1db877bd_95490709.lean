import Lean
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Vocabulary
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Base

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod

namespace PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PairedDerivatives then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PairedDerivatives))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives in

set_option autoImplicit false in
theorem statopia_math_node_760731893_1db877bd : (∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
        (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
        (f : X × Y → ℂ), Measurable f →
      (Integrable f (μ.prod ν) ↔
        (∫⁻ y : Y, (∫⁻ x : X, ‖f (x, y)‖ₑ ∂μ) ∂ν) < ⊤) ∧
      (Integrable f (μ.prod ν) ↔
        (∫⁻ x : X, (∫⁻ y : Y, ‖f (x, y)‖ₑ ∂ν) ∂μ) < ⊤) ∧
      (Integrable f (μ.prod ν) →
        (∫ z : X × Y, f z ∂(μ.prod ν)) =
          (∫ y : Y, (∫ x : X, f (x, y) ∂μ) ∂ν) ∧
        (∫ y : Y, (∫ x : X, f (x, y) ∂μ) ∂ν) =
          (∫ x : X, (∫ y : Y, f (x, y) ∂ν) ∂μ))) ∧
    (∀ {Ω J : Type*} [MeasurableSpace Ω] [Countable J]
        (P : Measure Ω) [IsProbabilityMeasure P] (Z : J → Ω → ℂ),
      (∀ j : J, Measurable (Z j)) →
      (∫⁻ omega : Ω, (∑' j : J, ‖Z j omega‖ₑ) ∂P) < ⊤ →
      (∀ᵐ omega : Ω ∂P, Summable (fun j : J => ‖Z j omega‖)) ∧
      (∫ omega : Ω, (∑' j : J, Z j omega) ∂P) =
        (∑' j : J, ∫ omega : Ω, Z j omega ∂P)) := by
  /- @proof-region region.external.ef6b210cac30ea58a442ce706b9a755c begin -/
  constructor
  · intro X Y mX mY μ ν sμ sν f hf
    have hfinite : Integrable f (μ.prod ν) ↔
        (∫⁻ z : X × Y, ‖f z‖ₑ ∂(μ.prod ν)) < ⊤ :=
      ⟨fun h => hasFiniteIntegral_iff_enorm.mp h.2,
        fun h => ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr h⟩⟩
    have hy := lintegral_prod_symm (μ := μ) (ν := ν)
      (fun z => ‖f z‖ₑ) hf.enorm.aemeasurable
    have hx := lintegral_prod (μ := μ) (ν := ν)
      (fun z => ‖f z‖ₑ) hf.enorm.aemeasurable
    refine ⟨?_, ?_, ?_⟩
    · exact hfinite.trans (by rw [hy])
    · exact hfinite.trans (by rw [hx])
    · intro h
      have hy' := integral_prod_symm f h
      have hx' := integral_prod f h
      exact ⟨hy', hy'.symm.trans hx'⟩
  · intro Ω J mΩ cJ P pP Z hZ hfin
    have hm (j : J) : Measurable (fun omega => ‖Z j omega‖ₑ) := (hZ j).enorm
    constructor
    · have hae := ae_lt_top (Measurable.ennreal_tsum hm) hfin.ne
      filter_upwards [hae] with omega homega
      simpa only [toReal_enorm] using ENNReal.summable_toReal homega.ne
    · apply integral_tsum (fun j => (hZ j).aestronglyMeasurable)
      have heq := lintegral_tsum (μ := P) (fun j => (hm j).aemeasurable)
      exact (heq ▸ hfin).ne
  /- @proof-region region.external.ef6b210cac30ea58a442ce706b9a755c end -/

end

end Statlib.Imported

