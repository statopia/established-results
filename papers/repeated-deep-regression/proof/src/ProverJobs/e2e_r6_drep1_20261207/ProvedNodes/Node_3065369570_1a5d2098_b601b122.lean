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
theorem statopia_math_node_3065369570_1a5d2098 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZint : Integrable (fun ω => max (Z ω) 0) μ)
    (htail : ∀ t : ℝ, 0 < t → μ.real {ω : Ω | β * t < Z ω} ≤ Real.exp (-t)),
    ∫ ω, max (Z ω) 0 ∂μ ≤ β := by
  /- @proof-region region.target-node.session.184e1cff2dc7ae2d begin -/
  intro Ω _ μ _ β hβ Z hZ hZint htail
  have hZp_nonneg : 0 ≤ᵐ[μ] fun ω => max (Z ω) 0 :=
    Filter.Eventually.of_forall fun ω => le_max_right (Z ω) 0
  have hlayer : ∫ ω, max (Z ω) 0 ∂μ
      = ∫ t in Set.Ioi (0:ℝ), μ.real {ω : Ω | t < max (Z ω) 0} :=
    MeasureTheory.Integrable.integral_eq_integral_meas_lt hZint hZp_nonneg
  have hbound : ∀ t : ℝ, 0 < t →
      μ.real {ω : Ω | t < max (Z ω) 0} ≤ Real.exp (-β⁻¹ * t) := by
    intro t ht
    have hset : {ω : Ω | t < max (Z ω) 0} = {ω : Ω | β * (β⁻¹ * t) < Z ω} := by
      have hβt : β * (β⁻¹ * t) = t := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hβ), one_mul]
      rw [hβt]
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [lt_max_iff]
      simp [not_lt.mpr ht.le]
    have h := htail (β⁻¹ * t) (by positivity)
    rw [← hset] at h
    simpa only [neg_mul] using h
  have hmono : ∫ t in Set.Ioi (0:ℝ), μ.real {ω : Ω | t < max (Z ω) 0}
      ≤ ∫ t in Set.Ioi (0:ℝ), Real.exp (-β⁻¹ * t) := by
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => ENNReal.toReal_nonneg) ?_ ?_
    · exact exp_neg_integrableOn_Ioi (0:ℝ) (by positivity)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound t ht
  have hβinv : (0:ℝ) < β⁻¹ := by positivity
  have hexp_val : ∫ t in Set.Ioi (0:ℝ), Real.exp (-β⁻¹ * t) = β := by
    rw [integral_exp_mul_Ioi (a := -β⁻¹) (by linarith) 0,
      mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, inv_inv]
  calc ∫ ω, max (Z ω) 0 ∂μ
      = ∫ t in Set.Ioi (0:ℝ), μ.real {ω : Ω | t < max (Z ω) 0} := hlayer
    _ ≤ ∫ t in Set.Ioi (0:ℝ), Real.exp (-β⁻¹ * t) := hmono
    _ = β := hexp_val
  /- @proof-region region.target-node.session.184e1cff2dc7ae2d end -/

end

end Statlib.Imported

