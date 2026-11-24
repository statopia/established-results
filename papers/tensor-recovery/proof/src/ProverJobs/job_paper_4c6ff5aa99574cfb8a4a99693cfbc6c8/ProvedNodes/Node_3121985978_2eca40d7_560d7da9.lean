import Statlib.StatFoundation.BasicAnalysis.ENNRealBridge
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2652944199_c91078c8_79266dcd

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_3121985978_2eca40d7 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (hXnn : ∀ ω, 0 ≤ X ω)
    (K : ℝ) (hK : 0 < K)
    (hpsi : wobPsi1Norm X μ ≤ ENNReal.ofReal K)
    (hexp_int : Integrable (fun ω => Real.exp (X ω / (2 * K))) μ),
    (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) ≤ 2 ∧
      ∀ x : ℝ, 0 ≤ x →
        μ {ω | x < X ω} ≤ ENNReal.ofReal (2 * Real.exp (-x / (2 * K))) := by
  /- @proof-region region.target-node.session.35b281c7663b9593 begin -/
  intro Ω _ μ _ X hX hXnn K hK hpsi hexp_int
  have hInt : (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) ≤ 2 :=
    statopia_math_node_2652944199_c91078c8 μ X hX hXnn K hK
      (by simpa only [wobPsi1Norm] using hpsi) hexp_int
  refine ⟨hInt, ?_⟩
  intro x hx
  have h2K : (0 : ℝ) < 2 * K := by linarith [hK]
  have hfnn : 0 ≤ᵐ[μ] (fun ω => Real.exp (X ω / (2 * K))) :=
    Filter.Eventually.of_forall (fun ω => (Real.exp_pos (X ω / (2 * K))).le)
  have ht : (0 : ℝ) < Real.exp (x / (2 * K)) := Real.exp_pos (x / (2 * K))
  have hmarkov := Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.meas_ge_le_ofReal_integral_div μ (fun ω => Real.exp (X ω / (2 * K))) hfnn hexp_int (Real.exp (x / (2 * K))) ht
  have hsubset : {ω | x < X ω} ⊆ {ω | Real.exp (x / (2 * K)) ≤ Real.exp (X ω / (2 * K))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hxc : x / (2 * K) < X ω / (2 * K) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right hω (inv_pos.mpr h2K)
    exact (Real.exp_lt_exp.mpr hxc).le
  refine le_trans (measure_mono hsubset) (le_trans hmarkov ?_)
  apply ENNReal.ofReal_le_ofReal
  have hquot : (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) / Real.exp (x / (2 * K)) ≤ 2 * Real.exp (-x / (2 * K)) := by
    rw [div_le_iff₀ ht]
    have hprod : Real.exp (-x / (2 * K)) * Real.exp (x / (2 * K)) = 1 := by
      rw [← Real.exp_add]
      have hz : -x / (2 * K) + x / (2 * K) = 0 := by ring
      rw [hz, Real.exp_zero]
    calc (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) ≤ 2 := hInt
      _ = (2 * Real.exp (-x / (2 * K))) * Real.exp (x / (2 * K)) := by rw [mul_assoc, hprod, mul_one]
  exact hquot
  /- @proof-region region.target-node.session.35b281c7663b9593 end -/

end Statlib.Imported
end

