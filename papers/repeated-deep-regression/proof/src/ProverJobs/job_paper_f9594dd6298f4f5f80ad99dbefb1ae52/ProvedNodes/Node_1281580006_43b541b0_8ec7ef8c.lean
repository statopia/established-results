import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1281580006_43b541b0 : ∀ {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (ξ : Ωp → ℝ) (hξ : Measurable ξ) (b3 : ℝ) (hb3 : 0 ≤ b3)
    (hint : Integrable (fun ω => Real.exp (|ξ ω| / b3)) μ)
    (hbound : ∫ ω, Real.exp (|ξ ω| / b3) ∂μ ≤ (2 : ℝ))
    (hzero : b3 = 0 → ∀ᵐ ω ∂μ, ξ ω = 0),
    Integrable (fun ω => ξ ω ^ 2) μ ∧
      ∫ ω, ξ ω ^ 2 ∂μ ≤ 4 * b3 ^ 2 := by
  /- @proof-region region.target-node.session.75d967e4db590988 begin -/
  intro Ωp _ μ _ ξ hmeas b3 hb3 hexp_int hexp_le hzero
  rcases eq_or_lt_of_le hb3 with hb | hbpos
  · have hb0 : b3 = 0 := hb.symm
    have hξ : ∀ᵐ ω ∂μ, ξ ω = 0 := hzero hb0
    have hsq : (fun ω => ξ ω ^ 2) =ᵐ[μ] (fun _ => (0 : ℝ)) :=
      hξ.mono (fun ω h => by simp [h])
    refine ⟨Integrable.congr (integrable_zero Ωp ℝ μ) hsq.symm, ?_⟩
    rw [integral_congr_ae hsq, hb0]
    simp
  · have key : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 ≤ Real.exp x := by
      intro x hx
      have h := Real.pow_div_factorial_le_exp x hx 2
      simpa using h
    have hbn : b3 ≠ 0 := ne_of_gt hbpos
    have hpt : ∀ ω : Ωp, ξ ω ^ 2 ≤ 2 * b3 ^ 2 * Real.exp (|ξ ω| / b3) := by
      intro ω
      have hu : 0 ≤ |ξ ω| / b3 := div_nonneg (abs_nonneg _) hbpos.le
      have h1 : (|ξ ω| / b3) ^ 2 / 2 ≤ Real.exp (|ξ ω| / b3) := key _ hu
      have h4 : (|ξ ω| / b3) ^ 2 ≤ 2 * Real.exp (|ξ ω| / b3) := by linarith
      have hb3u : b3 * (|ξ ω| / b3) = |ξ ω| := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hbn
      have hkey : b3 ^ 2 * (|ξ ω| / b3) ^ 2 = ξ ω ^ 2 := by
        rw [← mul_pow, hb3u, sq_abs]
      calc ξ ω ^ 2 = b3 ^ 2 * (|ξ ω| / b3) ^ 2 := hkey.symm
        _ ≤ b3 ^ 2 * (2 * Real.exp (|ξ ω| / b3)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg b3)
        _ = 2 * b3 ^ 2 * Real.exp (|ξ ω| / b3) := by ring
    have hg : Integrable (fun ω => 2 * b3 ^ 2 * Real.exp (|ξ ω| / b3)) μ :=
      hexp_int.const_mul (2 * b3 ^ 2)
    have hf : Integrable (fun ω => ξ ω ^ 2) μ := by
      refine hg.mono' ((hmeas.pow_const 2).aestronglyMeasurable) ?_
      have hbnd : ∀ᵐ ω ∂μ, ‖ξ ω ^ 2‖ ≤ 2 * b3 ^ 2 * Real.exp (|ξ ω| / b3) := by
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ξ ω))]
        exact hpt ω
      exact hbnd
    refine ⟨hf, ?_⟩
    have hmono : ∫ ω, ξ ω ^ 2 ∂μ ≤ ∫ ω, 2 * b3 ^ 2 * Real.exp (|ξ ω| / b3) ∂μ :=
      integral_mono_ae hf hg (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul] at hmono
    have h2b : (0 : ℝ) ≤ 2 * b3 ^ 2 := by positivity
    nlinarith [hmono, hexp_le, mul_le_mul_of_nonneg_left hexp_le h2b]
  /- @proof-region region.target-node.session.75d967e4db590988 end -/

end
end Statlib.Imported

