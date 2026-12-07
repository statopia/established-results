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
theorem statopia_math_node_3049548689_1856158b : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (B : ℝ) (hB : 0 < B) (hZ : Measurable Z)
    (hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (|Z ω| / B)) ∂μ ≤ ENNReal.ofReal 2),
    Integrable (fun ω => Z ω ^ 2) μ ∧ ∫ ω, Z ω ^ 2 ∂μ ≤ B ^ 2 := by
  /- @proof-region region.target-node.session.ca9778e532035bf1 begin -/
  intro Ω _ μ _ Z B hB hZ hexp
  have hf_meas : Measurable (fun ω : Ω => Real.exp (|Z ω| / B)) := by
    measurability
  have hf_aes : AEStronglyMeasurable (fun ω : Ω => Real.exp (|Z ω| / B)) μ :=
    hf_meas.aestronglyMeasurable
  have hf_nonneg : ∀ᵐ ω ∂μ, 0 ≤ Real.exp (|Z ω| / B) :=
    Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le)
  have hf_top : (∫⁻ ω, ENNReal.ofReal (Real.exp (|Z ω| / B)) ∂μ) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hexp ENNReal.ofReal_lt_top)
  have hf_int : Integrable (fun ω : Ω => Real.exp (|Z ω| / B)) μ :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hf_aes hf_nonneg).mp hf_top
  have hf_eq : (∫ ω, Real.exp (|Z ω| / B) ∂μ)
      = (∫⁻ ω, ENNReal.ofReal (Real.exp (|Z ω| / B)) ∂μ).toReal :=
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae hf_nonneg hf_aes
  have hf_le : (∫ ω, Real.exp (|Z ω| / B) ∂μ) ≤ 2 := by
    rw [hf_eq]
    calc (∫⁻ ω, ENNReal.ofReal (Real.exp (|Z ω| / B)) ∂μ).toReal
        ≤ (ENNReal.ofReal 2).toReal :=
          ENNReal.toReal_mono (ne_of_lt ENNReal.ofReal_lt_top) hexp
      _ = 2 := ENNReal.toReal_ofReal (by norm_num)
  have hsq_exp : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ Real.exp t - 1 := by
    intro t ht
    have hsum : (∑ i ∈ Finset.range 4, t ^ i / (i.factorial : ℝ)) ≤ Real.exp t :=
      Real.sum_le_exp_of_nonneg ht 4
    have h4 : (∑ i ∈ Finset.range 4, t ^ i / (i.factorial : ℝ))
        = 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
      norm_num [Finset.sum_range_succ]
    rw [h4] at hsum
    have hquad : 0 ≤ t ^ 2 / 6 - t / 2 + 1 := by
      nlinarith [sq_nonneg (t - 3 / 2)]
    have hprod : 0 ≤ t * (t ^ 2 / 6 - t / 2 + 1) := mul_nonneg ht hquad
    nlinarith [hsum, hprod]
  have hpt : ∀ ω : Ω, (Z ω) ^ 2 ≤ B ^ 2 * (Real.exp (|Z ω| / B) - 1) := by
    intro ω
    have hz : 0 ≤ |Z ω| / B := div_nonneg (abs_nonneg _) hB.le
    have hsq := hsq_exp (|Z ω| / B) hz
    have hBsq : 0 ≤ B ^ 2 := sq_nonneg B
    have h1 : B ^ 2 * (|Z ω| / B) ^ 2 ≤ B ^ 2 * (Real.exp (|Z ω| / B) - 1) :=
      mul_le_mul_of_nonneg_left hsq hBsq
    have heq : B ^ 2 * (|Z ω| / B) ^ 2 = (Z ω) ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp
    rwa [heq] at h1
  have hone : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by
    rw [MeasureTheory.integral_const]
    simp
  have hconst_int : Integrable (fun _ : Ω => (1 : ℝ)) μ :=
    MeasureTheory.integrable_const (1 : ℝ)
  have hf_sub_int : Integrable (fun ω : Ω => Real.exp (|Z ω| / B) - 1) μ :=
    hf_int.sub hconst_int
  have hg_int : Integrable (fun ω : Ω => B ^ 2 * (Real.exp (|Z ω| / B) - 1)) μ :=
    hf_sub_int.const_mul (B ^ 2)
  have hZ2_int : Integrable (fun ω : Ω => (Z ω) ^ 2) μ := by
    refine hg_int.mono' ?_ ?_
    · measurability
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Z ω))]
      exact hpt ω
  constructor
  · exact hZ2_int
  · have hdiff_nonneg :
        0 ≤ ∫ ω, (B ^ 2 * (Real.exp (|Z ω| / B) - 1) - (Z ω) ^ 2) ∂μ := by
      apply MeasureTheory.integral_nonneg
      intro ω
      exact sub_nonneg.mpr (hpt ω)
    have hsplit : (∫ ω, (B ^ 2 * (Real.exp (|Z ω| / B) - 1) - (Z ω) ^ 2) ∂μ)
        = (∫ ω, B ^ 2 * (Real.exp (|Z ω| / B) - 1) ∂μ) - ∫ ω, (Z ω) ^ 2 ∂μ :=
      MeasureTheory.integral_sub hg_int hZ2_int
    have hle1 : (∫ ω, (Z ω) ^ 2 ∂μ)
        ≤ ∫ ω, B ^ 2 * (Real.exp (|Z ω| / B) - 1) ∂μ := by
      rw [hsplit] at hdiff_nonneg
      linarith
    have hg_eval : (∫ ω, B ^ 2 * (Real.exp (|Z ω| / B) - 1) ∂μ)
        = B ^ 2 * ((∫ ω, Real.exp (|Z ω| / B) ∂μ) - 1) := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [MeasureTheory.integral_sub hf_int hconst_int, hone]
    have hle2 : (∫ ω, B ^ 2 * (Real.exp (|Z ω| / B) - 1) ∂μ) ≤ B ^ 2 := by
      rw [hg_eval]
      have h1 : (∫ ω, Real.exp (|Z ω| / B) ∂μ) - 1 ≤ 1 := by linarith
      have h2 : B ^ 2 * ((∫ ω, Real.exp (|Z ω| / B) ∂μ) - 1) ≤ B ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg B)
      simpa using h2
    linarith
  /- @proof-region region.target-node.session.ca9778e532035bf1 end -/

end

end Statlib.Imported

