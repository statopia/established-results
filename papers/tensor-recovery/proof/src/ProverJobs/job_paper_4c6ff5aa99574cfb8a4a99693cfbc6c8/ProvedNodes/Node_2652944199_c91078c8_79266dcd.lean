import Statlib.StatFoundation.Vocabulary.OrliczNorm
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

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
theorem statopia_math_node_2652944199_c91078c8 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (hXnn : ∀ ω, 0 ≤ X ω)
    (K : ℝ) (hK : 0 < K)
    (hpsi : Statlib.StatFoundation.Vocabulary.orliczNorm (1 : ℝ) X μ ≤ ENNReal.ofReal K)
    (hexp_int : Integrable (fun ω => Real.exp (X ω / (2 * K))) μ),
    (∫ ω, Real.exp (X ω / (2 * K)) ∂μ) ≤ 2 := by
  /- @proof-region region.target-node.session.3cfa21d9a10f4fd4 begin -/
  intro Ω _ μ _ X hX hXnn K hK hpsi hexp
  unfold Statlib.StatFoundation.Vocabulary.orliczNorm Statlib.StatFoundation.Vocabulary.psiOrlicz at hpsi
  have h2K : (0 : ℝ) ≤ 2 * K := by linarith
  have hKc : ENNReal.ofReal K < ENNReal.ofReal (2 * K) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < 2 * K)]
    linarith
  have hlt :
      sInf {t : ℝ≥0∞ | 0 < t ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp ((|X ω| / t.toReal) ^ (1 : ℝ)) - 1) ∂μ ≤ 1}
        < ENNReal.ofReal (2 * K) := lt_of_le_of_lt hpsi hKc
  obtain ⟨b, hbS, hbc⟩ := sInf_lt_iff.1 hlt
  obtain ⟨hb0, hbint⟩ := hbS
  have hbc' : b ≤ ENNReal.ofReal (2 * K) := le_of_lt hbc
  have hc_top : ENNReal.ofReal (2 * K) ≠ ⊤ := ENNReal.ofReal_lt_top.ne
  have hc_real : (ENNReal.ofReal (2 * K)).toReal = 2 * K := ENNReal.toReal_ofReal h2K
  have hb_le : b.toReal ≤ (ENNReal.ofReal (2 * K)).toReal := ENNReal.toReal_mono hc_top hbc'
  have hb_ne_top : b ≠ ⊤ := ne_top_of_le_ne_top hc_top hbc'
  have hb_pos : 0 < b.toReal := by
    apply ENNReal.ofReal_pos.1
    rw [ENNReal.ofReal_toReal hb_ne_top]
    exact hb0
  have hpt : ∀ ω : Ω, ENNReal.ofReal (Real.exp ((|X ω| / (ENNReal.ofReal (2 * K)).toReal) ^ (1 : ℝ)) - 1)
      ≤ ENNReal.ofReal (Real.exp ((|X ω| / b.toReal) ^ (1 : ℝ)) - 1) := by
    intro ω
    refine ENNReal.ofReal_mono (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
    rw [Real.rpow_one, Real.rpow_one]
    exact div_le_div_of_nonneg_left (abs_nonneg (X ω)) hb_pos hb_le
  have hmain : ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1) ∂μ ≤ 1 := by
    have hstep :
        ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp ((|X ω| / (ENNReal.ofReal (2 * K)).toReal) ^ (1 : ℝ)) - 1) ∂μ ≤ 1 :=
      le_trans (lintegral_mono hpt) hbint
    have hcongr :
        (fun ω : Ω => ENNReal.ofReal (Real.exp ((|X ω| / (ENNReal.ofReal (2 * K)).toReal) ^ (1 : ℝ)) - 1))
          = fun ω : Ω => ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1) := by
      funext ω
      rw [hc_real, Real.rpow_one, abs_of_nonneg (hXnn ω)]
    rw [hcongr] at hstep
    exact hstep
  have hgint : Integrable (fun ω : Ω => Real.exp (X ω / (2 * K)) - 1) μ :=
    hexp.sub (integrable_const (1 : ℝ))
  have hgnonneg : 0 ≤ᵐ[μ] (fun ω : Ω => Real.exp (X ω / (2 * K)) - 1) := by
    apply Filter.Eventually.of_forall
    intro ω
    have hx : 0 ≤ X ω / (2 * K) := div_nonneg (hXnn ω) h2K
    have h1 : Real.exp 0 ≤ Real.exp (X ω / (2 * K)) := Real.exp_le_exp.2 hx
    simpa using h1
  have hof : ENNReal.ofReal (∫ ω : Ω, (Real.exp (X ω / (2 * K)) - 1) ∂μ)
      = ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1) ∂μ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgint hgnonneg
  have hle : (∫ ω : Ω, (Real.exp (X ω / (2 * K)) - 1) ∂μ) ≤ 1 := by
    have h : ENNReal.ofReal (∫ ω : Ω, (Real.exp (X ω / (2 * K)) - 1) ∂μ) ≤ (1 : ℝ≥0∞) := by
      rw [hof]
      exact hmain
    exact ENNReal.ofReal_le_one.1 h
  have hsub : (∫ ω : Ω, (Real.exp (X ω / (2 * K)) - 1) ∂μ)
      = (∫ ω : Ω, Real.exp (X ω / (2 * K)) ∂μ) - 1 := by
    rw [integral_sub hexp (integrable_const (1 : ℝ))]
    simp
  linarith
  /- @proof-region region.target-node.session.3cfa21d9a10f4fd4 end -/

end Statlib.Imported
end

