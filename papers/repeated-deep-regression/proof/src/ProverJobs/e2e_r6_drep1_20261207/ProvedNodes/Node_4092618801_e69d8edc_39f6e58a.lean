import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3049548689_1856158b_b4fb4c1f
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_846548078_94df54f4_91e3614c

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
theorem statopia_math_node_4092618801_e69d8edc : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε Y : Ωp → Fin n → Fin m → ℝ) (f0 : 𝒳 → ℝ) (fhat : Ωp → 𝒳 → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
    (hf0 : Measurable f0)
    (hfhat_meas : Measurable (fun p : Ωp × 𝒳 => fhat p.1 p.2))
    (hintP : Integrable (fun ω => ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) μ)
    (𝓕 : FunctionClass 𝒳) (hF_meas : IsMeasurableClass 𝓕)
    (b1 rstar : ℝ) (φ : ℝ → ℝ)
    (hsup : SupNormBoundAssumption 𝓕 f0 b1)
    (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
    (herm : IsEmpiricalRiskMinimizer Y X 𝓕 fhat),
    ∫ ω, |∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x) * (fhat ω x - f0 x) ∂Px| ∂μ
      ≤ (1 / 32 : ℝ) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
        + 8 * b2 ^ 2 / (n : ℝ) := by
  /- @proof-region region.target-node.session.69fee8b67a25eef7 begin -/
  intro 𝒳 _ _ Px _ n m hn hm Ωp _ μ _ b2 b3 X U ε Y f0 fhat hmodel hf0 hfhat_meas hintP 𝓕 hF_meas b1 rstar φ hsup hfix herm
  classical
  have hmodel' := hmodel
  obtain ⟨_, _, _, _, _, _, _, _, hUmeas, _⟩ := hmodel'
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let V : Ωp → 𝒳 → ℝ := fun ω x => (n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x
  let ψ : Ωp → 𝒳 → ℝ := fun ω x => fhat ω x - f0 x
  have hb1pos : 0 < b1 := hsup.1
  have hf0bdd : ∀ x, |f0 x| ≤ b1 := hsup.2.1
  have hbdd : ∀ ω x, |fhat ω x| ≤ b1 := by
    have hU : IsUniformlyBoundedClass 𝓕 b1 := hsup.2.2
    simp only [IsUniformlyBoundedClass] at hU
    intro ω x
    exact hU (fhat ω) (herm ω).1 x
  have hψbdd : ∀ p : Ωp × 𝒳, |ψ p.1 p.2| ≤ 2 * b1 := by
    intro p
    have h1 : |fhat p.1 p.2| ≤ b1 := hbdd p.1 p.2
    have h2 : |f0 p.2| ≤ b1 := hf0bdd p.2
    have h3 : |ψ p.1 p.2| = |fhat p.1 p.2 - f0 p.2| := rfl
    rw [h3]
    calc |fhat p.1 p.2 - f0 p.2| ≤ |fhat p.1 p.2| + |f0 p.2| := abs_sub _ _
      _ ≤ 2 * b1 := by linarith
  have hVmeas : Measurable (fun p : Ωp × 𝒳 => V p.1 p.2) := by
    have h : Measurable (fun p : Ωp × 𝒳 => ∑ i : Fin n, U p.1 i p.2) :=
      Finset.measurable_sum _ (fun i _ => hUmeas i)
    exact h.const_mul _
  have hψmeas : Measurable (fun p : Ωp × 𝒳 => ψ p.1 p.2) :=
    hfhat_meas.sub (hf0.comp measurable_snd)
  have hHmeas : Measurable (fun p : Ωp × 𝒳 => V p.1 p.2 * ψ p.1 p.2) := hVmeas.mul hψmeas
  have hchild := statopia_math_node_846548078_94df54f4 Px n m hn hm μ b2 b3 X U ε Y f0 hmodel
  have hWint : Integrable (fun p : Ωp × 𝒳 => V p.1 p.2 ^ 2) (μ.prod Px) := hchild.1
  have hWb : ∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px) ≤ b2 ^ 2 / (n : ℝ) := hchild.2
  have hψ2meas : Measurable (fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2) := by
    have hEq : (fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2) = (fun p : Ωp × 𝒳 => ψ p.1 p.2 * ψ p.1 p.2) := by
      funext p
      ring
    rw [hEq]
    exact hψmeas.mul hψmeas
  have hKint : Integrable (fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2) (μ.prod Px) := by
    refine Integrable.of_bound (f := fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2)
      hψ2meas.aestronglyMeasurable ((2 * b1) ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ψ p.1 p.2 ≤ 2 * b1 := (abs_le.mp (hψbdd p)).2
    have h2 : -(2 * b1) ≤ ψ p.1 p.2 := (abs_le.mp (hψbdd p)).1
    have h3 : (0 : ℝ) ≤ 2 * b1 + ψ p.1 p.2 := by linarith
    have h4 : (0 : ℝ) ≤ 2 * b1 - ψ p.1 p.2 := by linarith
    nlinarith [mul_nonneg h3 h4]
  have hGint : Integrable (fun p : Ωp × 𝒳 => 8 * V p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2) (μ.prod Px) :=
    (hWint.const_mul 8).add (hKint.const_mul (1 / 32))
  have hGval : ∫ p : Ωp × 𝒳, 8 * V p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2 ∂(μ.prod Px)
      = 8 * (∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px)) +
        (1 / 32) * (∫ p : Ωp × 𝒳, ψ p.1 p.2 ^ 2 ∂(μ.prod Px)) := by
    rw [MeasureTheory.integral_add (hWint.const_mul 8) (hKint.const_mul (1 / 32)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hKval : ∫ p : Ωp × 𝒳, ψ p.1 p.2 ^ 2 ∂(μ.prod Px)
      = ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ :=
    MeasureTheory.integral_prod (fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2) hKint
  have htop : ∀ g : 𝒳 → ℝ, (∀ a, 0 ≤ g a) →
      ENNReal.ofReal (∫ a, g a ∂Px) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂Px := by
    intro g hg
    by_cases h : Integrable g Px
    · rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall hg)]
    · rw [MeasureTheory.integral_undef h, ENNReal.ofReal_zero]
      exact zero_le _
  have hstep1 : ∀ ω : Ωp, ENNReal.ofReal |∫ x, V ω x * ψ ω x ∂Px|
      ≤ ∫⁻ x, ENNReal.ofReal |V ω x * ψ ω x| ∂Px := by
    intro ω
    refine le_trans (ENNReal.ofReal_le_ofReal
      (MeasureTheory.abs_integral_le_integral_abs (μ := Px) (f := fun x => V ω x * ψ ω x))) ?_
    exact htop _ (fun x => abs_nonneg _)
  have hpt : ∀ p : Ωp × 𝒳, ENNReal.ofReal |V p.1 p.2 * ψ p.1 p.2|
      ≤ ENNReal.ofReal (8 * V p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2) := by
    intro p
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : |V p.1 p.2 * ψ p.1 p.2| = |V p.1 p.2| * |ψ p.1 p.2| := abs_mul _ _
    have ha : (|V p.1 p.2| : ℝ) ^ 2 = V p.1 p.2 ^ 2 := sq_abs _
    have hb : (|ψ p.1 p.2| : ℝ) ^ 2 = ψ p.1 p.2 ^ 2 := sq_abs _
    have hnn : (0 : ℝ) ≤ (16 * |V p.1 p.2| - |ψ p.1 p.2|) ^ 2 := sq_nonneg _
    nlinarith [hm, ha, hb, hnn]
  have hfinal : ENNReal.ofReal
      (∫ ω, |∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x) * (fhat ω x - f0 x) ∂Px| ∂μ)
      ≤ ENNReal.ofReal
        ((1 / 32) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ) + 8 * b2 ^ 2 / (n : ℝ)) := by
    have heq : (∫ ω, |∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x) * (fhat ω x - f0 x) ∂Px| ∂μ)
        = ∫ ω, |∫ x, V ω x * ψ ω x ∂Px| ∂μ := rfl
    rw [heq]
    calc ENNReal.ofReal (∫ ω, |∫ x, V ω x * ψ ω x ∂Px| ∂μ)
        ≤ ∫⁻ ω, ENNReal.ofReal |∫ x, V ω x * ψ ω x ∂Px| ∂μ := by
          by_cases h : Integrable (fun ω => |∫ x, V ω x * ψ ω x ∂Px|) μ
          · rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal h
              (Filter.Eventually.of_forall fun ω => abs_nonneg _)]
          · rw [MeasureTheory.integral_undef h, ENNReal.ofReal_zero]
            exact zero_le _
      _ ≤ ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |V ω x * ψ ω x| ∂Px ∂μ := lintegral_mono hstep1
      _ = ∫⁻ p : Ωp × 𝒳, ENNReal.ofReal |V p.1 p.2 * ψ p.1 p.2| ∂(μ.prod Px) := by
          rw [MeasureTheory.lintegral_prod
            (fun p : Ωp × 𝒳 => ENNReal.ofReal |V p.1 p.2 * ψ p.1 p.2|)
            (hHmeas.abs.ennreal_ofReal.aemeasurable)]
      _ ≤ ∫⁻ p : Ωp × 𝒳,
            ENNReal.ofReal (8 * V p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2) ∂(μ.prod Px) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal
            (∫ p : Ωp × 𝒳, 8 * V p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2 ∂(μ.prod Px)) := by
          rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hGint
            (Filter.Eventually.of_forall fun p => by positivity)]
      _ = ENNReal.ofReal
            (8 * (∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px)) +
              (1 / 32) * (∫ p : Ωp × 𝒳, ψ p.1 p.2 ^ 2 ∂(μ.prod Px))) := by
          rw [hGval]
      _ ≤ ENNReal.ofReal
            ((1 / 32) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ) + 8 * b2 ^ 2 / (n : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← hKval]
          have h8 : 8 * (∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px)) ≤
              8 * b2 ^ 2 / (n : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hWb (show (0 : ℝ) ≤ 8 by norm_num)
            calc 8 * (∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px)) ≤ 8 * (b2 ^ 2 / (n : ℝ)) := h
              _ = 8 * b2 ^ 2 / (n : ℝ) := by ring
          linarith
  have hLnn : 0 ≤ ∫ ω, |∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x) * (fhat ω x - f0 x) ∂Px| ∂μ :=
    integral_nonneg fun ω => abs_nonneg _
  have hRnn : 0 ≤ (1 / 32) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ) + 8 * b2 ^ 2 / (n : ℝ) := by
    have h1 : 0 ≤ ∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ :=
      integral_nonneg fun ω => integral_nonneg fun x => sq_nonneg _
    have h2 : (0 : ℝ) ≤ b2 ^ 2 := sq_nonneg b2
    have h4 : (0 : ℝ) ≤ 8 * b2 ^ 2 / (n : ℝ) := div_nonneg (by linarith) (le_of_lt hnpos)
    linarith
  have hto := ENNReal.toReal_mono (by simp) hfinal
  rwa [ENNReal.toReal_ofReal hLnn, ENNReal.toReal_ofReal hRnn] at hto
  /- @proof-region region.target-node.session.69fee8b67a25eef7 end -/

end

end Statlib.Imported

