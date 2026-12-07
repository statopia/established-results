import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2403299591_8c593ac4_3e50a9fc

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
theorem statopia_math_node_3708348416_22a1dd71 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ) (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε Y : Ωp → Fin n → Fin m → ℝ) (f0 : 𝒳 → ℝ) (fhat : Ωp → 𝒳 → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
    (𝓕 : FunctionClass 𝒳) (b1 : ℝ)
    (hsup : SupNormBoundAssumption 𝓕 f0 b1)
    (herm : IsEmpiricalRiskMinimizer Y X 𝓕 fhat)
    (hf0 : Measurable f0)
    (hfhat_meas : Measurable (fun p : Ωp × 𝒳 => fhat p.1 p.2))
    (beta : ℝ) (hbeta : 0 ≤ beta),
    Integrable (fun ω => ((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) beta)
            * (fhat ω (X ω i j) - f0 (X ω i j))) μ
    ∧ (∫ ω, |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) beta)
              * (fhat ω (X ω i j) - f0 (X ω i j))| ∂μ
        ≤ 4 * b1 * b2 * Real.exp (-(beta / b2))) := by
  /- @proof-region region.target-node.session.5296872368b04546 begin -/
  intro 𝒳 _ _ Px _ n m hn hm Ωp _ μ _ b2 b3 X U ε Y f0 fhat hmodel 𝓕 b1 hsup herm hf0
    hfhat_meas β hβ
  rcases hmodel with ⟨hYeq, hYmeas, hXmeas, hUint, hUmean, hUindep, hUmap, hUcont, hUjmeas,
    hUslice, hUprod, hCross, hXindep, hXlaw, hb2nn, hUXmeas, hUexpint, hUexpbound, hUzero,
    hεindep, hεmeas, hεint, hεmean, hb3nn, hεexpint, hεexpbound, hεzero, hindep⟩
  have hb1pos : 0 < b1 := hsup.1
  have hf0bd : ∀ x, |f0 x| ≤ b1 := hsup.2.1
  have hFbd : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1 := hsup.2.2
  have hfhat_mem : ∀ ω, fhat ω ∈ 𝓕 := fun ω => (herm ω).1
  have hψb : ∀ ω x, |fhat ω x - f0 x| ≤ 2 * b1 := by
    intro ω x
    have h1 : |fhat ω x| ≤ b1 := hFbd (fhat ω) (hfhat_mem ω) x
    have h2 : |f0 x| ≤ b1 := hf0bd x
    have h3 : |fhat ω x - f0 x| ≤ |fhat ω x| + |f0 x| := by
      simpa [sub_eq_add_neg] using abs_add_le (fhat ω x) (-(f0 x))
    calc |fhat ω x - f0 x| ≤ |fhat ω x| + |f0 x| := h3
      _ ≤ b1 + b1 := add_le_add h1 h2
      _ = 2 * b1 := by ring
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hApos : (0 : ℝ) < ((n : ℝ) * (m : ℝ))⁻¹ := inv_pos.mpr (mul_pos hn0 hm0)
  have hnmne : ((n : ℝ) * (m : ℝ)) ≠ 0 := ne_of_gt (mul_pos hn0 hm0)
  have hsign_meas : Measurable (Real.sign : ℝ → ℝ) := by
    have hf : Measurable (Set.indicator (Set.Ioi (0 : ℝ)) (fun _ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ioi
    have hg : Measurable (Set.indicator (Set.Iio (0 : ℝ)) (fun _ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Iio
    have hfun : Real.sign = fun x : ℝ =>
        Set.indicator (Set.Ioi (0 : ℝ)) (fun _ => (1 : ℝ)) x -
          Set.indicator (Set.Iio (0 : ℝ)) (fun _ => (1 : ℝ)) x := by
      funext x
      rcases lt_trichotomy x 0 with h | h | h
      · rw [Real.sign_of_neg h]
        have h1 : x ∉ Set.Ioi (0 : ℝ) := not_lt.mpr h.le
        have h2 : x ∈ Set.Iio (0 : ℝ) := h
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
        norm_num
      · subst h
        rw [Real.sign_zero]
        have h1 : (0 : ℝ) ∉ Set.Ioi (0 : ℝ) := by simp
        have h2 : (0 : ℝ) ∉ Set.Iio (0 : ℝ) := by simp
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        norm_num
      · rw [Real.sign_of_pos h]
        have h1 : x ∈ Set.Ioi (0 : ℝ) := h
        have h2 : x ∉ Set.Iio (0 : ℝ) := not_lt.mpr h.le
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
        norm_num
    rw [hfun]
    exact hf.sub hg
  have hTpt : ∀ z : ℝ, |z - Real.sign z * min (|z|) β| ≤ |z| + β := by
    intro z
    have hsign_le : |Real.sign z| ≤ 1 := by
      rcases Real.sign_apply_eq z with h | h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
      · rw [h]; norm_num
    have hmin_nn : 0 ≤ min (|z|) β := le_min (abs_nonneg z) hβ
    have hmin_le : |min (|z|) β| ≤ β := by
      rw [abs_of_nonneg hmin_nn]
      exact min_le_right _ _
    have hmul : |Real.sign z * min (|z|) β| ≤ β := by
      rw [abs_mul]
      calc |Real.sign z| * |min (|z|) β| ≤ 1 * β :=
            mul_le_mul hsign_le hmin_le (abs_nonneg _) (by norm_num)
        _ = β := one_mul β
    have hsplit : |z - Real.sign z * min (|z|) β| ≤ |z| + |Real.sign z * min (|z|) β| := by
      simpa [sub_eq_add_neg] using abs_add_le z (-(Real.sign z * min (|z|) β))
    linarith
  have hTmeas : ∀ i j, Measurable (fun ω =>
      U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) := by
    intro i j
    have h := hUXmeas i j
    have h1 : Measurable (fun ω => Real.sign (U ω i (X ω i j))) := hsign_meas.comp h
    have h2 : Measurable (fun ω => min (|U ω i (X ω i j)|) β) := h.abs.min measurable_const
    exact h.sub (h1.mul h2)
  have hψmeas : ∀ i j, Measurable (fun ω => fhat ω (X ω i j) - f0 (X ω i j)) := by
    intro i j
    have h1 : Measurable (fun ω => fhat ω (X ω i j)) := by
      have hpair : Measurable (fun ω : Ωp => (ω, X ω i j)) := by
        measurability
      exact hfhat_meas.comp hpair
    have h2 : Measurable (fun ω => f0 (X ω i j)) := hf0.comp (hXmeas i j)
    exact h1.sub h2
  have hZdom : ∀ i j, ∀ᵐ ω ∂μ,
      |U ω i (X ω i j)| ≤ b2 * Real.exp (|U ω i (X ω i j)| / b2) := by
    intro i j
    rcases lt_or_eq_of_le hb2nn with hpos | hzero
    · filter_upwards with ω
      have h1 : |U ω i (X ω i j)| / b2 ≤ Real.exp (|U ω i (X ω i j)| / b2) :=
        le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
      have h2 : |U ω i (X ω i j)| ≤ Real.exp (|U ω i (X ω i j)| / b2) * b2 :=
        (div_le_iff₀ hpos).mp h1
      calc |U ω i (X ω i j)| ≤ Real.exp (|U ω i (X ω i j)| / b2) * b2 := h2
        _ = b2 * Real.exp (|U ω i (X ω i j)| / b2) := by ring
    · have hb : b2 = 0 := hzero.symm
      have hz : ∀ᵐ ω ∂μ, U ω i (X ω i j) = 0 := hUzero hb i j
      filter_upwards [hz] with ω hω
      rw [hω, hb]
      simp
  have hTabsint : ∀ i j, Integrable (fun ω =>
      |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β|) μ := by
    intro i j
    have hdom : Integrable (fun ω => b2 * Real.exp (|U ω i (X ω i j)| / b2) + β) μ :=
      ((hUexpint i j).const_mul b2).add (integrable_const β)
    refine Integrable.mono' hdom ?_ ?_
    · exact (hTmeas i j).abs.aestronglyMeasurable
    · filter_upwards [hZdom i j] with ω hω
      have h := hTpt (U ω i (X ω i j))
      rw [Real.norm_eq_abs, abs_abs]
      linarith
  have hTbd : ∀ i j, ∫ ω,
      |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| ∂μ
      ≤ 2 * b2 * Real.exp (-(β / b2)) := by
    intro i j
    have h := statopia_math_node_2403299591_8c593ac4 (hUXmeas i j) hb2nn (hUexpint i j)
      (fun _ => hUexpbound i j) (fun h0 => hUzero h0 i j) hβ
    have hneg : -(β / b2) = -β / b2 := by rw [neg_div]
    rw [hneg]
    exact h
  have hPint : ∀ i j, Integrable (fun ω =>
      (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
        (fhat ω (X ω i j) - f0 (X ω i j))) μ := by
    intro i j
    have hdom : Integrable (fun ω => 2 * b1 *
        |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β|) μ :=
      (hTabsint i j).const_mul (2 * b1)
    refine Integrable.mono' hdom ((hTmeas i j).mul (hψmeas i j)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    calc |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| *
          |fhat ω (X ω i j) - f0 (X ω i j)|
        ≤ |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| *
            (2 * b1) := mul_le_mul_of_nonneg_left (hψb ω (X ω i j)) (abs_nonneg _)
      _ = 2 * b1 *
          |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| := by ring
  have hSumInt : Integrable (fun ω => ∑ i : Fin n, ∑ j : Fin m,
      (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
        (fhat ω (X ω i j) - f0 (X ω i j))) μ := by
    refine integrable_finset_sum Finset.univ (fun i _ => ?_)
    exact integrable_finset_sum Finset.univ (fun j _ => hPint i j)
  have hRint : Integrable (fun ω => ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
        (fhat ω (X ω i j) - f0 (X ω i j))) μ := hSumInt.const_mul _
  have hRdom : ∀ ω : Ωp, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
        (fhat ω (X ω i j) - f0 (X ω i j))|
      ≤ 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| := by
    intro ω
    have h1 : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
          (fhat ω (X ω i j) - f0 (X ω i j))|
        = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
          (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
            (fhat ω (X ω i j) - f0 (X ω i j))| := by
      rw [abs_mul, abs_of_nonneg hApos.le]
    rw [h1]
    have h2 : |∑ i : Fin n, ∑ j : Fin m,
          (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
            (fhat ω (X ω i j) - f0 (X ω i j))|
        ≤ ∑ i : Fin n, ∑ j : Fin m,
          |(U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
            (fhat ω (X ω i j) - f0 (X ω i j))| := by
      refine le_trans (Finset.abs_sum_le_sum_abs (fun i : Fin n => ∑ j : Fin m,
        (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
          (fhat ω (X ω i j) - f0 (X ω i j))) Finset.univ) ?_
      exact Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs (fun j : Fin m =>
        (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
          (fhat ω (X ω i j) - f0 (X ω i j))) Finset.univ)
    have h3 : ∀ i j, |(U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
            (fhat ω (X ω i j) - f0 (X ω i j))|
        ≤ 2 * b1 * |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| := by
      intro i j
      rw [abs_mul]
      calc |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| *
            |fhat ω (X ω i j) - f0 (X ω i j)|
          ≤ |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| * (2 * b1) :=
            mul_le_mul_of_nonneg_left (hψb ω (X ω i j)) (abs_nonneg _)
        _ = 2 * b1 *
            |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| := by ring
    have h4 : ∑ i : Fin n, ∑ j : Fin m,
          |(U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
            (fhat ω (X ω i j) - f0 (X ω i j))|
        ≤ ∑ i : Fin n, ∑ j : Fin m, 2 * b1 *
          |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h3 i j))
    have h5 : ∑ i : Fin n, ∑ j : Fin m, 2 * b1 *
          |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β|
        = 2 * b1 * ∑ i : Fin n, ∑ j : Fin m,
          |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| := by
      simp only [Finset.mul_sum]
    calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
          (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
            (fhat ω (X ω i j) - f0 (X ω i j))|
        ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          |(U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
            (fhat ω (X ω i j) - f0 (X ω i j))| := mul_le_mul_of_nonneg_left h2 hApos.le
      _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, 2 * b1 *
          |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| :=
            mul_le_mul_of_nonneg_left h4 hApos.le
      _ = 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| := by
            rw [h5]; ring
  have habsint : Integrable (fun ω => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
        (fhat ω (X ω i j) - f0 (X ω i j))|) μ := by
    simpa [Real.norm_eq_abs] using hRint.norm
  have hDint : Integrable (fun ω => 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β|) μ := by
    have hinner : Integrable (fun ω => ∑ i : Fin n, ∑ j : Fin m,
        |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β|) μ :=
      integrable_finset_sum Finset.univ (fun i _ =>
        integrable_finset_sum Finset.univ (fun j _ => hTabsint i j))
    exact hinner.const_mul _
  constructor
  · exact hRint
  · have hbound : ∫ ω, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
          (fhat ω (X ω i j) - f0 (X ω i j))| ∂μ
        ≤ ∫ ω, 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| ∂μ :=
      integral_mono_ae habsint hDint (Filter.Eventually.of_forall hRdom)
    have hDval : ∫ ω, 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| ∂μ
        = 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ∫ ω, |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| ∂μ := by
      rw [integral_const_mul]
      congr 1
      rw [integral_finset_sum Finset.univ
        (fun i _ => integrable_finset_sum Finset.univ (fun j _ => hTabsint i j))]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [integral_finset_sum Finset.univ (fun j _ => hTabsint i j)])
    have hsumval : ∑ i : Fin n, ∑ j : Fin m, (2 * b2 * Real.exp (-(β / b2)))
        = (n : ℝ) * (m : ℝ) * (2 * b2 * Real.exp (-(β / b2))) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    have hsumle : ∑ i : Fin n, ∑ j : Fin m,
        ∫ ω, |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| ∂μ
        ≤ (n : ℝ) * (m : ℝ) * (2 * b2 * Real.exp (-(β / b2))) := by
      refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hTbd i j))) ?_
      exact le_of_eq hsumval
    have hA1 : ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ)) = 1 := inv_mul_cancel₀ hnmne
    calc ∫ ω, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
          (fhat ω (X ω i j) - f0 (X ω i j))| ∂μ
        ≤ ∫ ω, 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| ∂μ := hbound
      _ = 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ∫ ω, |U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β| ∂μ :=
            hDval
      _ ≤ 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ *
          ((n : ℝ) * (m : ℝ) * (2 * b2 * Real.exp (-(β / b2)))) :=
            mul_le_mul_of_nonneg_left hsumle (mul_nonneg (by linarith [hb1pos]) hApos.le)
      _ = 4 * b1 * b2 * Real.exp (-(β / b2)) := by
            calc 2 * b1 * ((n : ℝ) * (m : ℝ))⁻¹ *
                  ((n : ℝ) * (m : ℝ) * (2 * b2 * Real.exp (-(β / b2))))
                = 2 * b1 * (((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ))) *
                    (2 * b2 * Real.exp (-(β / b2))) := by ring
              _ = 2 * b1 * 1 * (2 * b2 * Real.exp (-(β / b2))) := by rw [hA1]
              _ = 4 * b1 * b2 * Real.exp (-(β / b2)) := by ring
  /- @proof-region region.target-node.session.5296872368b04546 end -/

end

end Statlib.Imported

