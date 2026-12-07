import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1331615604_23f8117c_7d7d6275
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2266953861_93cc9521_3f423a4a
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2403299591_8c593ac4_3e50a9fc
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3049548689_1856158b_b4fb4c1f
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3181724952_991bed4e_bceccb36
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3708348416_22a1dd71_cacdabf5
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_4092618801_e69d8edc_39f6e58a
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_974231129_40190ae0_8e1ef794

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
theorem statopia_math_node_2688691659_5b61b32a : ∃ KU : ℝ, 0 < KU ∧
      ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
        (Px : Measure 𝒳) [IsProbabilityMeasure Px]
        (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ)
        (hF_meas : IsMeasurableClass 𝓕)
        (hdense : HasCountablePointwiseDenseSubclass 𝓕)
        (hf0_meas : Measurable f0)
        (b1 rstar : ℝ) (φ : ℝ → ℝ)
        (hsup : SupNormBoundAssumption 𝓕 f0 b1)
        (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
        {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
        (b2 b3 : ℝ) (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
        (ε Y : Ωp → Fin n → Fin m → ℝ) (fhat : Ωp → 𝒳 → ℝ)
        (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
        (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
        (herm : IsEmpiricalRiskMinimizer Y X 𝓕 fhat)
        (hfhat_meas : Measurable (fun p : Ωp × 𝒳 => fhat p.1 p.2))
        (hintP : Integrable (fun ω => ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) μ),
        |(1 / ((n : ℝ) * (m : ℝ))) * ∫ ω, (∑ i : Fin n, ∑ j : Fin m,
            U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j))) ∂μ|
          ≤ (1 / 16) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
            + 8 * b2 ^ 2 / (n : ℝ)
            + KU * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ))
            + KU * (rstar + 1 / ((n : ℝ) * (m : ℝ))) *
                (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
  /- @proof-region region.target-node.session.95d63483530c8de7 begin -/
  refine ⟨(10 : ℝ) ^ 20, by norm_num, ?_⟩
  intro 𝒳 _ _ Px _ 𝓕 f0 hclass hdense hf0_meas b1 rstar φ hsup n m hn hm Ωp _ μ _ b2 b3 X U ε Y fhat
    hmodel hfix herm hfhat_meas hintP
  have hb1 : 0 < b1 := hsup.1
  have hf0_bound : ∀ x, |f0 x| ≤ b1 := hsup.2.1
  set β : ℝ := 2 * b2 * Real.log (n : ℝ) with hβdef
  have hmodel' := hmodel
  obtain ⟨hYeq, hYmeas, hXmeas, hUint, hUmean, hUindep, hUmap, hUcont, hUjmeas, hUslice, hUprod,
    hCross, hXindep, hXlaw, hb2, hUXmeas, hUexpint, hUexpbound, hUzero, hεindep, hεmeas, hεint,
    hεmean, hb3nn, hεexpint, hεexpbound, hεzero, hindep⟩ := hmodel'
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hβ : 0 ≤ β := by
    rw [hβdef]
    exact mul_nonneg (mul_nonneg (by norm_num) hb2) hlogn
  have hmem : ∀ ω, fhat ω ∈ 𝓕 := fun ω => (herm ω).1
  have hψ : ∀ ω x, |fhat ω x - f0 x| ≤ 2 * b1 := by
    intro ω x
    have h1 : |f0 x| ≤ b1 := hf0_bound x
    have h2 : |fhat ω x| ≤ b1 := hsup.2.2 (fhat ω) (hmem ω) x
    have h3 : |fhat ω x - f0 x| ≤ |fhat ω x| + |f0 x| := by
      simpa using abs_add_le (fhat ω x) (-(f0 x))
    nlinarith [h1, h2, h3]
  obtain ⟨hIint, hIpt, hIbd⟩ :=
    statopia_math_node_974231129_40190ae0 Px n m hn hm μ b2 b3 X U ε Y f0 fhat hmodel hf0_meas
      hfhat_meas hintP 𝓕 b1 rstar φ hclass hdense hsup hfix herm β hβ
  obtain ⟨hIIint, hIIbd⟩ :=
    statopia_math_node_3708348416_22a1dd71 Px n m hn hm μ b2 b3 X U ε Y f0 fhat hmodel 𝓕 b1 hsup
      herm hf0_meas hfhat_meas β hβ
  obtain ⟨⟨hCint, hCpt⟩, hC2, hCbd⟩ :=
    statopia_math_node_3181724952_991bed4e Px n m hn hm μ b2 b3 X U ε Y f0 fhat 𝓕 b1 rstar φ
      hmodel hf0_meas hfhat_meas hintP hclass hsup hfix herm β hβ
  have hTint : ∀ (ω : Ωp) (i : Fin n), Integrable
      (fun x : 𝒳 => Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x)) Px := by
    intro ω i
    have h1m : Measurable (fun x : 𝒳 => U ω i x) :=
      (hUjmeas i).comp (Measurable.prodMk measurable_const measurable_id)
    have h2m : Measurable (fun x : 𝒳 => fhat ω x - f0 x) :=
      (hfhat_meas.comp (Measurable.prodMk measurable_const measurable_id)).sub hf0_meas
    have hclamp : ∀ z : ℝ, Real.sign z * min (|z|) β = min β (max (-β) z) := by
      intro z
      rcases lt_trichotomy z 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt, neg_one_mul]
        rcases le_total (-β) z with hle | hge
        · rw [min_eq_left (by linarith), max_eq_right hle, min_eq_right (by linarith)]
          ring
        · rw [min_eq_right (by linarith), max_eq_left hge,
            min_eq_right (by linarith)]
      · rw [heq, Real.sign_zero, abs_zero, min_eq_left hβ, zero_mul,
          max_eq_right (by linarith), min_eq_right hβ]
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul, max_eq_right (by linarith)]
        exact min_comm z β
    have hcont : Continuous (fun z : ℝ => min β (max (-β) z)) :=
      continuous_const.min (continuous_const.max continuous_id)
    have hTm : Measurable (fun x : 𝒳 => Real.sign (U ω i x) * min (|U ω i x|) β) := by
      have hEq : (fun x : 𝒳 => Real.sign (U ω i x) * min (|U ω i x|) β)
          = (fun x : 𝒳 => min β (max (-β) (U ω i x))) := funext fun x => hclamp (U ω i x)
      rw [hEq]
      exact hcont.measurable.comp h1m
    have h3m : Measurable (fun x : 𝒳 =>
        Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x)) :=
      hTm.mul h2m
    have hTb : ∀ x : 𝒳, |Real.sign (U ω i x) * min (|U ω i x|) β| ≤ β := by
      intro x
      have hbm : |min (|U ω i x|) β| ≤ β := by
        rw [abs_of_nonneg (le_min (abs_nonneg _) hβ)]
        exact min_le_right _ _
      obtain h | h | h := Real.sign_apply_eq (U ω i x)
      · rw [h, neg_one_mul, abs_neg]; exact hbm
      · rw [h, zero_mul, abs_zero]; exact hβ
      · rw [h, one_mul]; exact hbm
    have hnn : (0 : ℝ) ≤ 2 * b1 * β :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hb1)) hβ
    refine Integrable.mono' (integrable_const (2 * b1 * β)) h3m.aestronglyMeasurable ?_
    filter_upwards with x
    have hb : |Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x)| ≤ 2 * b1 * β := by
      rw [abs_mul]
      calc |Real.sign (U ω i x) * min (|U ω i x|) β| * |fhat ω x - f0 x| ≤ β * (2 * b1) :=
            mul_le_mul (hTb x) (hψ ω x) (abs_nonneg _) hβ
        _ = 2 * b1 * β := by ring
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hb
  have hlin : ∀ ω : Ωp,
      ∫ x, ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min (|U ω i x|) β) * (fhat ω x - f0 x)
          ∂Px
        = (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ x, Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x) ∂Px := by
    intro ω
    have hfun : (fun x : 𝒳 =>
          ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min (|U ω i x|) β) * (fhat ω x - f0 x))
        = (fun x : 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n,
            (Real.sign (U ω i x) * min (|U ω i x|) β) * (fhat ω x - f0 x)) := by
      funext x
      rw [mul_assoc, Finset.sum_mul]
    rw [hfun, MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum]
    intro i _
    exact hTint ω i
  have h1 : ∀ ω : Ωp,
      (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
          U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j))
        = (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
            (Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β
              * (fhat ω (X ω i j) - f0 (X ω i j)))
          + (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
              (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β)
                * (fhat ω (X ω i j) - f0 (X ω i j)) := by
    intro ω
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have h2 : ∀ ω : Ωp,
      (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
          (Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β
            * (fhat ω (X ω i j) - f0 (X ω i j)))
        = (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
            (Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β
                * (fhat ω (X ω i j) - f0 (X ω i j))
              - ∫ x : 𝒳, Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x) ∂Px)
          + (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
              (∫ x : 𝒳, Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x) ∂Px) := by
    intro ω
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have h3 : ∀ ω : Ωp,
      (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
          (∫ x : 𝒳, Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x) ∂Px)
        = ∫ x : 𝒳, ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min (|U ω i x|) β)
            * (fhat ω x - f0 x) ∂Px := by
    intro ω
    rw [hlin ω]
    have hconst : ∀ i : Fin n,
        (∑ j : Fin m, (∫ x : 𝒳, Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x) ∂Px))
          = (m : ℝ) * ∫ x : 𝒳, Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x) ∂Px := by
      intro i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun i _ => hconst i), ← Finset.mul_sum]
    have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    field_simp
  have hS : ∀ ω : Ωp,
      (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
          U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j))
        = (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
            (Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β
                * (fhat ω (X ω i j) - f0 (X ω i j))
              - ∫ x : 𝒳, Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x) ∂Px)
          + (1 / ((n : ℝ) * (m : ℝ))) * ∑ i : Fin n, ∑ j : Fin m,
              (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β)
                * (fhat ω (X ω i j) - f0 (X ω i j))
          + ∫ x : 𝒳, ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min (|U ω i x|) β)
              * (fhat ω x - f0 x) ∂Px := by
    intro ω
    rw [h1 ω, h2 ω, h3 ω]
    ring
  set FA : Ωp → ℝ := fun ω => ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      (Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β * (fhat ω (X ω i j) - f0 (X ω i j))
        - ∫ x : 𝒳, Real.sign (U ω i x) * min (|U ω i x|) β * (fhat ω x - f0 x) ∂Px) with hFA
  set FR : Ωp → ℝ := fun ω => ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
      (U ω i (X ω i j) - Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β)
        * (fhat ω (X ω i j) - f0 (X ω i j)) with hFR
  set FC : Ωp → ℝ := fun ω => ∫ x : 𝒳, ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min (|U ω i x|) β)
      * (fhat ω x - f0 x) ∂Px with hFC
  set FS : Ωp → ℝ := fun ω => ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
      U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j))) with hFS
  have hAint : Integrable FA μ := by simpa [hFA] using hIint
  have hRint : Integrable FR μ := by simpa [hFR] using hIIint
  have hCint' : Integrable FC μ := by simpa [hFC] using hCint
  have hAb : ∫ ω, |FA ω| ∂μ ≤ (1 / 32 : ℝ) * (∫ ω, ∫ x : 𝒳, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
      + (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
      + (((10 : ℝ) ^ 8) * (b1 + β) * β) / (16 * ((n : ℝ) * (m : ℝ))) := by
    simpa [hFA] using hIbd
  have hRb : ∫ ω, |FR ω| ∂μ ≤ 4 * b1 * b2 * Real.exp (-(β / b2)) := by
    simpa [hFR] using hIIbd
  have hCb : |∫ ω, FC ω ∂μ| ≤ (1 / 32) * (∫ ω, ∫ x : 𝒳, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
      + 8 * b2 ^ 2 / (n : ℝ) + 4 * b1 * b2 * Real.exp (-(β / b2)) := by
    have h := hCbd
    rw [show Real.exp (-β / b2) = Real.exp (-(β / b2)) from by rw [neg_div]] at h
    simpa [hFC] using h
  have hFeq : ∀ ω : Ωp, FS ω = FA ω + FR ω + FC ω := by
    intro ω
    have h := hS ω
    rw [hFS, hFA, hFR, hFC]
    simpa [one_div] using h
  have habs3 : ∀ (a b c A B C' : ℝ), |a| ≤ A → |b| ≤ B → |c| ≤ C' →
      |a + b + c| ≤ A + B + C' := by
    intro a b c A B C' ha hb hc
    have h2 : |a + b| ≤ |a| + |b| := abs_add_le a b
    have h3 : |a + b + c| ≤ |a + b| + |c| := abs_add_le (a + b) c
    linarith
  have hAR : Integrable (fun ω => FA ω + FR ω) μ := hAint.add hRint
  have htri : |∫ ω, FS ω ∂μ| ≤ (∫ ω, |FA ω| ∂μ) + (∫ ω, |FR ω| ∂μ) + |∫ ω, FC ω ∂μ| := by
    rw [show FS = fun ω => FA ω + FR ω + FC ω from funext hFeq]
    rw [integral_add (f := fun ω => FA ω + FR ω) (g := FC) hAR hCint',
      integral_add (f := FA) (g := FR) hAint hRint]
    exact habs3 _ _ _ _ _ _
      (by simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm FA)
      (by simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm FR)
      (le_refl _)
  have hSY : (1 / ((n : ℝ) * (m : ℝ))) * ∫ ω, (∑ i : Fin n, ∑ j : Fin m,
        U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j))) ∂μ = ∫ ω, FS ω ∂μ := by
    rw [hFS, MeasureTheory.integral_const_mul]
    simp [one_div]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv1 : (n : ℝ)⁻¹ ≤ 1 := by
    have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hn1
    simpa using h
  have hinv2 : (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
    have hp : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hnpos
    nlinarith [hinv1, hp]
  have hexpval : 4 * b1 * b2 * Real.exp (-(β / b2)) + 4 * b1 * b2 * Real.exp (-(β / b2))
      = 8 * b1 * b2 * Real.exp (-(β / b2)) := by ring
  have hres : 8 * b1 * b2 * Real.exp (-(β / b2))
      ≤ (10 : ℝ) ^ 20 * ((b1 ^ 2 + b2 ^ 2) / (n : ℝ)) := by
    rcases eq_or_lt_of_le hb2 with hz | hpos
    · rw [← hz]
      have h0 : 8 * b1 * 0 * Real.exp (-(β / 0)) = 0 := by ring
      rw [h0]
      have hnn : (0 : ℝ) ≤ (10 : ℝ) ^ 20 * ((b1 ^ 2 + 0 ^ 2) / (n : ℝ)) := by
        have h1 : (0 : ℝ) ≤ b1 ^ 2 + 0 ^ 2 := by positivity
        have h3 : (0 : ℝ) ≤ (10 : ℝ) ^ 20 := by norm_num
        have h4 : (0 : ℝ) ≤ (b1 ^ 2 + 0 ^ 2) / (n : ℝ) := div_nonneg h1 (le_of_lt hnpos)
        exact mul_nonneg h3 h4
      exact hnn
    · have hβdiv : β / b2 = 2 * Real.log (n : ℝ) := by
        rw [hβdef]
        field_simp
      have hsq : Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 := by
        rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hnpos]
      have hval : Real.exp (-(β / b2)) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
        rw [hβdiv, Real.exp_neg, hsq, ← inv_pow]
        ring
      rw [hval, div_eq_mul_inv]
      have h8 : 8 * b1 * b2 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) ≤ 8 * b1 * b2 * (n : ℝ)⁻¹ := by
        have h4 : (0 : ℝ) ≤ 8 * b1 * b2 := by nlinarith [le_of_lt hb1, hb2]
        exact mul_le_mul_of_nonneg_left hinv2 h4
      have h9 : 8 * b1 * b2 * (n : ℝ)⁻¹ ≤ 4 * (b1 ^ 2 + b2 ^ 2) * (n : ℝ)⁻¹ := by
        have hx : (0 : ℝ) ≤ (n : ℝ)⁻¹ := le_of_lt (inv_pos.mpr hnpos)
        have hb : 8 * b1 * b2 ≤ 4 * (b1 ^ 2 + b2 ^ 2) := by
          nlinarith [sq_nonneg (b1 - b2), le_of_lt hb1, hb2]
        exact mul_le_mul_of_nonneg_right hb hx
      have h10 : 4 * (b1 ^ 2 + b2 ^ 2) * (n : ℝ)⁻¹
          ≤ (10 : ℝ) ^ 20 * ((b1 ^ 2 + b2 ^ 2) * (n : ℝ)⁻¹) := by
        have hx : (0 : ℝ) ≤ (n : ℝ)⁻¹ := le_of_lt (inv_pos.mpr hnpos)
        have h0 : (0 : ℝ) ≤ b1 ^ 2 + b2 ^ 2 := by nlinarith [sq_nonneg b1, sq_nonneg b2]
        nlinarith [mul_nonneg h0 hx]
      linarith [h8, h9, h10]
  have hRL : (1 / 16) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
        + (10 : ℝ) ^ 8 * (b1 + β) * β / (16 * ((n : ℝ) * (m : ℝ)))
      ≤ (10 : ℝ) ^ 20 * (rstar + 1 / ((n : ℝ) * (m : ℝ)))
        * (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
    have hnmpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := mul_pos hnpos hmpos
    have hinvnm : (0 : ℝ) ≤ 1 / ((n : ℝ) * (m : ℝ)) := by positivity
    have hrstar : 0 < rstar := hfix.1
    have hLnn : (0 : ℝ) ≤ b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg b1, mul_nonneg (sq_nonneg b2) (sq_nonneg (Real.log (n : ℝ)))]
    rw [hβdef]
    have hkey : (b1 + 2 * b2 * Real.log (n : ℝ)) * (2 * b2 * Real.log (n : ℝ))
        ≤ 5 * (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
      nlinarith [sq_nonneg (b1 - 2 * b2 * Real.log (n : ℝ)),
        sq_nonneg (b1 - b2 * Real.log (n : ℝ)), sq_nonneg (b2 * Real.log (n : ℝ)),
        mul_nonneg hb2 (sq_nonneg (Real.log (n : ℝ)))]
    have hhalf1 : (1 / 16) * (b1 ^ 2 + (10 : ℝ) ^ 8 * (2 * b2 * Real.log (n : ℝ)) ^ 2) * rstar
        ≤ (10 : ℝ) ^ 20 / 2 * ((rstar + 1 / ((n : ℝ) * (m : ℝ)))
          * (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2)) := by
      nlinarith [hLnn, le_of_lt hrstar, hinvnm, sq_nonneg (b2 * Real.log (n : ℝ)),
        sq_nonneg b1, mul_nonneg hb2 (sq_nonneg (Real.log (n : ℝ)))]
    have hhalf2 : (10 : ℝ) ^ 8 * (b1 + 2 * b2 * Real.log (n : ℝ))
          * (2 * b2 * Real.log (n : ℝ)) / (16 * ((n : ℝ) * (m : ℝ)))
        ≤ (10 : ℝ) ^ 20 / 2 * ((rstar + 1 / ((n : ℝ) * (m : ℝ)))
          * (b1 ^ 2 + b2 ^ 2 * (Real.log (n : ℝ)) ^ 2)) := by
      rw [div_le_iff₀ (show (0 : ℝ) < 16 * ((n : ℝ) * (m : ℝ)) by
        have h := mul_pos hnpos hmpos
        linarith)]
      have hmul : (1 : ℝ) ≤ (rstar + 1 / ((n : ℝ) * (m : ℝ))) * ((n : ℝ) * (m : ℝ)) := by
        have h1 : (1 / ((n : ℝ) * (m : ℝ))) * ((n : ℝ) * (m : ℝ)) = 1 := by
          field_simp
        nlinarith [h1, le_of_lt hrstar, le_of_lt hnmpos]
      nlinarith [hkey, hLnn, hmul, le_of_lt hnmpos, mul_pos hnmpos hnmpos,
        sq_nonneg (b2 * Real.log (n : ℝ)), sq_nonneg b1]
    linarith [hhalf1, hhalf2]
  rw [hSY]
  linarith [htri, hAb, hRb, hCb, hexpval, hres, hRL, hinv1, hinv2]
  /- @proof-region region.target-node.session.95d63483530c8de7 end -/

end

end Statlib.Imported

