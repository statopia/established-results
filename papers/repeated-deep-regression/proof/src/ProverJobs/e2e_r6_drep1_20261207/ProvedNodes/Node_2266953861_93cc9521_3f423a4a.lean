import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1789624192_3789012b_45ff9227
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2078023492_2474b344_e130c0da
import ProverJobs.e2e_r6_drep1_20261207.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.e2e_r6_drep1_20261207.ExternalNodes.Node_103826e30030eda123b2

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
theorem statopia_math_node_2266953861_93cc9521 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (𝓕 : FunctionClass 𝒳) (hF_meas : IsMeasurableClass 𝓕)
    (f0 : 𝒳 → ℝ) (hf0 : Measurable f0)
    (b1 rstar : ℝ) (φ : ℝ → ℝ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε Y : Ωp → Fin n → Fin m → ℝ) (fhat : Ωp → 𝒳 → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
    (hsup : SupNormBoundAssumption 𝓕 f0 b1)
    (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
    (hdense : HasCountablePointwiseDenseSubclass 𝓕)
    (hfhat_mem : ∀ ω, fhat ω ∈ 𝓕)
    (hfhat_meas : Measurable (fun p : Ωp × 𝒳 => fhat p.1 p.2))
    (β : ℝ) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t),
    μ.real {ω : Ωp |
        |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                (fhat ω (X ω i j) - f0 (X ω i j))
              - ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) *
                  (fhat ω x - f0 x) ∂Px)| >
        (1 / 32 : ℝ) * (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px)
          + (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
          + ((10 : ℝ) ^ 8 * (b1 + β) * β * t) / (16 * ((n : ℝ) * (m : ℝ)))} ≤
      Real.exp (-t) := by
  /- @proof-region region.target-node.session.c5be27d650c4e60b begin -/
  intro 𝒳 _ _ Px hPx 𝓕 hF_meas f0 hf0 b1 rstar φ n m hn hm Ωp _ μ hμ b2 b3 X U ε Y fhat
    hmodel hsup hfix hdense hfhat_mem hfhat_meas β hβ t ht
  haveI : IsProbabilityMeasure Px := hPx
  haveI : IsProbabilityMeasure μ := hμ
  obtain ⟨S, hS_count, hS_sub, hS_dense⟩ := hdense
  set r : ℝ := (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
    + (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ)) with hr
  have hdep := statopia_math_node_1789624192_3789012b Px 𝓕 hF_meas f0 hf0 b1 rstar φ n m hn hm
    μ b2 b3 X U ε Y hmodel hsup hfix S hS_count hS_sub β hβ t ht
  obtain ⟨hb1_pos, hf0_d, hF_d⟩ := hsup
  have hF_bd : ∀ (f : 𝒳 → ℝ), f ∈ 𝓕 → ∀ x : 𝒳, |f x| ≤ b1 := fun f hf => hF_d f hf
  have hF_meas' : ∀ (f : 𝒳 → ℝ), f ∈ 𝓕 → Measurable f := fun f hf => hF_meas f hf
  have hsign : ∀ u : ℝ, (SignType.sign u : ℝ) = Real.sign u := by
    intro u
    rcases lt_trichotomy u 0 with h | h | h
    · simp [Real.sign, SignType.sign, h, not_lt.mpr h.le]
    · simp [Real.sign, SignType.sign, h]
    · simp [Real.sign, SignType.sign, h, not_lt.mpr h.le]
  have hr_pos : 0 < r := by
    rw [hr]
    have hp2 : 0 < b1 ^ 2 := pow_pos hb1_pos 2
    have hcoef : 0 < b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2 := by nlinarith [sq_nonneg β]
    have h1 : 0 < (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar := mul_pos hcoef hfix.1
    have hβb1 : 0 ≤ b1 + β := by linarith
    have hpoly : 0 ≤ (10 : ℝ) ^ 8 * (b1 + β) * β * t :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβb1) hβ) ht
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden : 0 < (n : ℝ) * (m : ℝ) := mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ)) :=
      div_nonneg hpoly (le_of_lt hden)
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (m : ℝ) ≠ 0 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hgroup : ∀ (A : Fin n → Fin m → ℝ) (B : Fin n → ℝ),
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (A i j - B i)
        = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, A i j
          - (n : ℝ)⁻¹ * ∑ i : Fin n, B i := by
    intro A B
    have h1 : ∀ i : Fin n,
        ∑ j : Fin m, (A i j - B i) = (∑ j : Fin m, A i j) - (m : ℝ) * B i := by
      intro i
      simp [Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin n, ∑ j : Fin m, (A i j - B i)
        = ∑ i : Fin n, ((∑ j : Fin m, A i j) - (m : ℝ) * B i) :=
      Finset.sum_congr rfl (fun i _ => h1 i)
    rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  have hthr : ∀ C : ℝ, (1 / 32 : ℝ) * (C + 2 * r)
      = (1 / 32 : ℝ) * C + (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
        + (((10 : ℝ) ^ 8) * (b1 + β) * β * t) / (16 * ((n : ℝ) * (m : ℝ))) := by
    intro C
    rw [hr]
    field_simp
    ring
  have hU_joint : ∀ i : Fin n, Measurable (fun p : Ωp × 𝒳 => U p.1 i p.2) := by
    have hcopy := hmodel
    obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hcopy
    exact h9
  have hU_meas : ∀ (ω : Ωp) (i : Fin n), Measurable (fun x : 𝒳 => U ω i x) := by
    intro ω i
    exact (hU_joint i).comp (Measurable.prodMk measurable_const measurable_id)
  have htrans : ∀ (ω : Ωp) (f : 𝒳 → ℝ), f ∈ 𝓕 →
      |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                (f (X ω i j) - f0 (X ω i j)))
          - (n : ℝ)⁻¹ * ∑ i : Fin n,
              ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (f x - f0 x) ∂Px|
        ≤ (∫ x, (f x - f0 x) ^ 2 ∂Px + 2 * r) *
            (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
              |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ i : Fin n, ∑ j : Fin m,
                    ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                      (g.1 (X ω i j) - f0 (X ω i j)))
                - (n : ℝ)⁻¹ * ∑ i : Fin n,
                    ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (g.1 x - f0 x) ∂Px|
                / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + r)) := by
    intro ω f hf
    have h := statopia_math_node_2078023492_2474b344 (𝒳 := 𝒳) Px hPx n m hn hm (X ω) (U ω)
      (hU_meas ω) f0 b1 β r hb1_pos hβ hr_pos hf0 hf0_d 𝓕 S hF_meas' hF_bd hS_sub hS_dense
    simp only [hsign] at h
    exact h f hf
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hdep
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hcon
  push_neg at hcon
  have hVeq : ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
            (fhat ω (X ω i j) - f0 (X ω i j))
          - ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (fhat ω x - f0 x) ∂Px)
      = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
              (fhat ω (X ω i j) - f0 (X ω i j))
        - (n : ℝ)⁻¹ * ∑ i : Fin n,
            ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (fhat ω x - f0 x) ∂Px :=
    hgroup
      (fun i j => Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β *
        (fhat ω (X ω i j) - f0 (X ω i j)))
      (fun i => ∫ x, Real.sign (U ω i x) * min |U ω i x| β * (fhat ω x - f0 x) ∂Px)
  have hV := htrans ω (fhat ω) (hfhat_mem ω)
  rw [hVeq.symm] at hV
  have hcf : 0 ≤ ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px :=
    integral_nonneg (fun x => sq_nonneg (fhat ω x - f0 x))
  have hpos : 0 ≤ ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px + 2 * r := by linarith
  have hstep : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
            (fhat ω (X ω i j) - f0 (X ω i j))
          - ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (fhat ω x - f0 x) ∂Px)|
      ≤ (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px + 2 * r) * (1 / 32 : ℝ) := by
    refine le_trans hV ?_
    exact mul_le_mul_of_nonneg_left hcon hpos
  have hfinal : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
            (fhat ω (X ω i j) - f0 (X ω i j))
          - ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (fhat ω x - f0 x) ∂Px)|
      ≤ (1 / 32 : ℝ) * (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px)
        + (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
        + (((10 : ℝ) ^ 8) * (b1 + β) * β * t) / (16 * ((n : ℝ) * (m : ℝ))) := by
    calc |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
            (fhat ω (X ω i j) - f0 (X ω i j))
          - ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (fhat ω x - f0 x) ∂Px)|
        ≤ (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px + 2 * r) * (1 / 32 : ℝ) := hstep
      _ = (1 / 32 : ℝ) * (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px + 2 * r) := by ring
      _ = (1 / 32 : ℝ) * (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px)
            + (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
            + (((10 : ℝ) ^ 8) * (b1 + β) * β * t) / (16 * ((n : ℝ) * (m : ℝ))) :=
          hthr (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px)
  linarith

  /- @proof-region region.target-node.session.c5be27d650c4e60b end -/

end

end Statlib.Imported

