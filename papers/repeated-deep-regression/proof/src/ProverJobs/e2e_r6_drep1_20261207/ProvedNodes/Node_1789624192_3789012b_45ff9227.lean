import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1692328963_d4d34168_bfad7988
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2526508110_7f5c8d23_d3c13751
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2858052862_09137651_042c8fa5
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_890507745_2140b4eb_0e5c115c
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
theorem statopia_math_node_1789624192_3789012b : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (𝓕 : FunctionClass 𝒳) (h𝓕 : IsMeasurableClass 𝓕)
    (f0 : 𝒳 → ℝ) (hf0 : Measurable f0)
    (b1 rstar : ℝ) (φ : ℝ → ℝ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε Y : Ωp → Fin n → Fin m → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
    (hsup : SupNormBoundAssumption 𝓕 f0 b1)
    (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
    (S : Set (𝒳 → ℝ)) (hScount : S.Countable) (hSF : S ⊆ 𝓕)
    (β : ℝ) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t),
    μ.real {ω : Ωp |
      (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
        |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              (Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                (g.1 (X ω i j) - f0 (X ω i j))
          - (n : ℝ)⁻¹ *
              ∑ i : Fin n,
                ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (g.1 x - f0 x) ∂Px|
          / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px)
              + ((b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
                  + (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ))))) >
        (1 : ℝ) / 32}
      ≤ Real.exp (-t) := by
  /- @proof-region region.target-node.session.b9242e94c32daedc begin -/
  classical
  intro 𝒳 inst𝒳 inst𝒳top Px hPxI 𝓕 hF_meas f0 hf0_meas b1 rstar φ n m hn hm Ωp instΩp μ hμI b2 b3 X
    U ε Y hmodel hsup hfix S hS_countable hS_subset β hβ t ht
  haveI : IsProbabilityMeasure Px := hPxI
  haveI : IsProbabilityMeasure μ := hμI
  let w : Ωp → Fin n → 𝒳 → ℝ := fun ω i x => Real.sign (U ω i x) * min |U ω i x| β
  let Gg : {g : 𝒳 → ℝ // g ∈ S} → Ωp → ℝ := fun g ω =>
    |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
        - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x,
          w ω i x * (g.1 x - f0 x) ∂Px)|
      / (integratedSquaredError Px g.1 f0
          + ((b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
              + (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ))))
  show μ.real {ω : Ωp | (⨆ g : {g : 𝒳 → ℝ // g ∈ S}, Gg g ω) > 1 / 32} ≤ Real.exp (-t)
  set A : Set Ωp := {ω : Ωp | (⨆ g : {g : 𝒳 → ℝ // g ∈ S}, Gg g ω) ≤ 1 / 32} with hA
  set B : Set Ωp := {ω : Ωp | (⨆ g : {g : 𝒳 → ℝ // g ∈ S}, Gg g ω) > 1 / 32} with hB
  show μ.real B ≤ Real.exp (-t)
  obtain ⟨hb1pos, hb1f0, hb1F⟩ := hsup
  have hsgn_eq : ∀ y : ℝ, (SignType.sign y : ℝ) = if y < 0 then (-1 : ℝ) else if 0 < y then (1 : ℝ) else 0 := by
    intro y
    by_cases hp : 0 < y
    · have hq : ¬ y < 0 := by linarith
      simp [SignType.sign, hp, hq]
    · by_cases hq : y < 0
      · simp [SignType.sign, hp, hq]
      · simp [SignType.sign, hp, hq]
  have hsgn_real : ∀ y : ℝ, Real.sign y = if y < 0 then (-1 : ℝ) else if 0 < y then (1 : ℝ) else 0 := by
    intro y
    rcases lt_trichotomy y 0 with h | h | h
    · rw [Real.sign_of_neg h, if_pos h]
    · rw [h, Real.sign_zero]
      simp
    · rw [Real.sign_of_pos h, if_neg (not_lt.mpr h.le), if_pos h]
  have hw_bound : ∀ (ω : Ωp) (i : Fin n) (x : 𝒳), |w ω i x| ≤ β := by
    intro ω i x
    have hwx : w ω i x = Real.sign (U ω i x) * min |U ω i x| β := rfl
    have hs : |Real.sign (U ω i x)| ≤ 1 := by
      rw [hsgn_real (U ω i x)]
      split_ifs <;> norm_num
    have hm : |min (|U ω i x|) β| ≤ β := by
      rw [abs_le]
      exact ⟨by linarith [le_min (abs_nonneg (U ω i x)) hβ], min_le_right _ _⟩
    calc |w ω i x| = |Real.sign (U ω i x)| * |min (|U ω i x|) β| := by rw [hwx, abs_mul]
      _ ≤ 1 * |min (|U ω i x|) β| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = |min (|U ω i x|) β| := one_mul _
      _ ≤ β := hm
  have hψ_bound : ∀ g : {g : 𝒳 → ℝ // g ∈ S}, ∀ x : 𝒳, |g.1 x - f0 x| ≤ 2 * b1 := by
    intro g x
    have h1 : |g.1 x| ≤ b1 := hb1F g.1 (hS_subset g.2) x
    have h2 : |f0 x| ≤ b1 := hb1f0 x
    have hab : |g.1 x - f0 x| ≤ |g.1 x| + |f0 x| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (g.1 x) (-f0 x)
    linarith
  have hcf_le : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}), integratedSquaredError Px g.1 f0 ≤ 4 * b1 ^ 2 := by
    intro g
    have hgm : Measurable g.1 := hF_meas g.1 (hS_subset g.2)
    have hle : ∀ x : 𝒳, (g.1 x - f0 x) ^ 2 ≤ (2 * b1) ^ 2 := by
      intro x
      have h2 := abs_le.mp (hψ_bound g x)
      nlinarith [mul_nonneg (by linarith [h2.2] : (0 : ℝ) ≤ 2 * b1 - (g.1 x - f0 x))
        (by linarith [h2.1] : (0 : ℝ) ≤ 2 * b1 + (g.1 x - f0 x))]
    have hsq_meas : Measurable (fun x : 𝒳 => (g.1 x - f0 x) ^ 2) := by
      simpa [pow_two] using (hgm.sub hf0_meas).mul (hgm.sub hf0_meas)
    have hint : Integrable (fun x : 𝒳 => (g.1 x - f0 x) ^ 2) Px := by
      refine Integrable.of_bound hsq_meas.aestronglyMeasurable ((2 * b1) ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle x
    calc integratedSquaredError Px g.1 f0 = ∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px := rfl
      _ ≤ ∫ _x : 𝒳, (2 * b1) ^ 2 ∂Px := integral_mono hint (integrable_const _) hle
      _ = 4 * b1 ^ 2 := by
          rw [integral_const]
          simp
          ring
  have hn0 : (n : ℝ) ≠ 0 := by
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : (m : ℝ) ≠ 0 := by
    have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hnm_m : ((n : ℝ) * (m : ℝ))⁻¹ * (m : ℝ) = (n : ℝ)⁻¹ := by
    rw [mul_inv]
    field_simp
  have hcombine : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}) (ω : Ωp),
      ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
        - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)
      = ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          (w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))
            - ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)) := by
    intro g ω
    have h1 : ∀ i : Fin n, (∑ j : Fin m,
        (w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))
          - ∫ x, w ω i x * (g.1 x - f0 x) ∂Px))
        = (∑ j : Fin m, w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
          - (m : ℝ) * ∫ x, w ω i x * (g.1 x - f0 x) ∂Px := by
      intro i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have step1 : (∑ i : Fin n, ∑ j : Fin m,
        (w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))
          - ∫ x, w ω i x * (g.1 x - f0 x) ∂Px))
        = (∑ i : Fin n, ∑ j : Fin m, w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
          - (m : ℝ) * (∑ i : Fin n, ∫ x, w ω i x * (g.1 x - f0 x) ∂Px) := by
      simp only [h1]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    calc ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
        - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)
        = ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
          - ((n : ℝ) * (m : ℝ))⁻¹ *
            ((m : ℝ) * (∑ i : Fin n, ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)) := by
          rw [← hnm_m]
          ring
      _ = ((n : ℝ) * (m : ℝ))⁻¹ * ((∑ i : Fin n, ∑ j : Fin m,
            w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
          - (m : ℝ) * (∑ i : Fin n, ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)) := by
          ring
      _ = ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          (w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))
            - ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)) := by
          rw [step1]
  have hsub_bound : ∀ (f : 𝒳 → ℝ), f ∈ 𝓕 → ∀ x : 𝒳, |f x - f0 x| ≤ 2 * b1 := by
    intro f hf x
    have h1 : |f x| ≤ b1 := hb1F f hf x
    have h2 : |f0 x| ≤ b1 := hb1f0 x
    have hab : |f x - f0 x| ≤ |f x| + |f0 x| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (f x) (-f0 x)
    linarith
  have hsign_one : ∀ b : Bool, |repeatedMeasuresRademacherSign b| = 1 := by
    intro b
    cases b <;> norm_num [repeatedMeasuresRademacherSign]
  have hnm_pos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) := by
      have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2 : (0 : ℝ) < (m : ℝ) := by
      have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact mul_pos h1 h2
  have hRFA_le : ∀ (ρ : ℝ) (x : Fin n → Fin m → 𝒳)
      (s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
      localizedRademacherFiniteAverage Px 𝓕 f0 ρ x s ≤ 2 * b1 := by
    intro ρ x s
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
      have h : 0 < Fintype.card (Fin n → Fin m → Bool) := Fintype.card_pos
      exact_mod_cast h
    have hterm : ∀ σ : Fin n → Fin m → Bool,
        (if h : s.Nonempty then s.sup' h (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|) else 0)
          ≤ 2 * b1 := by
      intro σ
      split_ifs with h
      · refine Finset.sup'_le h _ (fun f _ => ?_)
        have hsum : |∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|
            ≤ (n : ℝ) * (m : ℝ) * (2 * b1) := by
          calc |∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|
              ≤ ∑ i : Fin n, |∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                |repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))| := by
                refine Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
            _ = ∑ i : Fin n, ∑ j : Fin m, |f.1 (x i j) - f0 (x i j)| := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
                rw [abs_mul, hsign_one, one_mul]
            _ ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * b1) := by
                refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
                exact hsub_bound f.1 f.2.1 (x i j)
            _ = (n : ℝ) * (m : ℝ) * (2 * b1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        rw [abs_mul, abs_of_pos (inv_pos.mpr hnm_pos)]
        calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|
            ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * b1)) :=
              mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hnm_pos).le
          _ = 2 * b1 := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnm_pos), one_mul]
      · have hb1nn : (0 : ℝ) ≤ 2 * b1 := by linarith
        exact hb1nn
    unfold localizedRademacherFiniteAverage
    calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then s.sup' h (fun f =>
              |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|) else 0)
        ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ _σ : Fin n → Fin m → Bool, (2 * b1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hterm σ))
            (inv_pos.mpr hcard_pos).le
      _ = 2 * b1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul]
  obtain ⟨hrstar_pos, hb1_pos, hsubroot, hφrstar, hfp⟩ := hfix
  have hbdd : ∀ (ρ : ℝ), BddAbove (Set.range fun s :
      Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} =>
      ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ) := by
    have hmodel₂ := hmodel
    obtain ⟨_, _, hXm₂, _, _, _, _, _, _, _⟩ := hmodel₂
    intro ρ
    refine ⟨2 * b1, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hlRFA_nonneg : ∀ (x : Fin n → Fin m → 𝒳)
        (t : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
        0 ≤ localizedRademacherFiniteAverage Px 𝓕 f0 ρ x t := by
      intro x t
      unfold localizedRademacherFiniteAverage
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun σ _ => ?_))
      split_ifs with h
      · obtain ⟨f, hf⟩ := h
        exact le_trans (abs_nonneg _)
          (Finset.le_sup' (s := t) (f := fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (x i j) - f0 (x i j))|) hf)
      · exact le_refl 0
    have hmeasF : Measurable (fun ω : Ωp =>
        localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s) := by
      unfold localizedRademacherFiniteAverage
      refine measurable_const.mul (Finset.measurable_sum _ (fun σ _ => ?_))
      split_ifs with h
      · have hG : Measurable (s.sup' h (fun f (ω : Ωp) => |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|)) := by
          refine Finset.measurable_sup' h (fun f _ => ?_)
          refine Measurable.abs ?_
          refine measurable_const.mul
            (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_)))
          exact measurable_const.mul
            (((hF_meas f.1 f.2.1).comp (hXm₂ i j)).sub (hf0_meas.comp (hXm₂ i j)))
        rw [show (fun ω : Ωp => s.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|))
            = (s.sup' h (fun f (ω : Ωp) => |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|)) from by
          funext ω
          rw [Finset.sup'_apply]]
        exact hG
      · exact measurable_const
    have hint : Integrable (fun ω : Ωp => localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s) μ := by
      refine Integrable.of_bound hmeasF.aestronglyMeasurable (2 * b1) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hlRFA_nonneg (X ω) s], hRFA_le ρ (X ω) s⟩
    calc ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ
        ≤ ∫ _ω : Ωp, (2 * b1) ∂μ :=
          integral_mono hint (integrable_const (2 * b1)) (fun ω => hRFA_le ρ (X ω) s)
      _ = 2 * b1 := by
          rw [integral_const]
          simp
  have hfix_child : ∀ (ρ : ℝ), b1 ^ 2 * rstar ≤ ρ →
      ∀ (t : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
        ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) t ∂μ ≤ b1 * φ (ρ / b1 ^ 2) := by
    intro ρ hρ t
    have hrstar_le : rstar ≤ ρ / b1 ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < b1 ^ 2)]
      nlinarith [hρ]
    have hb1sq : b1 ^ 2 * (ρ / b1 ^ 2) = ρ := by
      rw [mul_comm]
      exact div_mul_cancel₀ ρ (ne_of_gt (by positivity : (0 : ℝ) < b1 ^ 2))
    have hfp' := hfp (ρ / b1 ^ 2) hrstar_le
    unfold localizedRademacherExpectation at hfp'
    rw [hb1sq] at hfp'
    have h1 : (⨆ s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ},
        ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ)
        ≤ b1 * φ (ρ / b1 ^ 2) := by
      have hstep := mul_le_mul_of_nonneg_left hfp' (le_of_lt hb1_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hb1_pos), one_mul] at hstep
    exact le_trans (le_ciSup (hbdd ρ) t) h1
  have hmodel' := hmodel
  obtain ⟨_, _, hXm', _, _, _, _, _, _, _, _, _, hX_ind, hX_law, _⟩ := hmodel'
  have hchild : ∀ (ρ : ℝ), b1 ^ 2 * rstar ≤ ρ → ∀ (u : Fin n → 𝒳 → ℝ), (∀ i, Measurable (u i)) →
      ∀ (t : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
      (∫ ω, (if h : t.Nonempty then t.sup' h (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ x, (SignType.sign (u i x) * min |u i x| β) * (f.1 x - f0 x) ∂Px|)
        else 0) ∂μ)
        ≤ 4 * β * b1 * φ (ρ / b1 ^ 2) := by
    intro ρ hρ u hu t
    exact statopia_math_node_1692328963_d4d34168 Px hPxI 𝓕 f0 b1 n m hn hm μ hμI X φ rstar
      hF_meas hf0_meas hb1_pos hb1f0 hb1F (fun p => hXm' p.1 p.2) hX_ind hX_law hrstar_pos
      hfix_child ρ hρ β hβ u hu t
  have hwfun : Measurable (fun y : ℝ => Real.sign y * min (|y|) β) := by
    have hy : Measurable (fun y : ℝ => (if y < 0 then (-1 : ℝ) else if 0 < y then (1 : ℝ) else 0)) := by
      refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const
    have hmin : Measurable (fun y : ℝ => min (|y|) β) := measurable_id.abs.min measurable_const
    have hfun : (fun y : ℝ => Real.sign y * min (|y|) β) =
        fun y => (if y < 0 then (-1 : ℝ) else if 0 < y then (1 : ℝ) else 0) * min (|y|) β := by
      funext y
      rw [hsgn_real y]
    rw [hfun]
    exact hy.mul hmin
  let Rr : ℝ := (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
    + (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ))
  have hRr_expand : Rr = b1 ^ 2 * rstar + (10 : ℝ) ^ 8 * β ^ 2 * rstar
      + (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ)) := by
    simp only [Rr]
    ring
  have hRr_tail_nonneg : 0 ≤ (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ)) := by
    have hb1β : 0 ≤ b1 + β := by linarith
    have h1e8 : (0 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1e8 hb1β) hβ) ht) hnm_pos.le
  have hRr_ge : b1 ^ 2 * rstar ≤ Rr := by
    have hmid : 0 ≤ (10 : ℝ) ^ 8 * β ^ 2 * rstar :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg β)) hrstar_pos.le
    linarith [hRr_expand]
  have hRr_pos : 0 < Rr := by
    have hb1sq : (0 : ℝ) < b1 ^ 2 := by positivity
    have h1 : 0 < b1 ^ 2 * rstar := mul_pos hb1sq hrstar_pos
    linarith [hRr_ge]
  let Vsc : {g : 𝒳 → ℝ // g ∈ S} → Ωp → ℝ := fun g ω =>
    |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
        - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)|
  have hGg_def : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}) (ω : Ωp),
      Gg g ω = Vsc g ω / (integratedSquaredError Px g.1 f0 + Rr) := fun g ω => rfl
  have hVsc_nonneg : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}) (ω : Ωp), 0 ≤ Vsc g ω :=
    fun g ω => abs_nonneg _
  have hcf_nonneg : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}), 0 ≤ integratedSquaredError Px g.1 f0 := by
    intro g
    show 0 ≤ ∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px
    exact integral_nonneg (fun x => sq_nonneg (g.1 x - f0 x))
  have hmodel_c := hmodel
  obtain ⟨_, _, hXm, _, _, _, _, _, hUm, _⟩ := hmodel_c
  have hwsec : ∀ (ω : Ωp) (i : Fin n), Measurable (fun x : 𝒳 => w ω i x) := by
    intro ω i
    have hpair : Measurable (fun x : 𝒳 => (ω, x)) := by
      have h1 : Measurable (fun _ : 𝒳 => ω) := measurable_const
      have h2 : Measurable (fun x : 𝒳 => x) := measurable_id
      exact h1.prod h2
    have hjoint : Measurable (fun p : Ωp × 𝒳 =>
        (Real.sign (U p.1 i p.2)) * min (|U p.1 i p.2|) β) := hwfun.comp (hUm i)
    exact hjoint.comp hpair
  have hVsc_le : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}) (ω : Ωp), Vsc g ω ≤ 4 * b1 * β := by
    intro g ω
    have hpt : ∀ (i : Fin n) (x : 𝒳), |w ω i x * (g.1 x - f0 x)| ≤ β * (2 * b1) := by
      intro i x
      rw [abs_mul]
      exact mul_le_mul (hw_bound ω i x) (hψ_bound g x) (abs_nonneg _) hβ
    have hsum1 : |∑ i : Fin n, ∑ j : Fin m,
          w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))|
        ≤ (n : ℝ) * (m : ℝ) * (β * (2 * b1)) := by
      calc |∑ i : Fin n, ∑ j : Fin m, w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))|
          ≤ ∑ i : Fin n, |∑ j : Fin m,
              w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin m,
              |w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin m, (β * (2 * b1)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i (X ω i j)))
        _ = (n : ℝ) * (m : ℝ) * (β * (2 * b1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hint : ∀ i : Fin n, |∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px| ≤ β * (2 * b1) := by
      intro i
      have hmeas : Measurable (fun x : 𝒳 => w ω i x * (g.1 x - f0 x)) :=
        (hwsec ω i).mul ((hF_meas g.1 (hS_subset g.2)).sub hf0_meas)
      have hInt : Integrable (fun x : 𝒳 => w ω i x * (g.1 x - f0 x)) Px := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable (β * (2 * b1)) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs]
        exact hpt i x
      have hstep : |∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px|
          ≤ ∫ x : 𝒳, |w ω i x * (g.1 x - f0 x)| ∂Px := by
        simpa [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := Px)
            (f := fun x : 𝒳 => w ω i x * (g.1 x - f0 x)))
      calc |∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px|
          ≤ ∫ x : 𝒳, |w ω i x * (g.1 x - f0 x)| ∂Px := hstep
        _ ≤ ∫ _x : 𝒳, (β * (2 * b1)) ∂Px :=
            integral_mono hInt.abs (integrable_const _) (fun x => hpt i x)
        _ = β * (2 * b1) := by
            rw [integral_const]
            simp
    have hsum2 : |∑ i : Fin n, ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px|
        ≤ (n : ℝ) * (β * (2 * b1)) := by
      calc |∑ i : Fin n, ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px|
          ≤ ∑ i : Fin n, |∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (β * (2 * b1)) := Finset.sum_le_sum (fun i _ => hint i)
        _ = (n : ℝ) * (β * (2 * b1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpart1 : |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))| ≤ β * (2 * b1) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnm_pos)]
      calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
            w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))|
          ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (β * (2 * b1))) :=
            mul_le_mul_of_nonneg_left hsum1 (inv_pos.mpr hnm_pos).le
        _ = β * (2 * b1) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnm_pos), one_mul]
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpart2 : |(n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px)|
        ≤ β * (2 * b1) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (β * (2 * b1))) :=
            mul_le_mul_of_nonneg_left hsum2 (inv_pos.mpr hnpos).le
        _ = β * (2 * b1) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnpos), one_mul]
    show |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
        - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px)| ≤ 4 * b1 * β
    calc |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
          w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
        - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px)|
        ≤ |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))|
          + |(n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px)| := by
          simpa [sub_eq_add_neg, abs_neg] using
            (abs_add_le (((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
              w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j))))
              (-((n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px))))
      _ ≤ β * (2 * b1) + β * (2 * b1) := add_le_add hpart1 hpart2
      _ = 4 * b1 * β := by ring
  have hGg_le : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}) (ω : Ωp), Gg g ω ≤ 4 * b1 * β / Rr := by
    intro g ω
    have hden : 0 < integratedSquaredError Px g.1 f0 + Rr := by
      have h := hcf_nonneg g
      linarith
    have hnum_nonneg : 0 ≤ 4 * b1 * β := by nlinarith [hb1pos, hβ]
    rw [hGg_def g ω, div_le_iff₀ hden]
    have hsplit : (4 * b1 * β / Rr) * (integratedSquaredError Px g.1 f0 + Rr)
        = (4 * b1 * β / Rr) * (integratedSquaredError Px g.1 f0) + 4 * b1 * β := by
      rw [mul_add, div_mul_cancel₀ _ (ne_of_gt hRr_pos)]
    have hnn1 : 0 ≤ (4 * b1 * β / Rr) * (integratedSquaredError Px g.1 f0) :=
      mul_nonneg (div_nonneg hnum_nonneg hRr_pos.le) (hcf_nonneg g)
    rw [hsplit]
    linarith [hVsc_le g ω]
  have hGg_nonneg : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}) (ω : Ωp), 0 ≤ Gg g ω := by
    intro g ω
    have hden : 0 < integratedSquaredError Px g.1 f0 + Rr := by
      have h := hcf_nonneg g
      linarith
    rw [hGg_def g ω]
    exact div_nonneg (hVsc_nonneg g ω) hden.le
  have hsign_eq : ∀ y : ℝ, Real.sign y = (SignType.sign y : ℝ) := by
    intro y
    rcases lt_trichotomy y 0 with h | h | h
    · rw [Real.sign_of_neg h, hsgn_eq y, if_pos h]
    · subst h
      rw [Real.sign_zero, hsgn_eq 0]
      simp
    · rw [Real.sign_of_pos h, hsgn_eq y, if_neg (not_lt.mpr h.le), if_pos h]
  have hb1sq_pos : (0 : ℝ) < b1 ^ 2 := by positivity
  have hRr_div_ge : rstar ≤ Rr / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq_pos]
    nlinarith [hRr_ge]
  have hphi_bound : φ (Rr / b1 ^ 2) ≤ Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar := by
    have hs0 : 0 < Real.sqrt (Rr / b1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs1 : 0 < Real.sqrt rstar := Real.sqrt_pos.mpr hrstar_pos
    have hmono := hsubroot.2 rstar (Rr / b1 ^ 2) le_rfl hRr_div_ge
    have hφr : φ rstar / Real.sqrt rstar ≤ Real.sqrt rstar := by
      rw [div_le_iff₀ hs1]
      calc φ rstar ≤ rstar := hφrstar
        _ = Real.sqrt rstar * Real.sqrt rstar := by rw [Real.mul_self_sqrt hrstar_pos.le]
    have h2 : φ (Rr / b1 ^ 2) / Real.sqrt (Rr / b1 ^ 2) ≤ Real.sqrt rstar := le_trans hmono hφr
    rw [div_le_iff₀ hs0] at h2
    simpa [mul_comm] using h2
  let Ms : ℝ := 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr
  have hMs_le : 2 * Ms ≤ 1 / 100 := by
    have hs : b1 ^ 2 * (Real.sqrt (Rr / b1 ^ 2)) ^ 2 = Rr := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hlbl : (10 : ℝ) ^ 8 * β ^ 2 * rstar ≤ Rr := by
      have hb1s : 0 ≤ b1 ^ 2 * rstar := mul_nonneg (sq_nonneg b1) hrstar_pos.le
      linarith [hRr_expand, hRr_tail_nonneg, hb1s]
    have hβ2 : 0 ≤ β ^ 2 * rstar := mul_nonneg (sq_nonneg β) hrstar_pos.le
    have hA_nn : 0 ≤ 32 * β * b1 * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar) := by
      have h1 : 0 ≤ 32 * β * b1 := by nlinarith [hb1pos, hβ]
      exact mul_nonneg h1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsq : (32 * β * b1 * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar)) ^ 2 ≤ (Rr / 100) ^ 2 := by
      have hy2 : (Real.sqrt rstar) ^ 2 = rstar := Real.sq_sqrt hrstar_pos.le
      have hW2 : (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar) ^ 2 = Rr / b1 ^ 2 * rstar := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hy2]
      have hsquares : (32 * β * b1 * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar)) ^ 2
          = 1024 * β ^ 2 * rstar * Rr := by
        calc (32 * β * b1 * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar)) ^ 2
            = 1024 * β ^ 2 * b1 ^ 2 * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar) ^ 2 := by ring
          _ = 1024 * β ^ 2 * b1 ^ 2 * (Rr / b1 ^ 2 * rstar) := by rw [hW2]
          _ = 1024 * β ^ 2 * rstar * Rr := by
              field_simp
      have hbig : (1024 : ℝ) * β ^ 2 * rstar * Rr ≤ Rr ^ 2 := by
        have hnn : 0 ≤ β ^ 2 * rstar * Rr := by
          have h0 := mul_nonneg hβ2 hRr_pos.le
          linarith [h0]
        have hmono : (1024 : ℝ) * β ^ 2 * rstar * Rr ≤ (10 : ℝ) ^ 8 * β ^ 2 * rstar * Rr := by
          nlinarith [hnn]
        have hbig2 : (10 : ℝ) ^ 8 * β ^ 2 * rstar * Rr ≤ Rr ^ 2 := by
          have h := mul_le_mul_of_nonneg_right hlbl hRr_pos.le
          nlinarith [h]
        exact le_trans hmono hbig2
      rw [hsquares, div_pow]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100 ^ 2)]
      nlinarith [hbig]
    have hstep1 : 2 * Ms ≤ 32 * β * b1 * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar) / Rr := by
      have hcoef : 0 ≤ 32 * β * b1 / Rr := by
        have h1 : (0 : ℝ) ≤ 32 * β * b1 := by nlinarith [hb1pos, hβ]
        exact div_nonneg h1 hRr_pos.le
      have heq : (2 : ℝ) * Ms = (32 * β * b1 / Rr) * φ (Rr / b1 ^ 2) := by
        rw [show Ms = 16 * β * b1 * φ (Rr / b1 ^ 2) / Rr from rfl]
        field_simp
        ring
      rw [heq]
      calc (32 * β * b1 / Rr) * φ (Rr / b1 ^ 2)
          ≤ (32 * β * b1 / Rr) * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar) :=
            mul_le_mul_of_nonneg_left hphi_bound hcoef
        _ = 32 * β * b1 * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar) / Rr := by ring
    have hstep2 : 32 * β * b1 * (Real.sqrt (Rr / b1 ^ 2) * Real.sqrt rstar) / Rr ≤ 1 / 100 := by
      rw [div_le_iff₀ hRr_pos]
      nlinarith [hsq, hA_nn]
    linarith [hstep1, hstep2]
  have hRr_lb : (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ)) ≤ Rr := by
    have hb1s : 0 ≤ b1 ^ 2 * rstar := mul_nonneg (sq_nonneg b1) hrstar_pos.le
    have hmid : 0 ≤ (10 : ℝ) ^ 8 * β ^ 2 * rstar :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg β)) hrstar_pos.le
    linarith [hRr_expand]
  have hnmRr_pos : 0 < ((n : ℝ) * (m : ℝ)) * Rr := mul_pos hnm_pos hRr_pos
  have hkey1 : (10 : ℝ) ^ 8 * (b1 + β) * β * t ≤ ((n : ℝ) * (m : ℝ)) * Rr := by
    have hle := mul_le_mul_of_nonneg_left hRr_lb hnm_pos.le
    calc (10 : ℝ) ^ 8 * (b1 + β) * β * t
        = ((n : ℝ) * (m : ℝ)) * ((10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ))) := by
          field_simp <;> ring
      _ ≤ ((n : ℝ) * (m : ℝ)) * Rr := hle
  have hkey2 : (10 : ℝ) ^ 8 * β ^ 2 * t ≤ ((n : ℝ) * (m : ℝ)) * Rr := by
    have h2 : β ^ 2 * t ≤ (b1 + β) * β * t := by
      have hb : β ^ 2 ≤ (b1 + β) * β := by nlinarith [hb1pos, hβ]
      nlinarith [hb, ht, hβ, sq_nonneg β]
    nlinarith [hkey1, h2]
  have hdev1 : Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ))) ≤ 1 / 200 := by
    have hX : 8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ)) ≤ 1 / 40000 := by
      have heq : 8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ))
          = 8 * (β ^ 2 * t) / (((n : ℝ) * (m : ℝ)) * Rr) := by
        field_simp <;> ring
      rw [heq, div_le_iff₀ hnmRr_pos]
      have hβ2t : 0 ≤ β ^ 2 * t := mul_nonneg (sq_nonneg β) ht
      nlinarith [hkey2, hβ2t]
    have hs := Real.sqrt_le_sqrt hX
    rwa [show Real.sqrt (1 / 40000 : ℝ) = 1 / 200 from by
      rw [show (1 / 40000 : ℝ) = (1 / 200) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
  have hdev2 : 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ)) ≤ 1 / 200 := by
    have heq : 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ))
        = 140 * (b1 * β * t) / (((n : ℝ) * (m : ℝ)) * Rr) := by
      field_simp <;> ring
    rw [heq, div_le_iff₀ hnmRr_pos]
    nlinarith [hkey1, hb1pos, hβ, ht]
  have hmain : 1 - Real.exp (-t) ≤ μ.real A := by
    have hfix' : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X :=
      ⟨hrstar_pos, hb1_pos, hsubroot, hφrstar, hfp⟩
    have hMs_hyp : ∀ (u : Fin n → 𝒳 → ℝ), (∀ i : Fin n, Measurable (u i)) →
        (∫ xarr : Fin n → Fin m → 𝒳,
          (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (Real.sign (u i (xarr i j)) * min (|u i (xarr i j)|) β) *
                    (g.1 (xarr i j) - f0 (xarr i j))
              - (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ∫ x : 𝒳, (Real.sign (u i x) * min (|u i x|) β) * (g.1 x - f0 x) ∂Px|
            / (integratedSquaredError Px g.1 f0 + Rr)) ∂(μ.map X)) ≤ Ms := by
      intro u hu
      have hpeel := statopia_math_node_2526508110_7f5c8d23 Px hPxI 𝓕 hF_meas f0 hf0_meas b1
        hb1pos hb1f0 hb1F n m hn hm μ hμI X (fun p => hXm' p.1 p.2) hX_ind hX_law φ rstar hfix'
        S hS_countable hS_subset β hβ Rr hRr_pos hRr_ge
      simpa only [Ms, hsign_eq] using hpeel u hu
    have hconc := statopia_math_node_2858052862_09137651 Px 𝓕 hF_meas f0 b1 hb1pos hf0_meas hb1f0
      hb1F n m hn hm μ b2 b3 X U ε Y hmodel S hS_countable hS_subset β hβ t ht Rr hRr_pos Ms hMs_hyp
    have hnum : 2 * Ms + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ)))
        + 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ)) ≤ 1 / 32 := by
      linarith [hMs_le, hdev1, hdev2]
    have hcontain : {ω : Ωp | (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β) *
              (g.1 (X ω i j) - f0 (X ω i j))
          - (n : ℝ)⁻¹ * ∑ i : Fin n,
              ∫ x : 𝒳, (Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x) ∂Px|
        / (integratedSquaredError Px g.1 f0 + Rr))
        ≤ 2 * Ms + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ)))
            + 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ))} ⊆ A := by
      intro ω hω
      have hω' := le_trans hω hnum
      simp only [hA, Set.mem_setOf_eq]
      simp only [Gg, w]
      simp only [Rr] at hω'
      exact hω'
    refine le_trans hconc.2 ?_
    refine measureReal_mono hcontain ?_
    have hAle : μ A ≤ 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ A)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hAle
  have hA_meas : MeasurableSet A := by
    obtain ⟨_, _, hXm, _, _, _, _, _, hUm, _⟩ := hmodel
    haveI : Countable {g : 𝒳 → ℝ // g ∈ S} := hS_countable.to_subtype
    have hGg : ∀ g : {g : 𝒳 → ℝ // g ∈ S}, Measurable (Gg g) := by
      intro g
      have hgm : Measurable g.1 := hF_meas g.1 (hS_subset g.2)
      have hUX : ∀ i j, Measurable (fun ω : Ωp => U ω i (X ω i j)) := fun i j => by
        have hp : Measurable (fun ω : Ωp => (ω, X ω i j)) := measurable_id.prod (hXm i j)
        have := (hUm i).comp hp
        simpa [Function.comp_def] using this
      have hnum1 : Measurable (fun ω : Ωp =>
          ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))) := by
        refine measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
          Finset.measurable_sum _ (fun j _ => ?_)))
        exact (hwfun.comp (hUX i j)).mul
          ((hgm.comp (hXm i j)).sub (hf0_meas.comp (hXm i j)))
      have hnum2 : Measurable (fun ω : Ωp =>
          (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)) := by
        refine measurable_const.mul (Finset.measurable_sum _ (fun i _ => ?_))
        have hj : Measurable (fun p : Ωp × 𝒳 => w p.1 i p.2 * (g.1 p.2 - f0 p.2)) :=
          (hwfun.comp (hUm i)).mul
            ((hgm.comp measurable_snd).sub (hf0_meas.comp measurable_snd))
        exact hj.stronglyMeasurable.integral_prod_right.measurable
      have hnum : Measurable (fun ω : Ωp =>
          ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            w ω i (X ω i j) * (g.1 (X ω i j) - f0 (X ω i j)))
            - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w ω i x * (g.1 x - f0 x) ∂Px)) :=
        hnum1.sub hnum2
      have hden : Measurable (fun _ : Ωp => integratedSquaredError Px g.1 f0
          + ((b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
              + (10 : ℝ) ^ 8 * (b1 + β) * β * t / ((n : ℝ) * (m : ℝ)))) := measurable_const
      exact hnum.abs.div hden
    have hsup : Measurable (fun ω : Ωp => ⨆ g : {g : 𝒳 → ℝ // g ∈ S}, Gg g ω) :=
      Measurable.iSup hGg
    have hAe : A = {ω : Ωp | (⨆ g : {g : 𝒳 → ℝ // g ∈ S}, Gg g ω) ≤ 1 / 32} := hA
    rw [hAe]
    exact measurableSet_le hsup measurable_const
  have hB_eq : B = Aᶜ := by
    rw [hA, hB]
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    exact not_le.symm
  have hA_ne_top : μ A ≠ ∞ := by
    have hle : μ A ≤ 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ A)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hB_ne_top : μ B ≠ ∞ := by
    have hle : μ B ≤ 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ B)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hsum : μ.real A + μ.real B = 1 := by
    have hsum_enn : μ A + μ B = 1 := by
      rw [hB_eq, measure_add_measure_compl hA_meas, measure_univ]
    have h2 : (μ A + μ B).toReal = 1 := by rw [hsum_enn]; simp
    rw [ENNReal.toReal_add hA_ne_top hB_ne_top] at h2
    exact h2
  linarith
  /- @proof-region region.target-node.session.b9242e94c32daedc end -/

end

end Statlib.Imported

