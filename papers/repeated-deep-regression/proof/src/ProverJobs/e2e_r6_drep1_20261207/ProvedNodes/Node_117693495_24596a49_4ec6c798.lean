import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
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
theorem statopia_math_node_117693495_24596a49 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (𝓕 : FunctionClass 𝒳) (h𝓕_meas : IsMeasurableClass 𝓕)
    (f0 : 𝒳 → ℝ) (b1 : ℝ) (hb1 : 0 < b1) (hf0_meas : Measurable f0)
    (hf0_bound : ∀ x : 𝒳, |f0 x| ≤ b1)
    (h𝓕_bound : ∀ f ∈ 𝓕, ∀ x : 𝒳, |f x| ≤ b1)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ) (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε : Ωp → Fin n → Fin m → ℝ) (Y : Ωp → Fin n → Fin m → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
    (S : Set (𝒳 → ℝ)) (hS_countable : S.Countable) (hS_subset : S ⊆ 𝓕)
    (β : ℝ) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) (Rr : ℝ) (hRr : 0 < Rr)
    (u : Fin n → 𝒳 → ℝ) (hu : ∀ i : Fin n, Measurable (u i)),
    (let Psi : (Fin n → Fin m → 𝒳) → ℝ := fun xarr =>
        ⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |((n : ℝ) * (m : ℝ))⁻¹ *
              (∑ i : Fin n, ∑ j : Fin m,
                (Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
                  (g.1 (xarr i j) - f0 (xarr i j)))
            - (n : ℝ)⁻¹ *
              (∑ i : Fin n,
                ∫ x, (Real.sign (u i x) * min |u i x| β) * (g.1 x - f0 x) ∂Px)|
            / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + Rr)
     Measurable Psi ∧
      (∀ xarr : Fin n → Fin m → 𝒳, Psi xarr ≤ 4 * b1 * β / Rr) ∧
      Integrable Psi (μ.map X) ∧
      (1 - Real.exp (-t) ≤
        (μ.map X).real {xarr : Fin n → Fin m → 𝒳 |
          Psi xarr ≤ 2 * (∫ xarr, Psi xarr ∂(μ.map X))
            + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ)))
            + 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ))})) := by
  /- @proof-region region.target-node.session.8bcd93912408dbbf begin -/
  intro 𝒳 _ _ Px _ 𝓕 h𝓕_meas f0 b1 hb1 hf0_meas hf0_bound h𝓕_bound n m hn hm Ωp _ μ _ b2 b3 X U ε Y hmodel S hS_countable hS_subset β hβ t ht Rr hRr u hu
  have hmeas_mem : ∀ f ∈ 𝓕, Measurable f := h𝓕_meas
  dsimp only
  haveI hS_count : Countable {g : 𝒳 → ℝ // g ∈ S} := hS_countable
  have hsign : Measurable (Real.sign : ℝ → ℝ) := by
    have hfun : (Real.sign : ℝ → ℝ) =
        fun r => if 0 < r then (1 : ℝ) else if r < 0 then (-1 : ℝ) else 0 := by
      funext r
      rcases lt_trichotomy r 0 with hneg | hzero | hpos
      · rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
        rcases Real.sign_apply_eq r with h | h | h
        · exact h
        · exact absurd (Real.sign_eq_zero_iff.mp h) (ne_of_lt hneg)
        · exfalso
          have hp : 0 < Real.sign r * r := Real.sign_mul_pos_of_ne_zero r (ne_of_lt hneg)
          rw [h] at hp
          nlinarith
      · rw [if_neg (not_lt.mpr hzero.le), if_neg (not_lt.mpr hzero.ge)]
        exact Real.sign_eq_zero_iff.mpr hzero
      · rw [if_pos hpos]
        rcases Real.sign_apply_eq r with h | h | h
        · exfalso
          have hp : 0 < Real.sign r * r := Real.sign_mul_pos_of_ne_zero r (ne_of_gt hpos)
          rw [h] at hp
          nlinarith
        · exact absurd (Real.sign_eq_zero_iff.mp h) (ne_of_gt hpos)
        · exact h
    rw [hfun]
    refine Measurable.ite isOpen_Ioi.measurableSet measurable_const ?_
    exact Measurable.ite isOpen_Iio.measurableSet measurable_const measurable_const
  have hPsi_meas : Measurable (fun xarr : Fin n → Fin m → 𝒳 =>
      ⨆ g : {g : 𝒳 → ℝ // g ∈ S},
        |((n : ℝ) * (m : ℝ))⁻¹ *
            (∑ i : Fin n, ∑ j : Fin m,
              (Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
                (g.1 (xarr i j) - f0 (xarr i j)))
          - (n : ℝ)⁻¹ *
            (∑ i : Fin n,
              ∫ x, (Real.sign (u i x) * min |u i x| β) * (g.1 x - f0 x) ∂Px)|
          / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + Rr)) := by
    apply Measurable.iSup
    intro g
    have hval : Measurable (g.1 : 𝒳 → ℝ) := hmeas_mem g.1 (hS_subset g.2)
    measurability
  have hPsi_bound : ∀ xarr : Fin n → Fin m → 𝒳,
      (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
        |((n : ℝ) * (m : ℝ))⁻¹ *
            (∑ i : Fin n, ∑ j : Fin m,
              (Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
                (g.1 (xarr i j) - f0 (xarr i j)))
          - (n : ℝ)⁻¹ *
            (∑ i : Fin n,
              ∫ x, (Real.sign (u i x) * min |u i x| β) * (g.1 x - f0 x) ∂Px)|
          / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + Rr)) ≤ 4 * b1 * β / Rr := by
    intro xarr
    have h4b : 0 ≤ 4 * b1 * β / Rr := by positivity
    refine Real.iSup_le ?_ h4b
    intro g
    have hval : Measurable (g.1 : 𝒳 → ℝ) := hmeas_mem g.1 (hS_subset g.2)
    have hpsi_abs : ∀ y : 𝒳, |g.1 y - f0 y| ≤ 2 * b1 := by
      intro y
      have hb : |g.1 y| ≤ b1 := h𝓕_bound g.1 (hS_subset g.2) y
      have hf : |f0 y| ≤ b1 := hf0_bound y
      have h := abs_add_le (g.1 y) (-(f0 y))
      rw [abs_neg] at h
      have h2 : g.1 y - f0 y = g.1 y + -(f0 y) := by ring
      rw [h2]
      linarith
    have hw_abs : ∀ z : ℝ, |Real.sign z * min |z| β| ≤ β := by
      intro z
      have hs1 : |Real.sign z| ≤ 1 := by
        rcases Real.sign_apply_eq z with h | h | h <;> rw [h] <;> norm_num
      have hmin : |min |z| β| ≤ β := by
        rw [abs_of_nonneg (le_min (abs_nonneg z) hβ)]
        exact min_le_right _ _
      calc |Real.sign z * min |z| β| = |Real.sign z| * |min |z| β| := abs_mul _ _
        _ ≤ 1 * β := mul_le_mul hs1 hmin (abs_nonneg _) zero_le_one
        _ = β := one_mul β
    set T : ℝ := ∑ i : Fin n, ∑ j : Fin m, Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β * (g.1 (xarr i j) - f0 (xarr i j)) with hT
    set B : ℝ := (↑n)⁻¹ * (∑ i : Fin n, ∫ x, Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x) ∂Px) with hB
    set D : ℝ := (∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + Rr with hDdef
    have hD : Rr ≤ D := by
      rw [hDdef]
      have h0 : 0 ≤ ∫ x, (g.1 x - f0 x) ^ 2 ∂Px := integral_nonneg (fun x => sq_nonneg (g.1 x - f0 x))
      linarith
    have hDpos : (0:ℝ) < D := by linarith
    have hI_bound : ∀ i : Fin n, |∫ x, Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x) ∂Px| ≤ 2 * b1 * β := by
      intro i
      have hbound : ∀ x, |Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x)| ≤ 2 * b1 * β := by
        intro x
        calc |Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x)|
            = |Real.sign (u i x) * min |u i x| β| * |g.1 x - f0 x| := abs_mul _ _
          _ ≤ β * (2 * b1) := mul_le_mul (hw_abs _) (hpsi_abs x) (abs_nonneg _) hβ
          _ = 2 * b1 * β := by ring
      have hfm : Measurable (fun x => Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x)) := by
        measurability
      have hint : Integrable (fun x => Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x)) Px := by
        apply Integrable.of_bound hfm.aestronglyMeasurable (2 * b1 * β)
        filter_upwards with x
        rw [Real.norm_eq_abs]
        exact hbound x
      calc |∫ x, Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x) ∂Px|
          ≤ ∫ x, |Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x)| ∂Px := abs_integral_le_integral_abs
        _ ≤ ∫ x, (2 * b1 * β) ∂Px := by
            exact integral_mono hint.abs (integrable_const (2 * b1 * β)) (fun x => hbound x)
        _ = 2 * b1 * β := by simp
    have hterm : ∀ (i : Fin n) (j : Fin m), |Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β * (g.1 (xarr i j) - f0 (xarr i j))| ≤ 2 * b1 * β := by
      intro i j
      calc |Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β * (g.1 (xarr i j) - f0 (xarr i j))|
          = |Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β| * |g.1 (xarr i j) - f0 (xarr i j)| := abs_mul _ _
        _ ≤ β * (2 * b1) := mul_le_mul (hw_abs _) (hpsi_abs _) (abs_nonneg _) hβ
        _ = 2 * b1 * β := by ring
    have hT_bound : |T| ≤ ((n : ℝ) * (m : ℝ)) * (2 * b1 * β) := by
      rw [hT]
      calc |∑ i : Fin n, ∑ j : Fin m, Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β * (g.1 (xarr i j) - f0 (xarr i j))|
          ≤ ∑ i : Fin n, |∑ j : Fin m, Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β * (g.1 (xarr i j) - f0 (xarr i j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin m, |Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β * (g.1 (xarr i j) - f0 (xarr i j))| := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * b1 * β) := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j _
            exact hterm i j
        _ = ((n : ℝ) * (m : ℝ)) * (2 * b1 * β) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    have hA_bound : |((n : ℝ) * (m : ℝ))⁻¹ * T| ≤ 2 * b1 * β := by
      have hpos : (0:ℝ) < (n:ℝ) * (m:ℝ) := by
        have hn' : (0:ℝ) < (n:ℝ) := by
          have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
          linarith
        have hm' : (0:ℝ) < (m:ℝ) := by
          have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
          linarith
        exact mul_pos hn' hm'
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      calc ((n : ℝ) * (m : ℝ))⁻¹ * |T|
          ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (((n : ℝ) * (m : ℝ)) * (2 * b1 * β)) := by
            apply mul_le_mul_of_nonneg_left hT_bound (le_of_lt (inv_pos.mpr hpos))
        _ = 2 * b1 * β := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    have hB_bound : |B| ≤ 2 * b1 * β := by
      rw [hB]
      have hnpos : (0:ℝ) < (n:ℝ) := by
        have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
        linarith
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
      calc (↑n)⁻¹ * |∑ i : Fin n, ∫ x, Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x) ∂Px|
          ≤ (↑n)⁻¹ * ∑ i : Fin n, |∫ x, Real.sign (u i x) * min |u i x| β * (g.1 x - f0 x) ∂Px| := by
            apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (le_of_lt (inv_pos.mpr hnpos))
        _ ≤ (↑n)⁻¹ * ∑ i : Fin n, (2 * b1 * β) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr hnpos))
            apply Finset.sum_le_sum
            intro i _
            exact hI_bound i
        _ = 2 * b1 * β := by
            have hsum : (∑ i : Fin n, (2 * b1 * β)) = (n:ℝ) * (2 * b1 * β) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [hsum, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnpos), one_mul]
    have hnum : |((n : ℝ) * (m : ℝ))⁻¹ * T - B| ≤ 4 * b1 * β := by
      have h1 : |((n : ℝ) * (m : ℝ))⁻¹ * T - B| ≤ |((n : ℝ) * (m : ℝ))⁻¹ * T| + |B| := by
        calc |((n : ℝ) * (m : ℝ))⁻¹ * T - B| = |((n : ℝ) * (m : ℝ))⁻¹ * T + -B| := by rw [sub_eq_add_neg]
          _ ≤ |((n : ℝ) * (m : ℝ))⁻¹ * T| + |-B| := abs_add_le _ _
          _ = |((n : ℝ) * (m : ℝ))⁻¹ * T| + |B| := by rw [abs_neg]
      linarith
    calc |((n : ℝ) * (m : ℝ))⁻¹ * T - B| / D ≤ (4 * b1 * β) / D := (div_le_div_iff_of_pos_right hDpos).mpr hnum
      _ ≤ (4 * b1 * β) / Rr := div_le_div_of_nonneg_left (by positivity) hRr hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hPsi_meas
  · exact hPsi_bound
  · have hX_meas : Measurable X := by
      rw [measurable_pi_iff]
      intro i
      rw [measurable_pi_iff]
      intro j
      exact hmodel.2.2.1 i j
    haveI : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX_meas.aemeasurable
    refine Integrable.of_bound hPsi_meas.aestronglyMeasurable (4 * b1 * β / Rr) ?_
    filter_upwards with xarr
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.iSup_nonneg (fun (g : {g : 𝒳 → ℝ // g ∈ S}) => div_nonneg (abs_nonneg _) (add_nonneg (integral_nonneg (fun x => sq_nonneg (g.1 x - f0 x))) hRr.le)))]
    exact hPsi_bound xarr
  · obtain ⟨e⟩ : Nonempty (Fin (n * m) ≃ Fin n × Fin m) := ⟨Fintype.equivOfCardEq (by simp [Fintype.card_prod])⟩
    set w : Fin n → 𝒳 → ℝ := fun i x => Real.sign (u i x) * min |u i x| β with hw
    set cf : {g : 𝒳 → ℝ // g ∈ S} → ℝ := fun g => ∫ x, (g.1 x - f0 x) ^ 2 ∂Px with hcf
    set mg : Fin n → {g : 𝒳 → ℝ // g ∈ S} → ℝ := fun i g => ∫ x, w i x * (g.1 x - f0 x) ∂Px with hmg
    set W : (Fin n → Fin m → 𝒳) → Fin (n * m) → {g : 𝒳 → ℝ // g ∈ S} → ℝ := fun xarr k g => (cf g + Rr)⁻¹ * (w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) - mg (e k).1 g) with hW
    haveI hXm : Measurable X := by
      rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j; exact hmodel.2.2.1 i j
    haveI hνprob : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hXm.aemeasurable
    have hgsup : ∀ xarr : Fin n → Fin m → 𝒳, (⨆ g : {g : 𝒳 → ℝ // g ∈ S}, |(↑(n * m))⁻¹ * ∑ k : Fin (n * m), W xarr k g|) = (⨆ g : {g : 𝒳 → ℝ // g ∈ S}, |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xarr i j) * (g.1 (xarr i j) - f0 (xarr i j))) - (n : ℝ)⁻¹ * (∑ i : Fin n, mg i g)| / (cf g + Rr)) := by
      intro xarr
      have hcast : (↑(n * m) : ℝ) = (n : ℝ) * (m : ℝ) := by rw [Nat.cast_mul]
      have hkey : ∀ g : {g : 𝒳 → ℝ // g ∈ S}, (↑(n * m))⁻¹ * ∑ k : Fin (n * m), W xarr k g = (cf g + Rr)⁻¹ * (((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xarr i j) * (g.1 (xarr i j) - f0 (xarr i j))) - (n : ℝ)⁻¹ * (∑ i : Fin n, mg i g)) := by
        intro g
        have hpos : (0:ℝ) < cf g + Rr := by
          have h0 : 0 ≤ cf g := by
            rw [hcf]
            exact integral_nonneg (fun x => sq_nonneg (g.1 x - f0 x))
          linarith
        have hsumW : ∑ k : Fin (n * m), W xarr k g = (cf g + Rr)⁻¹ * ((∑ i : Fin n, ∑ j : Fin m, w i (xarr i j) * (g.1 (xarr i j) - f0 (xarr i j))) - (m : ℝ) * (∑ i : Fin n, mg i g)) := by
          simp only [hW]
          rw [← Finset.mul_sum]
          have hF : ∑ k : Fin (n * m), (w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) - mg (e k).1 g) = ∑ p : Fin n × Fin m, (w p.1 (xarr p.1 p.2) * (g.1 (xarr p.1 p.2) - f0 (xarr p.1 p.2)) - mg p.1 g) :=
            Equiv.sum_comp e (fun p : Fin n × Fin m => w p.1 (xarr p.1 p.2) * (g.1 (xarr p.1 p.2) - f0 (xarr p.1 p.2)) - mg p.1 g)
          rw [hF, Fintype.sum_prod_type]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
        rw [hsumW, hcast]
        have hm0 : (m : ℝ) ≠ 0 := by
          have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
          linarith
        have hn0 : (n : ℝ) ≠ 0 := by
          have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
          linarith
        have hnm0 : ((n : ℝ) * (m : ℝ)) ≠ 0 := mul_ne_zero hn0 hm0
        have hd0 : (cf g + Rr) ≠ 0 := ne_of_gt hpos
        field_simp
        try ring
      have hterm : ∀ g : {g : 𝒳 → ℝ // g ∈ S}, |(↑(n * m))⁻¹ * ∑ k : Fin (n * m), W xarr k g| = |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xarr i j) * (g.1 (xarr i j) - f0 (xarr i j))) - (n : ℝ)⁻¹ * (∑ i : Fin n, mg i g)| / (cf g + Rr) := by
        intro g
        have hpos : (0:ℝ) < cf g + Rr := by
          have h0 : 0 ≤ cf g := by
            rw [hcf]
            exact integral_nonneg (fun x => sq_nonneg (g.1 x - f0 x))
          linarith
        rw [hkey g, abs_mul, abs_of_pos (inv_pos.mpr hpos), div_eq_mul_inv, mul_comm]
      simp only [hterm]
    have hcf_nonneg : ∀ g : {g : 𝒳 → ℝ // g ∈ S}, 0 ≤ cf g := by
      intro g; rw [hcf]; exact integral_nonneg (fun x => sq_nonneg (g.1 x - f0 x))
    have hgpos : ∀ g : {g : 𝒳 → ℝ // g ∈ S}, 0 < cf g + Rr := by
      intro g; linarith [hcf_nonneg g, hRr]
    have hw_abs : ∀ (i : Fin n) (y : 𝒳), |w i y| ≤ β := by
      intro i y
      rw [hw]
      have hs1 : |Real.sign (u i y)| ≤ 1 := by
        rcases Real.sign_apply_eq (u i y) with h | h | h <;> rw [h] <;> norm_num
      have hmin : |min |u i y| β| ≤ β := by
        rw [abs_of_nonneg (le_min (abs_nonneg _) hβ)]
        exact min_le_right _ _
      calc |Real.sign (u i y) * min |u i y| β| = |Real.sign (u i y)| * |min |u i y| β| := abs_mul _ _
        _ ≤ 1 * β := mul_le_mul hs1 hmin (abs_nonneg _) zero_le_one
        _ = β := one_mul β
    have hpsi_abs : ∀ (y : 𝒳) (g : {g : 𝒳 → ℝ // g ∈ S}), |g.1 y - f0 y| ≤ 2 * b1 := by
      intro y g
      have hb : |g.1 y| ≤ b1 := h𝓕_bound g.1 (hS_subset g.2) y
      have hf : |f0 y| ≤ b1 := hf0_bound y
      have h := abs_add_le (g.1 y) (-(f0 y))
      rw [abs_neg] at h
      have h2 : g.1 y - f0 y = g.1 y + -(f0 y) := by ring
      rw [h2]; linarith
    have hwmeas : ∀ i : Fin n, Measurable (w i) := by
      intro i; rw [hw]; measurability
    have hmg_bound : ∀ (i : Fin n) (g : {g : 𝒳 → ℝ // g ∈ S}), |mg i g| ≤ 2 * b1 * β := by
      intro i g
      rw [hmg]
      have hbound : ∀ x : 𝒳, |w i x * (g.1 x - f0 x)| ≤ 2 * b1 * β := by
        intro x
        rw [abs_mul]
        calc |w i x| * |g.1 x - f0 x| ≤ β * (2 * b1) := mul_le_mul (hw_abs i x) (hpsi_abs x g) (abs_nonneg _) hβ
          _ = 2 * b1 * β := by ring
      have hfm : Measurable (fun x => w i x * (g.1 x - f0 x)) :=
        (hwmeas i).mul ((hmeas_mem g.1 (hS_subset g.2)).sub hf0_meas)
      have hint : Integrable (fun x => w i x * (g.1 x - f0 x)) Px := by
        apply Integrable.of_bound hfm.aestronglyMeasurable (2 * b1 * β)
        filter_upwards with x
        rw [Real.norm_eq_abs]
        exact hbound x
      calc |∫ x, w i x * (g.1 x - f0 x) ∂Px| ≤ ∫ x, |w i x * (g.1 x - f0 x)| ∂Px := abs_integral_le_integral_abs
        _ ≤ ∫ x, (2 * b1 * β) ∂Px := integral_mono hint.abs (integrable_const _) (fun x => hbound x)
        _ = 2 * b1 * β := by simp
    have hW_meas_ : ∀ (k : Fin (n * m)) (g : {g : 𝒳 → ℝ // g ∈ S}), Measurable (fun xarr => W xarr k g) := by
      intro k g
      have hval : Measurable (g.1 : 𝒳 → ℝ) := hmeas_mem g.1 (hS_subset g.2)
      have heval : Measurable (fun xarr : Fin n → Fin m → 𝒳 => xarr (e k).1 (e k).2) :=
        (measurable_pi_apply (e k).2).comp (measurable_pi_apply (e k).1)
      have hphi : Measurable (fun y : 𝒳 => (u (e k).1 y).sign * min |u (e k).1 y| β * (g.1 y - f0 y) - mg (e k).1 g) := by
        have h1 : Measurable (fun y : 𝒳 => (u (e k).1 y).sign * min |u (e k).1 y| β) :=
          (hsign.comp (hu (e k).1)).mul ((continuous_abs.min continuous_const).measurable.comp (hu (e k).1))
        have h2 : Measurable (fun y : 𝒳 => g.1 y - f0 y) := hval.sub hf0_meas
        exact (h1.mul h2).sub measurable_const
      rw [hW]; simp only [hw]
      exact (hphi.comp heval).const_mul ((cf g + Rr)⁻¹)
    have hW_bound_ : ∀ (k : Fin (n * m)) (g : {g : 𝒳 → ℝ // g ∈ S}), ∀ᵐ xarr ∂(μ.map X), |W xarr k g| ≤ 4 * b1 * β / Rr := by
      intro k g
      filter_upwards with xarr
      rw [hW]
      have hpos := hgpos g
      have hle : (cf g + Rr)⁻¹ ≤ Rr⁻¹ := by rw [← one_div, ← one_div]; exact div_le_div_of_nonneg_left zero_le_one hRr (by linarith [hcf_nonneg g])
      have hkey2 : |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) - mg (e k).1 g| ≤ 4 * b1 * β := by
        have h1 : |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) - mg (e k).1 g| ≤ |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2))| + |mg (e k).1 g| := by
          calc |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) - mg (e k).1 g| = |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) + -mg (e k).1 g| := by rw [sub_eq_add_neg]
            _ ≤ |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2))| + |-mg (e k).1 g| := abs_add_le _ _
            _ = |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2))| + |mg (e k).1 g| := by rw [abs_neg]
        have h2 : |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2))| ≤ β * (2 * b1) := by
          rw [abs_mul]; exact mul_le_mul (hw_abs _ _) (hpsi_abs _ _) (abs_nonneg _) hβ
        have h3 : |mg (e k).1 g| ≤ 2 * b1 * β := hmg_bound _ _
        linarith
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      calc (cf g + Rr)⁻¹ * |w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) - mg (e k).1 g| ≤ (cf g + Rr)⁻¹ * (4 * b1 * β) := mul_le_mul_of_nonneg_left hkey2 (by positivity)
        _ ≤ (4 * b1 * β) / Rr := by
            calc (cf g + Rr)⁻¹ * (4 * b1 * β) ≤ Rr⁻¹ * (4 * b1 * β) := mul_le_mul_of_nonneg_right hle (by positivity)
              _ = (4 * b1 * β) / Rr := by rw [div_eq_inv_mul, mul_comm]
    have hW_int_ : ∀ (k : Fin (n * m)) (g : {g : 𝒳 → ℝ // g ∈ S}), Integrable (fun xarr => W xarr k g) (μ.map X) := by
      intro k g
      refine Integrable.of_bound (hW_meas_ k g).aestronglyMeasurable (4 * b1 * β / Rr) ?_
      filter_upwards [hW_bound_ k g] with xarr hx
      rwa [Real.norm_eq_abs]
    have hW_sqint_ : ∀ (k : Fin (n * m)) (g : {g : 𝒳 → ℝ // g ∈ S}), Integrable (fun xarr => (W xarr k g) ^ 2) (μ.map X) := by
      intro k g
      refine Integrable.of_bound ((hW_meas_ k g).pow_const 2).aestronglyMeasurable ((4 * b1 * β / Rr) ^ 2) ?_
      filter_upwards [hW_bound_ k g] with xarr hx
      rw [Real.norm_eq_abs, abs_pow, pow_two, pow_two]
      exact mul_le_mul hx hx (abs_nonneg _) (by positivity)
    have hsup_meas_ : Measurable (fun xarr => ⨆ g : {g : 𝒳 → ℝ // g ∈ S}, |(↑(n * m))⁻¹ * ∑ k : Fin (n * m), W xarr k g|) := by
      simpa only [hgsup] using hPsi_meas
    have hsup_int_ : Integrable (fun xarr => ⨆ g : {g : 𝒳 → ℝ // g ∈ S}, |(↑(n * m))⁻¹ * ∑ k : Fin (n * m), W xarr k g|) (μ.map X) := by
      have hI : Integrable (fun xarr => ⨆ g : {g : 𝒳 → ℝ // g ∈ S}, |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xarr i j) * (g.1 (xarr i j) - f0 (xarr i j))) - (n : ℝ)⁻¹ * (∑ i : Fin n, mg i g)| / (cf g + Rr)) (μ.map X) := by
        refine Integrable.of_bound hPsi_meas.aestronglyMeasurable (4 * b1 * β / Rr) ?_
        filter_upwards with xarr
        rw [Real.norm_eq_abs]
        rw [abs_of_nonneg (Real.iSup_nonneg (fun (g : {g : 𝒳 → ℝ // g ∈ S}) => div_nonneg (abs_nonneg _) (le_of_lt (hgpos g))))]
        exact hPsi_bound xarr
      simpa only [hgsup] using hI
    have hint_wpsi : ∀ (i : Fin n) (g : {g : 𝒳 → ℝ // g ∈ S}), Integrable (fun x => w i x * (g.1 x - f0 x)) Px := by
      intro i g
      have hbound : ∀ x : 𝒳, |w i x * (g.1 x - f0 x)| ≤ 2 * b1 * β := by
        intro x
        rw [abs_mul]
        calc |w i x| * |g.1 x - f0 x| ≤ β * (2 * b1) := mul_le_mul (hw_abs i x) (hpsi_abs x g) (abs_nonneg _) hβ
          _ = 2 * b1 * β := by ring
      apply Integrable.of_bound (((hwmeas i).mul ((hmeas_mem g.1 (hS_subset g.2)).sub hf0_meas))).aestronglyMeasurable (2 * b1 * β)
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact hbound x
    have hmap_p : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px := hmodel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hW_mean_ : ∀ (k : Fin (n * m)) (g : {g : 𝒳 → ℝ // g ∈ S}), ∫ xarr, W xarr k g ∂(μ.map X) = 0 := by
      intro k g
      have hY_meas : Measurable (fun xarr : Fin n → Fin m → 𝒳 => xarr (e k).1 (e k).2) :=
        (measurable_pi_apply (e k).2).comp (measurable_pi_apply (e k).1)
      have hmapY : (μ.map X).map (fun xarr : Fin n → Fin m → 𝒳 => xarr (e k).1 (e k).2) = Px := by
        rw [Measure.map_map hY_meas hXm]; exact hmap_p (e k)
      have hW_eq : (fun xarr => W xarr k g) = fun xarr => (cf g + Rr)⁻¹ * (w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) - mg (e k).1 g) := by
        funext xarr; rw [hW]
      rw [hW_eq]
      have hphi_meas : Measurable (fun y : 𝒳 => (cf g + Rr)⁻¹ * (w (e k).1 y * (g.1 y - f0 y) - mg (e k).1 g)) :=
        measurable_const.mul (((hwmeas (e k).1).mul ((hmeas_mem g.1 (hS_subset g.2)).sub hf0_meas)).sub measurable_const)
      rw [← integral_map hY_meas.aemeasurable hphi_meas.aestronglyMeasurable, hmapY]
      rw [integral_const_mul, integral_sub (hint_wpsi (e k).1 g) (integrable_const _)]
      have hmgval : (∫ y, w (e k).1 y * (g.1 y - f0 y) ∂Px) = mg (e k).1 g := by rw [hmg]
      have hconst : (∫ y, mg (e k).1 g ∂Px) = mg (e k).1 g := by simp
      rw [hmgval, hconst, sub_self, mul_zero]
    have hint_psisq : ∀ (g : {g : 𝒳 → ℝ // g ∈ S}), Integrable (fun y => (g.1 y - f0 y) ^ 2) Px := by
      intro g
      have hbound : ∀ y : 𝒳, |(g.1 y - f0 y) ^ 2| ≤ (2 * b1) ^ 2 := by
        intro y
        rw [abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg (show (0:ℝ) ≤ 2 * b1 by linarith)]
        exact hpsi_abs y g
      apply Integrable.of_bound (((hmeas_mem g.1 (hS_subset g.2)).sub hf0_meas).pow_const 2).aestronglyMeasurable ((2 * b1) ^ 2)
      filter_upwards with y; rw [Real.norm_eq_abs]; exact hbound y
    have hint_zsq : ∀ (i : Fin n) (g : {g : 𝒳 → ℝ // g ∈ S}), Integrable (fun y => (w i y * (g.1 y - f0 y)) ^ 2) Px := by
      intro i g
      have hbound : ∀ y : 𝒳, |(w i y * (g.1 y - f0 y)) ^ 2| ≤ (2 * b1 * β) ^ 2 := by
        intro y
        rw [abs_of_nonneg (sq_nonneg _), sq_le_sq]
        have h1 : |w i y * (g.1 y - f0 y)| ≤ 2 * b1 * β := by
          rw [abs_mul]
          calc |w i y| * |g.1 y - f0 y| ≤ β * (2 * b1) := mul_le_mul (hw_abs i y) (hpsi_abs y g) (abs_nonneg _) hβ
            _ = 2 * b1 * β := by ring
        rw [abs_of_nonneg (show (0:ℝ) ≤ 2 * b1 * β by positivity)]
        exact h1
      apply Integrable.of_bound (((hwmeas i).mul ((hmeas_mem g.1 (hS_subset g.2)).sub hf0_meas)).pow_const 2).aestronglyMeasurable ((2 * b1 * β) ^ 2)
      filter_upwards with y; rw [Real.norm_eq_abs]; exact hbound y
    have hW_sq_ : ∀ (k : Fin (n * m)) (g : {g : 𝒳 → ℝ // g ∈ S}), ∫ xarr, (W xarr k g) ^ 2 ∂(μ.map X) ≤ β ^ 2 / Rr := by
      intro k g
      have hY_meas : Measurable (fun xarr : Fin n → Fin m → 𝒳 => xarr (e k).1 (e k).2) :=
        (measurable_pi_apply (e k).2).comp (measurable_pi_apply (e k).1)
      have hmapY : (μ.map X).map (fun xarr : Fin n → Fin m → 𝒳 => xarr (e k).1 (e k).2) = Px := by
        rw [Measure.map_map hY_meas hXm]; exact hmap_p (e k)
      have hW_eq : (fun xarr => (W xarr k g) ^ 2) = fun xarr => ((cf g + Rr)⁻¹ * (w (e k).1 (xarr (e k).1 (e k).2) * (g.1 (xarr (e k).1 (e k).2) - f0 (xarr (e k).1 (e k).2)) - mg (e k).1 g)) ^ 2 := by
        funext xarr; rw [hW]
      rw [hW_eq]
      have hφ2_meas : Measurable (fun y : 𝒳 => ((cf g + Rr)⁻¹ * (w (e k).1 y * (g.1 y - f0 y) - mg (e k).1 g)) ^ 2) := by
        apply Measurable.pow_const
        exact measurable_const.mul (((hwmeas (e k).1).mul ((hmeas_mem g.1 (hS_subset g.2)).sub hf0_meas)).sub measurable_const)
      rw [← integral_map hY_meas.aemeasurable hφ2_meas.aestronglyMeasurable, hmapY]
      rw [show (fun y : 𝒳 => ((cf g + Rr)⁻¹ * (w (e k).1 y * (g.1 y - f0 y) - mg (e k).1 g)) ^ 2) = fun y => (cf g + Rr)⁻¹ ^ 2 * (w (e k).1 y * (g.1 y - f0 y) - mg (e k).1 g) ^ 2 from by
            funext y; ring]
      rw [integral_const_mul]
      have hmgval : (∫ y, w (e k).1 y * (g.1 y - f0 y) ∂Px) = mg (e k).1 g := by rw [hmg]
      have hz_int : Integrable (fun y => w (e k).1 y * (g.1 y - f0 y)) Px := hint_wpsi (e k).1 g
      have hvar : ∫ y, (w (e k).1 y * (g.1 y - f0 y) - mg (e k).1 g) ^ 2 ∂Px ≤ β ^ 2 * cf g := by
        have hexp : ∫ y, (w (e k).1 y * (g.1 y - f0 y) - mg (e k).1 g) ^ 2 ∂Px
            = ∫ y, ((w (e k).1 y * (g.1 y - f0 y)) ^ 2 - 2 * (mg (e k).1 g) * (w (e k).1 y * (g.1 y - f0 y)) + (mg (e k).1 g) ^ 2) ∂Px := by
          congr 1; funext y; ring
        have hle : ∫ y, (w (e k).1 y * (g.1 y - f0 y)) ^ 2 ∂Px ≤ β ^ 2 * cf g := by
          rw [hcf]
          calc ∫ y, (w (e k).1 y * (g.1 y - f0 y)) ^ 2 ∂Px ≤ ∫ y, β ^ 2 * (g.1 y - f0 y) ^ 2 ∂Px := by
                apply integral_mono (hint_zsq (e k).1 g) ((hint_psisq g).const_mul (β ^ 2))
                intro y
                change (w (e k).1 y * (g.1 y - f0 y)) ^ 2 ≤ β ^ 2 * (g.1 y - f0 y) ^ 2
                rw [mul_pow]
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                rw [sq_le_sq]; rw [abs_of_nonneg hβ]; exact hw_abs _ _
            _ = β ^ 2 * ∫ y, (g.1 y - f0 y) ^ 2 ∂Px := by rw [integral_const_mul]
        rw [hexp]
        have hz2_int : Integrable (fun y => (w (e k).1 y * (g.1 y - f0 y)) ^ 2) Px := hint_zsq (e k).1 g
        have hmz_int : Integrable (fun y => 2 * (mg (e k).1 g) * (w (e k).1 y * (g.1 y - f0 y))) Px := hz_int.const_mul (2 * mg (e k).1 g)
        have hAB_int : Integrable (fun y => (w (e k).1 y * (g.1 y - f0 y)) ^ 2 - 2 * (mg (e k).1 g) * (w (e k).1 y * (g.1 y - f0 y))) Px :=
          hz2_int.sub hmz_int
        rw [integral_add hAB_int (integrable_const ((mg (e k).1 g) ^ 2))]
        rw [integral_sub hz2_int hmz_int]
        rw [integral_const_mul, hmgval, integral_const]
        simp
        nlinarith [hle, sq_nonneg (mg (e k).1 g)]
      have hA : 0 < cf g + Rr := hgpos g
      have hleA : (cf g + Rr)⁻¹ ≤ Rr⁻¹ := by
        rw [← one_div, ← one_div]
        exact div_le_div_of_nonneg_left zero_le_one hRr (by linarith [hcf_nonneg g])
      have hstep1 : cf g * (cf g + Rr)⁻¹ ≤ 1 := by
        calc cf g * (cf g + Rr)⁻¹ ≤ (cf g + Rr) * (cf g + Rr)⁻¹ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hRr.le) (le_of_lt (inv_pos.mpr hA))
          _ = 1 := mul_inv_cancel₀ hA.ne'
      have hstep2 : cf g * (cf g + Rr)⁻¹ * (cf g + Rr)⁻¹ ≤ Rr⁻¹ := by
        calc cf g * (cf g + Rr)⁻¹ * (cf g + Rr)⁻¹ ≤ 1 * (cf g + Rr)⁻¹ := mul_le_mul_of_nonneg_right hstep1 (le_of_lt (inv_pos.mpr hA))
          _ = (cf g + Rr)⁻¹ := one_mul _
          _ ≤ Rr⁻¹ := hleA
      calc (cf g + Rr)⁻¹ ^ 2 * (∫ y, (w (e k).1 y * (g.1 y - f0 y) - mg (e k).1 g) ^ 2 ∂Px) ≤ (cf g + Rr)⁻¹ ^ 2 * (β ^ 2 * cf g) := mul_le_mul_of_nonneg_left hvar (by positivity)
        _ ≤ β ^ 2 / Rr := by
            rw [div_eq_mul_inv]
            calc (cf g + Rr)⁻¹ ^ 2 * (β ^ 2 * cf g) = β ^ 2 * (cf g * (cf g + Rr)⁻¹ * (cf g + Rr)⁻¹) := by
                    rw [show (cf g + Rr)⁻¹ ^ 2 = (cf g + Rr)⁻¹ * (cf g + Rr)⁻¹ from pow_two _]
                    ring
              _ ≤ β ^ 2 * Rr⁻¹ := mul_le_mul_of_nonneg_left hstep2 (by positivity)
    have hW_indep_ : iIndepFun (fun i (ω : Fin n → Fin m → 𝒳) (f : {g // g ∈ S}) => W ω i f) (μ.map X) := by
      haveI : IsProbabilityMeasure (μ.map X) := hνprob
      have hYmeas : ∀ p : Fin n × Fin m, AEMeasurable (fun ω : Ωp => X ω p.1 p.2) μ :=
        fun p => (hmodel.2.2.1 p.1 p.2).aemeasurable
      have hYdet : iIndepFun (fun p : Fin n × Fin m => fun ω : Ωp => X ω p.1 p.2) μ :=
        hmodel.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hYjoint := (iIndepFun_iff_map_fun_eq_pi_map (μ := μ) (f := fun p : Fin n × Fin m => fun ω : Ωp => X ω p.1 p.2) hYmeas).mp hYdet
      have hgmeas : ∀ p : Fin n × Fin m, AEMeasurable (fun xarr : Fin n → Fin m → 𝒳 => xarr p.1 p.2) (μ.map X) :=
        fun p => ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).aemeasurable
      have hcoordp : iIndepFun (fun p : Fin n × Fin m => fun xarr : Fin n → Fin m → 𝒳 => xarr p.1 p.2) (μ.map X) := by
        refine (iIndepFun_iff_map_fun_eq_pi_map (μ := μ.map X) (f := fun p : Fin n × Fin m => fun xarr : Fin n → Fin m → 𝒳 => xarr p.1 p.2) hgmeas).mpr ?_
        rw [Measure.map_map (by rw [measurable_pi_iff]; intro p; exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) hXm]
        change Measure.map (fun ω (p : Fin n × Fin m) => X ω p.1 p.2) μ = Measure.pi fun i => Measure.map (fun xarr => xarr i.1 i.2) (Measure.map X μ)
        rw [hYjoint]
        congr 1
        funext p
        have hgm_p : Measurable (fun xarr : Fin n → Fin m → 𝒳 => xarr p.1 p.2) := (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
        rw [Measure.map_map hgm_p hXm]
        rfl
      have hcoordk : iIndepFun (fun k : Fin (n * m) => fun xarr : Fin n → Fin m → 𝒳 => xarr (e k).1 (e k).2) (μ.map X) :=
        iIndepFun.precomp e.injective hcoordp
      have hgfun_meas : ∀ k : Fin (n * m), Measurable (fun y : 𝒳 => fun gg : {g // g ∈ S} => (cf gg + Rr)⁻¹ * (w (e k).1 y * (gg.1 y - f0 y) - mg (e k).1 gg)) := by
        intro k
        rw [measurable_pi_iff]
        intro gg
        exact measurable_const.mul (((hwmeas (e k).1).mul ((hmeas_mem gg.1 (hS_subset gg.2)).sub hf0_meas)).sub measurable_const)
      exact iIndepFun.comp hcoordk (fun k y gg => (cf gg + Rr)⁻¹ * (w (e k).1 y * (gg.1 y - f0 y) - mg (e k).1 gg)) hgfun_meas
    have hend := ext_model_4 (n * m) (by have := Nat.mul_le_mul hn hm; simpa using this) (μ := μ.map X) 𝒳 S hS_countable W (4 * b1 * β / Rr) (β ^ 2 / Rr) (by positivity) (by positivity) hW_meas_ hW_indep_ hW_bound_ hW_int_ hW_mean_ hW_sqint_ hW_sq_ hsup_meas_ hsup_int_ t ht
    simp only [hgsup] at hend
    simp only [Nat.cast_mul] at hend
    exact hend
  /- @proof-region region.target-node.session.8bcd93912408dbbf end -/

end

end Statlib.Imported

