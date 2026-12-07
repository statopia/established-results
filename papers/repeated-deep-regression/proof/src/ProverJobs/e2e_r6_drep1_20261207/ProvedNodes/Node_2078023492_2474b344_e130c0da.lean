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
theorem statopia_math_node_2078023492_2474b344 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (xs : Fin n → Fin m → 𝒳)
    (u : Fin n → 𝒳 → ℝ) (hu : ∀ i, Measurable (u i))
    (f0 : 𝒳 → ℝ) (b1 β r : ℝ)
    (hb1 : 0 < b1) (hβ : 0 ≤ β) (hr : 0 < r)
    (hf0_meas : Measurable f0) (hf0_bd : ∀ x, |f0 x| ≤ b1)
    (𝓕 S : Set (𝒳 → ℝ))
    (hF_meas : ∀ f ∈ 𝓕, Measurable f)
    (hF_bd : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (hS_sub : S ⊆ 𝓕)
    (hS_dense : ∀ f ∈ 𝓕, ∃ g : ℕ → (𝒳 → ℝ),
      (∀ k, g k ∈ S) ∧
        ∀ x, Filter.Tendsto (fun k => g k x) Filter.atTop (nhds (f x))),
    ∀ f ∈ 𝓕,
      |((n : ℝ) * (m : ℝ))⁻¹ *
          (∑ i : Fin n, ∑ j : Fin m,
            ((SignType.sign (u i (xs i j)) : ℝ) * min |u i (xs i j)| β) *
              (f (xs i j) - f0 (xs i j)))
        - (n : ℝ)⁻¹ *
          (∑ i : Fin n,
            ∫ x, ((SignType.sign (u i x) : ℝ) * min |u i x| β) * (f x - f0 x) ∂Px)|
      ≤ ((∫ x, (f x - f0 x) ^ 2 ∂Px) + 2 * r) *
          (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
            |((n : ℝ) * (m : ℝ))⁻¹ *
                (∑ i : Fin n, ∑ j : Fin m,
                  ((SignType.sign (u i (xs i j)) : ℝ) * min |u i (xs i j)| β) *
                    (g.1 (xs i j) - f0 (xs i j)))
              - (n : ℝ)⁻¹ *
                (∑ i : Fin n,
                  ∫ x, ((SignType.sign (u i x) : ℝ) * min |u i x| β) * (g.1 x - f0 x) ∂Px)|
            / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + r)) := by
  /- @proof-region region.target-node.session.e9a9d7e8366e9a49 begin -/
  intro 𝒳 _ Px hPx n m hn hm xs u hu f0 b1 β r hb1 hβ hr hf0_meas hf0_bd 𝓕 S hF_meas hF_bd
    hS_sub hS_dense f hf
  haveI : IsProbabilityMeasure Px := hPx
  set w := fun (i : Fin n) (x : 𝒳) => (SignType.sign (u i x) : ℝ) * min |u i x| β with hw_def
  set V := fun h : 𝒳 → ℝ =>
    ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j)))
      - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w i x * (h x - f0 x) ∂Px) with hV_def
  set c := fun h : 𝒳 → ℝ => ∫ x, (h x - f0 x) ^ 2 ∂Px with hc_def
  set Z := ⨆ g : {g : 𝒳 → ℝ // g ∈ S}, |V g.1| / (c g.1 + r) with hZ_def
  obtain ⟨g, hgS, hgc⟩ := hS_dense f hf
  have hw_apply : ∀ (i : Fin n) (x : 𝒳), w i x = (SignType.sign (u i x) : ℝ) * min |u i x| β := by
    intro i x
    rw [hw_def]
  have hV_apply : ∀ h : 𝒳 → ℝ, V h =
      ((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j)))
        - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w i x * (h x - f0 x) ∂Px) := by
    intro h
    rw [hV_def]
  have hc_apply : ∀ h : 𝒳 → ℝ, c h = ∫ x, (h x - f0 x) ^ 2 ∂Px := by
    intro h
    rw [hc_def]
  have htri : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := by
    intro a b
    have h := abs_add_le a (-b)
    simpa [sub_eq_add_neg] using h
  have hsign_bound : ∀ y : ℝ, |(SignType.sign y : ℝ)| ≤ 1 := by
    intro y
    generalize SignType.sign y = s
    cases s <;> simp
  have hsign_meas : Measurable (fun y : ℝ => (SignType.sign y : ℝ)) := by
    have hfun : (fun y : ℝ => (SignType.sign y : ℝ))
        = fun y => if y < 0 then (-1 : ℝ) else if y = 0 then (0 : ℝ) else 1 := by
      funext y
      by_cases h1 : y < 0
      · have h2 : (SignType.sign y : ℝ) = -1 := by
          have h1' : ¬ (0 : ℝ) < y := not_lt.mpr (le_of_lt h1)
          simp [SignType.sign, h1, h1']
        rw [h2, if_pos h1]
      · by_cases h0 : y = 0
        · have h2 : (SignType.sign y : ℝ) = 0 := by simp [SignType.sign, h1, h0]
          rw [h2, if_neg h1, if_pos h0]
        · have h2 : (SignType.sign y : ℝ) = 1 := by
            have h1' : (0 : ℝ) < y := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h0)
            simp [SignType.sign, h1, h0, h1']
          rw [h2, if_neg h1, if_neg h0]
    rw [hfun]
    show Measurable (fun y : ℝ => if y ∈ {z : ℝ | z < 0} then (-1 : ℝ)
      else if y ∈ {z : ℝ | z = 0} then (0 : ℝ) else 1)
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
  have hw_bound : ∀ (i : Fin n) (x : 𝒳), |w i x| ≤ β := by
    intro i x
    have hm : (0 : ℝ) ≤ min |u i x| β := le_min (abs_nonneg _) hβ
    calc |w i x| = |(SignType.sign (u i x) : ℝ)| * |min |u i x| β| := by
          rw [hw_apply i x, abs_mul]
      _ = |(SignType.sign (u i x) : ℝ)| * min |u i x| β := by rw [abs_of_nonneg hm]
      _ ≤ 1 * β := mul_le_mul (hsign_bound _) (min_le_right _ _) hm zero_le_one
      _ = β := one_mul β
  have hw_meas : ∀ i : Fin n, Measurable (w i) := by
    intro i
    have h : w i = fun x => (SignType.sign (u i x) : ℝ) * min |u i x| β := by
      funext x
      rw [hw_apply]
    rw [h]
    exact (hsign_meas.comp (hu i)).mul ((hu i).abs.min measurable_const)
  have hpsi_bound : ∀ h : 𝒳 → ℝ, h ∈ 𝓕 → ∀ x : 𝒳, |h x - f0 x| ≤ 2 * b1 := by
    intro h hh x
    have h1 := hF_bd h hh x
    have h2 := hf0_bd x
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hprod_bound : ∀ (h : 𝒳 → ℝ), (∀ x, |h x - f0 x| ≤ 2 * b1) → ∀ (i : Fin n) (x : 𝒳),
      |w i x * (h x - f0 x)| ≤ 2 * b1 * β := by
    intro h hh i x
    rw [abs_mul]
    calc |w i x| * |h x - f0 x| ≤ β * (2 * b1) := mul_le_mul (hw_bound i x) (hh x) (abs_nonneg _) hβ
      _ = 2 * b1 * β := by ring
  have hint_bound : ∀ (h : 𝒳 → ℝ), (∀ x, |h x - f0 x| ≤ 2 * b1) → ∀ i : Fin n,
      |∫ x, w i x * (h x - f0 x) ∂Px| ≤ 2 * b1 * β := by
    intro h hh i
    have h1 : ‖∫ x, w i x * (h x - f0 x) ∂Px‖ ≤ (2 * b1 * β) * Px.real Set.univ :=
      MeasureTheory.norm_integral_le_of_norm_le_const (μ := Px)
        (f := fun x => w i x * (h x - f0 x)) (C := 2 * b1 * β)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact hprod_bound h hh i x)
    have huniv : Px.real Set.univ = 1 := by simp
    rw [huniv, mul_one] at h1
    simpa using h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hnm : (0 : ℝ) < (n : ℝ) * (m : ℝ) := mul_pos hn_pos hm_pos
  have hc_nonneg : ∀ h : 𝒳 → ℝ, 0 ≤ c h := by
    intro h
    rw [hc_apply]
    exact integral_nonneg (fun x => sq_nonneg (h x - f0 x))
  have hV_bound : ∀ h : 𝒳 → ℝ, h ∈ 𝓕 → |V h| ≤ 4 * b1 * β := by
    intro h hh
    have hψ := hpsi_bound h hh
    have hA : |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j)))|
        ≤ 2 * b1 * β := by
      have hsum : |∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j))|
          ≤ (n : ℝ) * (m : ℝ) * (2 * b1 * β) := by
        calc |∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j))|
            ≤ ∑ i : Fin n, |∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin m, |w i (xs i j) * (h (xs i j) - f0 (xs i j))| := by
              apply Finset.sum_le_sum
              intro i _
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin m, 2 * b1 * β := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro j _
              exact hprod_bound h hψ i (xs i j)
          _ = (n : ℝ) * (m : ℝ) * (2 * b1 * β) := by
              simp [Finset.sum_const, mul_assoc, mul_comm, mul_left_comm]
      rw [abs_mul, abs_of_pos (inv_pos.2 hnm)]
      calc ((n : ℝ) * (m : ℝ))⁻¹ *
            |∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j))|
          ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (2 * b1 * β)) :=
              mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.2 hnm))
        _ = 2 * b1 * β := by field_simp
    have hB : |(n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w i x * (h x - f0 x) ∂Px)| ≤ 2 * b1 * β := by
      have hsum : |∑ i : Fin n, ∫ x, w i x * (h x - f0 x) ∂Px| ≤ (n : ℝ) * (2 * b1 * β) := by
        calc |∑ i : Fin n, ∫ x, w i x * (h x - f0 x) ∂Px|
            ≤ ∑ i : Fin n, |∫ x, w i x * (h x - f0 x) ∂Px| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, 2 * b1 * β := by
              apply Finset.sum_le_sum
              intro i _
              exact hint_bound h hψ i
          _ = (n : ℝ) * (2 * b1 * β) := by
              simp [Finset.sum_const, mul_assoc, mul_comm, mul_left_comm]
      rw [abs_mul, abs_of_pos (inv_pos.2 hn_pos)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ∫ x, w i x * (h x - f0 x) ∂Px|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * b1 * β)) :=
              mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.2 hn_pos))
        _ = 2 * b1 * β := by field_simp
    calc |V h| = |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j)))
          - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w i x * (h x - f0 x) ∂Px)| := by rw [hV_apply h]
      _ ≤ |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (h (xs i j) - f0 (xs i j)))|
            + |(n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w i x * (h x - f0 x) ∂Px)| := htri _ _
      _ ≤ 2 * b1 * β + 2 * b1 * β := add_le_add hA hB
      _ = 4 * b1 * β := by ring
  have hZ_bdd : BddAbove (Set.range fun g : {g : 𝒳 → ℝ // g ∈ S} => |V g.1| / (c g.1 + r)) := by
    refine ⟨4 * b1 * β / r, ?_⟩
    rintro a ⟨⟨v, hv⟩, rfl⟩
    have hVF : |V v| ≤ 4 * b1 * β := hV_bound v (hS_sub hv)
    have hcv : 0 ≤ c v := hc_nonneg v
    have hden : (0 : ℝ) < c v + r := by linarith
    have hnum : (0 : ℝ) ≤ 4 * b1 * β := by nlinarith [hb1, hβ]
    have step1 : |V v| * r ≤ (4 * b1 * β) * r := mul_le_mul_of_nonneg_right hVF (le_of_lt hr)
    have step2 : (4 * b1 * β) * r ≤ (4 * b1 * β) * (c v + r) :=
      mul_le_mul_of_nonneg_left (by linarith) hnum
    have key : |V v| / (c v + r) ≤ 4 * b1 * β / r := by
      have hkey : |V v| * r ≤ (4 * b1 * β) * (c v + r) := le_trans step1 step2
      rw [div_le_div_iff₀ hden hr]
      exact hkey
    simpa using key
  have hZ_ge : 0 ≤ Z := by
    have hci := le_ciSup hZ_bdd (⟨g 0, hgS 0⟩ : {g : 𝒳 → ℝ // g ∈ S})
    rw [hZ_def]
    refine le_trans ?_ hci
    exact div_nonneg (abs_nonneg _) (by have h := hc_nonneg (g 0); linarith)
  have hstep : ∀ k : ℕ, |V (g k)| ≤ (c (g k) + r) * Z := by
    intro k
    have hci : |V (g k)| / (c (g k) + r) ≤ Z := by
      have h := le_ciSup hZ_bdd (⟨g k, hgS k⟩ : {g : 𝒳 → ℝ // g ∈ S})
      rw [hZ_def]
      exact h
    have hden : (0 : ℝ) < c (g k) + r := by have h := hc_nonneg (g k); linarith
    have h1 : |V (g k)| / (c (g k) + r) * (c (g k) + r) = |V (g k)| := by field_simp
    calc |V (g k)| = |V (g k)| / (c (g k) + r) * (c (g k) + r) := h1.symm
      _ ≤ Z * (c (g k) + r) := mul_le_mul_of_nonneg_right hci (le_of_lt hden)
      _ = (c (g k) + r) * Z := by ring
  have hc_conv : Filter.Tendsto (fun k => c (g k)) Filter.atTop (nhds (c f)) := by
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x : 𝒳 => (g k x - f0 x) ^ 2) Px := by
      intro k
      have hm0 : Measurable (fun x : 𝒳 => g k x - f0 x) :=
        (hF_meas (g k) (hS_sub (hgS k))).sub hf0_meas
      have hm : Measurable (fun x : 𝒳 => (g k x - f0 x) ^ 2) := by
        simpa [pow_two] using hm0.mul hm0
      exact hm.aestronglyMeasurable
    have hb : ∀ k : ℕ, ∀ᵐ x ∂Px, ‖(g k x - f0 x) ^ 2‖ ≤ 4 * b1 ^ 2 := by
      intro k
      apply Filter.Eventually.of_forall
      intro x
      have h1 : |g k x - f0 x| ≤ 2 * b1 := hpsi_bound (g k) (hS_sub (hgS k)) x
      have h2 : (0 : ℝ) ≤ |g k x - f0 x| := abs_nonneg _
      have h3 : |g k x - f0 x| ^ 2 ≤ 4 * b1 ^ 2 := by nlinarith [h1, h2]
      calc ‖(g k x - f0 x) ^ 2‖ = |(g k x - f0 x) ^ 2| := Real.norm_eq_abs _
        _ = (g k x - f0 x) ^ 2 := abs_of_nonneg (sq_nonneg _)
        _ = |g k x - f0 x| ^ 2 := (sq_abs _).symm
        _ ≤ 4 * b1 ^ 2 := h3
    have haef : ∀ᵐ x ∂Px,
        Filter.Tendsto (fun k => (g k x - f0 x) ^ 2) Filter.atTop (nhds ((f x - f0 x) ^ 2)) := by
      apply Filter.Eventually.of_forall
      intro x
      exact ((hgc x).sub tendsto_const_nhds).pow 2
    have hint := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := Px)
      (F := fun k x => (g k x - f0 x) ^ 2) (f := fun x => (f x - f0 x) ^ 2)
      (bound := fun _ => 4 * b1 ^ 2) hmeas (integrable_const (4 * b1 ^ 2)) hb haef
    simpa only [hc_apply] using hint
  have hV_conv : Filter.Tendsto (fun k => V (g k)) Filter.atTop (nhds (V f)) := by
    have hpoint : ∀ (i : Fin n) (j : Fin m),
        Filter.Tendsto (fun k => w i (xs i j) * (g k (xs i j) - f0 (xs i j))) Filter.atTop
          (nhds (w i (xs i j) * (f (xs i j) - f0 (xs i j)))) := by
      intro i j
      have hg : Filter.Tendsto (fun k => g k (xs i j) - f0 (xs i j)) Filter.atTop
          (nhds (f (xs i j) - f0 (xs i j))) := (hgc (xs i j)).sub tendsto_const_nhds
      exact Filter.Tendsto.mul tendsto_const_nhds hg
    have hsum : Filter.Tendsto
        (fun k => ∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (g k (xs i j) - f0 (xs i j)))
        Filter.atTop
        (nhds (∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (f (xs i j) - f0 (xs i j)))) := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), Filter.Tendsto
          (fun k => ∑ j : Fin m, w i (xs i j) * (g k (xs i j) - f0 (xs i j))) Filter.atTop
          (nhds (∑ j : Fin m, w i (xs i j) * (f (xs i j) - f0 (xs i j)))) := by
        intro i _
        exact tendsto_finset_sum _ (fun j _ => hpoint i j)
      exact tendsto_finset_sum _ h1
    have hint : ∀ i : Fin n, Filter.Tendsto (fun k => ∫ x, w i x * (g k x - f0 x) ∂Px)
        Filter.atTop (nhds (∫ x, w i x * (f x - f0 x) ∂Px)) := by
      intro i
      have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x : 𝒳 => w i x * (g k x - f0 x)) Px := by
        intro k
        exact ((hw_meas i).mul ((hF_meas (g k) (hS_sub (hgS k))).sub hf0_meas)).aestronglyMeasurable
      have hb : ∀ k : ℕ, ∀ᵐ x ∂Px, ‖w i x * (g k x - f0 x)‖ ≤ 2 * b1 * β := by
        intro k
        apply Filter.Eventually.of_forall
        intro x
        rw [Real.norm_eq_abs]
        exact hprod_bound (g k) (hpsi_bound (g k) (hS_sub (hgS k))) i x
      have haef : ∀ᵐ x ∂Px, Filter.Tendsto (fun k => w i x * (g k x - f0 x)) Filter.atTop
          (nhds (w i x * (f x - f0 x))) := by
        apply Filter.Eventually.of_forall
        intro x
        exact Filter.Tendsto.mul tendsto_const_nhds ((hgc x).sub tendsto_const_nhds)
      exact MeasureTheory.tendsto_integral_of_dominated_convergence (μ := Px)
        (F := fun k x => w i x * (g k x - f0 x)) (f := fun x => w i x * (f x - f0 x))
        (bound := fun _ => 2 * b1 * β) hmeas (integrable_const (2 * b1 * β)) hb haef
    have hintsum : Filter.Tendsto (fun k => ∑ i : Fin n, ∫ x, w i x * (g k x - f0 x) ∂Px)
        Filter.atTop (nhds (∑ i : Fin n, ∫ x, w i x * (f x - f0 x) ∂Px)) :=
      tendsto_finset_sum _ (fun i _ => hint i)
    have hsub : Filter.Tendsto
        (fun k => ((n : ℝ) * (m : ℝ))⁻¹ *
              (∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (g k (xs i j) - f0 (xs i j)))
            - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w i x * (g k x - f0 x) ∂Px)) Filter.atTop
        (nhds (((n : ℝ) * (m : ℝ))⁻¹ *
              (∑ i : Fin n, ∑ j : Fin m, w i (xs i j) * (f (xs i j) - f0 (xs i j)))
            - (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ x, w i x * (f x - f0 x) ∂Px))) :=
      Filter.Tendsto.sub (Filter.Tendsto.mul tendsto_const_nhds hsum)
        (Filter.Tendsto.mul tendsto_const_nhds hintsum)
    simpa only [hV_apply] using hsub
  have habs_conv : Filter.Tendsto (fun k => |V (g k)|) Filter.atTop (nhds (|V f|)) :=
    (continuous_abs.tendsto (V f)).comp hV_conv
  have hlim : Filter.Tendsto (fun k => (c (g k) + r) * Z) Filter.atTop (nhds ((c f + r) * Z)) :=
    Filter.Tendsto.mul (Filter.Tendsto.add hc_conv tendsto_const_nhds) tendsto_const_nhds
  have hfinal : |V f| ≤ (c f + r) * Z :=
    le_of_tendsto_of_tendsto habs_conv hlim (Filter.Eventually.of_forall hstep)
  have hmain : |V f| ≤ (c f + 2 * r) * Z :=
    calc |V f| ≤ (c f + r) * Z := hfinal
      _ ≤ (c f + 2 * r) * Z := mul_le_mul_of_nonneg_right (by linarith) hZ_ge
  simpa only [hw_def, hV_def, hc_def, hZ_def] using hmain
  /- @proof-region region.target-node.session.e9a9d7e8366e9a49 end -/

end

end Statlib.Imported

