import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1331615604_23f8117c_7d7d6275
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2266953861_93cc9521_3f423a4a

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
theorem statopia_math_node_974231129_40190ae0 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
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
    (𝓕 : FunctionClass 𝒳) (b1 rstar : ℝ) (φ : ℝ → ℝ)
    (hF_meas : IsMeasurableClass 𝓕)
    (hdense : HasCountablePointwiseDenseSubclass 𝓕)
    (hsup : SupNormBoundAssumption 𝓕 f0 b1)
    (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
    (herm : IsEmpiricalRiskMinimizer Y X 𝓕 fhat)
    (β : ℝ) (hβ : 0 ≤ β),
    Integrable (fun ω : Ωp =>
        ((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                (fhat ω (X ω i j) - f0 (X ω i j))
              - ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) *
                  (fhat ω x - f0 x) ∂Px)) μ ∧
    (∀ ω : Ωp,
        |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                (fhat ω (X ω i j) - f0 (X ω i j))
              - ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) *
                  (fhat ω x - f0 x) ∂Px)| ≤ 4 * b1 * β) ∧
    (∫ ω, |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            ((Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                (fhat ω (X ω i j) - f0 (X ω i j))
              - ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) *
                  (fhat ω x - f0 x) ∂Px)| ∂μ
      ≤ (1 / 32 : ℝ) * (∫ ω, ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px ∂μ)
        + (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
        + (((10 : ℝ) ^ 8) * (b1 + β) * β) / (16 * ((n : ℝ) * (m : ℝ)))) := by
  /- @proof-region region.target-node.session.31167f90d730bea1 begin -/
  intro 𝒳 instX instTop Px instPx n m hn hm Ωp instOm μ instMu b2 b3 X U ε Y f0 fhat hmodel hf0 hfhat_meas hintP 𝓕 b1 rstar φ hF_meas hdense hsup hfix herm β hβ
  classical
  have hb1pos : 0 < b1 := hsup.1
  have hb1 : 0 ≤ b1 := le_of_lt hb1pos
  have hf0_bound : ∀ x : 𝒳, |f0 x| ≤ b1 := hsup.2.1
  have hF_bound : ∀ f ∈ 𝓕, ∀ x : 𝒳, |f x| ≤ b1 := hsup.2.2
  have hmem : ∀ ω : Ωp, fhat ω ∈ 𝓕 := fun ω => (herm ω).1
  let ψ : Ωp → 𝒳 → ℝ := fun ω x => fhat ω x - f0 x
  let T : Ωp → Fin n → 𝒳 → ℝ := fun ω i x => Real.sign (U ω i x) * min |U ω i x| β
  let A1 : Ωp → ℝ := fun ω =>
    ((n : ℝ) * (m : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m, (T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px)
  let cf : Ωp → ℝ := fun ω => ∫ x, ψ ω x ^ 2 ∂Px
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have h : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hnmpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := mul_pos hnpos hmpos
  have hψ_bound : ∀ (ω : Ωp) (x : 𝒳), |ψ ω x| ≤ 2 * b1 := by
    intro ω x
    have h1 : |fhat ω x| ≤ b1 := hF_bound (fhat ω) (hmem ω) x
    have h2 : |f0 x| ≤ b1 := hf0_bound x
    have h3 : |ψ ω x| ≤ |fhat ω x| + |f0 x| := by
      have habs := abs_add_le (fhat ω x) (-f0 x)
      simpa [ψ] using habs
    linarith
  have hmax1 : ∀ (a b : ℝ), b ≤ a → max a b = a :=
    fun a b h => le_antisymm (max_le le_rfl h) (le_max_left a b)
  have hmax2 : ∀ (a b : ℝ), a ≤ b → max a b = b :=
    fun a b h => le_antisymm (max_le h le_rfl) (le_max_right a b)
  have hmin1 : ∀ (a b : ℝ), a ≤ b → min a b = a :=
    fun a b h => le_antisymm (min_le_left a b) (le_min le_rfl h)
  have hmin2 : ∀ (a b : ℝ), b ≤ a → min a b = b :=
    fun a b h => le_antisymm (min_le_right a b) (le_min h le_rfl)
  have hT_eq : ∀ u : ℝ, Real.sign u * min |u| β = max (min u β) (-β) := by
    intro u
    rcases lt_or_ge u 0 with hneg | hnonneg
    · have hs : Real.sign u = -1 := Real.sign_of_neg hneg
      have habs : |u| = -u := abs_of_neg hneg
      have hminu : min u β = u := hmin1 u β (by linarith)
      rw [hs, habs, hminu]
      rcases lt_or_ge β (-u) with h1 | h1
      · rw [hmin2 (-u) β (le_of_lt h1), hmax2 u (-β) (by linarith)]
        ring
      · rw [hmin1 (-u) β h1, hmax1 u (-β) (by linarith)]
        ring
    · rcases eq_or_lt_of_le hnonneg with h0 | hpos
      · subst h0
        rw [Real.sign_zero, hmin1 0 β hβ, hmax1 0 (-β) (by linarith)]
        simp
      · have hs : Real.sign u = 1 := Real.sign_of_pos hpos
        have habs : |u| = u := abs_of_pos hpos
        rw [hs, habs, one_mul, hmax1 (min u β) (-β) (le_min (by linarith : -β ≤ u) (by linarith : -β ≤ β))]
  have hT_bound : ∀ u : ℝ, |Real.sign u * min |u| β| ≤ β := by
    intro u
    rw [hT_eq u]
    exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have hU_meas : ∀ i : Fin n, Measurable (fun p : Ωp × 𝒳 => U p.1 i p.2) :=
    hmodel.2.2.2.2.2.2.2.2.1
  have hX_meas : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω : Ωp => X ω i j) := hmodel.2.2.1
  have hψ_meas : Measurable (fun p : Ωp × 𝒳 => ψ p.1 p.2) :=
    show Measurable (fun p : Ωp × 𝒳 => fhat p.1 p.2 - f0 p.2) from
      hfhat_meas.sub (hf0.comp measurable_snd)
  have hT_meas : ∀ i : Fin n, Measurable (fun p : Ωp × 𝒳 => T p.1 i p.2) := by
    intro i
    have h : Measurable (fun p : Ωp × 𝒳 => max (min (U p.1 i p.2) β) (-β)) :=
      ((hU_meas i).min measurable_const).max measurable_const
    show Measurable (fun p : Ωp × 𝒳 => Real.sign (U p.1 i p.2) * min |U p.1 i p.2| β)
    simpa only [hT_eq] using h
  have hG_meas : ∀ i : Fin n, Measurable (fun p : Ωp × 𝒳 => T p.1 i p.2 * ψ p.1 p.2) :=
    fun i => (hT_meas i).mul hψ_meas
  have hpt_meas : ∀ (i : Fin n) (j : Fin m),
      Measurable (fun ω : Ωp => T ω i (X ω i j) * ψ ω (X ω i j)) := by
    intro i j
    have hmk : Measurable (fun ω : Ωp => (ω, X ω i j)) := by
      fun_prop
    exact (hG_meas i).comp hmk
  have hint_meas : ∀ i : Fin n, Measurable (fun ω : Ωp => ∫ x, T ω i x * ψ ω x ∂Px) := by
    intro i
    have hsm : StronglyMeasurable (fun p : Ωp × 𝒳 => T p.1 i p.2 * ψ p.1 p.2) :=
      (hG_meas i).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right' (ν := Px) hsm).measurable
  have hA1_meas : Measurable A1 := by
    have h1 : Measurable (fun ω : Ωp =>
        ((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px)) := by
      refine Measurable.const_mul ?_ _
      refine Finset.measurable_sum Finset.univ ?_
      intro i _
      refine Finset.measurable_sum Finset.univ ?_
      intro j _
      exact (hpt_meas i j).sub (hint_meas i)
    exact h1
  have hcf_meas : Measurable cf := by
    have hsq : Measurable (fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2) := by
      simpa only [pow_two] using hψ_meas.mul hψ_meas
    exact (StronglyMeasurable.integral_prod_right' (ν := Px) hsq.stronglyMeasurable).measurable
  have hA1_bound : ∀ ω : Ωp, |A1 ω| ≤ 4 * b1 * β := by
    intro ω
    have hterm : ∀ (i : Fin n) (j : Fin m),
        |T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px| ≤ 4 * b1 * β := by
      intro i j
      have h1 : |T ω i (X ω i j) * ψ ω (X ω i j)| ≤ 2 * b1 * β := by
        calc |T ω i (X ω i j) * ψ ω (X ω i j)|
            = |T ω i (X ω i j)| * |ψ ω (X ω i j)| := abs_mul _ _
          _ ≤ β * (2 * b1) :=
              mul_le_mul (hT_bound (U ω i (X ω i j))) (hψ_bound ω (X ω i j)) (abs_nonneg _) hβ
          _ = 2 * b1 * β := by ring
      have h2 : |∫ x, T ω i x * ψ ω x ∂Px| ≤ 2 * b1 * β := by
        have hp : ∀ x : 𝒳, |T ω i x * ψ ω x| ≤ 2 * b1 * β := by
          intro x
          calc |T ω i x * ψ ω x| = |T ω i x| * |ψ ω x| := abs_mul _ _
            _ ≤ β * (2 * b1) := mul_le_mul (hT_bound (U ω i x)) (hψ_bound ω x) (abs_nonneg _) hβ
            _ = 2 * b1 * β := by ring
        have hmk : Measurable (fun x : 𝒳 => (ω, x)) := by
          fun_prop
        have hm : Measurable (fun x : 𝒳 => T ω i x * ψ ω x) := (hG_meas i).comp hmk
        have hint : Integrable (fun x : 𝒳 => |T ω i x * ψ ω x|) Px :=
          Integrable.of_bound hm.abs.aestronglyMeasurable (2 * b1 * β)
            (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hp x))
        have hconst : Integrable (fun x : 𝒳 => 2 * b1 * β) Px := integrable_const _
        have hmono : ∫ x, |T ω i x * ψ ω x| ∂Px ≤ ∫ x, (2 * b1 * β) ∂Px :=
          integral_mono hint hconst hp
        have hval : ∫ x, (2 * b1 * β) ∂Px = 2 * b1 * β := by
          rw [integral_const]
          simp
        calc |∫ x, T ω i x * ψ ω x ∂Px| ≤ ∫ x, |T ω i x * ψ ω x| ∂Px :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x, (2 * b1 * β) ∂Px := hmono
          _ = 2 * b1 * β := hval
      have h3 : |T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px|
          ≤ |T ω i (X ω i j) * ψ ω (X ω i j)| + |∫ x, T ω i x * ψ ω x ∂Px| := by
        have habs := abs_add_le (T ω i (X ω i j) * ψ ω (X ω i j)) (-(∫ x, T ω i x * ψ ω x ∂Px))
        simpa using habs
      linarith
    have hsum : |∑ i : Fin n, ∑ j : Fin m,
        (T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px)|
        ≤ (n : ℝ) * (m : ℝ) * (4 * b1 * β) := by
      have hstep1 : |∑ i : Fin n, ∑ j : Fin m,
          (T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px)|
          ≤ ∑ i : Fin n, |∑ j : Fin m,
            (T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px)| :=
        Finset.abs_sum_le_sum_abs (s := Finset.univ) _
      have hstep2 : ∑ i : Fin n, |∑ j : Fin m,
          (T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px)|
          ≤ ∑ i : Fin n, ∑ j : Fin m,
            |T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs (s := Finset.univ) _)
      have hstep3 : ∑ i : Fin n, ∑ j : Fin m,
          |T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px|
          ≤ ∑ i : Fin n, ∑ j : Fin m, (4 * b1 * β) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      have hstep4 : ∑ i : Fin n, ∑ j : Fin m, (4 * b1 * β) = (n : ℝ) * (m : ℝ) * (4 * b1 * β) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      linarith [hstep1, hstep2, hstep3, hstep4]
    have hinv : |((n : ℝ) * (m : ℝ))⁻¹| = ((n : ℝ) * (m : ℝ))⁻¹ :=
      abs_of_pos (inv_pos.mpr hnmpos)
    calc |A1 ω| = |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          (T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px)| := rfl
      _ = |((n : ℝ) * (m : ℝ))⁻¹| * |∑ i : Fin n, ∑ j : Fin m,
          (T ω i (X ω i j) * ψ ω (X ω i j) - ∫ x, T ω i x * ψ ω x ∂Px)| := abs_mul _ _
      _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (4 * b1 * β)) := by
          rw [hinv]
          exact mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hnmpos))
      _ = 4 * b1 * β := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnmpos), one_mul]
  have hcf_int : Integrable cf μ := hintP
  have hA1_int : Integrable A1 μ := by
    refine Integrable.of_bound hA1_meas.aestronglyMeasurable (4 * b1 * β) ?_
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hA1_bound ω
  refine ⟨hA1_int, hA1_bound, ?_⟩
  have hrstar : 0 < rstar := hfix.1
  have hcf_nonneg : ∀ ω : Ωp, 0 ≤ cf ω := fun ω => integral_nonneg (fun x => sq_nonneg (ψ ω x))
  have hA_nonneg : 0 ≤ (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar := by
    have h1 : (0 : ℝ) ≤ b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) :=
      mul_nonneg (by norm_num) h1
    exact mul_nonneg h2 (le_of_lt hrstar)
  have hb_nonneg : 0 ≤ ((10 : ℝ) ^ 8) * (b1 + β) * β / (16 * ((n : ℝ) * (m : ℝ))) := by
    have h1 : (0 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
    have h2 : (0 : ℝ) ≤ (10 : ℝ) ^ 8 * (b1 + β) * β :=
      mul_nonneg (mul_nonneg h1 (by linarith)) hβ
    have h3 : (0 : ℝ) < 16 * ((n : ℝ) * (m : ℝ)) := by linarith
    exact div_nonneg h2 (le_of_lt h3)
  let Ac : ℝ := (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar
  let bc : ℝ := ((10 : ℝ) ^ 8) * (b1 + β) * β / (16 * ((n : ℝ) * (m : ℝ)))
  have hkey : ∀ T : ℝ, Ac + bc * T =
      (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
        (((10 : ℝ) ^ 8) * (b1 + β) * β * T) / (16 * ((n : ℝ) * (m : ℝ))) := by
    intro T
    show (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
        (((10 : ℝ) ^ 8) * (b1 + β) * β) / (16 * ((n : ℝ) * (m : ℝ))) * T =
      (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
        (((10 : ℝ) ^ 8) * (b1 + β) * β * T) / (16 * ((n : ℝ) * (m : ℝ)))
    ring_nf
  have hengine : ∀ t : ℝ, 0 ≤ t →
      μ.real {ω : Ωp |
        |A1 ω| > (1 / 32 : ℝ) * cf ω +
          (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
          (((10 : ℝ) ^ 8) * (b1 + β) * β * t) / (16 * ((n : ℝ) * (m : ℝ)))} ≤
      Real.exp (-t) :=
    fun t ht => statopia_math_node_2266953861_93cc9521 Px 𝓕 hF_meas f0 hf0 b1 rstar φ n m hn hm
      μ b2 b3 X U ε Y fhat hmodel hsup hfix hdense hmem hfhat_meas β hβ t ht
  let Z : Ωp → ℝ := fun ω => max (|A1 ω| - cf ω / 32) 0
  have hZ_meas : Measurable Z := by
    have h1 : Measurable fun ω : Ωp => |A1 ω| - cf ω / 32 :=
      hA1_meas.abs.sub (hcf_meas.div_const 32)
    exact h1.max measurable_const
  have hZ_nonneg : ∀ ω : Ωp, 0 ≤ Z ω := fun ω => le_max_right _ _
  have hZ_le : ∀ ω : Ωp, Z ω ≤ 4 * b1 * β := by
    intro ω
    have h1 : |A1 ω| - cf ω / 32 ≤ |A1 ω| := by linarith [hcf_nonneg ω]
    calc Z ω = max (|A1 ω| - cf ω / 32) 0 := rfl
      _ ≤ |A1 ω| := max_le h1 (abs_nonneg _)
      _ ≤ 4 * b1 * β := hA1_bound ω
  have hZ_int : Integrable Z μ := by
    refine Integrable.of_bound hZ_meas.aestronglyMeasurable (4 * b1 * β) ?_
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg ω)]
    exact hZ_le ω
  have hdev : ∀ T : ℝ, 0 ≤ T → μ.real {ω : Ωp | Ac + bc * T < Z ω} ≤ Real.exp (-T) := by
    intro T hT
    have hAT : 0 ≤ Ac + bc * T := add_nonneg hA_nonneg (mul_nonneg hb_nonneg hT)
    have hkeyT := hkey T
    let SE : Set Ωp := {ω : Ωp |
      |A1 ω| > (1 / 32 : ℝ) * cf ω +
        (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
        (((10 : ℝ) ^ 8) * (b1 + β) * β * T) / (16 * ((n : ℝ) * (m : ℝ)))}
    have hsub : {ω : Ωp | Ac + bc * T < Z ω} ⊆ SE := by
      intro ω hω
      have hω' : Ac + bc * T < max (|A1 ω| - cf ω / 32) 0 := hω
      rcases lt_max_iff.mp hω' with h | h
      · show |A1 ω| > (1 / 32 : ℝ) * cf ω +
            (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
            (((10 : ℝ) ^ 8) * (b1 + β) * β * T) / (16 * ((n : ℝ) * (m : ℝ)))
        linarith
      · linarith
    have hfin : μ SE ≠ ⊤ := by
      have h1 : μ SE ≤ 1 := by
        have h2 := measure_mono (Set.subset_univ SE) (μ := μ)
        rwa [measure_univ] at h2
      exact ne_of_lt (lt_of_le_of_lt h1 ENNReal.one_lt_top)
    have hmono_real : μ.real {ω : Ωp | Ac + bc * T < Z ω} ≤ μ.real SE :=
      ENNReal.toReal_mono hfin (measure_mono hsub)
    exact le_trans hmono_real (hengine T hT)
  have hZ_tail : ∫ ω, Z ω ∂μ ≤ Ac + bc :=
    statopia_math_node_1331615604_23f8117c μ Z Ac bc hZ_meas hZ_int
      (Filter.Eventually.of_forall hZ_nonneg) hA_nonneg hb_nonneg hdev
  have h_int1 : Integrable (fun ω : Ωp => (1 / 32 : ℝ) * cf ω) μ := hcf_int.const_mul _
  have h_int2 : Integrable (fun ω : Ωp => (1 / 32 : ℝ) * cf ω + Z ω) μ := h_int1.add hZ_int
  have hmono : ∫ ω, |A1 ω| ∂μ ≤ ∫ ω, ((1 / 32 : ℝ) * cf ω + Z ω) ∂μ := by
    refine integral_mono hA1_int.abs h_int2 (fun ω => ?_)
    have h4 : |A1 ω| - cf ω / 32 ≤ Z ω := le_max_left _ _
    linarith
  have hsplit : ∫ ω, ((1 / 32 : ℝ) * cf ω + Z ω) ∂μ =
      (1 / 32 : ℝ) * (∫ ω, cf ω ∂μ) + ∫ ω, Z ω ∂μ := by
    rw [integral_add h_int1 hZ_int, integral_const_mul]
  have hfinal : ∫ ω, |A1 ω| ∂μ ≤
      (1 / 32 : ℝ) * (∫ ω, cf ω ∂μ) +
        (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
        (((10 : ℝ) ^ 8) * (b1 + β) * β) / (16 * ((n : ℝ) * (m : ℝ))) := by
    calc ∫ ω, |A1 ω| ∂μ ≤ ∫ ω, ((1 / 32 : ℝ) * cf ω + Z ω) ∂μ := hmono
      _ = (1 / 32 : ℝ) * (∫ ω, cf ω ∂μ) + ∫ ω, Z ω ∂μ := hsplit
      _ ≤ (1 / 32 : ℝ) * (∫ ω, cf ω ∂μ) + (Ac + bc) := by linarith [hZ_tail]
      _ = (1 / 32 : ℝ) * (∫ ω, cf ω ∂μ) +
            (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
            (((10 : ℝ) ^ 8) * (b1 + β) * β) / (16 * ((n : ℝ) * (m : ℝ))) := by
          have h1 : Ac + bc = (1 / 16 : ℝ) * (b1 ^ 2 + (10 : ℝ) ^ 8 * β ^ 2) * rstar +
              (((10 : ℝ) ^ 8) * (b1 + β) * β) / (16 * ((n : ℝ) * (m : ℝ))) := by
            simpa using hkey 1
          linarith [h1]
  exact hfinal
  /- @proof-region region.target-node.session.31167f90d730bea1 end -/

end

end Statlib.Imported

