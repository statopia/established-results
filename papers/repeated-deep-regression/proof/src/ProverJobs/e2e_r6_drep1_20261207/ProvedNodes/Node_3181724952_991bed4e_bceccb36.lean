import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3049548689_1856158b_b4fb4c1f
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_826022766_b7f29e90_df470e78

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
theorem statopia_math_node_3181724952_991bed4e : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ) (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε Y : Ωp → Fin n → Fin m → ℝ) (f0 : 𝒳 → ℝ) (fhat : Ωp → 𝒳 → ℝ)
    (𝓕 : FunctionClass 𝒳) (b1 rstar : ℝ) (φ : ℝ → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
    (hf0 : Measurable f0)
    (hfhat : Measurable (fun p : Ωp × 𝒳 => fhat p.1 p.2))
    (hintP : Integrable (fun ω => ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) μ)
    (hF : IsMeasurableClass 𝓕)
    (hsup : SupNormBoundAssumption 𝓕 f0 b1)
    (hfix : IsRademacherFixedPoint μ Px 𝓕 f0 b1 rstar φ X)
    (herm : IsEmpiricalRiskMinimizer Y X 𝓕 fhat)
    (β : ℝ) (hβ : 0 ≤ β),
    (Integrable (fun ω => ∫ x, ((n : ℝ)⁻¹ *
        (∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| β)) * (fhat ω x - f0 x) ∂Px) μ ∧
      ∀ ω, |∫ x, ((n : ℝ)⁻¹ *
        (∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| β)) * (fhat ω x - f0 x) ∂Px| ≤
        2 * b1 * β) ∧
    (∫ ω, (∫ x, ((n : ℝ)⁻¹ *
        (∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| β)) ^ 2 ∂Px) ∂μ ≤ b2 ^ 2) ∧
    (|∫ ω, (∫ x, ((n : ℝ)⁻¹ *
        (∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| β)) * (fhat ω x - f0 x) ∂Px) ∂μ| ≤
      (1 / 32) * (∫ ω, (∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) ∂μ) + 8 * b2 ^ 2 / (n : ℝ) +
        4 * b1 * b2 * Real.exp (-β / b2)) := by
  /- @proof-region region.target-node.session.e5ef6b922e282c54 begin -/
  intro 𝒳 _ _ Px _ n m hn hm Ωp _ μ _ b2 b3 X U ε Y f0 fhat 𝓕 b1 rstar φ hmodel hf0 hhatmeas
    hintP hFmeas hsup hfix herm beta hbeta
  let ψ : Ωp → 𝒳 → ℝ := fun ω x => fhat ω x - f0 x
  let V : Ωp → 𝒳 → ℝ := fun ω x =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta
  let Vbar : Ωp → 𝒳 → ℝ := fun ω x => (n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x
  obtain ⟨hmodel_eq, hYmeas, hXmeas, hUint, hUmean, hUiindep, hUlaw, hUcont, hUmeasP,
    hUslice, hUpint, hcross, hXindep, hXlaw, hb2nn, hUXmeas, hUXexpint, hUXexpbnd, hzero2,
    hεindep, hεmeas, hεint, hεmean, hb3nn, hεexpint, hεexpbnd, hzero3, hindepBlk⟩ := hmodel
  have hmin0 : ∀ u : ℝ, 0 ≤ min |u| beta := fun u => le_min (abs_nonneg u) hbeta
  have hterm_abs : ∀ u : ℝ, |Real.sign u * min |u| beta| = min |u| beta := by
    intro u
    rcases lt_trichotomy u 0 with h | h | h
    · rw [Real.sign_of_neg h, neg_one_mul, abs_neg]
      exact abs_of_nonneg (hmin0 u)
    · subst h
      simp [Real.sign_zero, hbeta]
    · rw [Real.sign_of_pos h, one_mul]
      exact abs_of_nonneg (hmin0 u)
  have hTmeas : Measurable (fun u : ℝ => Real.sign u * min |u| beta) := by
    have hEq : (fun u : ℝ => Real.sign u * min |u| beta)
        = fun u : ℝ => if u < 0 then -(min (-u) beta) else min u beta := by
      funext u
      rcases lt_or_ge u 0 with h | h
      · rw [if_pos h, Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
      · rw [if_neg (not_lt.mpr h)]
        rcases eq_or_lt_of_le h with h' | h'
        · subst h'
          simp [Real.sign_zero, hbeta]
        · rw [Real.sign_of_pos h', abs_of_pos h', one_mul]
    rw [hEq]
    refine Measurable.ite (f := fun u : ℝ => -(min (-u) beta)) (g := fun u : ℝ => min u beta)
      measurableSet_Iio ?_ ?_
    · exact ((continuous_id.neg.min continuous_const).neg).measurable
    · exact (continuous_id.min continuous_const).measurable
  have hψb : ∀ ω x, |ψ ω x| ≤ 2 * b1 := by
    intro ω x
    have h1 : |fhat ω x| ≤ b1 := hsup.2.2 (fhat ω) (herm ω).1 x
    have h2 : |f0 x| ≤ b1 := hsup.2.1 x
    have h3 : |ψ ω x| = |fhat ω x - f0 x| := rfl
    rw [h3]
    have h4 : |fhat ω x - f0 x| ≤ |fhat ω x| + |f0 x| := by
      simpa using abs_add_le (fhat ω x) (-(f0 x))
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hVb : ∀ ω x, |V ω x| ≤ beta := by
    intro ω x
    have hterm : ∀ i : Fin n, |Real.sign (U ω i x) * min |U ω i x| beta| ≤ beta := by
      intro i
      rw [hterm_abs (U ω i x)]
      exact min_le_right _ _
    have hsum : |∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta|
        ≤ ∑ i : Fin n, beta := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      exact Finset.sum_le_sum fun i _ => hterm i
    have hsum' : (∑ i : Fin n, beta) = (n : ℝ) * beta := by simp
    have hstep : |V ω x| ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, beta := by
      rw [show V ω x = (n : ℝ)⁻¹ * ∑ i : Fin n,
            Real.sign (U ω i x) * min |U ω i x| beta from rfl,
        abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
      exact mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hnpos))
    have hval : (n : ℝ)⁻¹ * ∑ i : Fin n, beta = beta := by
      rw [hsum', ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnpos), one_mul]
    rw [hval] at hstep
    exact hstep
  have hVsq : ∀ ω x, V ω x ^ 2 ≤ beta ^ 2 := by
    intro ω x
    have h2 : |V ω x| ^ 2 ≤ beta ^ 2 := by nlinarith [abs_nonneg (V ω x), hVb ω x, hbeta]
    rwa [sq_abs] at h2
  have hψmeas : Measurable (fun p : Ωp × 𝒳 => ψ p.1 p.2) := by
    have hEq2 : (fun p : Ωp × 𝒳 => ψ p.1 p.2)
        = fun p : Ωp × 𝒳 => fhat p.1 p.2 - f0 p.2 := rfl
    rw [hEq2]
    exact hhatmeas.sub (hf0.comp measurable_snd)
  have hVmeas : Measurable (fun p : Ωp × 𝒳 => V p.1 p.2) := by
    have hsum : Measurable (fun p : Ωp × 𝒳 =>
        ∑ i : Fin n, Real.sign (U p.1 i p.2) * min |U p.1 i p.2| beta) :=
      Finset.measurable_sum _ (fun i _ => hTmeas.comp (hUmeasP i))
    have hEq2 : (fun p : Ωp × 𝒳 => V p.1 p.2)
        = fun p : Ωp × 𝒳 => (n : ℝ)⁻¹ *
            ∑ i : Fin n, Real.sign (U p.1 i p.2) * min |U p.1 i p.2| beta := rfl
    rw [hEq2]
    exact measurable_const.mul hsum
  have hGmeas : Measurable (fun p : Ωp × 𝒳 => V p.1 p.2 * ψ p.1 p.2) :=
    hVmeas.mul hψmeas
  have hC_aesm : AEStronglyMeasurable (fun ω : Ωp => ∫ x : 𝒳, V ω x * ψ ω x ∂Px) μ :=
    MeasureTheory.AEStronglyMeasurable.integral_prod_right'
      (f := fun p : Ωp × 𝒳 => V p.1 p.2 * ψ p.1 p.2) hGmeas.aestronglyMeasurable
  have hbound : ∀ ω : Ωp, |∫ x : 𝒳, V ω x * ψ ω x ∂Px| ≤ 2 * b1 * beta := by
    intro ω
    have h1 : |∫ x : 𝒳, V ω x * ψ ω x ∂Px| ≤ ∫ x : 𝒳, |V ω x * ψ ω x| ∂Px := by
      simpa using MeasureTheory.abs_integral_le_integral_abs (f := fun x : 𝒳 => V ω x * ψ ω x)
    have h2 : ∫ x : 𝒳, |V ω x * ψ ω x| ∂Px ≤ ∫ x : 𝒳, (2 * b1 * beta) ∂Px := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [abs_mul]
      calc |V ω x| * |ψ ω x| ≤ beta * (2 * b1) :=
            mul_le_mul (hVb ω x) (hψb ω x) (abs_nonneg _) hbeta
        _ = 2 * b1 * beta := by ring
    have h3 : ∫ x : 𝒳, (2 * b1 * beta) ∂Px = 2 * b1 * beta := by simp
    linarith
  have hintC : Integrable (fun ω : Ωp => ∫ x : 𝒳, V ω x * ψ ω x ∂Px) μ := by
    refine Integrable.of_bound hC_aesm (2 * b1 * beta) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact hbound ω
  have hVsqmeas : Measurable (fun p : Ωp × 𝒳 => V p.1 p.2 ^ 2) := by
    simpa [pow_two] using hVmeas.mul hVmeas
  have hA_aesm : AEStronglyMeasurable (fun ω : Ωp => ∫ x : 𝒳, V ω x ^ 2 ∂Px) μ :=
    MeasureTheory.AEStronglyMeasurable.integral_prod_right'
      (f := fun p : Ωp × 𝒳 => V p.1 p.2 ^ 2) hVsqmeas.aestronglyMeasurable
  have hA_int : Integrable (fun ω : Ωp => ∫ x : 𝒳, V ω x ^ 2 ∂Px) μ := by
    refine Integrable.of_bound hA_aesm (beta ^ 2) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    have h1 : |∫ x : 𝒳, V ω x ^ 2 ∂Px| ≤ ∫ x : 𝒳, |V ω x ^ 2| ∂Px :=
      MeasureTheory.abs_integral_le_integral_abs (f := fun x : 𝒳 => V ω x ^ 2)
    have h2 : ∫ x : 𝒳, |V ω x ^ 2| ∂Px ≤ ∫ x : 𝒳, (beta ^ 2) ∂Px := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [abs_of_nonneg (sq_nonneg (V ω x))]
      exact hVsq ω x
    have h3 : ∫ x : 𝒳, (beta ^ 2) ∂Px = beta ^ 2 := by simp
    linarith
  have hV2le : ∀ ω : Ωp, ∀ x : 𝒳, V ω x ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x ^ 2 := by
    intro ω x
    have hf_bound : ∀ i : Fin n,
        (Real.sign (U ω i x) * min |U ω i x| beta) ^ 2 ≤ U ω i x ^ 2 := by
      intro i
      have h1 : |Real.sign (U ω i x) * min |U ω i x| beta| ≤ |U ω i x| := by
        rw [hterm_abs (U ω i x)]
        exact min_le_left _ _
      nlinarith [h1, abs_nonneg (Real.sign (U ω i x) * min |U ω i x| beta),
        abs_nonneg (U ω i x), sq_abs (Real.sign (U ω i x) * min |U ω i x| beta),
        sq_abs (U ω i x)]
    have hsq : (∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta) ^ 2
        ≤ (n : ℝ) * ∑ i : Fin n, (Real.sign (U ω i x) * min |U ω i x| beta) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin n => Real.sign (U ω i x) * min |U ω i x| beta)
      simpa using h
    have hsum2 : (∑ i : Fin n, (Real.sign (U ω i x) * min |U ω i x| beta) ^ 2)
        ≤ ∑ i : Fin n, U ω i x ^ 2 := Finset.sum_le_sum fun i _ => hf_bound i
    have hkey : (∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta) ^ 2
        ≤ (n : ℝ) * ∑ i : Fin n, U ω i x ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hsum2 (le_of_lt hnpos)
      linarith [hsq, h]
    have hVeq : V ω x
        = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta := rfl
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    rw [hVeq, mul_pow]
    have hstep : ((n : ℝ)⁻¹) ^ 2 *
          (∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta) ^ 2
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, U ω i x ^ 2) :=
      mul_le_mul_of_nonneg_left hkey (sq_nonneg _)
    have hfin : ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, U ω i x ^ 2)
        = (n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x ^ 2 := by
      rw [show ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, U ω i x ^ 2)
            = ((n : ℝ)⁻¹ * (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x ^ 2) by ring]
      rw [inv_mul_cancel₀ hn0, one_mul]
    linarith [hstep, hfin]
  have hb2n_nonneg : (0 : ℝ) ≤ b2 ^ 2 / (n : ℝ) :=
    div_nonneg (sq_nonneg b2) (Nat.cast_nonneg n)
  have hU2meas : Measurable (fun p : Ωp × 𝒳 => ∑ i : Fin n, U p.1 i p.2 ^ 2) :=
    Finset.measurable_sum _ (fun i _ => by
      simpa [pow_two] using (hUmeasP i).mul (hUmeasP i))
  have hU2nn : ∀ p : Ωp × 𝒳, (0 : ℝ) ≤ ∑ i : Fin n, U p.1 i p.2 ^ 2 :=
    fun p => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hUXsq : ∀ i j, ∫ ω : Ωp, U ω i (X ω i j) ^ 2 ∂μ ≤ b2 ^ 2 := by
    intro i j
    rcases eq_or_lt_of_le hb2nn with h2 | h2
    · have h0 : (fun ω : Ωp => U ω i (X ω i j) ^ 2) =ᵐ[μ] 0 := by
        filter_upwards [hzero2 h2.symm i j] with ω hω
        simp [hω]
      rw [MeasureTheory.integral_eq_zero_of_ae h0, ← h2]
      norm_num
    · have hH : ∫⁻ ω, ENNReal.ofReal (Real.exp (|U ω i (X ω i j)| / b2)) ∂μ
          ≤ ENNReal.ofReal 2 := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hUXexpint i j)
          (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
        exact ENNReal.ofReal_le_ofReal (hUXexpbnd i j)
      exact (statopia_math_node_3049548689_1856158b μ
        (fun ω => U ω i (X ω i j)) b2 h2 (hUXmeas i j) hH).2
  have hUXsq_int : ∀ i j, Integrable (fun ω : Ωp => U ω i (X ω i j) ^ 2) μ := by
    intro i j
    rcases eq_or_lt_of_le hb2nn with h2 | h2
    · have hmeas2 : Measurable (fun ω : Ωp => U ω i (X ω i j) ^ 2) := by
        simpa [pow_two] using (hUXmeas i j).mul (hUXmeas i j)
      refine Integrable.of_bound hmeas2.aestronglyMeasurable 0 ?_
      filter_upwards [hzero2 h2.symm i j] with ω hω
      simp [hω]
    · exact (statopia_math_node_3049548689_1856158b μ (fun ω => U ω i (X ω i j)) b2 h2
        (hUXmeas i j) (by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hUXexpint i j)
            (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
          exact ENNReal.ofReal_le_ofReal (hUXexpbnd i j))).1
  have hUXlin : ∀ i j, ∫⁻ ω : Ωp, ENNReal.ofReal (U ω i (X ω i j) ^ 2) ∂μ
      ≤ ENNReal.ofReal (b2 ^ 2) := by
    intro i j
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hUXsq_int i j)
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hUXsq i j)
  have hVbar_sub : ∀ (ω : Ωp) (x : 𝒳), Vbar ω x - V ω x
      = (n : ℝ)⁻¹ * ∑ i : Fin n,
          (U ω i x - Real.sign (U ω i x) * min |U ω i x| beta) := by
    intro ω x
    show (n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x
        - (n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta = _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hclip_pt : ∀ u : ℝ, |u - Real.sign u * min |u| beta| = max (|u| - beta) 0 := by
    intro u
    rcases le_or_gt |u| beta with hle | hgt
    · have hmin : min |u| beta = |u| := min_eq_left hle
      have hmax0 : max (|u| - beta) 0 = 0 := max_eq_right (by linarith)
      have hTu : Real.sign u * min |u| beta = u := by
        rw [hmin]
        rcases lt_trichotomy u 0 with h | h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · subst h; simp
        · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
      rw [hTu, sub_self, abs_zero, hmax0]
    · have hmax : max (|u| - beta) 0 = |u| - beta := max_eq_left (by linarith)
      have hmin : min |u| beta = beta := min_eq_right (le_of_lt hgt)
      rw [hmax, hmin]
      rcases lt_trichotomy u 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]
        have hlt : u + beta < 0 := by
          rw [abs_of_neg h] at hgt
          linarith
        rw [show u - -1 * beta = u + beta from by ring, abs_of_neg hlt]
        ring
      · subst h
        rw [abs_zero] at hgt
        linarith
      · rw [Real.sign_of_pos h, abs_of_pos h]
        have hpos : (0 : ℝ) < u - beta := by
          rw [abs_of_pos h] at hgt
          linarith
        rw [show u - 1 * beta = u - beta from by ring, abs_of_pos hpos]
  have hclip_sum : ∀ (ω : Ωp) (x : 𝒳), |Vbar ω x - V ω x|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, max (|U ω i x| - beta) 0 := by
    intro ω x
    rw [hVbar_sub ω x, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hnpos))
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact le_of_eq (Finset.sum_congr rfl fun i _ => hclip_pt (U ω i x))
  have hVbar2exp : ∀ (ω : Ωp) (x : 𝒳), Vbar ω x ^ 2
      = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ i' : Fin n, U ω i x * U ω i' x := by
    intro ω x
    show ((n : ℝ)⁻¹ * ∑ i : Fin n, U ω i x) ^ 2 = _
    rw [mul_pow, pow_two (∑ i : Fin n, U ω i x), Finset.sum_mul_sum]
  have hyoung_bar : ∀ (ω : Ωp) (x : 𝒳),
      |Vbar ω x * ψ ω x| ≤ 8 * Vbar ω x ^ 2 + (1 / 32) * ψ ω x ^ 2 := by
    intro ω x
    rw [abs_mul]
    nlinarith [sq_nonneg (16 * |Vbar ω x| - |ψ ω x|), sq_abs (Vbar ω x), sq_abs (ψ ω x)]
  have hVbar_meas : Measurable (fun p : Ωp × 𝒳 => Vbar p.1 p.2) := by
    have hsum : Measurable (fun p : Ωp × 𝒳 => ∑ i : Fin n, U p.1 i p.2) :=
      Finset.measurable_sum _ (fun i _ => hUmeasP i)
    have hEq2 : (fun p : Ωp × 𝒳 => Vbar p.1 p.2)
        = fun p : Ωp × 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2 := rfl
    rw [hEq2]
    exact measurable_const.mul hsum
  have hclip_bd : ∀ (ω : Ωp) (x : 𝒳),
      |Vbar ω x - V ω x| ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |U ω i x| := by
    intro ω x
    rw [hVbar_sub ω x, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hnpos))
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hclip_pt (U ω i x)]
    exact max_le (by linarith [abs_nonneg (U ω i x)]) (abs_nonneg _)
  have habs_int : Integrable (fun p : Ωp × 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n, |U p.1 i p.2|)
      (μ.prod Px) := by
    refine Integrable.const_mul ?_ ((n : ℝ)⁻¹)
    exact integrable_finset_sum _ (fun i _ => hUpint i)
  have hsplit_pt : ∀ (ω : Ωp) (x : 𝒳), V ω x * ψ ω x
      = Vbar ω x * ψ ω x - (Vbar ω x - V ω x) * ψ ω x := by
    intro ω x
    ring
  have hV2exp : ∀ (ω : Ωp) (x : 𝒳), V ω x ^ 2
      = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ i' : Fin n,
          (Real.sign (U ω i x) * min |U ω i x| beta)
            * (Real.sign (U ω i' x) * min |U ω i' x| beta) := by
    intro ω x
    show ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta) ^ 2 = _
    rw [mul_pow, pow_two (∑ i : Fin n, Real.sign (U ω i x) * min |U ω i x| beta),
      Finset.sum_mul_sum]
  have hdiag : ∀ (ω : Ωp) (x : 𝒳) (i : Fin n),
      (Real.sign (U ω i x) * min |U ω i x| beta) ^ 2 ≤ U ω i x ^ 2 := by
    intro ω x i
    have h1 : |Real.sign (U ω i x) * min |U ω i x| beta| ≤ |U ω i x| := by
      rw [hterm_abs (U ω i x)]
      exact min_le_left _ _
    have hsq : |Real.sign (U ω i x) * min |U ω i x| beta| ^ 2 ≤ |U ω i x| ^ 2 := by
      simpa [pow_two] using mul_self_le_mul_self (abs_nonneg _) h1
    rwa [sq_abs, sq_abs] at hsq
  have hprocindep := hindepBlk.indep (i := (2 : Fin 3)) (j := (0 : Fin 3)) (by decide)
  have hExpProd : ∀ (i : Fin n) (j : Fin m),
      ∫⁻ p : Ωp × 𝒳, ENNReal.ofReal (Real.exp (|U p.1 i p.2| / b2)) ∂(μ.prod Px)
        ≤ ENNReal.ofReal 2 := by
    intro i j
    have hg : (letI : MeasurableSpace Ωp := MeasurableSpace.comap (fun ω => fun x => U ω i x) (inferInstance : MeasurableSpace (𝒳 → ℝ)); Measurable (fun p : Ωp × 𝒳 => ENNReal.ofReal (Real.exp (|U p.1 i p.2| / b2)))) := by
      letI : MeasurableSpace Ωp :=
        MeasurableSpace.comap (fun ω => fun x => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ))
      exact ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp ((hUslice i).abs.div_const b2))
    have hEq := (statopia_math_node_826022766_b7f29e90 μ Px n m hn hm U X hUmeasP hUslice
      hprocindep (fun i j => hXlaw (i, j)) hUXmeas hUXsq_int i j).1
      (fun p : Ωp × 𝒳 => ENNReal.ofReal (Real.exp (|U p.1 i p.2| / b2))) hg
    rw [hEq]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hUXexpint i j)
      (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal (hUXexpbnd i j)
  have hsub : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun p : Ωp × 𝒳 => U p.1 i p.2 ^ 2) (μ.prod Px) ∧
        ∫ p : Ωp × 𝒳, U p.1 i p.2 ^ 2 ∂(μ.prod Px) = ∫ ω : Ωp, U ω i (X ω i j) ^ 2 ∂μ := by
    intro i j
    exact (statopia_math_node_826022766_b7f29e90 μ Px n m hn hm U X hUmeasP hUslice
      hprocindep (fun i j => hXlaw (i, j)) hUXmeas hUXsq_int i j).2
  have hUiUj_int : ∀ (i i' : Fin n) (j0 : Fin m),
      Integrable (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i' p.2) (μ.prod Px) := by
    intro i i' j0
    have h1 := (hsub i j0).1
    have h2 := (hsub i' j0).1
    have hmeas : Measurable (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i' p.2) :=
      (hUmeasP i).mul (hUmeasP i')
    have hsum : Integrable (fun p : Ωp × 𝒳 => U p.1 i p.2 ^ 2 + U p.1 i' p.2 ^ 2)
        (μ.prod Px) := h1.add h2
    exact hsum.mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|U p.1 i p.2| - |U p.1 i' p.2|), abs_nonneg (U p.1 i p.2),
          abs_nonneg (U p.1 i' p.2), sq_abs (U p.1 i p.2), sq_abs (U p.1 i' p.2)])
  have hoff : ∀ (i i' : Fin n) (j0 : Fin m), i ≠ i' →
      ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px) = 0 := by
    intro i i' j0 hij
    have hinner : ∀ x : 𝒳, ∫ ω : Ωp, U ω i x * U ω i' x ∂μ = 0 := by
      intro x
      have hcomp := hUiindep.comp (fun (k : Fin n) (f : 𝒳 → ℝ) => f x)
        (fun k => measurable_pi_apply x)
      have hind : (fun ω : Ωp => U ω i x) ⟂ᵢ[μ] (fun ω : Ωp => U ω i' x) :=
        hcomp.indepFun hij
      rw [hind.integral_fun_mul_eq_mul_integral (hUint i x).aestronglyMeasurable
        (hUint i' x).aestronglyMeasurable, hUmean i x, hUmean i' x]
      ring
    rw [MeasureTheory.integral_prod (f := fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i' p.2)
      (hUiUj_int i i' j0)]
    rw [MeasureTheory.integral_integral_swap
      (f := fun (ω : Ωp) (x : 𝒳) => U ω i x * U ω i' x) (hUiUj_int i i' j0)]
    simp [hinner]
  have hVbar_sq : ∫ p : Ωp × 𝒳, Vbar p.1 p.2 ^ 2 ∂(μ.prod Px) ≤ b2 ^ 2 / (n : ℝ) := by
    have hJ0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
    have hinner_sum : ∀ i : Fin n,
        ∑ i' : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px)
          = ∫ p : Ωp × 𝒳, U p.1 i p.2 ^ 2 ∂(μ.prod Px) := by
      intro i
      have h1 : ∑ i' : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px)
          = ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i p.2 ∂(μ.prod Px) := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro i' _ hi'
          exact hoff i i' hJ0 (Ne.symm hi')
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [h1]
      simp only [sq]
    have hbig : ∑ i : Fin n, ∑ i' : Fin n,
        ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px) ≤ (n : ℝ) * b2 ^ 2 := by
      calc ∑ i : Fin n, ∑ i' : Fin n,
              ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px)
          = ∑ i : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 ^ 2 ∂(μ.prod Px) :=
            Finset.sum_congr rfl fun i _ => hinner_sum i
        _ ≤ ∑ _i : Fin n, b2 ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [(hsub i hJ0).2]
            exact hUXsq i hJ0
        _ = (n : ℝ) * b2 ^ 2 := by simp
    have hEqI : ∫ p : Ωp × 𝒳, Vbar p.1 p.2 ^ 2 ∂(μ.prod Px)
        = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ i' : Fin n,
            ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px) := by
      rw [show (fun p : Ωp × 𝒳 => Vbar p.1 p.2 ^ 2)
          = fun p : Ωp × 𝒳 => (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ i' : Fin n,
              U p.1 i p.2 * U p.1 i' p.2 from funext fun p => hVbar2exp p.1 p.2]
      rw [integral_const_mul]
      congr 1
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
        (fun i' _ => hUiUj_int i i' hJ0))]
      exact Finset.sum_congr rfl fun i _ =>
        integral_finset_sum _ (fun i' _ => hUiUj_int i i' hJ0)
    have hn2 : (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * b2 ^ 2) = b2 ^ 2 / (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      field_simp
    calc ∫ p : Ωp × 𝒳, Vbar p.1 p.2 ^ 2 ∂(μ.prod Px)
        = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ i' : Fin n,
            ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px) := hEqI
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * b2 ^ 2) :=
          mul_le_mul_of_nonneg_left hbig (sq_nonneg _)
      _ = b2 ^ 2 / (n : ℝ) := hn2
  have hVbar2_int : Integrable (fun p : Ωp × 𝒳 => Vbar p.1 p.2 ^ 2) (μ.prod Px) := by
    have hJ0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
    rw [show (fun p : Ωp × 𝒳 => Vbar p.1 p.2 ^ 2)
        = fun p : Ωp × 𝒳 => (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ i' : Fin n,
            U p.1 i p.2 * U p.1 i' p.2 from funext fun p => hVbar2exp p.1 p.2]
    refine Integrable.const_mul ?_ _
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _
      (fun i' _ => hUiUj_int i i' hJ0))
  have hVbar_bd : ∀ p : Ωp × 𝒳,
      |Vbar p.1 p.2| ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |U p.1 i p.2| := by
    intro p
    show |(n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |U p.1 i p.2|
    rw [abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (le_of_lt (inv_pos.mpr hnpos))
  have hb : ∫ ω : Ωp, ∫ x : 𝒳, V ω x ^ 2 ∂Px ∂μ ≤ b2 ^ 2 := by
    have hJ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
    have hV2prod : Integrable (fun p : Ωp × 𝒳 => V p.1 p.2 ^ 2) (μ.prod Px) := by
      refine Integrable.of_bound hVsqmeas.aestronglyMeasurable (beta ^ 2) ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (V p.1 p.2))]
      exact hVsq p.1 p.2
    have hSint : Integrable (fun p : Ωp × 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2 ^ 2)
        (μ.prod Px) := by
      refine Integrable.const_mul ?_ ((n : ℝ)⁻¹)
      exact integrable_finset_sum _ (fun i _ => (hsub i hJ).1)
    have hmono : ∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px)
        ≤ ∫ p : Ωp × 𝒳, (n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2 ^ 2 ∂(μ.prod Px) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => sq_nonneg _) hSint
        (Filter.Eventually.of_forall fun p => hV2le p.1 p.2)
    have hsum : ∫ p : Ωp × 𝒳, (n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2 ^ 2 ∂(μ.prod Px)
        = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 ^ 2 ∂(μ.prod Px) := by
      rw [integral_const_mul]
      congr 1
      exact integral_finset_sum _ (fun i _ => (hsub i hJ).1)
    have hS_le : ∫ p : Ωp × 𝒳, (n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2 ^ 2 ∂(μ.prod Px)
        ≤ b2 ^ 2 := by
      rw [hsum]
      have hbnd : ∑ i : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 ^ 2 ∂(μ.prod Px)
          ≤ ∑ _i : Fin n, b2 ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [(hsub i hJ).2]
        exact hUXsq i hJ
      have htot : ∑ _i : Fin n, (b2 ^ 2 : ℝ) = (n : ℝ) * b2 ^ 2 := by simp
      have h2 : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 ^ 2 ∂(μ.prod Px)
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b2 ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hnpos))
        rw [← htot]
        exact hbnd
      have h3 : (n : ℝ)⁻¹ * ((n : ℝ) * b2 ^ 2) = b2 ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnpos), one_mul]
      linarith [h2, h3]
    have hEqV : ∫ ω : Ωp, ∫ x : 𝒳, V ω x ^ 2 ∂Px ∂μ
        = ∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px) :=
      (MeasureTheory.integral_prod (f := fun p : Ωp × 𝒳 => V p.1 p.2 ^ 2) hV2prod).symm
    rw [hEqV]
    linarith [hmono, hS_le]
  have hexp_bound : 0 < b2 → ∀ u : ℝ, max (|u| - beta) 0
      ≤ 2 * b2 * Real.exp (-beta / b2) * (Real.exp (|u| / b2) - 1) := by
    intro hb2pos u
    have hb2le : Real.exp (-beta / b2) ≤ 1 := by
      have hx : -beta / b2 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hb2pos)
        linarith
      simpa using Real.exp_le_exp.mpr hx
    have hexp1 : (1 : ℝ) ≤ Real.exp (|u| / b2) := Real.one_le_exp (by positivity)
    have hb2e : (0 : ℝ) < Real.exp (-beta / b2) := Real.exp_pos _
    rcases le_or_gt |u| beta with hle | hgt
    · rw [max_eq_right (by linarith)]
      have hx : (0 : ℝ) ≤ Real.exp (|u| / b2) - 1 := by linarith
      have h2 : (0 : ℝ) ≤ 2 * b2 * Real.exp (-beta / b2) := by
        have := Real.exp_pos (-beta / b2)
        nlinarith
      exact mul_nonneg h2 hx
    · rw [max_eq_left (by linarith)]
      have harg1 : -beta / b2 + |u| / b2 = (|u| - beta) / b2 := by
        field_simp
        ring
      have hexpmul : Real.exp (-beta / b2) * Real.exp (|u| / b2)
          = Real.exp ((|u| - beta) / b2) := by
        rw [← Real.exp_add, harg1]
      have hkey : (|u| - beta) / b2 ≤ Real.exp ((|u| - beta) / b2) - 1 := by
        have h := Real.add_one_le_exp ((|u| - beta) / b2)
        linarith
      have hZ : (0 : ℝ) ≤ Real.exp ((|u| - beta) / b2) - Real.exp (-beta / b2) := by
        have h1 : -beta / b2 ≤ (|u| - beta) / b2 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hb2pos)
          linarith
        linarith [Real.exp_le_exp.mpr h1]
      have hstep : (|u| - beta) / b2
          ≤ Real.exp ((|u| - beta) / b2) - Real.exp (-beta / b2) := by
        linarith
      have hbs : b2 * ((|u| - beta) / b2) = |u| - beta := by
        field_simp
      have hgoal : 2 * b2 * Real.exp (-beta / b2) * (Real.exp (|u| / b2) - 1)
          = 2 * b2 * (Real.exp ((|u| - beta) / b2) - Real.exp (-beta / b2)) := by
        have hkey2 : Real.exp (-beta / b2) * (Real.exp (|u| / b2) - 1)
            = Real.exp ((|u| - beta) / b2) - Real.exp (-beta / b2) := by
          rw [mul_sub, mul_one, hexpmul]
        rw [← hkey2]
        ring
      rw [hgoal]
      have hs := mul_le_mul_of_nonneg_left hstep (le_of_lt hb2pos)
      rw [hbs] at hs
      nlinarith [hs, hZ, hb2pos]
  have hc : |∫ ω : Ωp, ∫ x : 𝒳, V ω x * ψ ω x ∂Px ∂μ|
      ≤ (1 / 32) * (∫ ω : Ωp, ∫ x : 𝒳, ψ ω x ^ 2 ∂Px ∂μ) + 8 * b2 ^ 2 / (n : ℝ)
        + 4 * b1 * b2 * Real.exp (-beta / b2) := by
    have hψ2meas : Measurable (fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2) := by
      simpa [pow_two] using hψmeas.mul hψmeas
    have hψ2prod : Integrable (fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2) (μ.prod Px) := by
      refine Integrable.of_bound hψ2meas.aestronglyMeasurable ((2 * b1) ^ 2) ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ψ p.1 p.2))]
      nlinarith [hψb p.1 p.2, abs_nonneg (ψ p.1 p.2), sq_abs (ψ p.1 p.2)]
    have hV2prod : Integrable (fun p : Ωp × 𝒳 => V p.1 p.2 ^ 2) (μ.prod Px) := by
      refine Integrable.of_bound hVsqmeas.aestronglyMeasurable (beta ^ 2) ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (V p.1 p.2))]
      exact hVsq p.1 p.2
    have hGprod : Integrable (fun p : Ωp × 𝒳 => V p.1 p.2 * ψ p.1 p.2) (μ.prod Px) := by
      refine Integrable.of_bound hGmeas.aestronglyMeasurable (2 * b1 * beta) ?_
      refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul]
      calc |V p.1 p.2| * |ψ p.1 p.2| ≤ beta * (2 * b1) :=
            mul_le_mul (hVb p.1 p.2) (hψb p.1 p.2) (abs_nonneg _) hbeta
        _ = 2 * b1 * beta := by ring
    have hEqG : ∫ p : Ωp × 𝒳, V p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px)
        = ∫ ω : Ωp, ∫ x : 𝒳, V ω x * ψ ω x ∂Px ∂μ :=
      MeasureTheory.integral_prod (f := fun p : Ωp × 𝒳 => V p.1 p.2 * ψ p.1 p.2) hGprod
    have hEqV : ∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px)
        = ∫ ω : Ωp, ∫ x : 𝒳, V ω x ^ 2 ∂Px ∂μ :=
      MeasureTheory.integral_prod (f := fun p : Ωp × 𝒳 => V p.1 p.2 ^ 2) hV2prod
    have hEqψ : ∫ p : Ωp × 𝒳, ψ p.1 p.2 ^ 2 ∂(μ.prod Px)
        = ∫ ω : Ωp, ∫ x : 𝒳, ψ ω x ^ 2 ∂Px ∂μ :=
      MeasureTheory.integral_prod (f := fun p : Ωp × 𝒳 => ψ p.1 p.2 ^ 2) hψ2prod
    have hYoung : ∫ p : Ωp × 𝒳, |V p.1 p.2 * ψ p.1 p.2| ∂(μ.prod Px)
        ≤ ∫ p : Ωp × 𝒳, (8 * V p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2) ∂(μ.prod Px) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _)
        ((hV2prod.const_mul 8).add (hψ2prod.const_mul (1 / 32)))
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [abs_mul]
      nlinarith [sq_nonneg (16 * |V p.1 p.2| - |ψ p.1 p.2|), sq_abs (V p.1 p.2),
        sq_abs (ψ p.1 p.2)]
    have hsplit : ∫ p : Ωp × 𝒳, (8 * V p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2) ∂(μ.prod Px)
        = 8 * (∫ p : Ωp × 𝒳, V p.1 p.2 ^ 2 ∂(μ.prod Px))
          + (1 / 32) * (∫ p : Ωp × 𝒳, ψ p.1 p.2 ^ 2 ∂(μ.prod Px)) := by
      rw [integral_add (hV2prod.const_mul 8) (hψ2prod.const_mul (1 / 32)),
        integral_const_mul, integral_const_mul]
    have h1 : |∫ p : Ωp × 𝒳, V p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px)|
        ≤ ∫ p : Ωp × 𝒳, |V p.1 p.2 * ψ p.1 p.2| ∂(μ.prod Px) := by
      simpa using MeasureTheory.abs_integral_le_integral_abs
        (f := fun p : Ωp × 𝒳 => V p.1 p.2 * ψ p.1 p.2)
    have hb1pos : (0 : ℝ) < b1 := hsup.1
    have hclipV_int : Integrable (fun p : Ωp × 𝒳 => |Vbar p.1 p.2 - V p.1 p.2|) (μ.prod Px) := by
      refine habs_int.mono' (hVbar_meas.sub hVmeas).abs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact hclip_bd p.1 p.2
    have hVbarψ_int : Integrable (fun p : Ωp × 𝒳 => Vbar p.1 p.2 * ψ p.1 p.2) (μ.prod Px) := by
      refine (habs_int.const_mul (2 * b1)).mono' (hVbar_meas.mul hψmeas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |Vbar p.1 p.2| * |ψ p.1 p.2|
          ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, |U p.1 i p.2|) * (2 * b1) :=
            mul_le_mul (hVbar_bd p) (hψb p.1 p.2) (abs_nonneg _) (by positivity)
        _ = 2 * b1 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |U p.1 i p.2|) := by ring
    have hresψ_int : Integrable (fun p : Ωp × 𝒳 => (Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2)
        (μ.prod Px) := by
      refine (habs_int.const_mul (2 * b1)).mono'
        ((hVbar_meas.sub hVmeas).mul hψmeas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |Vbar p.1 p.2 - V p.1 p.2| * |ψ p.1 p.2|
          ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, |U p.1 i p.2|) * (2 * b1) :=
            mul_le_mul (hclip_bd p.1 p.2) (hψb p.1 p.2) (abs_nonneg _) (by positivity)
        _ = 2 * b1 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |U p.1 i p.2|) := by ring
    have hclip_int : ∫ p : Ωp × 𝒳, |Vbar p.1 p.2 - V p.1 p.2| ∂(μ.prod Px)
        ≤ 2 * b2 * Real.exp (-beta / b2) := by
      have hExpInt : ∀ (i : Fin n) (j : Fin m),
          Integrable (fun p : Ωp × 𝒳 => Real.exp (|U p.1 i p.2| / b2)) (μ.prod Px) := by
        intro i j
        have hmeas : Measurable (fun p : Ωp × 𝒳 => Real.exp (|U p.1 i p.2| / b2)) :=
          Real.measurable_exp.comp ((hUmeasP i).abs.div_const b2)
        refine ⟨hmeas.aestronglyMeasurable, ?_⟩
        rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
          (Filter.Eventually.of_forall fun p => (Real.exp_pos _).le)]
        exact lt_of_le_of_lt (hExpProd i j) ENNReal.ofReal_lt_top
      have hExpReal : ∀ (i : Fin n) (j : Fin m),
          ∫ p : Ωp × 𝒳, Real.exp (|U p.1 i p.2| / b2) ∂(μ.prod Px) ≤ 2 := by
        intro i j
        have h := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hExpInt i j)
          (Filter.Eventually.of_forall fun p => (Real.exp_pos _).le)
        have h2 : ENNReal.ofReal (∫ p : Ωp × 𝒳, Real.exp (|U p.1 i p.2| / b2) ∂(μ.prod Px))
            ≤ ENNReal.ofReal 2 := by
          rw [h]; exact hExpProd i j
        have hnn : (0 : ℝ) ≤ ∫ p : Ωp × 𝒳, Real.exp (|U p.1 i p.2| / b2) ∂(μ.prod Px) :=
          integral_nonneg fun p => (Real.exp_pos _).le
        have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
        rwa [ENNReal.toReal_ofReal hnn,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at h3
      have hExpSub : ∀ (i : Fin n) (j : Fin m),
          Integrable (fun p : Ωp × 𝒳 => Real.exp (|U p.1 i p.2| / b2) - 1) (μ.prod Px) := by
        intro i j
        exact (hExpInt i j).sub (integrable_const (1 : ℝ))
      have hJ0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
      rcases eq_or_lt_of_le hb2nn with h2 | h2
      · rw [← h2]
        simp only [mul_zero, zero_mul]
        have hmax_int : ∀ i : Fin n,
            Integrable (fun p : Ωp × 𝒳 => max (|U p.1 i p.2| - beta) 0) (μ.prod Px) := by
          intro i
          have hmeas : Measurable (fun p : Ωp × 𝒳 => max (|U p.1 i p.2| - beta) 0) :=
            (((hUmeasP i).abs.sub measurable_const).max measurable_const)
          refine (hUpint i).mono' hmeas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [abs_nonneg (U p.1 i p.2)]) (abs_nonneg _)
        have hUXsq0 : ∀ i : Fin n, ∫ ω : Ωp, U ω i (X ω i hJ0) ^ 2 ∂μ = 0 := by
          intro i
          refine MeasureTheory.integral_eq_zero_of_ae ?_
          filter_upwards [hzero2 h2.symm i hJ0] with ω hω
          rw [hω]
          simp
        have hsq0 : ∀ i : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 ^ 2 ∂(μ.prod Px) = 0 := by
          intro i
          rw [(hsub i hJ0).2]
          exact hUXsq0 i
        have hmeasU2 : ∀ i : Fin n,
            Measurable (fun p : Ωp × 𝒳 => ENNReal.ofReal (U p.1 i p.2 ^ 2)) := by
          intro i
          refine ENNReal.measurable_ofReal.comp ?_
          simpa [pow_two] using (hUmeasP i).mul (hUmeasP i)
        have haeU : ∀ i : Fin n, (fun p : Ωp × 𝒳 => U p.1 i p.2) =ᵐ[μ.prod Px] 0 := by
          intro i
          have hlin : ∫⁻ p : Ωp × 𝒳, ENNReal.ofReal (U p.1 i p.2 ^ 2) ∂(μ.prod Px) = 0 := by
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hsub i hJ0).1
              (Filter.Eventually.of_forall fun p => sq_nonneg _)]
            rw [hsq0 i]
            simp
          have hae2 := (MeasureTheory.lintegral_eq_zero_iff (hmeasU2 i)).mp hlin
          filter_upwards [hae2] with p hp
          have hzero : U p.1 i p.2 ^ 2 = 0 := by
            have h := congrArg ENNReal.toReal hp
            simpa [ENNReal.toReal_ofReal (sq_nonneg (U p.1 i p.2))] using h
          exact mul_self_eq_zero.mp (by rwa [pow_two] at hzero)
        have hint0 : ∀ i : Fin n,
            ∫ p : Ωp × 𝒳, max (|U p.1 i p.2| - beta) 0 ∂(μ.prod Px) = 0 := by
          intro i
          refine MeasureTheory.integral_eq_zero_of_ae ?_
          filter_upwards [haeU i] with p hp
          have hU0 : U p.1 i p.2 = 0 := hp
          rw [hU0, abs_zero]
          exact max_eq_right (by linarith)
        have hsum0 : ∫ p : Ωp × 𝒳, (n : ℝ)⁻¹ * ∑ i : Fin n, max (|U p.1 i p.2| - beta) 0
            ∂(μ.prod Px) = 0 := by
          rw [integral_const_mul, integral_finset_sum _ (fun i _ => hmax_int i)]
          simp [hint0]
        have hdom : Integrable (fun p : Ωp × 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n,
            max (|U p.1 i p.2| - beta) 0) (μ.prod Px) :=
          (integrable_finset_sum _ (fun i _ => hmax_int i)).const_mul _
        have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _)
          hdom (Filter.Eventually.of_forall fun p => hclip_sum p.1 p.2)
        rw [hsum0] at hmono
        exact hmono
      · have hb2pos : 0 < b2 := h2
        have hpt : ∀ p : Ωp × 𝒳, |Vbar p.1 p.2 - V p.1 p.2|
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                (2 * b2 * Real.exp (-beta / b2)) * (Real.exp (|U p.1 i p.2| / b2) - 1) := by
          intro p
          refine le_trans (hclip_sum p.1 p.2) ?_
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hnpos))
          exact Finset.sum_le_sum fun i _ => hexp_bound hb2pos (U p.1 i p.2)
        have hval : ∀ (i : Fin n), ∫ p : Ωp × 𝒳,
            (2 * b2 * Real.exp (-beta / b2)) * (Real.exp (|U p.1 i p.2| / b2) - 1)
            ∂(μ.prod Px) ≤ 2 * b2 * Real.exp (-beta / b2) := by
          intro i
          rw [integral_const_mul]
          have h1 : ∫ p : Ωp × 𝒳, (Real.exp (|U p.1 i p.2| / b2) - 1) ∂(μ.prod Px) ≤ 1 := by
            have hEq : ∫ p : Ωp × 𝒳, (Real.exp (|U p.1 i p.2| / b2) - 1) ∂(μ.prod Px)
                = (∫ p : Ωp × 𝒳, Real.exp (|U p.1 i p.2| / b2) ∂(μ.prod Px)) - 1 := by
              rw [integral_sub (hExpInt i hJ0) (integrable_const (1 : ℝ))]
              congr 1
              simp
            rw [hEq]
            linarith [hExpReal i hJ0]
          have hnn2 : (0 : ℝ) ≤ 2 * b2 * Real.exp (-beta / b2) := by
            have := Real.exp_pos (-beta / b2)
            nlinarith
          nlinarith [h1, hnn2]
        have hdom : Integrable (fun p : Ωp × 𝒳 => (n : ℝ)⁻¹ * ∑ i : Fin n,
            (2 * b2 * Real.exp (-beta / b2)) * (Real.exp (|U p.1 i p.2| / b2) - 1))
            (μ.prod Px) := by
          refine Integrable.const_mul ?_ _
          exact integrable_finset_sum _ (fun i _ => (hExpSub i hJ0).const_mul _)
        have hmono : ∫ p : Ωp × 𝒳, |Vbar p.1 p.2 - V p.1 p.2| ∂(μ.prod Px)
            ≤ ∫ p : Ωp × 𝒳, (n : ℝ)⁻¹ * ∑ i : Fin n,
                (2 * b2 * Real.exp (-beta / b2)) * (Real.exp (|U p.1 i p.2| / b2) - 1)
                ∂(μ.prod Px) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _)
            hdom (Filter.Eventually.of_forall hpt)
        have hfin : ∫ p : Ωp × 𝒳, (n : ℝ)⁻¹ * ∑ i : Fin n,
            (2 * b2 * Real.exp (-beta / b2)) * (Real.exp (|U p.1 i p.2| / b2) - 1)
            ∂(μ.prod Px) ≤ 2 * b2 * Real.exp (-beta / b2) := by
          rw [integral_const_mul]
          rw [integral_finset_sum _ (fun i _ => (hExpSub i hJ0).const_mul _)]
          have hbnd : ∑ i : Fin n, ∫ p : Ωp × 𝒳,
              (2 * b2 * Real.exp (-beta / b2)) * (Real.exp (|U p.1 i p.2| / b2) - 1) ∂(μ.prod Px)
              ≤ ∑ _i : Fin n, (2 * b2 * Real.exp (-beta / b2)) :=
            Finset.sum_le_sum fun i _ => hval i
          have htot : ∑ _i : Fin n, (2 * b2 * Real.exp (-beta / b2))
              = (n : ℝ) * (2 * b2 * Real.exp (-beta / b2)) := by simp
          have hmul : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ p : Ωp × 𝒳,
              (2 * b2 * Real.exp (-beta / b2)) * (Real.exp (|U p.1 i p.2| / b2) - 1) ∂(μ.prod Px)
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * b2 * Real.exp (-beta / b2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hnpos))
            rw [← htot]
            exact hbnd
          have hcalc : (n : ℝ)⁻¹ * ((n : ℝ) * (2 * b2 * Real.exp (-beta / b2)))
              = 2 * b2 * Real.exp (-beta / b2) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnpos), one_mul]
          linarith [hmul, hcalc]
        linarith [hmono, hfin]
    have hId : ∫ p : Ωp × 𝒳, V p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px)
        = (∫ p : Ωp × 𝒳, Vbar p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px))
          - ∫ p : Ωp × 𝒳, (Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2 ∂(μ.prod Px) := by
      rw [← integral_sub hVbarψ_int hresψ_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => hsplit_pt p.1 p.2)
    have hY : |∫ p : Ωp × 𝒳, Vbar p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px)|
        ≤ 8 * (∫ p : Ωp × 𝒳, Vbar p.1 p.2 ^ 2 ∂(μ.prod Px))
          + (1 / 32) * (∫ p : Ωp × 𝒳, ψ p.1 p.2 ^ 2 ∂(μ.prod Px)) := by
      have h1' : |∫ p : Ωp × 𝒳, Vbar p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px)|
          ≤ ∫ p : Ωp × 𝒳, |Vbar p.1 p.2 * ψ p.1 p.2| ∂(μ.prod Px) := by
        simpa using MeasureTheory.abs_integral_le_integral_abs
          (f := fun p : Ωp × 𝒳 => Vbar p.1 p.2 * ψ p.1 p.2)
      have h2' : ∫ p : Ωp × 𝒳, |Vbar p.1 p.2 * ψ p.1 p.2| ∂(μ.prod Px)
          ≤ ∫ p : Ωp × 𝒳, (8 * Vbar p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2) ∂(μ.prod Px) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _)
          ((hVbar2_int.const_mul 8).add (hψ2prod.const_mul (1 / 32)))
          (Filter.Eventually.of_forall fun p => hyoung_bar p.1 p.2)
      have h3' : ∫ p : Ωp × 𝒳, (8 * Vbar p.1 p.2 ^ 2 + (1 / 32) * ψ p.1 p.2 ^ 2) ∂(μ.prod Px)
          = 8 * (∫ p : Ωp × 𝒳, Vbar p.1 p.2 ^ 2 ∂(μ.prod Px))
            + (1 / 32) * (∫ p : Ωp × 𝒳, ψ p.1 p.2 ^ 2 ∂(μ.prod Px)) := by
        rw [integral_add (hVbar2_int.const_mul 8) (hψ2prod.const_mul (1 / 32)),
          integral_const_mul, integral_const_mul]
      linarith [h1', h2', h3']
    have hR : |∫ p : Ωp × 𝒳, (Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2 ∂(μ.prod Px)|
        ≤ 4 * b1 * b2 * Real.exp (-beta / b2) := by
      have h1' : |∫ p : Ωp × 𝒳, (Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2 ∂(μ.prod Px)|
          ≤ ∫ p : Ωp × 𝒳, |(Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2| ∂(μ.prod Px) := by
        simpa using MeasureTheory.abs_integral_le_integral_abs
          (f := fun p : Ωp × 𝒳 => (Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2)
      have h2' : ∫ p : Ωp × 𝒳, |(Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2| ∂(μ.prod Px)
          ≤ ∫ p : Ωp × 𝒳, (2 * b1) * |Vbar p.1 p.2 - V p.1 p.2| ∂(μ.prod Px) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => abs_nonneg _)
          (hclipV_int.const_mul (2 * b1)) (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [abs_mul]
        nlinarith [hψb p.1 p.2, abs_nonneg (Vbar p.1 p.2 - V p.1 p.2),
          abs_nonneg (ψ p.1 p.2)]
      have h3' : ∫ p : Ωp × 𝒳, (2 * b1) * |Vbar p.1 p.2 - V p.1 p.2| ∂(μ.prod Px)
          = (2 * b1) * ∫ p : Ωp × 𝒳, |Vbar p.1 p.2 - V p.1 p.2| ∂(μ.prod Px) :=
        integral_const_mul (2 * b1) (fun p : Ωp × 𝒳 => |Vbar p.1 p.2 - V p.1 p.2|)
      have h4' : (2 * b1) * (2 * b2 * Real.exp (-beta / b2))
          = 4 * b1 * b2 * Real.exp (-beta / b2) := by ring
      have h5' : (2 * b1) * ∫ p : Ωp × 𝒳, |Vbar p.1 p.2 - V p.1 p.2| ∂(μ.prod Px)
          ≤ (2 * b1) * (2 * b2 * Real.exp (-beta / b2)) := by
        refine mul_le_mul_of_nonneg_left hclip_int ?_
        linarith [hb1pos]
      linarith [h1', h2', h3', h4', h5']
    have hmain : |∫ p : Ωp × 𝒳, V p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px)|
        ≤ (1 / 32) * (∫ p : Ωp × 𝒳, ψ p.1 p.2 ^ 2 ∂(μ.prod Px)) + 8 * b2 ^ 2 / (n : ℝ)
          + 4 * b1 * b2 * Real.exp (-beta / b2) := by
      rw [hId]
      have h8 : 8 * (∫ p : Ωp × 𝒳, Vbar p.1 p.2 ^ 2 ∂(μ.prod Px))
          ≤ 8 * (b2 ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hVbar_sq (by norm_num)
      have h9 : 8 * (b2 ^ 2 / (n : ℝ)) = 8 * b2 ^ 2 / (n : ℝ) := by ring
      have htri : |(∫ p : Ωp × 𝒳, Vbar p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px))
            - ∫ p : Ωp × 𝒳, (Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2 ∂(μ.prod Px)|
          ≤ |∫ p : Ωp × 𝒳, Vbar p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px)|
            + |∫ p : Ωp × 𝒳, (Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2 ∂(μ.prod Px)| := by
        have h := abs_add_le (∫ p : Ωp × 𝒳, Vbar p.1 p.2 * ψ p.1 p.2 ∂(μ.prod Px))
          (-(∫ p : Ωp × 𝒳, (Vbar p.1 p.2 - V p.1 p.2) * ψ p.1 p.2 ∂(μ.prod Px)))
        simpa [sub_eq_add_neg] using h
      linarith [htri, hY, hR, h8, h9]
    rw [← hEqG, ← hEqψ]
    exact hmain
  exact ⟨⟨hintC, hbound⟩, hb, hc⟩
  /- @proof-region region.target-node.session.e5ef6b922e282c54 end -/

end

end Statlib.Imported

