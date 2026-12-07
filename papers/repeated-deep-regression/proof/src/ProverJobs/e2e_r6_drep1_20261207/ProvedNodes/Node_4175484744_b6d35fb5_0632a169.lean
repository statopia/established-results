import Statlib.HypothesisTesting.Nonparametric.MannWhitney
import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Loss
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3049548689_1856158b_b4fb4c1f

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
theorem statopia_math_node_4175484744_b6d35fb5 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ) (b1 : ℝ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε : Ωp → Fin n → Fin m → ℝ) (Y : Ωp → Fin n → Fin m → ℝ)
    (fhat : Ωp → 𝒳 → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0)
    (hsup : SupNormBoundAssumption 𝓕 f0 b1)
    (hf0 : Measurable f0)
    (hmeas : IsMeasurableClass 𝓕)
    (herm : IsEmpiricalRiskMinimizer Y X 𝓕 fhat)
    (hint : Integrable (fun ω => ∫ x, (fhat ω x - f0 x) ^ 2 ∂Px) μ)
    (hjoint : Measurable (fun p : Ωp × 𝒳 => fhat p.1 p.2)),
    (∫ ω, ((n : ℝ) * (m : ℝ))⁻¹ *
        (∑ i : Fin n, ∑ j : Fin m, (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2) ∂μ)
      ≤ classApproximationError Px 𝓕 f0
        + 2 * |((n : ℝ) * (m : ℝ))⁻¹ *
            (∫ ω, (∑ i : Fin n, ∑ j : Fin m,
              U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j))) ∂μ)|
        + 2 * |((n : ℝ) * (m : ℝ))⁻¹ *
            (∫ ω, (∑ i : Fin n, ∑ j : Fin m,
              ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j))) ∂μ)| := by
  /- @proof-region region.target-node.session.6459abdde9ed4299 begin -/
  intro 𝒳 _ _ Px _ 𝓕 f0 b1 n m hn hm Ωp _ μ _ b2 b3 X U ε Y fhat hmodel hsup hf0 hclass hmin hint hjoint
  set c : ℝ := ((n : ℝ) * (m : ℝ))⁻¹ with hc
  set TU : ℝ := c * (∫ ω, ∑ i : Fin n, ∑ j : Fin m,
      U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ) with hTU
  set TE : ℝ := c * (∫ ω, ∑ i : Fin n, ∑ j : Fin m,
      ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ) with hTE
  have hmain : ∀ f ∈ 𝓕,
      (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ)
        ≤ (∫ x, (f x - f0 x) ^ 2 ∂Px) + 2 * |TU| + 2 * |TE| := by
    intro f hf
    have hsq : ∀ a b : ℝ, squaredLoss a b = (a - b) ^ 2 := by
      intro a b
      unfold squaredLoss
      ring
    have hpt : ∀ ω, c * ∑ i : Fin n, ∑ j : Fin m,
        (Y ω i j - fhat ω (X ω i j)) ^ 2
        ≤ c * ∑ i : Fin n, ∑ j : Fin m, (Y ω i j - f (X ω i j)) ^ 2 := by
      intro ω
      have h := (hmin ω).2 f hf
      simp only [repeatedMeasuresEmpiricalRisk, hsq] at h
      simpa only [hc] using h
    have hY1 : ∀ ω, ∑ i : Fin n, ∑ j : Fin m, (Y ω i j - fhat ω (X ω i j)) ^ 2
        = ∑ i : Fin n, ∑ j : Fin m, ((fhat ω (X ω i j) - f0 (X ω i j)) ^ 2
            - 2 * ((fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j))
            + (U ω i (X ω i j) + ε ω i j) ^ 2) := by
      intro ω
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hmodel.1 ω i j]
      ring
    have hY2 : ∀ ω, ∑ i : Fin n, ∑ j : Fin m, (Y ω i j - f (X ω i j)) ^ 2
        = ∑ i : Fin n, ∑ j : Fin m, ((f (X ω i j) - f0 (X ω i j)) ^ 2
            - 2 * ((f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j))
            + (U ω i (X ω i j) + ε ω i j) ^ 2) := by
      intro ω
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hmodel.1 ω i j]
      ring
    have hexp1 : ∀ ω, c * ∑ i : Fin n, ∑ j : Fin m, (Y ω i j - fhat ω (X ω i j)) ^ 2
        = c * ∑ i : Fin n, ∑ j : Fin m, (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2
          - 2 * (c * ∑ i : Fin n, ∑ j : Fin m,
              (fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j))
          + c * ∑ i : Fin n, ∑ j : Fin m, (U ω i (X ω i j) + ε ω i j) ^ 2 := by
      intro ω
      rw [hY1 ω]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hexp2 : ∀ ω, c * ∑ i : Fin n, ∑ j : Fin m, (Y ω i j - f (X ω i j)) ^ 2
        = c * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2
          - 2 * (c * ∑ i : Fin n, ∑ j : Fin m,
              (f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j))
          + c * ∑ i : Fin n, ∑ j : Fin m, (U ω i (X ω i j) + ε ω i j) ^ 2 := by
      intro ω
      rw [hY2 ω]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hfm : Measurable f := hclass f hf
    have hgm : Measurable (fun x : 𝒳 => (f x - f0 x) ^ 2) := by
      have h := (hfm.sub hf0).mul (hfm.sub hf0)
      simpa only [Pi.mul_apply, pow_two] using h
    have hfb : ∀ x : 𝒳, |f x| ≤ b1 := fun x => hsup.2.2 f hf x
    have hf0b : ∀ x : 𝒳, |f0 x| ≤ b1 := hsup.2.1
    have hgbound : ∀ x : 𝒳, |(f x - f0 x) ^ 2| ≤ (2 * b1) ^ 2 := by
      intro x
      have h2 : |f x - f0 x| ≤ |f x| + |f0 x| := abs_sub _ _
      have h3 : |f x| + |f0 x| ≤ b1 + b1 := by linarith [hfb x, hf0b x]
      have h1 : |f x - f0 x| ≤ 2 * b1 := by linarith
      have hb : (0:ℝ) ≤ 2 * b1 := by linarith [hsup.1]
      have h5 : (f x - f0 x) ^ 2 ≤ (2 * b1) ^ 2 := by
        have h6 : |f x - f0 x| ^ 2 ≤ (2 * b1) ^ 2 := by
          calc |f x - f0 x| ^ 2 = |f x - f0 x| * |f x - f0 x| := by ring
            _ ≤ (2 * b1) * (2 * b1) := mul_le_mul h1 h1 (abs_nonneg _) hb
            _ = (2 * b1) ^ 2 := by ring
        rwa [sq_abs] at h6
      rwa [abs_of_nonneg (sq_nonneg _)]
    obtain ⟨hYeq, hYmeas, hXmeas, hUint, hUzero, hUindep, hUlaw, hUcont, hUjoint, hUslice,
      hUprod, hUcross, hXindep, hXlaw, hb2nn, hUXmeas, hUexpint, hUexp2, hUzero2,
      hεindep, hεmeas, hεint, hεzero, hb3nn, hεexpint, hεexp2, hεzero2, hindep3⟩ := hmodel
    have hg_int : ∀ i j, Integrable (fun ω => (f (X ω i j) - f0 (X ω i j)) ^ 2) μ := by
      intro i j
      refine Integrable.of_bound ((hgm.comp (hXmeas i j)).aestronglyMeasurable) ((2 * b1) ^ 2) ?_
      exact Filter.Eventually.of_forall (fun ω => hgbound (X ω i j))
    have hg_val : ∀ i j, (∫ ω, (f (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ)
        = ∫ x, (f x - f0 x) ^ 2 ∂Px := by
      intro i j
      have hmap := integral_map (μ := μ) (φ := fun ω => X ω i j)
        (f := fun x : 𝒳 => (f x - f0 x) ^ 2) (hXmeas i j).aemeasurable hgm.aestronglyMeasurable
      rw [hXlaw (i, j)] at hmap
      exact hmap.symm
    have hinner_int : ∀ i, Integrable (fun ω => ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2) μ := by
      intro i
      exact integrable_finset_sum (s := Finset.univ) (fun j _ => hg_int i j)
    have hsum_int : (∫ ω, ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ)
        = ∑ i : Fin n, ∑ j : Fin m, ∫ x, (f x - f0 x) ^ 2 ∂Px := by
      rw [integral_finset_sum (s := Finset.univ) (fun i _ => hinner_int i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_finset_sum (s := Finset.univ) (fun j _ => hg_int i j)]
      exact Finset.sum_congr rfl (fun j _ => hg_val i j)
    have hconst : (∑ i : Fin n, ∑ j : Fin m, (∫ x, (f x - f0 x) ^ 2 ∂Px))
        = ((n : ℝ) * (m : ℝ)) * (∫ x, (f x - f0 x) ^ 2 ∂Px) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hnm : ((n : ℝ) * (m : ℝ)) ≠ 0 := by
      have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
      have hn0 : (0:ℝ) < (n:ℝ) := by linarith
      have hm0 : (0:ℝ) < (m:ℝ) := by linarith
      exact ne_of_gt (mul_pos hn0 hm0)
    have hP2 : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ)
        = ∫ x, (f x - f0 x) ^ 2 ∂Px := by
      rw [integral_const_mul, hsum_int, hconst, hc, ← mul_assoc, inv_mul_cancel₀ hnm, one_mul]
    have hε_sq : ∀ i j, Integrable (fun ω => (ε ω i j) ^ 2) μ := by
      intro i j
      rcases lt_or_eq_of_le hb3nn with hb3pos | hb3zero
      · have hExp : ∫⁻ ω, ENNReal.ofReal (Real.exp (|ε ω i j| / b3)) ∂μ ≤ ENNReal.ofReal 2 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hεexpint i j)
            (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
          exact ENNReal.ofReal_le_ofReal (hεexp2 i j)
        exact (statopia_math_node_3049548689_1856158b μ (fun ω => ε ω i j) b3 hb3pos (hεmeas i j)
          hExp).1
      · have hz : (fun _ : Ωp => (0:ℝ)) =ᵐ[μ] (fun ω => (ε ω i j) ^ 2) := by
          filter_upwards [hεzero2 hb3zero.symm i j] with ω hω
          simp [hω]
        exact (integrable_const (0 : ℝ)).congr hz
    have hU_sq : ∀ i j, Integrable (fun ω => (U ω i (X ω i j)) ^ 2) μ := by
      intro i j
      rcases lt_or_eq_of_le hb2nn with hb2pos | hb2zero
      · have hExp : ∫⁻ ω, ENNReal.ofReal (Real.exp (|U ω i (X ω i j)| / b2)) ∂μ
            ≤ ENNReal.ofReal 2 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hUexpint i j)
            (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
          exact ENNReal.ofReal_le_ofReal (hUexp2 i j)
        exact (statopia_math_node_3049548689_1856158b μ (fun ω => U ω i (X ω i j)) b2 hb2pos (hUXmeas i j)
          hExp).1
      · have hz : (fun _ : Ωp => (0:ℝ)) =ᵐ[μ] (fun ω => (U ω i (X ω i j)) ^ 2) := by
          filter_upwards [hUzero2 hb2zero.symm i j] with ω hω
          simp [hω]
        exact (integrable_const (0 : ℝ)).congr hz
    have hindXε : (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2) ⟂ᵢ[μ]
        (fun ω => fun p : Fin n × Fin m => ε ω p.1 p.2) :=
      (IndepFun_iff_Indep (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2)
        (fun ω => fun p : Fin n × Fin m => ε ω p.1 p.2) μ).mpr
        (by simpa [triple] using hindep3.indep (i := (0:Fin 3)) (j := (1:Fin 3)) (by decide))
    have hcoord_ε : ∀ i j, (fun ω => X ω i j) ⟂ᵢ[μ] (fun ω => ε ω i j) := by
      intro i j
      have h := hindXε.comp (φ := fun arr : Fin n × Fin m → 𝒳 => arr (i, j))
        (ψ := fun arr : Fin n × Fin m → ℝ => arr (i, j))
        (measurable_pi_apply (i, j) : Measurable (fun arr : Fin n × Fin m → 𝒳 => arr (i, j)))
        (measurable_pi_apply (i, j) : Measurable (fun arr : Fin n × Fin m → ℝ => arr (i, j)))
      simpa only [Function.comp_apply] using h
    have hε_cross : ∀ i j, (∫ ω, (f (X ω i j) - f0 (X ω i j)) * ε ω i j ∂μ) = 0 := by
      intro i j
      have hind2 : (fun ω => f (X ω i j) - f0 (X ω i j)) ⟂ᵢ[μ] (fun ω => ε ω i j) :=
        (hcoord_ε i j).comp (φ := fun x : 𝒳 => f x - f0 x) (ψ := fun y : ℝ => y)
          (hfm.sub hf0) measurable_id
      have hXm : AEStronglyMeasurable (fun ω => f (X ω i j) - f0 (X ω i j)) μ :=
        ((hfm.sub hf0).comp (hXmeas i j)).aestronglyMeasurable
      have hEm : AEStronglyMeasurable (fun ω => ε ω i j) μ := (hεmeas i j).aestronglyMeasurable
      rw [hind2.integral_fun_mul_eq_mul_integral hXm hEm, hεzero i j, mul_zero]
    have hphi_bound : ∀ x : 𝒳, |f x - f0 x| ≤ 2 * b1 := by
      intro x
      have h2 : |f x - f0 x| ≤ |f x| + |f0 x| := abs_sub _ _
      have h3 : |f x| + |f0 x| ≤ b1 + b1 := by linarith [hfb x, hf0b x]
      linarith
    have hfhatb : ∀ ω x, |fhat ω x| ≤ b1 := fun ω x => hsup.2.2 (fhat ω) (hmin ω).1 x
    have hpsi_bound : ∀ ω x, |fhat ω x - f0 x| ≤ 2 * b1 := by
      intro ω x
      have h2 : |fhat ω x - f0 x| ≤ |fhat ω x| + |f0 x| := abs_sub _ _
      have h3 : |fhat ω x| + |f0 x| ≤ b1 + b1 := by linarith [hfhatb ω x, hf0b x]
      linarith
    have hε_prod_int : ∀ i j, Integrable (fun ω => (f (X ω i j) - f0 (X ω i j)) * ε ω i j) μ := by
      intro i j
      have hg : Integrable (fun ω => (2 * b1) * |ε ω i j|) μ := (hεint i j).norm.const_mul (2 * b1)
      refine hg.mono' (((hfm.sub hf0).comp (hXmeas i j)).mul (hεmeas i j)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hphi_bound (X ω i j)) (abs_nonneg _)
    have hQ2 : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) * ε ω i j ∂μ) = 0 := by
      rw [integral_const_mul]
      have h1 : (∫ ω, ∑ i : Fin n, ∑ j : Fin m,
          (f (X ω i j) - f0 (X ω i j)) * ε ω i j ∂μ) = 0 := by
        rw [integral_finset_sum (s := Finset.univ)
          (fun i _ => integrable_finset_sum (s := Finset.univ) (fun j _ => hε_prod_int i j))]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [integral_finset_sum (s := Finset.univ) (fun j _ => hε_prod_int i j)]
        exact Finset.sum_eq_zero (fun j _ => hε_cross i j)
      rw [h1, mul_zero]
    have hεψ_int : ∀ i j, Integrable (fun ω => (fhat ω (X ω i j) - f0 (X ω i j)) * ε ω i j) μ := by
      intro i j
      have hp : Measurable (fun ω : Ωp => (ω, X ω i j)) := measurable_id.prod (hXmeas i j)
      have hfhat_at : Measurable (fun ω => fhat ω (X ω i j)) := by
        have h := hjoint.comp hp
        simpa only [Function.comp_apply] using h
      have hψm : Measurable (fun ω => fhat ω (X ω i j) - f0 (X ω i j)) :=
        hfhat_at.sub (hf0.comp (hXmeas i j))
      have hg : Integrable (fun ω => (2 * b1) * (1 + (ε ω i j) ^ 2)) μ :=
        ((integrable_const (1:ℝ)).add (hε_sq i j)).const_mul (2 * b1)
      refine hg.mono' (hψm.mul (hεmeas i j)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |fhat ω (X ω i j) - f0 (X ω i j)| ≤ 2 * b1 := hpsi_bound ω (X ω i j)
      have h1 : |ε ω i j| ≤ 1 + (ε ω i j) ^ 2 := by
        nlinarith [sq_nonneg (|ε ω i j| - 1), abs_nonneg (ε ω i j), sq_abs (ε ω i j)]
      exact mul_le_mul hb h1 (abs_nonneg _) (by linarith [hsup.1])
    have hUψ_int : ∀ i j, Integrable (fun ω => (fhat ω (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j)) μ := by
      intro i j
      have hp : Measurable (fun ω : Ωp => (ω, X ω i j)) := measurable_id.prod (hXmeas i j)
      have hfhat_at : Measurable (fun ω => fhat ω (X ω i j)) := by
        have h := hjoint.comp hp
        simpa only [Function.comp_apply] using h
      have hψm : Measurable (fun ω => fhat ω (X ω i j) - f0 (X ω i j)) :=
        hfhat_at.sub (hf0.comp (hXmeas i j))
      have hg : Integrable (fun ω => (2 * b1) * (1 + (U ω i (X ω i j)) ^ 2)) μ :=
        ((integrable_const (1:ℝ)).add (hU_sq i j)).const_mul (2 * b1)
      refine hg.mono' (hψm.mul (hUXmeas i j)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |fhat ω (X ω i j) - f0 (X ω i j)| ≤ 2 * b1 := hpsi_bound ω (X ω i j)
      have h1 : |U ω i (X ω i j)| ≤ 1 + (U ω i (X ω i j)) ^ 2 := by
        nlinarith [sq_nonneg (|U ω i (X ω i j)| - 1), abs_nonneg (U ω i (X ω i j)),
          sq_abs (U ω i (X ω i j))]
      exact mul_le_mul hb h1 (abs_nonneg _) (by linarith [hsup.1])
    have hsplit : ∀ ω, c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j)
        = c * ∑ i : Fin n, ∑ j : Fin m, (fhat ω (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j)
          + c * ∑ i : Fin n, ∑ j : Fin m, (fhat ω (X ω i j) - f0 (X ω i j)) * ε ω i j := by
      intro ω
      simp only [mul_add, Finset.sum_add_distrib]
    have hIA : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j)) μ :=
      (integrable_finset_sum (s := Finset.univ)
        (fun i _ => integrable_finset_sum (s := Finset.univ)
          (fun j _ => hUψ_int i j))).const_mul c
    have hIB : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) * ε ω i j) μ :=
      (integrable_finset_sum (s := Finset.univ)
        (fun i _ => integrable_finset_sum (s := Finset.univ)
          (fun j _ => hεψ_int i j))).const_mul c
    have hsumU : (∫ ω, ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j) ∂μ)
        = ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
            U ω i (X ω i j) * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun ω => ?_)
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsumE : (∫ ω, ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) * ε ω i j ∂μ)
        = ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
            ε ω i j * (fhat ω (X ω i j) - f0 (X ω i j)) ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun ω => ?_)
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hQ1 : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j) ∂μ) = TU + TE := by
      have e1 : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
          (fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j) ∂μ)
          = ∫ ω, (c * ∑ i : Fin n, ∑ j : Fin m,
              (fhat ω (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j))
            + (c * ∑ i : Fin n, ∑ j : Fin m,
              (fhat ω (X ω i j) - f0 (X ω i j)) * ε ω i j) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hsplit)
      have hUval : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
          (fhat ω (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j) ∂μ) = TU := by
        rw [integral_const_mul, hsumU, hTU]
      have hEval : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
          (fhat ω (X ω i j) - f0 (X ω i j)) * ε ω i j ∂μ) = TE := by
        rw [integral_const_mul, hsumE, hTE]
      rw [e1, integral_add hIA hIB, hUval, hEval]
    have hXU_indep : ∀ i j, (fun ω => X ω i j) ⟂ᵢ[μ] (fun ω => fun x => U ω i x) := by
      intro i j
      have h0 : (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2) ⟂ᵢ[μ]
          (fun ω => fun i : Fin n => fun x => U ω i x) :=
        (IndepFun_iff_Indep (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2)
          (fun ω => fun i : Fin n => fun x => U ω i x) μ).mpr
          (by simpa [triple] using hindep3.indep (i := (0:Fin 3)) (j := (2:Fin 3)) (by decide))
      have h := h0.comp (φ := fun arr : Fin n × Fin m → 𝒳 => arr (i, j))
        (ψ := fun uarr : Fin n → 𝒳 → ℝ => uarr i)
        (measurable_pi_apply (i, j) : Measurable (fun arr : Fin n × Fin m → 𝒳 => arr (i, j)))
        (measurable_pi_apply i : Measurable (fun uarr : Fin n → 𝒳 → ℝ => uarr i))
      simpa only [Function.comp_apply] using h
    have hproc_meas : ∀ i, Measurable (fun ω : Ωp => fun x => U ω i x) := by
      intro i
      rw [measurable_pi_iff]
      intro x
      have hp : Measurable (fun ω : Ωp => (ω, x)) := measurable_id.prod measurable_const
      have h := (hUjoint i).comp hp
      simpa only [Function.comp_apply] using h
    have hUpair : ∀ i j, Measure.map (fun ω => (X ω i j, fun x => U ω i x)) μ
        = Px.prod (Measure.map (fun ω => fun x => U ω i x) μ) := by
      intro i j
      rw [Statlib.HypothesisTesting.indepFun_map_pair (hXmeas i j).aemeasurable
        (hproc_meas i).aemeasurable (hXU_indep i j), hXlaw (i, j)]
    have hpsi_sq_int : ∀ i j, Integrable (fun ω => (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2) μ := by
      intro i j
      have hp : Measurable (fun ω : Ωp => (ω, X ω i j)) := measurable_id.prod (hXmeas i j)
      have hfhat_at : Measurable (fun ω => fhat ω (X ω i j)) := by
        have h := hjoint.comp hp
        simpa only [Function.comp_apply] using h
      have hψm : Measurable (fun ω => fhat ω (X ω i j) - f0 (X ω i j)) :=
        hfhat_at.sub (hf0.comp (hXmeas i j))
      have hpow : Measurable (fun ω => (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2) := by
        simpa only [pow_two] using hψm.mul hψm
      refine Integrable.of_bound hpow.aestronglyMeasurable ((2 * b1) ^ 2) ?_
      refine Filter.Eventually.of_forall (fun ω => ?_)
      have hb : |fhat ω (X ω i j) - f0 (X ω i j)| ≤ 2 * b1 := hpsi_bound ω (X ω i j)
      have hb0 : (0:ℝ) ≤ 2 * b1 := by linarith [hsup.1]
      have h5 : (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 ≤ (2 * b1) ^ 2 := by
        have h6 : |fhat ω (X ω i j) - f0 (X ω i j)| ^ 2 ≤ (2 * b1) ^ 2 := by
          calc |fhat ω (X ω i j) - f0 (X ω i j)| ^ 2
              = |fhat ω (X ω i j) - f0 (X ω i j)| * |fhat ω (X ω i j) - f0 (X ω i j)| := by ring
            _ ≤ (2 * b1) * (2 * b1) := mul_le_mul hb hb (abs_nonneg _) hb0
            _ = (2 * b1) ^ 2 := by ring
        rwa [sq_abs] at h6
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hF1_int : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) ^ 2) μ :=
      (integrable_finset_sum (s := Finset.univ)
        (fun i _ => integrable_finset_sum (s := Finset.univ) (fun j _ => hg_int i j))).const_mul c
    have hF2_int : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2) μ :=
      (integrable_finset_sum (s := Finset.univ)
        (fun i _ => integrable_finset_sum (s := Finset.univ)
          (fun j _ => hpsi_sq_int i j))).const_mul c
    have hU_cross : ∀ i j, (∫ ω, (f (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j) ∂μ) = 0 := by
      intro i j
      exact hUcross i j (fun x => f x - f0 x) (2 * b1) (hfm.sub hf0) hphi_bound
    have hU_prod_int : ∀ i j,
        Integrable (fun ω => (f (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j)) μ := by
      intro i j
      have hg : Integrable (fun ω => (2 * b1) * (1 + (U ω i (X ω i j)) ^ 2)) μ :=
        ((integrable_const (1:ℝ)).add (hU_sq i j)).const_mul (2 * b1)
      refine hg.mono' (((hfm.sub hf0).comp (hXmeas i j)).mul (hUXmeas i j)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |f (X ω i j) - f0 (X ω i j)| ≤ 2 * b1 := hphi_bound (X ω i j)
      have h1 : |U ω i (X ω i j)| ≤ 1 + (U ω i (X ω i j)) ^ 2 := by
        nlinarith [sq_nonneg (|U ω i (X ω i j)| - 1), abs_nonneg (U ω i (X ω i j)),
          sq_abs (U ω i (X ω i j))]
      exact mul_le_mul hb h1 (abs_nonneg _) (by linarith [hsup.1])
    have hIU_f : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j)) μ :=
      (integrable_finset_sum (s := Finset.univ)
        (fun i _ => integrable_finset_sum (s := Finset.univ)
          (fun j _ => hU_prod_int i j))).const_mul c
    have hIE_f : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) * ε ω i j) μ :=
      (integrable_finset_sum (s := Finset.univ)
        (fun i _ => integrable_finset_sum (s := Finset.univ)
          (fun j _ => hε_prod_int i j))).const_mul c
    have hsplit_f : ∀ ω, c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j)
        = c * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j)
          + c * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) * ε ω i j := by
      intro ω
      simp only [mul_add, Finset.sum_add_distrib]
    have hG1_int : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j)) μ :=
      (hIU_f.add hIE_f).congr (Filter.Eventually.of_forall (fun ω => (hsplit_f ω).symm))
    have hG2_int : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j)) μ :=
      (hIA.add hIB).congr (Filter.Eventually.of_forall (fun ω => (hsplit ω).symm))
    have hQU : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j) ∂μ) = 0 := by
      have hIU0 : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
          (f (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j) ∂μ) = 0 := by
        rw [integral_const_mul]
        have h1 : (∫ ω, ∑ i : Fin n, ∑ j : Fin m,
            (f (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j) ∂μ) = 0 := by
          rw [integral_finset_sum (s := Finset.univ)
            (fun i _ => integrable_finset_sum (s := Finset.univ)
              (fun j _ => hU_prod_int i j))]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [integral_finset_sum (s := Finset.univ) (fun j _ => hU_prod_int i j)]
          exact Finset.sum_eq_zero (fun j _ => hU_cross i j)
        rw [h1, mul_zero]
      have e1 : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
          (f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j) ∂μ)
          = ∫ ω, (c * ∑ i : Fin n, ∑ j : Fin m,
              (f (X ω i j) - f0 (X ω i j)) * U ω i (X ω i j))
            + (c * ∑ i : Fin n, ∑ j : Fin m,
              (f (X ω i j) - f0 (X ω i j)) * ε ω i j) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hsplit_f)
      rw [e1, integral_add hIU_f hIE_f, hIU0, hQ2, add_zero]
    have hG1z : (∫ ω, 2 * (c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j)) ∂μ) = 0 := by
      rw [integral_const_mul, hQU, mul_zero]
    have hG2v : (∫ ω, 2 * (c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j)) ∂μ)
        = 2 * (TU + TE) := by
      rw [integral_const_mul, hQ1]
    have hAB : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (f (X ω i j) - f0 (X ω i j)) ^ 2
        - 2 * (c * ∑ i : Fin n, ∑ j : Fin m,
          (f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j))) μ :=
      hF1_int.sub (hG1_int.const_mul 2)
    have hY_int : Integrable (fun ω => c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2
        - 2 * (c * ∑ i : Fin n, ∑ j : Fin m,
          (fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j))) μ :=
      hF2_int.sub (hG2_int.const_mul 2)
    have hFw : (0:ℝ) ≤ ∫ ω, ((c * ∑ i : Fin n, ∑ j : Fin m,
          (f (X ω i j) - f0 (X ω i j)) ^ 2
        - 2 * (c * ∑ i : Fin n, ∑ j : Fin m,
          (f (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j)))
        - (c * ∑ i : Fin n, ∑ j : Fin m,
          (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2
        - 2 * (c * ∑ i : Fin n, ∑ j : Fin m,
          (fhat ω (X ω i j) - f0 (X ω i j)) * (U ω i (X ω i j) + ε ω i j)))) ∂μ := by
      refine integral_nonneg (fun ω => ?_)
      have h1 := hexp1 ω
      have h2 := hexp2 ω
      have h3 := hpt ω
      rw [h1, h2] at h3
      exact sub_nonneg.mpr (le_of_add_le_add_right h3)
    rw [integral_sub hAB hY_int, integral_sub hF1_int (hG1_int.const_mul 2), hP2, hG1z,
      integral_sub hF2_int (hG2_int.const_mul 2), hG2v] at hFw
    linarith [hFw, le_abs_self TU, le_abs_self TE]
  have hise : ∀ f : 𝒳 → ℝ,
      integratedSquaredError Px f f0 = ∫ x, (f x - f0 x) ^ 2 ∂Px := by
    intro f
    rfl
  have hneΩp : Nonempty Ωp := by
    rcases isEmpty_or_nonempty Ωp with h | h
    · haveI : IsEmpty Ωp := h
      have h2 : (Set.univ : Set Ωp) = ∅ := by
        ext x
        exact ⟨fun _ => isEmptyElim x, fun _ => trivial⟩
      have h3 : μ Set.univ = 1 := measure_univ
      rw [h2] at h3
      simp only [measure_empty] at h3
      exact absurd h3 zero_ne_one
    · exact h
  have hA : (∫ ω, c * ∑ i : Fin n, ∑ j : Fin m,
        (fhat ω (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ) - 2 * |TU| - 2 * |TE|
      ≤ classApproximationError Px 𝓕 f0 := by
    rw [show classApproximationError Px 𝓕 f0
        = sInf ((fun g : 𝒳 → ℝ => integratedSquaredError Px g f0) '' 𝓕) from rfl]
    refine le_csInf ?_ ?_
    · obtain ⟨ω⟩ := hneΩp
      exact ⟨integratedSquaredError Px (fhat ω) f0, fhat ω, (hmin ω).1, rfl⟩
    · rintro b ⟨f, hf, rfl⟩
      have h1 := hmain f hf
      simp only [hise f]
      linarith
  linarith [hA]
  /- @proof-region region.target-node.session.6459abdde9ed4299 end -/

end

end Statlib.Imported

