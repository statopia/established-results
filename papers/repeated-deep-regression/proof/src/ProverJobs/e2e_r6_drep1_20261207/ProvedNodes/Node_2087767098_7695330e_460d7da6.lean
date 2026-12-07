import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_394686952_30c8121a_0b4e5e9f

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
theorem statopia_math_node_2087767098_7695330e : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ) (b1 : ℝ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳) (β : ℝ) (u : Fin n → 𝒳 → ℝ) (ρ : ℝ)
    (s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ})
    (h𝓕 : IsMeasurableClass 𝓕) (hf0 : Measurable f0)
    (hb1_pos : 0 < b1) (hb1_f0 : ∀ x, |f0 x| ≤ b1)
    (hb1_class : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (hX_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (hβ : 0 ≤ β) (hu : ∀ i, Measurable (u i)),
    ∫ ω, (if h : s.Nonempty then
        s.sup' h (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                  (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ x, (SignType.sign (u i x) * min |u i x| β) * (f.1 x - f0 x) ∂Px|)
      else 0) ∂μ
      ≤ 2 * (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then
              s.sup' h (fun f =>
                |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) *
                      (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                        (f.1 (X ω i j) - f0 (X ω i j))|)
            else 0)) ∂μ) := by
  /- @proof-region region.target-node.session.6370caa0b5a5be18 begin -/
  classical
  intro 𝒳 _ Px hPx 𝓕 f0 b1 n m hn hm Ωp _ μ hμ X β u ρ s h𝓕 hf0 hb1_pos hb1_f0
    hb1_class hX_meas hX_indep hX_law hβ hu
  by_cases hs : s.Nonempty
  · simp only [dif_pos hs]
    have hsign_defn : ∀ a : ℝ,
        SignType.sign a = (if 0 < a then (1 : SignType) else if a < 0 then -1 else 0) := by
      intro a
      rfl
    have hsign_bound : ∀ sgn : SignType, |(sgn : ℝ)| ≤ 1 := by
      intro sgn
      cases sgn <;> simp
    have hcoe : ∀ z : ℝ,
        (SignType.sign z : ℝ) = if 0 < z then (1:ℝ) else if z < 0 then (-1:ℝ) else 0 := by
      intro z
      rw [hsign_defn z]
      by_cases h1 : 0 < z <;> by_cases h2 : z < 0 <;> simp [h1, h2]
    have hsign_meas : ∀ i : Fin n, Measurable fun x : 𝒳 => (SignType.sign (u i x) : ℝ) := by
      intro i
      have heq : (fun x : 𝒳 => (SignType.sign (u i x) : ℝ))
          = fun x => if 0 < u i x then (1:ℝ) else if u i x < 0 then (-1:ℝ) else 0 := by
        funext x
        exact hcoe (u i x)
      rw [heq]
      exact Measurable.ite (measurableSet_lt measurable_const (hu i)) measurable_const
        (Measurable.ite (measurableSet_lt (hu i) measurable_const) measurable_const measurable_const)
    have hW_meas : ∀ i : Fin n, Measurable fun x : 𝒳 => SignType.sign (u i x) * min |u i x| β := by
      intro i
      exact (hsign_meas i).mul (Measurable.min (hu i).abs measurable_const)
    have hW_bound : ∀ (i : Fin n) (x : 𝒳), |SignType.sign (u i x) * min |u i x| β| ≤ β := by
      intro i x
      rw [abs_mul]
      have h1 : |(SignType.sign (u i x) : ℝ)| ≤ 1 := hsign_bound _
      have h2 : |min |u i x| β| ≤ β := by
        rw [abs_of_nonneg (le_min (abs_nonneg _) hβ)]
        exact min_le_right _ _
      have h3 : (0:ℝ) ≤ |(SignType.sign (u i x) : ℝ)| := abs_nonneg _
      nlinarith
    haveI hPxi : IsProbabilityMeasure Px := hPx
    haveI hμi : IsProbabilityMeasure μ := hμ
    have hcls : ∀ f ∈ 𝓕, Measurable f := fun f hf => h𝓕 f hf
    have hn0 : (n : ℝ) ≠ 0 := by
      have h : n ≠ 0 := by omega
      exact_mod_cast h
    have hm0 : (m : ℝ) ≠ 0 := by
      have h : m ≠ 0 := by omega
      exact_mod_cast h
    have hnm_ne : (n : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero hn0 hm0
    have hnm_pos : (0:ℝ) < (n : ℝ) * (m : ℝ) := by
      have h1 : (0:ℝ) < (n:ℝ) := by
        have h : 0 < n := by omega
        exact_mod_cast h
      have h2 : (0:ℝ) < (m:ℝ) := by
        have h : 0 < m := by omega
        exact_mod_cast h
      exact mul_pos h1 h2
    have hnm_inv_nonneg : (0:ℝ) ≤ ((n : ℝ) * (m : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt hnm_pos)
    have hmain : ∀ (wgt : Fin n → 𝒳 → ℝ), (∀ i, Measurable (wgt i)) →
        (∀ (i : Fin n) (x : 𝒳), |wgt i x| ≤ β) →
        ∫ ω, s.sup' hs (fun f =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))
              - (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ x, wgt i x * (f.1 x - f0 x) ∂Px|) ∂μ
          ≤ 2 * ∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool,
                s.sup' hs (fun f =>
                  |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) * wgt i (X ω i j) *
                      (f.1 (X ω i j) - f0 (X ω i j))|)) ∂μ := by
      intro wgt hw_meas hw_bound
      have hψ_bound : ∀ f ∈ s, ∀ x : 𝒳, |f.1 x - f0 x| ≤ 2 * b1 := by
        intro f hf x
        have h1 : |f.1 x| ≤ b1 := hb1_class f.1 f.2.1 x
        have h2 : |f0 x| ≤ b1 := hb1_f0 x
        have h3 := abs_add_le (f.1 x) (-f0 x)
        rw [abs_neg] at h3
        have h4 : f.1 x - f0 x = f.1 x + -f0 x := by ring
        rw [h4]
        linarith
      have hψ_meas : ∀ f ∈ s, Measurable fun x : 𝒳 => f.1 x - f0 x :=
        fun f hf => (hcls f.1 f.2.1).sub hf0
      have hterm_meas : ∀ f ∈ s, ∀ (i : Fin n) (j : Fin m),
          Measurable fun ω : Ωp => wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j)) := by
        intro f hf i j
        exact ((hw_meas i).comp (hX_meas (i, j))).mul ((hψ_meas f hf).comp (hX_meas (i, j)))
      have hterm_bound : ∀ f ∈ s, ∀ (i : Fin n) (j : Fin m) (ω : Ωp),
          |wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))| ≤ 2 * (2 * β * b1) := by
        intro f hf i j ω
        rw [abs_mul]
        have h1 : |wgt i (X ω i j)| ≤ β := hw_bound i _
        have h2 : |f.1 (X ω i j) - f0 (X ω i j)| ≤ 2 * b1 := hψ_bound f hf _
        have h3 : (0:ℝ) ≤ |wgt i (X ω i j)| := abs_nonneg _
        have h4 : (0:ℝ) ≤ |f.1 (X ω i j) - f0 (X ω i j)| := abs_nonneg _
        nlinarith
      have hint_term : ∀ f ∈ s, ∀ (i : Fin n) (j : Fin m),
          Integrable (fun ω : Ωp => wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))) μ := by
        intro f hf i j
        refine Integrable.of_bound (hterm_meas f hf i j).aestronglyMeasurable (2 * (2 * β * b1)) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact hterm_bound f hf i j ω
      have hint_inner : ∀ f ∈ s, ∀ i : Fin n,
          Integrable (fun ω : Ωp => ∑ j : Fin m,
            wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))) μ := by
        intro f hf i
        have hm : Measurable fun ω : Ωp => ∑ j : Fin m,
            wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j)) := by
          simpa using Finset.measurable_sum (Finset.univ : Finset (Fin m))
            (fun j _ => hterm_meas f hf i j)
        refine Integrable.of_bound hm.aestronglyMeasurable ((m:ℝ) * (2 * (2 * β * b1))) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        calc |∑ j : Fin m, wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))|
            ≤ ∑ j : Fin m, |wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, (2 * (2 * β * b1)) :=
              Finset.sum_le_sum fun j _ => hterm_bound f hf i j ω
          _ = (m:ℝ) * (2 * (2 * β * b1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hsingle : ∀ f ∈ s, ∀ (i : Fin n) (j : Fin m),
          ∫ ω, wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j)) ∂μ
            = ∫ x, wgt i x * (f.1 x - f0 x) ∂Px := by
        intro f hf i j
        have h1 : Measurable fun ω : Ωp => X ω i j := hX_meas (i, j)
        have h2 : AEStronglyMeasurable (fun x : 𝒳 => wgt i x * (f.1 x - f0 x))
            (Measure.map (fun ω : Ωp => X ω i j) μ) := by
          rw [hX_law (i, j)]
          exact ((hw_meas i).mul (hψ_meas f hf)).aestronglyMeasurable
        have hstep : ∫ x, wgt i x * (f.1 x - f0 x) ∂Px
            = ∫ y, wgt i y * (f.1 y - f0 y) ∂(Measure.map (fun ω : Ωp => X ω i j) μ) := by
          rw [hX_law (i, j)]
        exact (integral_map h1.aemeasurable h2).symm.trans hstep.symm
      have hA_meas : ∀ f ∈ s, Measurable fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m,
          wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j)) := by
        intro f hf
        refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
        exact Finset.measurable_sum (Finset.univ : Finset (Fin m))
          (fun j _ => hterm_meas f hf i j)
      have hZ_meas : ∀ f ∈ s, Measurable fun ω : Ωp =>
          ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j)) :=
        fun f hf => measurable_const.mul (hA_meas f hf)
      have hcoef : ((n : ℝ) * (m : ℝ))⁻¹ * (m : ℝ) = (n : ℝ)⁻¹ := by
        field_simp
      have hcenter : ∀ f ∈ s,
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px
            = ∫ ω, ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j)) ∂μ := by
        intro f hf
        rw [integral_const_mul]
        have hT : ∫ ω, ∑ i : Fin n, ∑ j : Fin m,
              wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j)) ∂μ
            = (m : ℝ) * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px := by
          rw [integral_finset_sum]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finset_sum]
            · rw [Finset.sum_congr rfl (fun j _ => hsingle f hf i j)]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            · exact fun j _ => hint_term f hf i j
          · exact fun i _ => hint_inner f hf i
        rw [hT]
        rw [← mul_assoc, hcoef]
      have hn_pos : (0:ℝ) < (n:ℝ) := by
        have h : 0 < n := by omega
        exact_mod_cast h
      have hn_inv_nonneg : (0:ℝ) ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hn_pos)
      have hZ_bound : ∀ f ∈ s, ∀ ω : Ωp,
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))| ≤ 2 * (2 * β * b1) := by
        intro f hf ω
        rw [abs_mul, abs_of_nonneg hnm_inv_nonneg]
        have hsum : |∑ i : Fin n, ∑ j : Fin m,
            wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))|
            ≤ (n:ℝ) * ((m:ℝ) * (2 * (2 * β * b1))) := by
          calc |∑ i : Fin n, ∑ j : Fin m,
                wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))|
              ≤ ∑ i : Fin n, |∑ j : Fin m,
                  wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                  |wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * (2 * β * b1)) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_bound f hf i j ω
            _ = (n:ℝ) * ((m:ℝ) * (2 * (2 * β * b1))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
              wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))|
            ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n:ℝ) * ((m:ℝ) * (2 * (2 * β * b1)))) :=
              mul_le_mul_of_nonneg_left hsum hnm_inv_nonneg
          _ = 2 * (2 * β * b1) := by
              field_simp
      have hPx_int : ∀ f ∈ s, ∀ i : Fin n,
          Integrable (fun x : 𝒳 => wgt i x * (f.1 x - f0 x)) Px := by
        intro f hf i
        refine Integrable.of_bound ((hw_meas i).mul (hψ_meas f hf)).aestronglyMeasurable
          (2 * (2 * β * b1)) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |wgt i x| ≤ β := hw_bound i x
        have h2 : |f.1 x - f0 x| ≤ 2 * b1 := hψ_bound f hf x
        have h3 : (0:ℝ) ≤ |wgt i x| := abs_nonneg _
        have h4 : (0:ℝ) ≤ |f.1 x - f0 x| := abs_nonneg _
        nlinarith
      have hM_bound : ∀ f ∈ s,
          |(n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px| ≤ 2 * (2 * β * b1) := by
        intro f hf
        have hInt_bound : ∀ i : Fin n,
            |∫ x, wgt i x * (f.1 x - f0 x) ∂Px| ≤ 2 * (2 * β * b1) := by
          intro i
          refine le_trans abs_integral_le_integral_abs ?_
          calc ∫ x, |wgt i x * (f.1 x - f0 x)| ∂Px ≤ ∫ x, (2 * (2 * β * b1)) ∂Px := by
                refine integral_mono (hPx_int f hf i).abs (integrable_const _) (fun x => ?_)
                rw [abs_mul]
                have h1 : |wgt i x| ≤ β := hw_bound i x
                have h2 : |f.1 x - f0 x| ≤ 2 * b1 := hψ_bound f hf x
                have h3 : (0:ℝ) ≤ |wgt i x| := abs_nonneg _
                have h4 : (0:ℝ) ≤ |f.1 x - f0 x| := abs_nonneg _
                nlinarith
            _ = 2 * (2 * β * b1) := by simp
        calc |(n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px|
            = |(n : ℝ)⁻¹| * |∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px| := abs_mul _ _
          _ = (n : ℝ)⁻¹ * |∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px| := by
              rw [abs_of_nonneg hn_inv_nonneg]
          _ ≤ (n : ℝ)⁻¹ * ((n:ℝ) * (2 * (2 * β * b1))) := by
              refine mul_le_mul_of_nonneg_left ?_ hn_inv_nonneg
              calc |∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px|
                  ≤ ∑ i : Fin n, |∫ x, wgt i x * (f.1 x - f0 x) ∂Px| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i : Fin n, (2 * (2 * β * b1)) :=
                    Finset.sum_le_sum fun i _ => hInt_bound i
                _ = (n:ℝ) * (2 * (2 * β * b1)) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = 2 * (2 * β * b1) := by
              field_simp
      have hZ_int : ∀ f ∈ s, Integrable (fun ω : Ωp =>
          ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))) μ := by
        intro f hf
        refine Integrable.of_bound (hZ_meas f hf).aestronglyMeasurable (2 * (2 * β * b1)) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact hZ_bound f hf ω
      have habs_sub : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := by
        intro a b
        have h := abs_add_le a (-b)
        rw [abs_neg] at h
        simpa [sub_eq_add_neg] using h
      have ha_diff_meas : ∀ f ∈ s, ∀ (i : Fin n) (j : Fin m),
          Measurable fun z : Ωp × Ωp =>
            wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
              - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)) := by
        intro f hf i j
        exact ((hterm_meas f hf i j).comp measurable_fst).sub
          ((hterm_meas f hf i j).comp measurable_snd)
      have ha_diff_bound : ∀ f ∈ s, ∀ (i : Fin n) (j : Fin m) (z : Ωp × Ωp),
          |wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
            - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j))|
            ≤ 2 * (2 * (2 * β * b1)) := by
        intro f hf i j z
        have h1 := hterm_bound f hf i j z.1
        have h2 := hterm_bound f hf i j z.2
        have h3 := habs_sub (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j)))
          (wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))
        linarith
      have hsum_diff_bound : ∀ f ∈ s, ∀ z : Ωp × Ωp,
          |∑ i : Fin n, ∑ j : Fin m,
            (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
              - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|
            ≤ (n:ℝ) * ((m:ℝ) * (2 * (2 * (2 * β * b1)))) := by
        intro f hf z
        calc |∑ i : Fin n, ∑ j : Fin m,
              (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
                - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|
            ≤ ∑ i : Fin n, |∑ j : Fin m,
                (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
                  - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin m,
                |wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
                  - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j))| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * (2 * (2 * β * b1))) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ha_diff_bound f hf i j z
          _ = (n:ℝ) * ((m:ℝ) * (2 * (2 * (2 * β * b1)))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      have hD_bound : ∀ f ∈ s, ∀ z : Ωp × Ωp,
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
              - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|
            ≤ 2 * (2 * (2 * β * b1)) := by
        intro f hf z
        rw [abs_mul, abs_of_nonneg hnm_inv_nonneg]
        calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
              (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
                - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|
            ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n:ℝ) * ((m:ℝ) * (2 * (2 * (2 * β * b1))))) :=
              mul_le_mul_of_nonneg_left (hsum_diff_bound f hf z) hnm_inv_nonneg
          _ = 2 * (2 * (2 * β * b1)) := by
              field_simp
      have sup'_meas_ω : ∀ (g : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → Ωp → ℝ),
          (∀ f ∈ s, Measurable (g f)) → Measurable fun z : Ωp => s.sup' hs (fun f => g f z) := by
        intro g hg
        have h := Finset.measurable_sup' (δ := Ωp) (α := ℝ) hs (f := g) hg
        rw [show (fun z : Ωp => s.sup' hs (fun f => g f z)) = s.sup' hs g from by
          funext z
          exact (Finset.sup'_apply hs g z).symm]
        exact h
      have sup'_meas_prod : ∀ (g : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → Ωp × Ωp → ℝ),
          (∀ f ∈ s, Measurable (g f)) → Measurable fun z : Ωp × Ωp => s.sup' hs (fun f => g f z) := by
        intro g hg
        have h := Finset.measurable_sup' (δ := Ωp × Ωp) (α := ℝ) hs (f := g) hg
        rw [show (fun z : Ωp × Ωp => s.sup' hs (fun f => g f z)) = s.sup' hs g from by
          funext z
          exact (Finset.sup'_apply hs g z).symm]
        exact h
      have hPair_meas : Measurable fun z : Ωp × Ωp => s.sup' hs (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
              - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|) := by
        refine sup'_meas_prod (fun f (z : Ωp × Ωp) =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
              - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|) ?_
        intro f hf
        refine (measurable_const.mul ?_).abs
        refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
        exact Finset.measurable_sum (Finset.univ : Finset (Fin m))
          (fun j _ => ha_diff_meas f hf i j)
      have hPair_bound : ∀ z : Ωp × Ωp, s.sup' hs (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
              - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|)
          ≤ 2 * (2 * (2 * β * b1)) := by
        intro z
        refine (Finset.sup'_le_iff hs _).mpr ?_
        intro f hf
        exact hD_bound f hf z
      have hPair_nonneg : ∀ z : Ωp × Ωp, (0:ℝ) ≤ s.sup' hs (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
              - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|) := by
        intro z
        have hne := hs
        obtain ⟨f₀, hf₀⟩ := hne
        exact le_trans (abs_nonneg _) ((Finset.le_sup'_iff hs).mpr ⟨f₀, hf₀, le_rfl⟩)
      have hPair_int : Integrable (fun z : Ωp × Ωp => s.sup' hs (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (wgt i (X z.1 i j) * (f.1 (X z.1 i j) - f0 (X z.1 i j))
              - wgt i (X z.2 i j) * (f.1 (X z.2 i j) - f0 (X z.2 i j)))|)) (μ.prod μ) := by
        refine Integrable.of_bound hPair_meas.aestronglyMeasurable (2 * (2 * (2 * β * b1))) ?_
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_of_nonneg (hPair_nonneg z)]
        exact hPair_bound z
      have hΦ_meas : Measurable fun ω : Ωp => s.sup' hs (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px|) := by
        refine sup'_meas_ω (fun f (ω : Ωp) =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px|) ?_
        intro f hf
        exact ((hZ_meas f hf).sub measurable_const).abs
      have hΦ_bound : ∀ ω : Ωp, s.sup' hs (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px|)
          ≤ 2 * (2 * (2 * β * b1)) := by
        intro ω
        refine (Finset.sup'_le_iff hs _).mpr ?_
        intro f hf
        have h1 := hZ_bound f hf ω
        have h2 := hM_bound f hf
        have h3 := habs_sub
          (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j)))
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px)
        linarith
      have hΦ_nonneg : ∀ ω : Ωp, (0:ℝ) ≤ s.sup' hs (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px|) := by
        intro ω
        have hne := hs
        obtain ⟨f₀, hf₀⟩ := hne
        exact le_trans (abs_nonneg _) ((Finset.le_sup'_iff hs).mpr ⟨f₀, hf₀, le_rfl⟩)
      have hΦ_int : Integrable (fun ω : Ωp => s.sup' hs (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px|)) μ := by
        refine Integrable.of_bound hΦ_meas.aestronglyMeasurable (2 * (2 * (2 * β * b1))) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg ω)]
        exact hΦ_bound ω
      let Fs := {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}
      let T : Fin n → Fin m → Fs → Ωp → ℝ :=
        fun i j f ω => wgt i (X ω i j) * (f.1 (X ω i j) - f0 (X ω i j))
      let Z : Fs → Ωp → ℝ := fun f ω =>
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, T i j f ω
      let Mf : Fs → ℝ := fun f => (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, wgt i x * (f.1 x - f0 x) ∂Px
      let Φ : Ωp → ℝ := fun ω => s.sup' hs (fun f => |Z f ω - Mf f|)
      let Dt : Fs → Ωp → Ωp → ℝ := fun f ω ω' =>
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (T i j f ω - T i j f ω')
      let Pair : Ωp → Ωp → ℝ := fun ω ω' => s.sup' hs (fun f => |Dt f ω ω'|)
      have hDZe : ∀ (f : Fs) (ω ω' : Ωp), Dt f ω ω' = Z f ω - Z f ω' := by
        intro f ω ω'
        show ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (T i j f ω - T i j f ω')
          = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, T i j f ω
            - ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, T i j f ω'
        simp only [Finset.sum_sub_distrib, mul_sub]
      have hΦle : ∀ ω : Ωp, Φ ω ≤ ∫ ω', Pair ω ω' ∂μ := by
        intro ω
        show s.sup' hs (fun f => |Z f ω - Mf f|)
          ≤ ∫ ω', s.sup' hs (fun f => |Dt f ω ω'|) ∂μ
        refine (Finset.sup'_le_iff hs _).mpr ?_
        intro f hf
        have hMf : Mf f = ∫ ω', Z f ω' ∂μ := hcenter f hf
        have h1 : |Z f ω - Mf f| ≤ ∫ ω', |Z f ω - Z f ω'| ∂μ := by
          rw [hMf]
          have hsub : Z f ω - ∫ ω', Z f ω' ∂μ = ∫ ω', (Z f ω - Z f ω') ∂μ := by
            have hconst : ∫ ω' : Ωp, Z f ω ∂μ = Z f ω := by
              simp [hμ.measure_univ]
            rw [integral_sub (integrable_const (Z f ω)) (hZ_int f hf), hconst]
          rw [hsub]
          exact abs_integral_le_integral_abs
        refine le_trans h1 ?_
        have hb : ∀ ω' : Ωp, |Z f ω - Z f ω'| ≤ Pair ω ω' := by
          intro ω'
          show |Z f ω - Z f ω'| ≤ s.sup' hs (fun f => |Dt f ω ω'|)
          rw [← hDZe f ω ω']
          exact (Finset.le_sup'_iff hs).mpr ⟨f, hf, le_rfl⟩
        refine integral_mono ((integrable_const _).sub (hZ_int f hf)).abs ?_ hb
        refine Integrable.of_bound ?_ (2 * (2 * (2 * β * b1))) ?_
        · refine (sup'_meas_ω (fun f (ω' : Ωp) => |Dt f ω ω'|) ?_).aestronglyMeasurable
          intro f hf'
          show Measurable fun ω' : Ωp =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (T i j f ω - T i j f ω')|
          refine (measurable_const.mul ?_).abs
          refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
          refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) (fun j _ => ?_)
          exact measurable_const.sub (hterm_meas f hf' i j)
        · filter_upwards with ω'
          rw [Real.norm_eq_abs, abs_of_nonneg (hPair_nonneg (ω, ω'))]
          exact hPair_bound (ω, ω')
      have hstep1 : ∫ ω, Φ ω ∂μ ≤ ∫ ω, ∫ ω', Pair ω ω' ∂μ ∂μ :=
        integral_mono hΦ_int hPair_int.integral_prod_left (fun ω => hΦle ω)
      let gg : Fin n → Fin m → Fs → 𝒳 → ℝ := fun i j f x => wgt i x * (f.1 x - f0 x)
      let Qa : (Fin n → Fin m → Bool) → Ωp → ℝ := fun σ ω =>
        s.sup' hs (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)|)
      let Ψ : Ωp → ℝ := fun ω =>
        (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, Qa σ ω
      let Tw : (Fin n → Fin m → Bool) → Ωp → Ωp → ℝ := fun σ ω ω' =>
        s.sup' hs (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (gg i j f (X ω i j) - gg i j f (X ω' i j))|)
      let Qp : ((Fin n × Fin m) → 𝒳 × 𝒳) → Fs → ℝ := fun y f =>
        ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          (gg i j f (y (i, j)).1 - gg i j f (y (i, j)).2)
      let G : ((Fin n × Fin m) → 𝒳 × 𝒳) → ℝ := fun y => s.sup' hs (fun f => |Qp y f|)
      have hsgn1 : ∀ b : Bool, |repeatedMeasuresRademacherSign b| = 1 := by
        intro b
        cases b
        · simp [repeatedMeasuresRademacherSign]
        · simp [repeatedMeasuresRademacherSign]
      have hggabs : ∀ (f : Fs), f ∈ s → ∀ (i : Fin n) (j : Fin m) (x : 𝒳),
          |gg i j f x| ≤ 2 * (2 * β * b1) := by
        intro f hf i j x
        show |wgt i x * (f.1 x - f0 x)| ≤ 2 * (2 * β * b1)
        rw [abs_mul]
        have h1 : |wgt i x| ≤ β := hw_bound i x
        have h2 : |f.1 x - f0 x| ≤ 2 * b1 := hψ_bound f hf x
        have h3 : |wgt i x| * |f.1 x - f0 x| ≤ β * (2 * b1) :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
        nlinarith [h3, hβ, hb1_pos]
      have hggdiff : ∀ (f : Fs), f ∈ s → ∀ (i : Fin n) (j : Fin m) (x x' : 𝒳),
          |gg i j f x - gg i j f x'| ≤ 2 * (2 * (2 * β * b1)) := by
        intro f hf i j x x'
        have hx := hggabs f hf i j x
        have hx' := hggabs f hf i j x'
        have h := habs_sub (gg i j f x) (gg i j f x')
        linarith
      have hQam : ∀ σ : Fin n → Fin m → Bool, Measurable (Qa σ) := by
        intro σ
        refine sup'_meas_ω (fun f (ω : Ωp) => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)|) ?_
        intro f hf
        refine (measurable_const.mul ?_).abs
        refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
        refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) (fun j _ => ?_)
        exact measurable_const.mul (hterm_meas f hf i j)
      have hQab : ∀ (σ : Fin n → Fin m → Bool) (ω : Ωp), |Qa σ ω| ≤ 2 * (2 * (2 * β * b1)) := by
        intro σ ω
        have hnn : (0:ℝ) ≤ s.sup' hs (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)|) := by
          have hne := hs
          obtain ⟨f₀, hf₀⟩ := hne
          exact le_trans (abs_nonneg _) ((Finset.le_sup'_iff hs).mpr ⟨f₀, hf₀, le_rfl⟩)
        show |s.sup' hs (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)|)| ≤ 2 * (2 * (2 * β * b1))
        rw [abs_of_nonneg hnn]
        refine (Finset.sup'_le_iff hs _).mpr ?_
        intro f hf
        rw [abs_mul, abs_of_nonneg hnm_inv_nonneg]
        have hsum : |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)|
            ≤ (n : ℝ) * ((m : ℝ) * (2 * (2 * β * b1))) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          refine le_trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)) ?_
          have h1 : ∀ (i : Fin n) (j : Fin m),
              |repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)| ≤ 2 * (2 * β * b1) := by
            intro i j
            rw [abs_mul, hsgn1, one_mul]
            exact hterm_bound f hf i j ω
          calc ∑ i : Fin n, ∑ j : Fin m, |repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)|
              ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * (2 * β * b1)) :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h1 i j))
            _ = (n : ℝ) * ((m : ℝ) * (2 * (2 * β * b1))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)|
            ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * ((m : ℝ) * (2 * (2 * β * b1)))) :=
              mul_le_mul_of_nonneg_left hsum hnm_inv_nonneg
          _ = 2 * (2 * β * b1) := by field_simp
          _ ≤ 2 * (2 * (2 * β * b1)) := by nlinarith [hb1_pos, hβ]
      have hQale : ∀ (σ : Fin n → Fin m → Bool) (ω : Ωp), Qa σ ω ≤ 2 * (2 * (2 * β * b1)) :=
        fun σ ω => le_trans (le_abs_self _) (hQab σ ω)
      have hQaint : ∀ σ : Fin n → Fin m → Bool, Integrable (Qa σ) μ := by
        intro σ
        refine Integrable.of_bound (hQam σ).aestronglyMeasurable (2 * (2 * (2 * β * b1))) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact hQab σ ω
      have hΨm : Measurable Ψ :=
        measurable_const.mul (Finset.measurable_sum Finset.univ (fun σ _ => hQam σ))
      have hΨab : ∀ ω : Ωp, |Ψ ω| ≤ 2 * (2 * (2 * β * b1)) := by
        intro ω
        show |(Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, Qa σ ω| ≤ 2 * (2 * (2 * β * b1))
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hnn2 : (0:ℝ) ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ) := Nat.cast_nonneg _
        have hcardpos : (0:ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := Fin n → Fin m → Bool)
        have hsum : |∑ σ : Fin n → Fin m → Bool, Qa σ ω| ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * (2 * (2 * β * b1))) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          refine le_trans (Finset.sum_le_sum (fun σ _ => hQab σ ω)) ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * |∑ σ : Fin n → Fin m → Bool, Qa σ ω|
            ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ((Fintype.card (Fin n → Fin m → Bool) : ℝ) * (2 * (2 * (2 * β * b1)))) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnn2)
          _ = 2 * (2 * (2 * β * b1)) := by field_simp
      have hΨint : Integrable Ψ μ := by
        refine Integrable.of_bound hΨm.aestronglyMeasurable (2 * (2 * (2 * β * b1))) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact hΨab ω
      have hGmm : Measurable G := by
        show Measurable (fun y : (Fin n × Fin m) → 𝒳 × 𝒳 => s.sup' hs (fun f => |Qp y f|))
        have h := Finset.measurable_sup' (δ := (Fin n × Fin m) → 𝒳 × 𝒳) (α := ℝ) hs
          (f := fun f (y : (Fin n × Fin m) → 𝒳 × 𝒳) => |Qp y f|) ?_
        · rw [show (fun y : (Fin n × Fin m) → 𝒳 × 𝒳 => s.sup' hs (fun f => |Qp y f|))
              = s.sup' hs (fun f (y : (Fin n × Fin m) → 𝒳 × 𝒳) => |Qp y f|) from by
            funext y
            exact (Finset.sup'_apply hs (fun f (y : (Fin n × Fin m) → 𝒳 × 𝒳) => |Qp y f|) y).symm]
          exact h
        · intro f hf
          refine (measurable_const.mul ?_).abs
          refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
          refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) (fun j _ => ?_)
          have hg : Measurable (gg i j f) := (hw_meas i).mul (hψ_meas f hf)
          have hy : Measurable fun y : (Fin n × Fin m) → 𝒳 × 𝒳 => y (i, j) := measurable_pi_apply (i, j)
          exact (hg.comp hy.fst).sub (hg.comp hy.snd)
      have hGbound : ∀ y : (Fin n × Fin m) → 𝒳 × 𝒳, |G y| ≤ 2 * (2 * (2 * β * b1)) := by
        intro y
        have hnn : (0:ℝ) ≤ s.sup' hs (fun f => |Qp y f|) := by
          have hne := hs
          obtain ⟨f₀, hf₀⟩ := hne
          exact le_trans (abs_nonneg _) ((Finset.le_sup'_iff hs).mpr ⟨f₀, hf₀, le_rfl⟩)
        show |s.sup' hs (fun f => |Qp y f|)| ≤ 2 * (2 * (2 * β * b1))
        rw [abs_of_nonneg hnn]
        refine (Finset.sup'_le_iff hs _).mpr ?_
        intro f hf
        have hsum : |∑ i : Fin n, ∑ j : Fin m, (gg i j f (y (i, j)).1 - gg i j f (y (i, j)).2)|
            ≤ (n : ℝ) * ((m : ℝ) * (2 * (2 * (2 * β * b1)))) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          refine le_trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)) ?_
          calc ∑ i : Fin n, ∑ j : Fin m, |gg i j f (y (i, j)).1 - gg i j f (y (i, j)).2|
              ≤ ∑ i : Fin n, ∑ j : Fin m, (2 * (2 * (2 * β * b1))) :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hggdiff f hf i j (y (i, j)).1 (y (i, j)).2))
            _ = (n : ℝ) * ((m : ℝ) * (2 * (2 * (2 * β * b1)))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        rw [abs_mul, abs_of_nonneg hnm_inv_nonneg]
        calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, (gg i j f (y (i, j)).1 - gg i j f (y (i, j)).2)|
            ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * ((m : ℝ) * (2 * (2 * (2 * β * b1))))) :=
              mul_le_mul_of_nonneg_left hsum hnm_inv_nonneg
          _ = 2 * (2 * (2 * β * b1)) := by field_simp
      have hp0 : ∀ (ω ω' : Ωp),
          G (fun p : Fin n × Fin m => (X ω p.1 p.2, X ω' p.1 p.2)) = Pair ω ω' := by
        intro ω ω'
        exact Finset.sup'_congr hs rfl (fun f hf => rfl)
      have hswap2 : ∀ (ε : Bool) (g' : 𝒳 → ℝ) (a b : 𝒳),
          g' (if ε = true then (a, b) else (b, a)).1 - g' (if ε = true then (a, b) else (b, a)).2
            = repeatedMeasuresRademacherSign ε * (g' a - g' b) := by
        intro ε g' a b
        cases ε
        · show g' b - g' a = repeatedMeasuresRademacherSign false * (g' a - g' b)
          rw [show repeatedMeasuresRademacherSign false = -1 from rfl]
          ring
        · show g' a - g' b = repeatedMeasuresRademacherSign true * (g' a - g' b)
          rw [show repeatedMeasuresRademacherSign true = 1 from rfl]
          ring
      have hpe : ∀ (σ : Fin n → Fin m → Bool) (ω ω' : Ωp),
          G (fun p : Fin n × Fin m =>
            if σ p.1 p.2 = true then (X ω p.1 p.2, X ω' p.1 p.2) else (X ω' p.1 p.2, X ω p.1 p.2)) = Tw σ ω ω' := by
        intro σ ω ω'
        have hQ : ∀ f : Fs,
            Qp (fun p : Fin n × Fin m =>
              if σ p.1 p.2 = true then (X ω p.1 p.2, X ω' p.1 p.2) else (X ω' p.1 p.2, X ω p.1 p.2)) f
              = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (gg i j f (X ω i j) - gg i j f (X ω' i j)) := by
          intro f
          show ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (gg i j f ((if σ i j = true then (X ω i j, X ω' i j) else (X ω' i j, X ω i j))).1
                - gg i j f ((if σ i j = true then (X ω i j, X ω' i j) else (X ω' i j, X ω i j))).2)
              = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (gg i j f (X ω i j) - gg i j f (X ω' i j))
          congr 1
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
            (fun j _ => hswap2 (σ i j) (gg i j f) (X ω i j) (X ω' i j)))
        exact Finset.sup'_congr hs rfl (fun f hf => by rw [hQ f])
      have hTwle : ∀ (σ : Fin n → Fin m → Bool) (ω ω' : Ωp), Tw σ ω ω' ≤ Qa σ ω + Qa σ ω' := by
        intro σ ω ω'
        refine (Finset.sup'_le_iff hs _).mpr ?_
        intro f hf
        have hA : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)| ≤ Qa σ ω :=
          (Finset.le_sup'_iff hs).mpr ⟨f, hf, le_rfl⟩
        have hB : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω' i j)| ≤ Qa σ ω' :=
          (Finset.le_sup'_iff hs).mpr ⟨f, hf, le_rfl⟩
        have hexp : ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (gg i j f (X ω i j) - gg i j f (X ω' i j))
            = ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω i j)
              - ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * gg i j f (X ω' i j) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hexp]
        exact le_trans (habs_sub _ _) (add_le_add hA hB)
      have hexch : ∀ σ : Fin n → Fin m → Bool,
          ∫ ω, ∫ ω', Tw σ ω ω' ∂μ ∂μ = ∫ ω, ∫ ω', Pair ω ω' ∂μ ∂μ := by
        intro σ
        have hTw_int : Integrable (fun z : Ωp × Ωp => Tw σ z.1 z.2) (μ.prod μ) := by
          refine Integrable.of_bound ?_ (2 * (2 * (2 * (2 * β * b1)))) ?_
          · refine (sup'_meas_prod (fun f (z : Ωp × Ωp) => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (gg i j f (X z.1 i j) - gg i j f (X z.2 i j))|) ?_).aestronglyMeasurable
            intro f hf
            refine (measurable_const.mul ?_).abs
            refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
            refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) (fun j _ => ?_)
            exact measurable_const.mul (ha_diff_meas f hf i j)
          · filter_upwards with z
            have hnn : (0:ℝ) ≤ Tw σ z.1 z.2 := by
              have hne := hs
              obtain ⟨f₀, hf₀⟩ := hne
              exact le_trans (abs_nonneg _) ((Finset.le_sup'_iff hs).mpr ⟨f₀, hf₀, le_rfl⟩)
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
            linarith [hTwle σ z.1 z.2, hQale σ z.1, hQale σ z.2]
        have hch := statopia_math_node_394686952_30c8121a (ι := Fin n × Fin m) Px hPx μ hμ
          (fun ω (p : Fin n × Fin m) => X ω p.1 p.2) (fun p => σ p.1 p.2)
          (fun p => hX_meas p) hX_indep hX_law
        have hI0 : Integrable (fun z : Ωp × Ωp =>
            G (fun p : Fin n × Fin m => (X z.1 p.1 p.2, X z.2 p.1 p.2))) (μ.prod μ) := hPair_int
        have hIε : Integrable (fun z : Ωp × Ωp => G (fun p : Fin n × Fin m =>
            if σ p.1 p.2 = true then (X z.1 p.1 p.2, X z.2 p.1 p.2)
            else (X z.2 p.1 p.2, X z.1 p.1 p.2))) (μ.prod μ) := by
          have hfeq : (fun z : Ωp × Ωp => G (fun p : Fin n × Fin m =>
              if σ p.1 p.2 = true then (X z.1 p.1 p.2, X z.2 p.1 p.2)
              else (X z.2 p.1 p.2, X z.1 p.1 p.2))) = (fun z : Ωp × Ωp => Tw σ z.1 z.2) :=
            funext (fun z => hpe σ z.1 z.2)
          rw [hfeq]
          exact hTw_int
        have hkey := hch.2.2.2.2.2 G hGmm hIε hI0
        have e0 : ∫ z : Ωp × Ωp, G (fun p : Fin n × Fin m => (X z.1 p.1 p.2, X z.2 p.1 p.2)) ∂(μ.prod μ)
            = ∫ ω, ∫ ω', Pair ω ω' ∂μ ∂μ := by
          rw [show (∫ z : Ωp × Ωp, G (fun p : Fin n × Fin m => (X z.1 p.1 p.2, X z.2 p.1 p.2)) ∂(μ.prod μ))
              = (∫ ω, ∫ ω', G (fun p : Fin n × Fin m => (X ω p.1 p.2, X ω' p.1 p.2)) ∂μ ∂μ) from
            integral_prod (fun (z : Ωp × Ωp) => G (fun p : Fin n × Fin m => (X z.1 p.1 p.2, X z.2 p.1 p.2))) hI0]
        have e1 : ∫ z : Ωp × Ωp, G (fun p : Fin n × Fin m =>
              if σ p.1 p.2 = true then (X z.1 p.1 p.2, X z.2 p.1 p.2)
              else (X z.2 p.1 p.2, X z.1 p.1 p.2)) ∂(μ.prod μ)
            = ∫ ω, ∫ ω', Tw σ ω ω' ∂μ ∂μ := by
          rw [show (∫ z : Ωp × Ωp, G (fun p : Fin n × Fin m =>
                if σ p.1 p.2 = true then (X z.1 p.1 p.2, X z.2 p.1 p.2)
                else (X z.2 p.1 p.2, X z.1 p.1 p.2)) ∂(μ.prod μ))
              = (∫ ω, ∫ ω', G (fun p : Fin n × Fin m =>
                if σ p.1 p.2 = true then (X ω p.1 p.2, X ω' p.1 p.2)
                else (X ω' p.1 p.2, X ω p.1 p.2)) ∂μ ∂μ) from
            integral_prod (fun (z : Ωp × Ωp) => G (fun p : Fin n × Fin m =>
              if σ p.1 p.2 = true then (X z.1 p.1 p.2, X z.2 p.1 p.2)
              else (X z.2 p.1 p.2, X z.1 p.1 p.2))) hIε]
          simp only [hpe]
        rw [← e1, ← e0]
        exact hkey
      have hTwint : ∀ σ : Fin n → Fin m → Bool, Integrable (fun z : Ωp × Ωp => Tw σ z.1 z.2) (μ.prod μ) := by
        intro σ
        refine Integrable.of_bound ?_ (2 * (2 * (2 * (2 * β * b1)))) ?_
        · refine (sup'_meas_prod (fun f (z : Ωp × Ωp) => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (gg i j f (X z.1 i j) - gg i j f (X z.2 i j))|) ?_).aestronglyMeasurable
          intro f hf
          refine (measurable_const.mul ?_).abs
          refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
          refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) (fun j _ => ?_)
          exact measurable_const.mul (ha_diff_meas f hf i j)
        · filter_upwards with z
          have hnn : (0:ℝ) ≤ Tw σ z.1 z.2 := by
            have hne := hs
            obtain ⟨f₀, hf₀⟩ := hne
            exact le_trans (abs_nonneg _) ((Finset.le_sup'_iff hs).mpr ⟨f₀, hf₀, le_rfl⟩)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          linarith [hTwle σ z.1 z.2, hQale σ z.1, hQale σ z.2]
      have hcardpos : (0:ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Fin n → Fin m → Bool)
      have hcardne : ((Fintype.card (Fin n → Fin m → Bool) : ℝ)) ≠ 0 := ne_of_gt hcardpos
      have hpt : ∀ (ω ω' : Ωp),
          (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, Tw σ ω ω'
            ≤ Ψ ω + Ψ ω' := by
        intro ω ω'
        have h1 : ∑ σ : Fin n → Fin m → Bool, Tw σ ω ω'
            ≤ ∑ σ : Fin n → Fin m → Bool, (Qa σ ω + Qa σ ω') :=
          Finset.sum_le_sum (fun σ _ => hTwle σ ω ω')
        rw [Finset.sum_add_distrib] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (Fin n → Fin m → Bool))))
        have h4 : (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ((∑ σ : Fin n → Fin m → Bool, Qa σ ω) + ∑ σ : Fin n → Fin m → Bool, Qa σ ω')
              = Ψ ω + Ψ ω' := by
          rw [mul_add]
        exact le_trans h2 (le_of_eq h4)
      have hAint2 : Integrable (fun z : Ωp × Ωp => ∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) (μ.prod μ) := by
        simpa using integrable_finset_sum (s := Finset.univ)
          (f := fun σ (z : Ωp × Ωp) => Tw σ z.1 z.2) (fun σ _ => hTwint σ)
      have hAint : Integrable (fun z : Ωp × Ωp =>
          ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2)) (μ.prod μ) :=
        hAint2.const_mul _
      have hBint : Integrable (fun z : Ωp × Ωp => Ψ z.1 + Ψ z.2) (μ.prod μ) := by
        have h1 : Integrable (fun z : Ωp × Ωp => Ψ z.1) (μ.prod μ) := by
          refine Integrable.of_bound (hΨm.comp measurable_fst).aestronglyMeasurable (2 * (2 * (2 * β * b1))) ?_
          filter_upwards with z
          rw [Real.norm_eq_abs]
          exact hΨab z.1
        have h2 : Integrable (fun z : Ωp × Ωp => Ψ z.2) (μ.prod μ) := by
          refine Integrable.of_bound (hΨm.comp measurable_snd).aestronglyMeasurable (2 * (2 * (2 * β * b1))) ?_
          filter_upwards with z
          rw [Real.norm_eq_abs]
          exact hΨab z.2
        exact h1.add h2
      have hPairAvg : ∫ ω, ∫ ω', Pair ω ω' ∂μ ∂μ
          = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool, ∫ ω, ∫ ω', Tw σ ω ω' ∂μ ∂μ := by
        have hsumeq : (∑ σ : Fin n → Fin m → Bool, ∫ ω, ∫ ω', Tw σ ω ω' ∂μ ∂μ)
            = ∑ σ : Fin n → Fin m → Bool, ∫ ω, ∫ ω', Pair ω ω' ∂μ ∂μ :=
          Finset.sum_congr rfl (fun σ _ => hexch σ)
        rw [hsumeq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcardne, one_mul]
      have hstep1p : ∀ σ : Fin n → Fin m → Bool,
          ∫ ω, ∫ ω', Tw σ ω ω' ∂μ ∂μ = ∫ z : Ωp × Ωp, Tw σ z.1 z.2 ∂(μ.prod μ) := by
        intro σ
        rw [show (∫ z : Ωp × Ωp, Tw σ z.1 z.2 ∂(μ.prod μ))
            = (∫ ω, ∫ ω', Tw σ ω ω' ∂μ ∂μ) from
          integral_prod (fun (z : Ωp × Ωp) => Tw σ z.1 z.2) (hTwint σ)]
      have hstep2p : (∑ σ : Fin n → Fin m → Bool, ∫ z : Ωp × Ωp, Tw σ z.1 z.2 ∂(μ.prod μ))
          = ∫ z : Ωp × Ωp, (∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) ∂(μ.prod μ) := by
        rw [← integral_finset_sum]
        intro σ _
        exact hTwint σ
      have hstep3p : (∫ z : Ωp × Ωp, (∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) ∂(μ.prod μ))
          = ∫ ω, ∫ ω', (∑ σ : Fin n → Fin m → Bool, Tw σ ω ω') ∂μ ∂μ := by
        rw [show (∫ z : Ωp × Ωp, (∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) ∂(μ.prod μ))
            = (∫ ω, ∫ ω', (∑ σ : Fin n → Fin m → Bool, Tw σ ω ω') ∂μ ∂μ) from
          integral_prod (fun (z : Ωp × Ωp) => ∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) hAint2]
      have hprodA : ∫ ω, ∫ ω', ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, Tw σ ω ω') ∂μ ∂μ
          = ∫ z : Ωp × Ωp, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) ∂(μ.prod μ) := by
        rw [show (∫ z : Ωp × Ωp, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) ∂(μ.prod μ))
            = (∫ ω, ∫ ω', ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
                ∑ σ : Fin n → Fin m → Bool, Tw σ ω ω') ∂μ ∂μ) from
          integral_prod (fun (z : Ωp × Ωp) => ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2)) hAint]
      have hprodB : ∫ ω, ∫ ω', (Ψ ω + Ψ ω') ∂μ ∂μ = ∫ z : Ωp × Ωp, (Ψ z.1 + Ψ z.2) ∂(μ.prod μ) := by
        rw [show (∫ z : Ωp × Ωp, (Ψ z.1 + Ψ z.2) ∂(μ.prod μ))
            = (∫ ω, ∫ ω', (Ψ ω + Ψ ω') ∂μ ∂μ) from
          integral_prod (fun (z : Ωp × Ωp) => Ψ z.1 + Ψ z.2) hBint]
      have hmonoP : ∫ z : Ωp × Ωp,
            ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2)
              ∂(μ.prod μ)
          ≤ ∫ z : Ωp × Ωp, (Ψ z.1 + Ψ z.2) ∂(μ.prod μ) :=
        integral_mono hAint hBint (fun z => hpt z.1 z.2)
      have hPairAvg2 : ∫ ω, ∫ ω', Pair ω ω' ∂μ ∂μ
          = ∫ z : Ωp × Ωp, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) ∂(μ.prod μ) := by
        have hs1 : (∑ σ : Fin n → Fin m → Bool, ∫ ω, ∫ ω', Tw σ ω ω' ∂μ ∂μ)
            = ∫ z : Ωp × Ωp, (∑ σ : Fin n → Fin m → Bool, Tw σ z.1 z.2) ∂(μ.prod μ) := by
          rw [Finset.sum_congr rfl (fun σ _ => hstep1p σ), hstep2p]
        rw [hPairAvg, hs1]
        exact (integral_const_mul _ _).symm
      have hfub : ∫ ω, ∫ ω', (Ψ ω + Ψ ω') ∂μ ∂μ = 2 * ∫ ω, Ψ ω ∂μ := by
        have hinner : ∀ ω : Ωp, ∫ ω', (Ψ ω + Ψ ω') ∂μ = Ψ ω + ∫ ω', Ψ ω' ∂μ := by
          intro ω
          rw [integral_add (integrable_const (Ψ ω)) hΨint]
          have hc : ∫ ω' : Ωp, Ψ ω ∂μ = Ψ ω := by simp [hμ.measure_univ]
          rw [hc]
        simp only [hinner]
        rw [integral_add hΨint (integrable_const _)]
        have hc : ∫ _ : Ωp, (∫ ω', Ψ ω' ∂μ) ∂μ = ∫ ω', Ψ ω' ∂μ := by simp [hμ.measure_univ]
        rw [hc]
        ring
      have hFinal : ∫ ω, Φ ω ∂μ ≤ 2 * ∫ ω, Ψ ω ∂μ := by
        refine le_trans hstep1 ?_
        rw [hPairAvg2]
        refine le_trans hmonoP ?_
        rw [← hprodB, hfub]
      simpa only [Φ, Ψ, Qa, Z, Mf, T, gg, mul_assoc] using hFinal
    exact hmain (fun i x => (SignType.sign (u i x) : ℝ) * min |u i x| β) hW_meas hW_bound
  · simp [dif_neg hs]
  /- @proof-region region.target-node.session.6370caa0b5a5be18 end -/

end

end Statlib.Imported

