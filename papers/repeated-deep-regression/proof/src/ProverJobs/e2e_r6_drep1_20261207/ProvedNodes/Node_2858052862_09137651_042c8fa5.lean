import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_117693495_24596a49_4ec6c798
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1434212044_5e35fae7_1c7a1c1b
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
theorem statopia_math_node_2858052862_09137651 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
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
    (Ms : ℝ)
    (hMs : ∀ u : Fin n → 𝒳 → ℝ, (∀ i : Fin n, Measurable (u i)) →
      (∫ xarr : Fin n → Fin m → 𝒳,
        (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |((n : ℝ) * (m : ℝ))⁻¹ *
              (∑ i : Fin n, ∑ j : Fin m,
                (Real.sign (u i (xarr i j)) * min |u i (xarr i j)| β) *
                  (g.1 (xarr i j) - f0 (xarr i j)))
            - (n : ℝ)⁻¹ *
              (∑ i : Fin n,
                ∫ x, (Real.sign (u i x) * min |u i x| β) * (g.1 x - f0 x) ∂Px)|
            / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + Rr)) ∂(μ.map X)) ≤ Ms),
    MeasurableSet {ω : Ωp |
        (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |((n : ℝ) * (m : ℝ))⁻¹ *
              (∑ i : Fin n, ∑ j : Fin m,
                (Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                  (g.1 (X ω i j) - f0 (X ω i j)))
            - (n : ℝ)⁻¹ *
              (∑ i : Fin n,
                ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (g.1 x - f0 x) ∂Px)|
            / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + Rr)) ≤
          2 * Ms + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ)))
            + 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ))} ∧
      1 - Real.exp (-t) ≤
        μ.real {ω : Ωp |
          (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
            |((n : ℝ) * (m : ℝ))⁻¹ *
                (∑ i : Fin n, ∑ j : Fin m,
                  (Real.sign (U ω i (X ω i j)) * min |U ω i (X ω i j)| β) *
                    (g.1 (X ω i j) - f0 (X ω i j)))
              - (n : ℝ)⁻¹ *
                (∑ i : Fin n,
                  ∫ x, (Real.sign (U ω i x) * min |U ω i x| β) * (g.1 x - f0 x) ∂Px)|
              / ((∫ x, (g.1 x - f0 x) ^ 2 ∂Px) + Rr)) ≤
            2 * Ms + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ)))
              + 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ))} := by
  /- @proof-region region.target-node.session.485c9830e0d28088 begin -/
  intro 𝒳 _ _ Px _ 𝓕 hF_meas f0 b1 hb1 hf0_meas hf0_bound hF_bound n m hn hm Ωp _ μ _ b2 b3 X U ε Y hmodel S hS_countable hS_subset β hβ t ht Rr hRr Ms hMs
  have hFib : ∀ (u : Fin n → 𝒳 → ℝ), (∀ i : Fin n, Measurable (u i)) →
      Measurable (fun xarr : Fin n → Fin m → 𝒳 =>
          (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (Real.sign (u i (xarr i j)) * min (|u i (xarr i j)|) β) *
                    (g.1 (xarr i j) - f0 (xarr i j))
              - (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ∫ x : 𝒳, (Real.sign (u i x) * min (|u i x|) β) * (g.1 x - f0 x) ∂Px|
            / (integratedSquaredError Px g.1 f0 + Rr))) ∧
        1 - Real.exp (-t) ≤
          (μ.map X).real {xarr : Fin n → Fin m → 𝒳 |
            (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
              |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ i : Fin n, ∑ j : Fin m,
                    (Real.sign (u i (xarr i j)) * min (|u i (xarr i j)|) β) *
                      (g.1 (xarr i j) - f0 (xarr i j))
                - (n : ℝ)⁻¹ * ∑ i : Fin n,
                    ∫ x : 𝒳, (Real.sign (u i x) * min (|u i x|) β) * (g.1 x - f0 x) ∂Px|
              / (integratedSquaredError Px g.1 f0 + Rr))
            ≤ 2 * Ms + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ)))
                + 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ))} := by
    intro u hu
    have hC := statopia_math_node_117693495_24596a49 (𝒳 := 𝒳) Px 𝓕 hF_meas f0 b1 hb1 hf0_meas
      hf0_bound hF_bound n m hn hm (Ωp := Ωp) μ b2 b3 X U ε Y hmodel S hS_countable hS_subset β hβ
      t ht Rr hRr u hu
    obtain ⟨hmeasC, -, -, hineqC⟩ := hC
    have hInt := hMs u hu
    refine ⟨hmeasC, ?_⟩
    refine le_trans hineqC (measureReal_mono ?_)
    intro xarr hx
    simp only [integratedSquaredError, Set.mem_setOf_eq] at hx hInt ⊢
    linarith [hx, hInt]
  obtain ⟨hYm, hYmeas, hXmeas, hUint, hUmean, hUiid, hUlaw, hUcont, hjoint, hjoint2, hUabs,
    hcross, hXiid, hXlaw, hb2nn, hUmeas2, hUexp1, hUexp2, hUzero, hEiid, hEmeas, hEint, hEmean,
    hb3nn, hEexp1, hEexp2, hEzero, hI⟩ := hmodel
  have hpathmeas : ∀ (ω : Ωp) (i : Fin n), Measurable (fun x : 𝒳 => U ω i x) := by
    intro ω i
    have hpair : Measurable (fun x : 𝒳 => (ω, x)) := by measurability
    exact (hjoint i).comp hpair
  have hAe : ∀ᵐ ω ∂μ,
      1 - Real.exp (-t) ≤
        (μ.map X).real {xarr : Fin n → Fin m → 𝒳 |
          (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (Real.sign (U ω i (xarr i j)) * min (|U ω i (xarr i j)|) β) *
                    (g.1 (xarr i j) - f0 (xarr i j))
              - (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ∫ x : 𝒳, (Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x) ∂Px|
            / (integratedSquaredError Px g.1 f0 + Rr))
          ≤ 2 * Ms + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ)))
              + 35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ))} := by
    refine Filter.Eventually.of_forall (fun ω => ?_)
    exact (hFib (fun i x => U ω i x) (fun i => hpathmeas ω i)).2
  have hsign_abs : ∀ y : ℝ, |Real.sign y| ≤ 1 := by
    intro y
    obtain hs | hs0 | hs1 := Real.sign_apply_eq y
    · rw [hs]; norm_num
    · rw [hs0]; norm_num
    · rw [hs1]; norm_num
  have hIntMeas : ∀ (i : Fin n) (g : {g : 𝒳 → ℝ // g ∈ S}),
      Measurable (fun ω : Ωp =>
        ∫ x : 𝒳, (Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x) ∂Px) := by
    intro i g
    have hg : Measurable g.1 := hF_meas g.1 (hS_subset g.2)
    have h_meas : Measurable (fun q : Ωp × 𝒳 =>
        (Real.sign (U q.1 i q.2) * min (|U q.1 i q.2|) β) * (g.1 q.2 - f0 q.2)) := by
      have h1 : Measurable (fun q : Ωp × 𝒳 => U q.1 i q.2) := hjoint i
      have h2 : Measurable (fun q : Ωp × 𝒳 => g.1 q.2) := hg.comp measurable_snd
      have h3 : Measurable (fun q : Ωp × 𝒳 => f0 q.2) := hf0_meas.comp measurable_snd
      have hsgn : Measurable (fun q : Ωp × 𝒳 => Real.sign (U q.1 i q.2)) := by
        have heq : (fun q : Ωp × 𝒳 => Real.sign (U q.1 i q.2))
            = fun q => if U q.1 i q.2 < 0 then (-1 : ℝ) else if U q.1 i q.2 = 0 then 0 else 1 := by
          funext q
          rcases lt_trichotomy (U q.1 i q.2) 0 with h | h | h
          · rw [Real.sign_of_neg h, if_pos h]
          · rw [h, Real.sign_zero, if_neg (lt_irrefl (0 : ℝ)), if_pos rfl]
          · rw [Real.sign_of_pos h, if_neg (not_lt.mpr h.le), if_neg h.ne']
        rw [heq]
        exact Measurable.ite (h1 measurableSet_Iio) measurable_const
          (Measurable.ite (h1 (measurableSet_singleton (0 : ℝ))) measurable_const measurable_const)
      exact (hsgn.mul (h1.abs.min measurable_const)).mul (h2.sub h3)
    have hInt : ∀ ω : Ωp, Integrable (fun x : 𝒳 =>
        (Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x)) Px := by
      intro ω
      have hx : Measurable (fun x : 𝒳 =>
          (Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x)) :=
        h_meas.comp (by measurability : Measurable (fun x : 𝒳 => (ω, x)))
      refine Integrable.of_bound hx.aestronglyMeasurable (β * (2 * b1)) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hmin : |min (|U ω i x|) β| ≤ β := by
        have h0 : (0 : ℝ) ≤ min (|U ω i x|) β := le_min (abs_nonneg _) hβ
        rw [abs_of_nonneg h0]
        exact min_le_right _ _
      have hd : |g.1 x - f0 x| ≤ 2 * b1 := by
        have h1 := abs_le.1 (hF_bound g.1 (hS_subset g.2) x)
        have h2 := abs_le.1 (hf0_bound x)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hb0 : (0 : ℝ) ≤ β := hβ
      calc |Real.sign (U ω i x)| * |min (|U ω i x|) β| * |g.1 x - f0 x|
          ≤ 1 * β * (2 * b1) := by
            apply mul_le_mul (mul_le_mul (hsign_abs _) hmin (abs_nonneg _) (by norm_num)) hd
              (abs_nonneg _) (by nlinarith [hb0, hb1.le])
        _ = β * (2 * b1) := by ring
    have heq : (fun ω : Ωp =>
          ∫ x : 𝒳, (Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x) ∂Px)
        = fun ω => (∫⁻ x : 𝒳, ENNReal.ofReal
              ((Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x)) ∂Px).toReal
            - (∫⁻ x : 𝒳, ENNReal.ofReal
              (-((Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x))) ∂Px).toReal := by
      funext ω
      exact MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hInt ω)
    rw [heq]
    have hp : Measurable (fun ω : Ωp => (∫⁻ x : 𝒳, ENNReal.ofReal
        ((Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x)) ∂Px).toReal) :=
      h_meas.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
    have hn : Measurable (fun ω : Ωp => (∫⁻ x : 𝒳, ENNReal.ofReal
        (-((Real.sign (U ω i x) * min (|U ω i x|) β) * (g.1 x - f0 x))) ∂Px).toReal) :=
      h_meas.neg.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
    exact hp.sub hn
  have hS_meas : ∀ g : 𝒳 → ℝ, g ∈ S → Measurable g := fun g hg => hF_meas g (hS_subset hg)
  have hS_bound : ∀ g : 𝒳 → ℝ, g ∈ S → ∀ x : 𝒳, |g x| ≤ b1 := fun g hg => hF_bound g (hS_subset hg)
  have hblock : MeasurableSpace.comap (fun ω : Ωp => fun i : Fin n => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))
      = ⨆ i : Fin n, MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ)) := by
    have hp1 : (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))
        = ⨆ i : Fin n, MeasurableSpace.comap (fun (f : Fin n → 𝒳 → ℝ) => f i)
            (inferInstance : MeasurableSpace (𝒳 → ℝ)) := rfl
    rw [hp1, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def]
  have hprod_le : ∀ i : Fin n,
      MeasurableSpace.prod
        (MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ)))
        (inferInstance : MeasurableSpace 𝒳)
      ≤ MeasurableSpace.prod
        (MeasurableSpace.comap (fun ω : Ωp => fun i : Fin n => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
        (inferInstance : MeasurableSpace 𝒳) := by
    intro i
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    refine sup_le_sup ?_ le_rfl
    refine MeasurableSpace.comap_mono ?_
    rw [hblock]
    exact le_iSup (fun i : Fin n => MeasurableSpace.comap (fun ω : Ωp => fun x : 𝒳 => U ω i x)
      (inferInstance : MeasurableSpace (𝒳 → ℝ))) i
  have hA0 : ∀ i : Fin n,
      Measurable[MeasurableSpace.prod
        (MeasurableSpace.comap (fun ω : Ωp => fun i : Fin n => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
        (inferInstance : MeasurableSpace 𝒳)]
        (fun p : Ωp × 𝒳 => U p.1 i p.2) := by
    intro i s hs
    exact hprod_le i ((fun p : Ωp × 𝒳 => U p.1 i p.2) ⁻¹' s) (hjoint2 i hs)
  have hdes : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : Ωp => fun i : Fin n => fun x : 𝒳 => U ω i x)
        (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
      (MeasurableSpace.comap (fun ω : Ωp => fun p : Fin n × Fin m => X ω p.1 p.2)
        (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳))) μ := by
    have h0 := hI.indep (i := (2 : Fin 3)) (j := (0 : Fin 3)) (by decide)
    simpa [triple] using h0
  have hFibre : ∀ᵐ ω ∂μ,
      1 - Real.exp (-t) ≤
        (μ.map X).real
          {xarr : Fin n → Fin m → 𝒳 |
            (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
              |repeatedMeasuresEmpiricalProcessFunctional Px f0 xarr
                  (fun (i : Fin n) (j : Fin m) =>
                    Real.sign (U ω i (xarr i j)) * min (|U ω i (xarr i j)|) β)
                  (fun (i : Fin n) (x : 𝒳) =>
                    Real.sign (U ω i x) * min (|U ω i x|) β) g.1|
                / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) ≤
          2 * Ms + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ))) +
            35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ))} := by
    simpa only [repeatedMeasuresEmpiricalProcessFunctional, integratedSquaredError] using hAe
  have hmain := statopia_math_node_1434212044_5e35fae7 (𝒳 := 𝒳) (Px := Px)
    (hPx := inferInstance) (hn := hn) (hm := hm) (μ := μ) (hμ := inferInstance) (X := X)
    (U := U) (f0 := f0) (b1 := b1) (S := S) (β := β) (Rr := Rr) (t := t)
    (c := 2 * Ms + Real.sqrt (8 * (β ^ 2 / Rr) * t / ((n : ℝ) * (m : ℝ))) +
      35 * (4 * b1 * β / Rr) * t / ((n : ℝ) * (m : ℝ)))
    (hf0 := hf0_meas) (hf0_bound := hf0_bound) (hS_count := hS_countable)
    (hS_meas := hS_meas) (hS_bound := hS_bound) (hβ := hβ) (hRr := hRr) (ht := ht)
    (hA0 := hA0) (hA1 := hXmeas) (hA2 := hjoint) (hA3 := hdes) (hA4 := hFibre)
  obtain ⟨hm1, hm2⟩ := hmain
  exact ⟨by simpa only [repeatedMeasuresEmpiricalProcessFunctional] using hm1,
    by simpa only [repeatedMeasuresEmpiricalProcessFunctional] using hm2⟩
  /- @proof-region region.target-node.session.485c9830e0d28088 end -/

end

end Statlib.Imported

