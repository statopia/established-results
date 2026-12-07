import Statlib.Nonparametric.Vocabulary.Loss
import Statlib.StatFoundation.BasicAnalysis.ENNRealBridge
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2986333853_bce48d30_9a0cd7a5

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
theorem statopia_math_node_826022766_b7f29e90 : ∀ {Ω : Type*} [MeasurableSpace Ω] {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (U : Ω → Fin n → 𝒳 → ℝ) (X : Ω → Fin n → Fin m → 𝒳)
    (hUmeas : ∀ i : Fin n, Measurable (fun p : Ω × 𝒳 => U p.1 i p.2))
    (hUslice : ∀ i : Fin n,
      letI : MeasurableSpace Ω :=
        MeasurableSpace.comap (fun ω => fun x => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ))
      Measurable (fun p : Ω × 𝒳 => U p.1 i p.2))
    (hindep : Indep
      (MeasurableSpace.comap (fun ω => fun (i : Fin n) (x : 𝒳) => U ω i x)
        (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
      (MeasurableSpace.comap (fun ω => fun (p : Fin n × Fin m) => X ω p.1 p.2)
        (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳)))
      μ)
    (hXlaw : ∀ (i : Fin n) (j : Fin m), μ.map (fun ω => X ω i j) = Px)
    (hUXmeas : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω => U ω i (X ω i j)))
    (hUXsq_int : ∀ (i : Fin n) (j : Fin m), Integrable (fun ω => (U ω i (X ω i j)) ^ 2) μ),
    ∀ (i : Fin n) (j : Fin m),
      (∀ g : Ω × 𝒳 → ℝ≥0∞,
        (letI : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => fun x => U ω i x) (inferInstance : MeasurableSpace (𝒳 → ℝ)); Measurable g) →
        ∫⁻ p, g p ∂(μ.prod Px) = ∫⁻ ω, g (ω, X ω i j) ∂μ) ∧
      (Integrable (fun p : Ω × 𝒳 => (U p.1 i p.2) ^ 2) (μ.prod Px) ∧
        ∫ p, (U p.1 i p.2) ^ 2 ∂(μ.prod Px) = ∫ ω, (U ω i (X ω i j)) ^ 2 ∂μ) := by
  /- @proof-region region.target-node.session.8b7e37acbaabf9fb begin -/
  intro Ω instΩ 𝒳 inst𝒳 μ instμ Px instPx n m hn hm U X hUmeas hUslice hindep hXlaw hUXmeas hUXsq_int i j
  letI : MeasurableSpace Ω := instΩ
  letI : MeasurableSpace 𝒳 := inst𝒳
  haveI : IsProbabilityMeasure μ := instμ
  haveI : IsProbabilityMeasure Px := instPx
  have hπ : Measurable (fun ω : Ω => fun x : 𝒳 => U ω i x) :=
    measurable_pi_iff.mpr fun x => (hUmeas i).comp (measurable_prodMk_right (y := x))
  have hmG_big : MeasurableSpace.comap (fun ω : Ω => fun x : 𝒳 => U ω i x) (inferInstance : MeasurableSpace (𝒳 → ℝ))
      ≤ MeasurableSpace.comap (fun ω : Ω => fun (i : Fin n) (x : 𝒳) => U ω i x) (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)) := by
    have hproj : Measurable (fun f : Fin n → 𝒳 → ℝ => f i) := measurable_pi_apply i
    have hle : MeasurableSpace.comap (fun f : Fin n → 𝒳 → ℝ => f i) (inferInstance : MeasurableSpace (𝒳 → ℝ))
        ≤ (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)) := measurable_iff_comap_le.mp hproj
    calc MeasurableSpace.comap (fun ω : Ω => fun x : 𝒳 => U ω i x) (inferInstance : MeasurableSpace (𝒳 → ℝ))
        = MeasurableSpace.comap (fun ω : Ω => fun (i : Fin n) (x : 𝒳) => U ω i x)
            (MeasurableSpace.comap (fun f : Fin n → 𝒳 → ℝ => f i) (inferInstance : MeasurableSpace (𝒳 → ℝ))) := by
          rw [MeasurableSpace.comap_comp]
          rfl
      _ ≤ MeasurableSpace.comap (fun ω : Ω => fun (i : Fin n) (x : 𝒳) => U ω i x) (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)) :=
          MeasurableSpace.comap_mono hle
  have hmX_big : MeasurableSpace.comap (fun ω : Ω => X ω i j) (inferInstance : MeasurableSpace 𝒳)
      ≤ MeasurableSpace.comap (fun ω : Ω => fun (p : Fin n × Fin m) => X ω p.1 p.2) (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳)) := by
    have hproj : Measurable (fun f : Fin n × Fin m → 𝒳 => f (i, j)) := measurable_pi_apply (i, j)
    have hle : MeasurableSpace.comap (fun f : Fin n × Fin m → 𝒳 => f (i, j)) (inferInstance : MeasurableSpace 𝒳)
        ≤ (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳)) := measurable_iff_comap_le.mp hproj
    calc MeasurableSpace.comap (fun ω : Ω => X ω i j) (inferInstance : MeasurableSpace 𝒳)
        = MeasurableSpace.comap (fun ω : Ω => fun (p : Fin n × Fin m) => X ω p.1 p.2)
            (MeasurableSpace.comap (fun f : Fin n × Fin m → 𝒳 => f (i, j)) (inferInstance : MeasurableSpace 𝒳)) := by
          rw [MeasurableSpace.comap_comp]
          rfl
      _ ≤ MeasurableSpace.comap (fun ω : Ω => fun (p : Fin n × Fin m) => X ω p.1 p.2) (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳)) :=
          MeasurableSpace.comap_mono hle
  have hindepG : ∀ (F : Set Ω) (B : Set 𝒳),
      @MeasurableSet Ω (MeasurableSpace.comap (fun ω : Ω => fun x : 𝒳 => U ω i x) (inferInstance : MeasurableSpace (𝒳 → ℝ))) F →
      MeasurableSet B → μ (F ∩ (fun ω => X ω i j) ⁻¹' B) = μ F * μ ((fun ω => X ω i j) ⁻¹' B) := by
    intro F B hF hB
    have hY : @MeasurableSet Ω (MeasurableSpace.comap (fun ω : Ω => X ω i j) (inferInstance : MeasurableSpace 𝒳)) ((fun ω => X ω i j) ⁻¹' B) :=
      (measurable_iff_comap_le.mpr le_rfl :
        @Measurable Ω 𝒳 (MeasurableSpace.comap (fun ω : Ω => X ω i j) (inferInstance : MeasurableSpace 𝒳)) (inferInstance : MeasurableSpace 𝒳) (fun ω => X ω i j)) hB
    have h := hindep F ((fun ω => X ω i j) ⁻¹' B) (hmG_big F hF) (hmX_big _ hY)
    simpa using h
  have hg_sq : (letI : MeasurableSpace Ω := MeasurableSpace.comap (fun ω : Ω => fun x : 𝒳 => U ω i x) (inferInstance : MeasurableSpace (𝒳 → ℝ)); Measurable (fun p : Ω × 𝒳 => ENNReal.ofReal ((U p.1 i p.2) ^ 2))) := by
    letI : MeasurableSpace Ω := MeasurableSpace.comap (fun ω : Ω => fun x : 𝒳 => U ω i x) (inferInstance : MeasurableSpace (𝒳 → ℝ))
    have h1 : Measurable (fun p : Ω × 𝒳 => U p.1 i p.2 * U p.1 i p.2) :=
      (hUslice i).mul (hUslice i)
    simpa only [pow_two] using ENNReal.measurable_ofReal.comp h1
  have core : ∀ g : Ω × 𝒳 → ℝ≥0∞,
      (letI : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => fun x => U ω i x) (inferInstance : MeasurableSpace (𝒳 → ℝ)); Measurable g) →
      ∫⁻ p, g p ∂(μ.prod Px) = ∫⁻ ω, g (ω, X ω i j) ∂μ := by
    intro g hg
    exact statopia_math_node_2986333853_bce48d30 μ Px (fun ω : Ω => fun x : 𝒳 => U ω i x) hπ
      (fun ω => X ω i j) hindepG (hXlaw i j) g hg
  have main2 : Integrable (fun p : Ω × 𝒳 => (U p.1 i p.2) ^ 2) (μ.prod Px) ∧
      ∫ p, (U p.1 i p.2) ^ 2 ∂(μ.prod Px) = ∫ ω, (U ω i (X ω i j)) ^ 2 ∂μ := by
    have hlin := core (fun p : Ω × 𝒳 => ENNReal.ofReal ((U p.1 i p.2) ^ 2)) hg_sq
    have hfinR : ∫⁻ ω, ENNReal.ofReal ((U ω i (X ω i j)) ^ 2) ∂μ
        = ENNReal.ofReal (∫ ω, (U ω i (X ω i j)) ^ 2 ∂μ) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hUXsq_int i j)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    have hlin_meas : Measurable (fun p : Ω × 𝒳 => (U p.1 i p.2) ^ 2) := by
      have h1 : Measurable (fun p : Ω × 𝒳 => U p.1 i p.2 * U p.1 i p.2) :=
        (hUmeas i).mul (hUmeas i)
      simpa only [pow_two] using h1
    have hae_meas : AEStronglyMeasurable (fun p : Ω × 𝒳 => (U p.1 i p.2) ^ 2) (μ.prod Px) :=
      hlin_meas.aestronglyMeasurable
    have hfin : ∫⁻ p, ENNReal.ofReal ((U p.1 i p.2) ^ 2) ∂(μ.prod Px) ≠ ⊤ := by
      rw [hlin, hfinR]
      exact ENNReal.ofReal_ne_top
    have hInt : Integrable (fun p : Ω × 𝒳 => (U p.1 i p.2) ^ 2) (μ.prod Px) := by
      refine ⟨hae_meas, ?_⟩
      rw [MeasureTheory.HasFiniteIntegral]
      have hnorm : ∫⁻ p, ‖(U p.1 i p.2) ^ 2‖ₑ ∂(μ.prod Px)
          = ∫⁻ p, ENNReal.ofReal ((U p.1 i p.2) ^ 2) ∂(μ.prod Px) := by
        refine lintegral_congr fun p => ?_
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hnorm]
      exact lt_top_iff_ne_top.mpr hfin
    refine ⟨hInt, ?_⟩
    have hL : ∫ p, (U p.1 i p.2) ^ 2 ∂(μ.prod Px)
        = (∫⁻ p, ENNReal.ofReal ((U p.1 i p.2) ^ 2) ∂(μ.prod Px)).toReal :=
      Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.integral_eq_lintegral_toReal_of_nonneg
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hInt
    have hR : ∫ ω, (U ω i (X ω i j)) ^ 2 ∂μ
        = (∫⁻ ω, ENNReal.ofReal ((U ω i (X ω i j)) ^ 2) ∂μ).toReal :=
      Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.integral_eq_lintegral_toReal_of_nonneg
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hUXsq_int i j)
    rw [hL, hR, hlin, hfinR, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  exact ⟨core, main2⟩
  /- @proof-region region.target-node.session.8b7e37acbaabf9fb end -/

end

end Statlib.Imported

