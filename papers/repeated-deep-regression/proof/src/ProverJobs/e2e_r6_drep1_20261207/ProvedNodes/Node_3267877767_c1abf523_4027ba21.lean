import Statlib.HypothesisTesting.Nonparametric.MannWhitney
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
theorem statopia_math_node_3267877767_c1abf523 : ∀ {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒳 : Type*} [m𝒳 : MeasurableSpace 𝒳] {Px : Measure 𝒳} [IsProbabilityMeasure Px]
    (hm : m ≤ mΩ)
    (Z : Ω → 𝒳) (hZ : Measurable Z) (hZlaw : Measure.map Z μ = Px)
    (hind : Indep m (MeasurableSpace.comap Z m𝒳) μ)
    (G : Ω × 𝒳 → ℝ) (hG : @Measurable (Ω × 𝒳) ℝ (m.prod m𝒳) _ G)
    (K : ℝ) (hK : ∀ ω x, |G (ω, x)| ≤ K),
    Integrable (fun ω => G (ω, Z ω)) μ ∧
      (∀ ω, |G (ω, Z ω)| ≤ K) ∧
      (@Measurable Ω ℝ m _ (fun ω => ∫ x, G (ω, x) ∂Px)) ∧
      Measurable (fun ω => ∫ x, G (ω, x) ∂Px) ∧
      (∀ ω, |∫ x, G (ω, x) ∂Px| ≤ K) ∧
      Integrable (fun ω => ∫ x, G (ω, x) ∂Px) μ ∧
      (∫ ω, G (ω, Z ω) ∂μ = ∫ ω, (∫ x, G (ω, x) ∂Px) ∂μ) ∧
      |∫ ω, G (ω, Z ω) ∂μ| ≤ K := by
  /- @proof-region region.target-node.session.cce40cff10a5b788 begin -/
  intro Ω m mΩ μ hμ 𝒳 m𝒳 Px hPx hm Z hZ hZlaw hind G hG K hK
  have hid : Measurable[mΩ, m] (fun ω : Ω => ω) := measurable_id.mono (le_refl mΩ) hm
  have hpair_meas : Measurable[mΩ, m.prod m𝒳] (fun ω => (ω, Z ω)) := hid.prod hZ
  have hsec_int : ∀ u, Integrable (fun x => G (u, x)) Px := by
    intro u
    have hsm : Measurable (fun x => G (u, x)) := hG.comp ((@measurable_const Ω 𝒳 m m𝒳 u).prod measurable_id)
    refine Integrable.of_bound hsm.aestronglyMeasurable (max K 0)
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs]
    exact (hK u x).trans (le_max_left K 0)
  have hsec_m : @Measurable Ω ℝ m _ (fun ω => ∫ x, G (ω, x) ∂Px) := by
    have h := @MeasureTheory.StronglyMeasurable.integral_prod_right' Ω 𝒳 ℝ m m𝒳 Px _ _ _ G
      hG.stronglyMeasurable
    exact h.measurable
  have hsec_amb : Measurable (fun ω => ∫ x, G (ω, x) ∂Px) := hsec_m.mono hm le_rfl
  have hsec_bound : ∀ ω, |∫ x, G (ω, x) ∂Px| ≤ K := by
    intro u
    have hInt := hsec_int u
    have hb : ‖∫ x, G (u, x) ∂Px‖ ≤ K := by
      calc ‖∫ x, G (u, x) ∂Px‖ ≤ ∫ x, ‖G (u, x)‖ ∂Px :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x, K ∂Px := integral_mono hInt.norm (integrable_const K)
            (fun x => by rw [Real.norm_eq_abs]; exact hK u x)
        _ = K := by simp
    rwa [← Real.norm_eq_abs]
  have hcomp_meas : Measurable (fun ω => G (ω, Z ω)) := hG.comp hpair_meas
  have hInt1 : Integrable (fun ω => G (ω, Z ω)) μ := by
    refine Integrable.of_bound hcomp_meas.aestronglyMeasurable (max K 0)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs]
    exact (hK ω (Z ω)).trans (le_max_left K 0)
  have hIntsec : Integrable (fun ω => ∫ x, G (ω, x) ∂Px) μ := by
    refine Integrable.of_bound hsec_amb.aestronglyMeasurable (max K 0)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs]
    exact (hsec_bound ω).trans (le_max_left K 0)
  refine ⟨hInt1, fun ω => hK ω (Z ω), hsec_m, hsec_amb, hsec_bound, hIntsec, ?_, ?_⟩
  · letI : MeasurableSpace (Ω × 𝒳) := m.prod m𝒳
    let μ_m : @Measure Ω m := @Measure.map Ω Ω mΩ m (fun ω => ω) μ
    let μ_prod : @Measure (Ω × 𝒳) (m.prod m𝒳) :=
      @MeasureTheory.Measure.prod Ω 𝒳 m m𝒳 μ_m Px
    let ν : @Measure (Ω × 𝒳) (m.prod m𝒳) :=
      @Measure.map Ω (Ω × 𝒳) mΩ (m.prod m𝒳) (fun ω => (ω, Z ω)) μ
    have hindep : @ProbabilityTheory.IndepFun Ω Ω 𝒳 mΩ m m𝒳 (fun ω => ω) Z μ := by
      rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      have hZt : MeasurableSet[MeasurableSpace.comap Z m𝒳] (Z ⁻¹' t) :=
        (MeasurableSpace.measurableSet_comap (f := Z) (m := m𝒳) (s := Z ⁻¹' t)).mpr
          ⟨t, ht, rfl⟩
      simpa using hind s (Z ⁻¹' t) hs hZt
    have hpairlaw : ν = μ_prod := by
      have h := @Statlib.HypothesisTesting.indepFun_map_pair Ω mΩ Ω 𝒳 m m𝒳 μ hμ
        (fun ω : Ω => ω) Z (aemeasurable_id'' μ hm) hZ.aemeasurable hindep
      rw [hZlaw] at h
      exact h
    have hstep1 : ∫ ω, G (ω, Z ω) ∂μ = ∫ p, G p ∂ν :=
      (MeasureTheory.integral_map hpair_meas.aemeasurable hG.aestronglyMeasurable).symm
    have hstep2 : ∫ p, G p ∂ν = ∫ p, G p ∂μ_prod := by rw [hpairlaw]
    have hstep3 : ∫ p, G p ∂μ_prod = ∫ u, (∫ x, G (u, x) ∂Px) ∂μ_m := by
      refine @MeasureTheory.integral_prod Ω 𝒳 ℝ m m𝒳 μ_m Px _ _ _ _ G ?_
      refine Integrable.of_bound hG.aestronglyMeasurable (max K 0)
        (Filter.Eventually.of_forall (fun p => ?_))
      rw [Real.norm_eq_abs]
      exact (hK p.1 p.2).trans (le_max_left K 0)
    have hstep4 : ∫ u, (∫ x, G (u, x) ∂Px) ∂μ_m
        = ∫ u, (∫ x, G (u, x) ∂Px) ∂μ :=
      @MeasureTheory.integral_map Ω ℝ _ _ mΩ μ Ω m (fun ω => ω) (aemeasurable_id'' μ hm)
        (fun u => ∫ x, G (u, x) ∂Px) hsec_m.aestronglyMeasurable
    calc ∫ ω, G (ω, Z ω) ∂μ
        = ∫ p, G p ∂ν := hstep1
      _ = ∫ p, G p ∂μ_prod := hstep2
      _ = ∫ u, (∫ x, G (u, x) ∂Px) ∂μ_m := hstep3
      _ = ∫ u, (∫ x, G (u, x) ∂Px) ∂μ := hstep4
  · have hb : ‖∫ ω, G (ω, Z ω) ∂μ‖ ≤ K := by
      calc ‖∫ ω, G (ω, Z ω) ∂μ‖ ≤ ∫ ω, ‖G (ω, Z ω)‖ ∂μ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ ω, K ∂μ := integral_mono hInt1.norm (integrable_const K)
            (fun ω => by rw [Real.norm_eq_abs]; exact hK ω (Z ω))
        _ = K := by simp
    rwa [← Real.norm_eq_abs]
  /- @proof-region region.target-node.session.cce40cff10a5b788 end -/

end

end Statlib.Imported

