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
theorem statopia_math_node_2986333853_bce48d30 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    {PP : Type*} [MeasurableSpace PP] {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (π : Ω → PP) (hπ : Measurable π) (Y : Ω → 𝒳)
    (hindep : ∀ (F : Set Ω) (B : Set 𝒳),
      @MeasurableSet Ω (MeasurableSpace.comap π (inferInstance : MeasurableSpace PP)) F →
        MeasurableSet B → μ (F ∩ Y ⁻¹' B) = μ F * μ (Y ⁻¹' B))
    (hlaw : μ.map Y = Px)
    (g : Ω × 𝒳 → ℝ≥0∞)
    (hg : @Measurable (Ω × 𝒳) ℝ≥0∞
      ((MeasurableSpace.comap π (inferInstance : MeasurableSpace PP)).prod
        (inferInstance : MeasurableSpace 𝒳))
      (inferInstance : MeasurableSpace ℝ≥0∞) g),
    ∫⁻ p, g p ∂(μ.prod Px) = ∫⁻ ω, g (ω, Y ω) ∂μ := by
  /- @proof-region region.target-node.session.f009ebb8d250f79a begin -/
  intro Ω hmΩ PP hmPP 𝒳 hm𝒳 μ hμ Px hPx π hπ Y hindep hlaw g hg
  let ψ : Ω → Ω × 𝒳 := fun ω => (ω, Y ω)
  have hPx_ne : Px ≠ 0 := by
    intro h
    have h1 : Px Set.univ = 1 := measure_univ
    rw [h] at h1
    simp at h1
  have hY : AEMeasurable Y μ := by
    by_contra h
    rw [MeasureTheory.Measure.map_of_not_aemeasurable h] at hlaw
    exact hPx_ne hlaw.symm
  have hid : AEMeasurable (fun ω : Ω => ω) μ := aemeasurable_id' (α := Ω) (μ := μ)
  have hψ : AEMeasurable ψ μ := AEMeasurable.prodMk hid hY
  have hle : (MeasurableSpace.comap π hmPP).prod hm𝒳 ≤
      (inferInstance : MeasurableSpace (Ω × 𝒳)) := by
    have h1 : (MeasurableSpace.comap π hmPP).prod hm𝒳 =
        MeasurableSpace.generateFrom (Set.image2 (fun x1 x2 => x1 ×ˢ x2)
          {s : Set Ω | @MeasurableSet Ω (MeasurableSpace.comap π hmPP) s}
          {t : Set 𝒳 | @MeasurableSet 𝒳 hm𝒳 t}) :=
      (@generateFrom_prod Ω 𝒳 (MeasurableSpace.comap π hmPP) hm𝒳).symm
    have h2 : (inferInstance : MeasurableSpace (Ω × 𝒳)) =
        MeasurableSpace.generateFrom (Set.image2 (fun x1 x2 => x1 ×ˢ x2)
          {s : Set Ω | @MeasurableSet Ω (inferInstance : MeasurableSpace Ω) s}
          {t : Set 𝒳 | @MeasurableSet 𝒳 (inferInstance : MeasurableSpace 𝒳) t}) :=
      (@generateFrom_prod Ω 𝒳 (inferInstance : MeasurableSpace Ω)
        (inferInstance : MeasurableSpace 𝒳)).symm
    rw [h1, h2]
    have hh : MeasurableSpace.comap π hmPP ≤ (inferInstance : MeasurableSpace Ω) :=
      measurable_iff_comap_le.mp hπ
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨F, hF, B, hB, rfl⟩
    exact ⟨F, hh F hF, B, hB, rfl⟩
  have hg_amb :
      @Measurable (Ω × 𝒳) ℝ≥0∞ (inferInstance : MeasurableSpace (Ω × 𝒳))
        (inferInstance : MeasurableSpace ℝ≥0∞) g := by
    rw [measurable_iff_comap_le] at hg ⊢
    exact le_trans hg hle
  have hYlaw : ∀ (B : Set 𝒳), @MeasurableSet 𝒳 hm𝒳 B → μ (Y ⁻¹' B) = Px B := by
    intro B hB
    rw [← MeasureTheory.Measure.map_apply_of_aemeasurable hY hB, hlaw]
  have hup : ∀ (F : Set Ω), @MeasurableSet Ω (MeasurableSpace.comap π hmPP) F →
      @MeasurableSet Ω (inferInstance : MeasurableSpace Ω) F := by
    intro F hF
    exact (measurable_iff_comap_le.mp hπ) F hF
  let C : Set (Set (Ω × 𝒳)) := Set.image2 (fun x1 x2 => x1 ×ˢ x2)
      {s : Set Ω | @MeasurableSet Ω (MeasurableSpace.comap π hmPP) s}
      {t : Set 𝒳 | @MeasurableSet 𝒳 hm𝒳 t}
  have hval : ∀ (F : Set Ω) (B : Set 𝒳), @MeasurableSet Ω (MeasurableSpace.comap π hmPP) F →
      @MeasurableSet 𝒳 hm𝒳 B →
      (μ.map ψ).trim hle (F ×ˢ B) = (μ.prod Px).trim hle (F ×ˢ B) := by
    intro F B hF hB
    have hsmall : @MeasurableSet (Ω × 𝒳) ((MeasurableSpace.comap π hmPP).prod hm𝒳) (F ×ˢ B) :=
      hF.prod hB
    have hbig : @MeasurableSet (Ω × 𝒳) (inferInstance : MeasurableSpace (Ω × 𝒳)) (F ×ˢ B) :=
      (hup F hF).prod hB
    rw [MeasureTheory.trim_measurableSet_eq hle hsmall,
      MeasureTheory.trim_measurableSet_eq hle hsmall]
    rw [MeasureTheory.Measure.map_apply_of_aemeasurable hψ hbig, MeasureTheory.Measure.prod_prod]
    have hpre : ψ ⁻¹' (F ×ˢ B) = F ∩ Y ⁻¹' B := by
      ext ω
      simp [ψ]
    rw [hpre, hindep F B hF hB, hYlaw B hB]
  have hmeq : (μ.map ψ).trim hle = (μ.prod Px).trim hle := by
    haveI : IsFiniteMeasure ((μ.map ψ).trim hle) := MeasureTheory.isFiniteMeasure_trim hle
    refine MeasureTheory.ext_of_generate_finite (C := C) ?_ ?_ ?_ ?_
    · exact (@generateFrom_prod Ω 𝒳 (MeasurableSpace.comap π hmPP) hm𝒳).symm
    · exact IsPiSystem.prod
        (@MeasurableSpace.isPiSystem_measurableSet Ω (MeasurableSpace.comap π hmPP))
        (@MeasurableSpace.isPiSystem_measurableSet 𝒳 hm𝒳)
    · rintro s ⟨F, hF, B, hB, rfl⟩
      exact hval F B hF hB
    · rw [MeasureTheory.trim_measurableSet_eq hle
            (@MeasurableSet.univ (Ω × 𝒳) ((MeasurableSpace.comap π hmPP).prod hm𝒳)),
          MeasureTheory.trim_measurableSet_eq hle
            (@MeasurableSet.univ (Ω × 𝒳) ((MeasurableSpace.comap π hmPP).prod hm𝒳)),
          MeasureTheory.Measure.map_apply_of_aemeasurable hψ MeasurableSet.univ]
      simp
  have htrim1 : @MeasureTheory.lintegral (Ω × 𝒳) ((MeasurableSpace.comap π hmPP).prod hm𝒳)
      ((μ.prod Px).trim hle) g = ∫⁻ p, g p ∂(μ.prod Px) :=
    MeasureTheory.lintegral_trim_ae hle hg.aemeasurable
  have htrim2 : @MeasureTheory.lintegral (Ω × 𝒳) ((MeasurableSpace.comap π hmPP).prod hm𝒳)
      ((μ.map ψ).trim hle) g = ∫⁻ p, g p ∂(μ.map ψ) :=
    MeasureTheory.lintegral_trim_ae hle hg.aemeasurable
  have hmap : ∫⁻ p, g p ∂(μ.map ψ) = ∫⁻ ω, g (ω, Y ω) ∂μ :=
    MeasureTheory.lintegral_map' hg_amb.aemeasurable hψ
  calc ∫⁻ p, g p ∂(μ.prod Px)
      = @MeasureTheory.lintegral (Ω × 𝒳) ((MeasurableSpace.comap π hmPP).prod hm𝒳)
          ((μ.prod Px).trim hle) g := htrim1.symm
    _ = @MeasureTheory.lintegral (Ω × 𝒳) ((MeasurableSpace.comap π hmPP).prod hm𝒳)
          ((μ.map ψ).trim hle) g := by rw [hmeq]
    _ = ∫⁻ p, g p ∂(μ.map ψ) := htrim2
    _ = ∫⁻ ω, g (ω, Y ω) ∂μ := hmap
  /- @proof-region region.target-node.session.f009ebb8d250f79a end -/

end

end Statlib.Imported

