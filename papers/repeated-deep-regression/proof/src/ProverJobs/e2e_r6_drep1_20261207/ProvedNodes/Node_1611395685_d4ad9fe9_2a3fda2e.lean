import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3651338586_e6a81343_66e79461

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
theorem statopia_math_node_1611395685_d4ad9fe9 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝒳 : Type*} [mX : MeasurableSpace 𝒳]
    (μ : Measure Ω) (Px : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure Px]
    (Φ : Ω → (𝒳 → ℝ)) (D : Ω → 𝒳)
    (hD_meas : @Measurable Ω 𝒳 mΩ mX D)
    (hD_law : μ.map D = Px)
    (hIndep : ∀ S : Set Ω,
      @MeasurableSet Ω (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) S →
      ∀ B : Set 𝒳, @MeasurableSet 𝒳 mX B →
        μ (S ∩ (D ⁻¹' B)) = μ S * μ (D ⁻¹' B))
    (hSlice : @Measurable (Ω × 𝒳) ℝ
      (MeasurableSpace.prod
        (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX)
      (inferInstance : MeasurableSpace ℝ) (fun p : Ω × 𝒳 => Φ p.1 p.2))
    (hsub : MeasurableSpace.prod
        (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX
      ≤ MeasurableSpace.prod mΩ mX)
    (F : Ω × 𝒳 → ℝ≥0∞)
    (hF : @Measurable (Ω × 𝒳) ℝ≥0∞
      (MeasurableSpace.prod
        (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX)
      (inferInstance : MeasurableSpace ℝ≥0∞) F),
    (∫⁻ p, F p ∂(μ.prod Px) = ∫⁻ ω, F (ω, D ω) ∂μ) ∧
    (∫⁻ p, ENNReal.ofReal ((Φ p.1 p.2) ^ 2) ∂(μ.prod Px)
      = ∫⁻ ω, ENNReal.ofReal ((Φ ω (D ω)) ^ 2) ∂μ) := by
  /- @proof-region region.target-node.session.264f8d34c6afee04 begin -/
  classical
  intro Ω mΩ 𝒳 mX μ Px hμ hPx Φ D hD_meas hD_law hIndep hSlice hsub F hF
  have hφ_meas : Measurable (fun ω : Ω => (ω, D ω)) := measurable_id.prodMk hD_meas
  have hagree : ∀ T : Set (Ω × 𝒳),
      @MeasurableSet (Ω × 𝒳)
        (MeasurableSpace.prod
          (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX) T →
      (μ.prod Px) T = (μ.map (fun ω => (ω, D ω))) T := by
    intro T hT
    refine MeasurableSpace.induction_on_inter
      (m := MeasurableSpace.prod (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX)
      (s := Set.image2 (fun a b => a ×ˢ b)
          {S : Set Ω | @MeasurableSet Ω (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) S}
          {B : Set 𝒳 | @MeasurableSet 𝒳 mX B})
      (C := fun t _ => (μ.prod Px) t = (μ.map (fun ω => (ω, D ω))) t)
      ?_ ?_ ?_ ?_ ?_ ?_ T hT
    · exact (@generateFrom_prod Ω 𝒳 (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX).symm
    · intro t₁ ht₁ t₂ ht₂
      rw [Set.mem_image2] at ht₁ ht₂
      obtain ⟨S₁, hS₁, B₁, hB₁, hE₁⟩ := ht₁
      obtain ⟨S₂, hS₂, B₂, hB₂, hE₂⟩ := ht₂
      simp only [Set.mem_setOf_eq] at hS₁ hB₁ hS₂ hB₂
      rw [Set.mem_image2]
      intro _
      exact ⟨S₁ ∩ S₂, hS₁.inter hS₂, B₁ ∩ B₂, hB₁.inter hB₂, by rw [← hE₁, ← hE₂, Set.prod_inter_prod]⟩
    · show (μ.prod Px) ∅ = (μ.map (fun ω => (ω, D ω))) ∅
      rw [MeasureTheory.measure_empty, MeasureTheory.measure_empty]
    · intro t ht
      rw [Set.mem_image2] at ht
      obtain ⟨S, hS, B, hB, hE⟩ := ht
      simp only [Set.mem_setOf_eq] at hS hB
      show (μ.prod Px) t = (μ.map (fun ω => (ω, D ω))) t
      rw [← hE]
      have hSu : @MeasurableSet (Ω × 𝒳)
          (MeasurableSpace.prod (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX)
          (S ×ˢ Set.univ) := hS.prod MeasurableSet.univ
      have hSu_amb : @MeasurableSet (Ω × 𝒳) (MeasurableSpace.prod mΩ mX) (S ×ˢ Set.univ) :=
        (MeasurableSpace.le_def.mp hsub) (S ×ˢ Set.univ) hSu
      have hB_amb : @MeasurableSet (Ω × 𝒳) (MeasurableSpace.prod mΩ mX) (Set.univ ×ˢ B) :=
        MeasurableSet.prod MeasurableSet.univ hB
      have hSB : @MeasurableSet (Ω × 𝒳) (MeasurableSpace.prod mΩ mX) (S ×ˢ B) := by
        have h := hSu_amb.inter hB_amb
        rwa [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter] at h
      rw [Measure.prod_prod, Measure.map_apply hφ_meas hSB,
        show (fun ω : Ω => (ω, D ω)) ⁻¹' (S ×ˢ B) = S ∩ D ⁻¹' B from by
          ext ω; simp [Set.mem_prod],
        hIndep S hS B hB,
        show μ (D ⁻¹' B) = Px B from by rw [← hD_law, Measure.map_apply hD_meas hB]]
    · intro t htm ht
      show (μ.prod Px) tᶜ = (μ.map (fun ω => (ω, D ω))) tᶜ
      have ht' : (μ.prod Px) t = (μ.map (fun ω => (ω, D ω))) t := ht
      have htm_amb : @MeasurableSet (Ω × 𝒳) (MeasurableSpace.prod mΩ mX) t :=
        (MeasurableSpace.le_def.mp hsub) t htm
      have h1 : (μ.prod Px) tᶜ = (μ.prod Px) Set.univ - (μ.prod Px) t :=
        measure_compl htm_amb (measure_ne_top _ _)
      have h2 : (μ.map (fun ω => (ω, D ω))) tᶜ
          = (μ.map (fun ω => (ω, D ω))) Set.univ - (μ.map (fun ω => (ω, D ω))) t :=
        measure_compl htm_amb (measure_ne_top _ _)
      have hu : (μ.prod Px) Set.univ = (μ.map (fun ω => (ω, D ω))) Set.univ := by
        rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
      rw [h1, h2, ht', hu]
    · intro f hdisj hfm hC
      show (μ.prod Px) (⋃ i, f i) = (μ.map (fun ω => (ω, D ω))) (⋃ i, f i)
      have hfm_amb : ∀ i, @MeasurableSet (Ω × 𝒳) (MeasurableSpace.prod mΩ mX) (f i) :=
        fun i => (MeasurableSpace.le_def.mp hsub) (f i) (hfm i)
      have i1 : (μ.prod Px) (⋃ i, f i) = ∑' i, (μ.prod Px) (f i) := measure_iUnion hdisj hfm_amb
      have i2 : (μ.map (fun ω => (ω, D ω))) (⋃ i, f i)
          = ∑' i, (μ.map (fun ω => (ω, D ω))) (f i) := measure_iUnion hdisj hfm_amb
      rw [i1, i2]
      exact tsum_congr (fun i => show (μ.prod Px) (f i) = (μ.map (fun ω => (ω, D ω))) (f i) from hC i)
  have hint : ∀ G : Ω × 𝒳 → ℝ≥0∞,
      @Measurable (Ω × 𝒳) ℝ≥0∞
        (MeasurableSpace.prod
          (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX) _ G →
      ∫⁻ p, G p ∂(μ.prod Px) = ∫⁻ p, G p ∂(μ.map (fun ω => (ω, D ω))) := by
    intro G hG
    exact statopia_math_node_3651338586_e6a81343
      (MeasurableSpace.prod
        (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX)
      (MeasurableSpace.prod mΩ mX)
      hsub (μ.prod Px) (μ.map (fun ω => (ω, D ω))) hagree G hG
  constructor
  · have hF_amb : Measurable F := by
      intro s hs
      exact (MeasurableSpace.le_def.mp hsub) (F ⁻¹' s) (hF hs)
    calc ∫⁻ p, F p ∂(μ.prod Px)
        = ∫⁻ p, F p ∂(μ.map (fun ω => (ω, D ω))) := hint F hF
      _ = ∫⁻ ω, F (ω, D ω) ∂μ := lintegral_map hF_amb hφ_meas
  · have hG : @Measurable (Ω × 𝒳) ℝ≥0∞
        (MeasurableSpace.prod
          (MeasurableSpace.comap Φ (inferInstance : MeasurableSpace (𝒳 → ℝ))) mX) _
        (fun p => ENNReal.ofReal ((Φ p.1 p.2) ^ 2)) := by
      measurability
    have hG_amb : Measurable (fun p : Ω × 𝒳 => ENNReal.ofReal ((Φ p.1 p.2) ^ 2)) := by
      intro s hs
      exact (MeasurableSpace.le_def.mp hsub) _ (hG hs)
    calc ∫⁻ p, ENNReal.ofReal ((Φ p.1 p.2) ^ 2) ∂(μ.prod Px)
        = ∫⁻ p, ENNReal.ofReal ((Φ p.1 p.2) ^ 2) ∂(μ.map (fun ω => (ω, D ω))) :=
          hint (fun p => ENNReal.ofReal ((Φ p.1 p.2) ^ 2)) hG
      _ = ∫⁻ ω, ENNReal.ofReal ((Φ ω (D ω)) ^ 2) ∂μ := lintegral_map hG_amb hφ_meas
  /- @proof-region region.target-node.session.264f8d34c6afee04 end -/

end

end Statlib.Imported

