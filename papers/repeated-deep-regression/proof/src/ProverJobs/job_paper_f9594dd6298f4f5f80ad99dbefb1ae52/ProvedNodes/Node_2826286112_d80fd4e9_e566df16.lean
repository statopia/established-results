import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_2999280617_3e56af24_4f839929

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2826286112_d80fd4e9 : ∀ {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {𝒳' : Type*} [MeasurableSpace 𝒳']
    (Y : Ω → (ι → ℝ)) (X : Ω → (ι → 𝒳')) (σ : Ω → (ι → ℝ))
    (hY_meas : ∀ p : ι, Measurable (fun ω => Y ω p))
    (hX_meas : ∀ p : ι, Measurable (fun ω => X ω p))
    (hσ_meas : Measurable σ)
    (hYX_ind : Indep (MeasurableSpace.comap Y (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap X (inferInstance : MeasurableSpace (ι → 𝒳'))) μ)
    (hσYX_ind : Indep (MeasurableSpace.comap σ (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p => (Y ω p, X ω p))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))) μ),
    (∀ Φ : (ι → (ℝ × 𝒳')) → (ι → ℝ) → ℝ,
      Measurable (fun q : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ q.1 q.2) →
      (∀ q y, 0 ≤ Φ q y) →
      ∫⁻ ω, (∫⁻ ω', ENNReal.ofReal (Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω' p)) ∂μ) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω p)) ∂μ) ∧
    (∀ Φ : (ι → (ℝ × 𝒳')) → (ι → ℝ) → ℝ,
      Measurable (fun q : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ q.1 q.2) →
      (∀ q y, 0 ≤ Φ q y) →
      Integrable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2)
        ((μ.map (fun ω => fun p => (σ ω p, X ω p))).prod
          (μ.map (fun ω => fun p => Y ω p))) →
      ∫ ω, (∫ ω', Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω' p) ∂μ) ∂μ
        = ∫ ω, Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω p) ∂μ) := by
  /- @proof-region region.target-node.session.2d1abaa228d0d63a begin -/
  intro ι _ Ω _ μ _ 𝒳' _ Y X σ hY_meas hX_meas hσ_meas hYX_ind hσYX_ind
  have hσX_meas : Measurable (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) := by
    refine measurable_pi_iff.mpr (fun p => ?_)
    have hσp : Measurable (fun ω : Ω => σ ω p) := (measurable_pi_iff.mp hσ_meas) p
    exact Measurable.prodMk hσp (hX_meas p)
  have hYf_meas : Measurable (fun ω : Ω => fun p : ι => Y ω p) := measurable_pi_iff.mpr hY_meas
  have hpair : Measurable (fun z : Ω × Ω =>
      ((fun p : ι => (σ z.1 p, X z.1 p)), (fun p : ι => Y z.2 p))) :=
    Measurable.prodMk (Measurable.comp hσX_meas measurable_fst)
      (Measurable.comp hYf_meas measurable_snd)
  have hW : Measure.map (fun ω : Ω => ((fun p : ι => (σ ω p, X ω p)), (fun p : ι => Y ω p))) μ
      = (Measure.map (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) μ).prod
          (Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ) :=
    statopia_math_node_2999280617_3e56af24 μ Y X σ hY_meas hX_meas hσ_meas hYX_ind hσYX_ind
  constructor
  · intro Φ hΦ_meas hΦ_nonneg
    have hΦe : Measurable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => ENNReal.ofReal (Φ p.1 p.2)) :=
      hΦ_meas.ennreal_ofReal
    have hF : Measurable (fun z : Ω × Ω =>
        ENNReal.ofReal (Φ (fun p : ι => (σ z.1 p, X z.1 p)) (fun p : ι => Y z.2 p))) := by
      show Measurable ((fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => ENNReal.ofReal (Φ p.1 p.2)) ∘
        (fun z : Ω × Ω => ((fun p : ι => (σ z.1 p, X z.1 p)), (fun p : ι => Y z.2 p))))
      exact Measurable.comp hΦe hpair
    have stepL : (∫⁻ (ω : Ω), (∫⁻ (ω' : Ω),
          ENNReal.ofReal (Φ (fun p : ι => (σ ω p, X ω p)) (fun p : ι => Y ω' p)) ∂μ) ∂μ)
        = ∫⁻ (z : Ω × Ω), ENNReal.ofReal
            (Φ (fun p : ι => (σ z.1 p, X z.1 p)) (fun p : ι => Y z.2 p)) ∂(μ.prod μ) :=
      (MeasureTheory.lintegral_prod
        (fun z : Ω × Ω => ENNReal.ofReal
          (Φ (fun p : ι => (σ z.1 p, X z.1 p)) (fun p : ι => Y z.2 p))) hF.aemeasurable).symm
    have stepM : (∫⁻ (z : Ω × Ω), ENNReal.ofReal
          (Φ (fun p : ι => (σ z.1 p, X z.1 p)) (fun p : ι => Y z.2 p)) ∂(μ.prod μ))
        = ∫⁻ (p : (ι → (ℝ × 𝒳')) × (ι → ℝ)), ENNReal.ofReal (Φ p.1 p.2)
            ∂((Measure.map (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) μ).prod
              (Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ)) := by
      rw [Measure.map_prod_map μ μ hσX_meas hYf_meas]
      exact (MeasureTheory.lintegral_map hΦe hpair).symm
    have stepR : (∫⁻ (ω : Ω), ENNReal.ofReal
          (Φ (fun p : ι => (σ ω p, X ω p)) (fun p : ι => Y ω p)) ∂μ)
        = ∫⁻ (p : (ι → (ℝ × 𝒳')) × (ι → ℝ)), ENNReal.ofReal (Φ p.1 p.2)
            ∂((Measure.map (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) μ).prod
              (Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ)) := by
      rw [← hW]
      exact (MeasureTheory.lintegral_map hΦe (Measurable.prodMk hσX_meas hYf_meas)).symm
    exact stepL.trans (stepM.trans stepR.symm)
  · intro Φ hΦ_meas hΦ_nonneg hΦ_int
    have hsec : ∀ ω : Ω, Measurable (fun y : ι → ℝ => Φ (fun p : ι => (σ ω p, X ω p)) y) := by
      intro ω
      show Measurable ((fun q : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ q.1 q.2) ∘
        (fun y : ι → ℝ => ((fun p : ι => (σ ω p, X ω p)), y)))
      exact Measurable.comp hΦ_meas (Measurable.prodMk measurable_const measurable_id)
    have hinner : ∀ ω : Ω, (∫ (ω' : Ω), Φ (fun p : ι => (σ ω p, X ω p)) (fun p : ι => Y ω' p) ∂μ)
        = ∫ (y : ι → ℝ), Φ (fun p : ι => (σ ω p, X ω p)) y
            ∂(Measure.map (fun ω' : Ω => fun p : ι => Y ω' p) μ) := by
      intro ω
      exact (MeasureTheory.integral_map (φ := fun ω' : Ω => fun p : ι => Y ω' p)
        (f := fun y : ι → ℝ => Φ (fun p : ι => (σ ω p, X ω p)) y)
        hYf_meas.aemeasurable (hsec ω).aestronglyMeasurable).symm
    have hG : Integrable (fun q : ι → (ℝ × 𝒳') =>
        ∫ (y : ι → ℝ), Φ q y ∂(Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ))
        (Measure.map (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) μ) :=
      MeasureTheory.Integrable.integral_prod_left
        (f := fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2) hΦ_int
    have h1 : (∫ (ω : Ω), (∫ (ω' : Ω), Φ (fun p : ι => (σ ω p, X ω p))
            (fun p : ι => Y ω' p) ∂μ) ∂μ)
        = ∫ (ω : Ω), (∫ (y : ι → ℝ), Φ (fun p : ι => (σ ω p, X ω p)) y
            ∂(Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ)) ∂μ := by
      simp only [hinner]
    have houter : (∫ (ω : Ω), (∫ (y : ι → ℝ), Φ (fun p : ι => (σ ω p, X ω p)) y
            ∂(Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ)) ∂μ)
        = ∫ (q : ι → (ℝ × 𝒳')), (∫ (y : ι → ℝ), Φ q y
            ∂(Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ))
            ∂(Measure.map (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) μ) :=
      (MeasureTheory.integral_map (φ := fun ω : Ω => fun p : ι => (σ ω p, X ω p))
        (f := fun q : ι → (ℝ × 𝒳') => ∫ (y : ι → ℝ), Φ q y
          ∂(Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ))
        hσX_meas.aemeasurable hG.aestronglyMeasurable).symm
    have hfub : (∫ (q : ι → (ℝ × 𝒳')), (∫ (y : ι → ℝ), Φ q y
            ∂(Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ))
            ∂(Measure.map (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) μ))
        = ∫ (p : (ι → (ℝ × 𝒳')) × (ι → ℝ)), Φ p.1 p.2
            ∂((Measure.map (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) μ).prod
              (Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ)) :=
      (MeasureTheory.integral_prod
        (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2) hΦ_int).symm
    have hR : (∫ (ω : Ω), Φ (fun p : ι => (σ ω p, X ω p)) (fun p : ι => Y ω p) ∂μ)
        = ∫ (p : (ι → (ℝ × 𝒳')) × (ι → ℝ)), Φ p.1 p.2
            ∂((Measure.map (fun ω : Ω => fun p : ι => (σ ω p, X ω p)) μ).prod
              (Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ)) := by
      rw [← hW]
      exact (MeasureTheory.integral_map
        (φ := fun ω : Ω => ((fun p : ι => (σ ω p, X ω p)), (fun p : ι => Y ω p)))
        (f := fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2)
        (Measurable.prodMk hσX_meas hYf_meas).aemeasurable hΦ_meas.aestronglyMeasurable).symm
    exact h1.trans (houter.trans (hfub.trans hR.symm))
  /- @proof-region region.target-node.session.2d1abaa228d0d63a end -/

end
end Statlib.Imported

