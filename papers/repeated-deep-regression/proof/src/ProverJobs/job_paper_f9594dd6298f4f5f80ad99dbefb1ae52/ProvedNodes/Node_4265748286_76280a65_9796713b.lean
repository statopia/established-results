import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_2354896801_34dc8176_fb3637cd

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
theorem statopia_math_node_4265748286_76280a65 : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒳' : Type*} [MeasurableSpace 𝒳']
    (Y : Ω → (ι → ℝ)) (X : Ω → (ι → 𝒳')) (σ : Ω → (ι → ℝ))
    (hY_meas : ∀ p : ι, Measurable (fun ω => Y ω p))
    (hX_meas : ∀ p : ι, Measurable (fun ω => X ω p))
    (hσ_meas : Measurable σ)
    (hYX_ind : Indep
      (MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳')))
      μ)
    (hσYX_ind : Indep
      (MeasurableSpace.comap (fun ω => fun p => σ ω p) (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p => (Y ω p, X ω p))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳'))))
      μ)
    (Φ : (ι → (ℝ × 𝒳')) → (ι → ℝ) → ℝ)
    (hΦ_meas : Measurable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2))
    (hΦ_int : Integrable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2)
      ((μ.map (fun ω => fun p => (σ ω p, X ω p))).prod (μ.map (fun ω => fun p => Y ω p)))),
    ∫ ω, (∫ ω', Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω' p) ∂μ) ∂μ
      = ∫ ω, Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω p) ∂μ := by
  /- @proof-region region.target-node.session.3fcdd1e42f255a07 begin -/
  classical
  intro ι _ Ω _ μ _ 𝒳' _ Y X σ hY_meas hX_meas hσ_meas hYX_ind hσYX_ind Φ hΦ_meas hΦ_int
  have hYf_meas : Measurable (fun ω p => Y ω p) := measurable_pi_iff.mpr hY_meas
  have hXf_meas : Measurable (fun ω p => X ω p) := measurable_pi_iff.mpr hX_meas
  have hσ_coord : ∀ p : ι, Measurable (fun ω => σ ω p) := fun p => measurable_pi_iff.mp hσ_meas p
  have hQ_meas : Measurable (fun ω p => (σ ω p, X ω p)) :=
    measurable_pi_iff.mpr (fun p => Measurable.prodMk (hσ_coord p) (hX_meas p))
  have hQ_comap : MeasurableSpace.comap (fun ω p => (σ ω p, X ω p)) inferInstance
      = MeasurableSpace.comap (fun ω p => σ ω p) inferInstance
        ⊔ MeasurableSpace.comap (fun ω p => X ω p) inferInstance := by
    letI mQ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω p => (σ ω p, X ω p)) inferInstance
    have hQ_self : Measurable (fun ω p => (σ ω p, X ω p)) := measurable_iff_comap_le.mpr le_rfl
    have hσ_le : MeasurableSpace.comap (fun ω p => σ ω p) inferInstance ≤ mQ := by
      have h : Measurable (fun ω => σ ω) := by
        refine measurable_pi_iff.mpr (fun p => ?_)
        exact (measurable_fst.comp (measurable_pi_apply p)).comp hQ_self
      exact measurable_iff_comap_le.mp h
    have hX_le : MeasurableSpace.comap (fun ω p => X ω p) inferInstance ≤ mQ := by
      have h : Measurable (fun ω => X ω) := by
        refine measurable_pi_iff.mpr (fun p => ?_)
        exact (measurable_snd.comp (measurable_pi_apply p)).comp hQ_self
      exact measurable_iff_comap_le.mp h
    have hA_le : MeasurableSpace.comap (fun ω p => (σ ω p, X ω p)) inferInstance
        ≤ MeasurableSpace.comap (fun ω p => σ ω p) inferInstance
          ⊔ MeasurableSpace.comap (fun ω p => X ω p) inferInstance := by
      letI mS : MeasurableSpace Ω := MeasurableSpace.comap (fun ω p => σ ω p) inferInstance
        ⊔ MeasurableSpace.comap (fun ω p => X ω p) inferInstance
      have hQ_sup : Measurable (fun ω p => (σ ω p, X ω p)) := by
        refine measurable_pi_iff.mpr (fun p => ?_)
        exact Measurable.prodMk
          ((measurable_pi_apply p).comp (measurable_iff_comap_le.mpr le_sup_left))
          ((measurable_pi_apply p).comp (measurable_iff_comap_le.mpr le_sup_right))
      exact measurable_iff_comap_le.mp hQ_sup
    exact le_antisymm hA_le (sup_le hσ_le hX_le)
  have hYX_comap : MeasurableSpace.comap (fun ω p => (Y ω p, X ω p)) inferInstance
      = MeasurableSpace.comap (fun ω p => Y ω p) inferInstance
        ⊔ MeasurableSpace.comap (fun ω p => X ω p) inferInstance := by
    letI mYX : MeasurableSpace Ω := MeasurableSpace.comap (fun ω p => (Y ω p, X ω p)) inferInstance
    have hYX_self : Measurable (fun ω p => (Y ω p, X ω p)) := measurable_iff_comap_le.mpr le_rfl
    have hY_le : MeasurableSpace.comap (fun ω p => Y ω p) inferInstance ≤ mYX := by
      have h : Measurable (fun ω => Y ω) := by
        refine measurable_pi_iff.mpr (fun p => ?_)
        exact (measurable_fst.comp (measurable_pi_apply p)).comp hYX_self
      exact measurable_iff_comap_le.mp h
    have hX_le : MeasurableSpace.comap (fun ω p => X ω p) inferInstance ≤ mYX := by
      have h : Measurable (fun ω => X ω) := by
        refine measurable_pi_iff.mpr (fun p => ?_)
        exact (measurable_snd.comp (measurable_pi_apply p)).comp hYX_self
      exact measurable_iff_comap_le.mp h
    have hA_le : MeasurableSpace.comap (fun ω p => (Y ω p, X ω p)) inferInstance
        ≤ MeasurableSpace.comap (fun ω p => Y ω p) inferInstance
          ⊔ MeasurableSpace.comap (fun ω p => X ω p) inferInstance := by
      letI mS : MeasurableSpace Ω := MeasurableSpace.comap (fun ω p => Y ω p) inferInstance
        ⊔ MeasurableSpace.comap (fun ω p => X ω p) inferInstance
      have hYX_sup : Measurable (fun ω p => (Y ω p, X ω p)) := by
        refine measurable_pi_iff.mpr (fun p => ?_)
        exact Measurable.prodMk
          ((measurable_pi_apply p).comp (measurable_iff_comap_le.mpr le_sup_left))
          ((measurable_pi_apply p).comp (measurable_iff_comap_le.mpr le_sup_right))
      exact measurable_iff_comap_le.mp hYX_sup
    exact le_antisymm hA_le (sup_le hY_le hX_le)
  have h_law : Measure.map (fun ω => ((fun p => (σ ω p, X ω p)), (fun p => Y ω p))) μ
      = (Measure.map (fun ω p => (σ ω p, X ω p)) μ).prod (Measure.map (fun ω p => Y ω p) μ) := by
    have h_ind : Indep (MeasurableSpace.comap (fun ω p => (σ ω p, X ω p)) inferInstance)
        (MeasurableSpace.comap (fun ω p => Y ω p) inferInstance) μ :=
      statopia_math_node_2354896801_34dc8176 μ Y X σ hY_meas hX_meas hσ_meas hYX_ind hσYX_ind
    exact (indepFun_iff_map_prod_eq_prod_map_map (μ := μ) (f := fun ω p => (σ ω p, X ω p))
      (g := fun ω p => Y ω p) hQ_meas.aemeasurable hYf_meas.aemeasurable).mp h_ind
  have h_prodmap :
      Measure.map (Prod.map (fun ω p => (σ ω p, X ω p)) (fun ω p => Y ω p)) (μ.prod μ)
      = (Measure.map (fun ω p => (σ ω p, X ω p)) μ).prod (Measure.map (fun ω p => Y ω p) μ) :=
    (Measure.map_prod_map μ μ hQ_meas hYf_meas).symm
  have hL : ∫ ω, (∫ ω', Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω' p) ∂μ) ∂μ
      = ∫ p : (ι → (ℝ × 𝒳')) × (ι → ℝ), Φ p.1 p.2
          ∂((Measure.map (fun ω p => (σ ω p, X ω p)) μ).prod (Measure.map (fun ω p => Y ω p) μ)) := by
    have hf_meas : Measurable (Prod.map (fun ω p => (σ ω p, X ω p)) (fun ω p => Y ω p)) :=
      Measurable.prodMk (hQ_meas.comp measurable_fst) (hYf_meas.comp measurable_snd)
    have hφ_map : Integrable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2)
        ((μ.prod μ).map (Prod.map (fun ω p => (σ ω p, X ω p)) (fun ω p => Y ω p))) := by
      rw [h_prodmap]
      exact hΦ_int
    have hψ_int : Integrable
        (fun z : Ω × Ω => Φ (fun p => (σ z.1 p, X z.1 p)) (fun p => Y z.2 p)) (μ.prod μ) :=
      (integrable_map_measure (f := Prod.map (fun ω p => (σ ω p, X ω p)) (fun ω p => Y ω p))
        (g := fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2)
        (μ := μ.prod μ) hΦ_meas.aestronglyMeasurable hf_meas.aemeasurable).mp hφ_map
    have step1 : ∫ ω, (∫ ω', Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω' p) ∂μ) ∂μ
        = ∫ z : Ω × Ω, Φ (fun p => (σ z.1 p, X z.1 p)) (fun p => Y z.2 p) ∂(μ.prod μ) :=
      (integral_prod (fun z : Ω × Ω => Φ (fun p => (σ z.1 p, X z.1 p)) (fun p => Y z.2 p))
        hψ_int).symm
    have step2 : ∫ z : Ω × Ω, Φ (fun p => (σ z.1 p, X z.1 p)) (fun p => Y z.2 p) ∂(μ.prod μ)
        = ∫ p : (ι → (ℝ × 𝒳')) × (ι → ℝ), Φ p.1 p.2
            ∂((μ.prod μ).map (Prod.map (fun ω p => (σ ω p, X ω p)) (fun ω p => Y ω p))) :=
      (integral_map (φ := Prod.map (fun ω p => (σ ω p, X ω p)) (fun ω p => Y ω p))
        (f := fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2)
        hf_meas.aemeasurable hΦ_meas.aestronglyMeasurable).symm
    rw [step1, step2, h_prodmap]
  have hR : ∫ ω, Φ (fun p => (σ ω p, X ω p)) (fun p => Y ω p) ∂μ
      = ∫ p : (ι → (ℝ × 𝒳')) × (ι → ℝ), Φ p.1 p.2
          ∂((Measure.map (fun ω p => (σ ω p, X ω p)) μ).prod (Measure.map (fun ω p => Y ω p) μ)) := by
    have hf_ae : AEMeasurable (fun ω => ((fun p => (σ ω p, X ω p)), (fun p => Y ω p))) μ :=
      (Measurable.prodMk hQ_meas hYf_meas).aemeasurable
    have hφ_ae : AEStronglyMeasurable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2)
        (Measure.map (fun ω => ((fun p => (σ ω p, X ω p)), (fun p => Y ω p))) μ) :=
      hΦ_meas.aestronglyMeasurable
    have h := integral_map (φ := fun ω => ((fun p => (σ ω p, X ω p)), (fun p => Y ω p)))
      (f := fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2) hf_ae hφ_ae
    rw [h_law] at h
    exact h.symm
  rw [hL, hR]
  /- @proof-region region.target-node.session.3fcdd1e42f255a07 end -/

end
end Statlib.Imported

