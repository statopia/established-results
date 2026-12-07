import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_2826286112_d80fd4e9_e566df16
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3077031921_baac2304_8487507e
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_4265748286_76280a65_9796713b
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_547437943_24ab678f_f9680648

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
theorem statopia_math_node_979885596_59f2b758 : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒳' : Type*} [MeasurableSpace 𝒳']
    (Y : Ω → ι → ℝ) (X : Ω → ι → 𝒳') (σ : Ω → ι → ℝ)
    (hY_meas : ∀ p : ι, Measurable (fun ω => Y ω p))
    (hX_meas : ∀ p : ι, Measurable (fun ω => X ω p))
    (hY_ind : iIndepFun (fun p : ι => fun ω => Y ω p) μ)
    (hσ_meas : Measurable σ)
    (hσ_rad : ∀ (ω : Ω) (p : ι), σ ω p = 1 ∨ σ ω p = -1)
    (hYX_ind :
      Indep
        (MeasurableSpace.comap (fun ω => fun p : ι => Y ω p)
          (inferInstance : MeasurableSpace (ι → ℝ)))
        (MeasurableSpace.comap (fun ω => fun p : ι => X ω p)
          (inferInstance : MeasurableSpace (ι → 𝒳'))) μ)
    (hσYX_ind :
      Indep
        (MeasurableSpace.comap (fun ω => fun p : ι => σ ω p)
          (inferInstance : MeasurableSpace (ι → ℝ)))
        (MeasurableSpace.comap (fun ω => fun p : ι => (Y ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))) μ),
    
    iIndepFun (fun p : ι => fun z : Ω × Ω => Y z.1 p - Y z.2 p) (μ.prod μ) ∧
      
      (∀ p : ι,
        (μ.prod μ).map (fun z : Ω × Ω => Y z.1 p - Y z.2 p) =
          (μ.prod μ).map (fun z : Ω × Ω => -(Y z.1 p - Y z.2 p))) ∧
      
      Indep
        (MeasurableSpace.comap (fun z : Ω × Ω => fun p : ι => Y z.1 p - Y z.2 p)
          (inferInstance : MeasurableSpace (ι → ℝ)))
        (MeasurableSpace.comap (fun z : Ω × Ω => fun p : ι => X z.1 p)
          (inferInstance : MeasurableSpace (ι → 𝒳'))) (μ.prod μ) ∧
      
      Measurable (fun z : Ω × Ω => fun p : ι => σ z.1 p) ∧
      
      (∀ (z : Ω × Ω) (p : ι), σ z.1 p = 1 ∨ σ z.1 p = -1) ∧
      
      Indep
        (MeasurableSpace.comap (fun z : Ω × Ω => fun p : ι => σ z.1 p)
          (inferInstance : MeasurableSpace (ι → ℝ)))
        (MeasurableSpace.comap
          (fun z : Ω × Ω => fun p : ι => (Y z.1 p - Y z.2 p, X z.1 p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))) (μ.prod μ) ∧
      
      (∀ (Φ : (ι → (ℝ × 𝒳')) → (ι → ℝ) → ℝ),
        Measurable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2) →
          (∀ (q : ι → (ℝ × 𝒳')) (y : ι → ℝ), 0 ≤ Φ q y) →
            ∫⁻ ω, (∫⁻ ω',
                ENNReal.ofReal (Φ (fun p : ι => (σ ω p, X ω p)) (fun p : ι => Y ω' p)) ∂μ) ∂μ =
              ∫⁻ ω,
                ENNReal.ofReal (Φ (fun p : ι => (σ ω p, X ω p)) (fun p : ι => Y ω p)) ∂μ) ∧
      
      (∀ (Φ : (ι → (ℝ × 𝒳')) → (ι → ℝ) → ℝ),
        Measurable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2) →
          Integrable (fun p : (ι → (ℝ × 𝒳')) × (ι → ℝ) => Φ p.1 p.2)
            ((μ.map (fun ω => fun p : ι => (σ ω p, X ω p))).prod
              (μ.map (fun ω => fun p : ι => Y ω p))) →
            ∫ ω, (∫ ω',
                Φ (fun p : ι => (σ ω p, X ω p)) (fun p : ι => Y ω' p) ∂μ) ∂μ =
              ∫ ω, Φ (fun p : ι => (σ ω p, X ω p)) (fun p : ι => Y ω p) ∂μ) := by
  /- @proof-region region.target-node.session.ec6b5a2d2d7569d9 begin -/
  intro ι _ Ω _ μ _ 𝒳' _ Y X σ hY_meas hX_meas hY_ind hσ_meas hσ_rad hYX_ind hσYX_ind
  have hYf_meas : Measurable (fun ω => fun p : ι => Y ω p) := measurable_pi_iff.mpr hY_meas
  have hXf_meas : Measurable (fun ω => fun p : ι => X ω p) := measurable_pi_iff.mpr hX_meas
  have hνY : Measure.map (fun ω => fun p : ι => Y ω p) μ
      = Measure.pi (fun p : ι => Measure.map (fun ω => Y ω p) μ) :=
    (iIndepFun_iff_map_fun_eq_pi_map (f := fun p : ι => fun ω => Y ω p)
      (fun p => (hY_meas p).aemeasurable)).mp hY_ind
  have hpairmeas : ∀ p : ι, Measurable (fun z : Ω × Ω => (Y z.1 p, Y z.2 p)) := fun p => by
    fun_prop
  have hpairpi : iIndepFun (fun p : ι => fun z : Ω × Ω => (Y z.1 p, Y z.2 p)) (μ.prod μ) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (f := fun p : ι => fun z : Ω × Ω => (Y z.1 p, Y z.2 p))
      (fun p => (hpairmeas p).aemeasurable)]
    have hcoord : (fun p : ι => Measure.map (fun z : Ω × Ω => (Y z.1 p, Y z.2 p)) (μ.prod μ))
        = (fun p : ι =>
            (Measure.map (fun ω => Y ω p) μ).prod (Measure.map (fun ω => Y ω p) μ)) := by
      funext p
      exact (Measure.map_prod_map μ μ (hY_meas p) (hY_meas p)).symm
    have hsymm : Measure.map (⇑(MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm)
        ((Measure.pi (fun p : ι => Measure.map (fun ω => Y ω p) μ)).prod
          (Measure.pi (fun p : ι => Measure.map (fun ω => Y ω p) μ)))
        = Measure.pi
            (fun p : ι => (Measure.map (fun ω => Y ω p) μ).prod (Measure.map (fun ω => Y ω p) μ)) := by
      have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
        (fun p : ι => Measure.map (fun ω => Y ω p) μ)
        (fun p : ι => Measure.map (fun ω => Y ω p) μ)
      rw [← hmp.map_eq]
      rw [Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm.measurable
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).measurable]
      simp
    have hstep : Measure.map (fun z : Ω × Ω => fun p : ι => (Y z.1 p, Y z.2 p)) (μ.prod μ)
        = Measure.map (⇑(MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm)
            ((Measure.map (fun ω => fun p : ι => Y ω p) μ).prod
              (Measure.map (fun ω => fun p : ι => Y ω p) μ)) := by
      have hF : Measurable (fun z : Ω × Ω =>
          ((fun ω => fun p : ι => Y ω p) z.1, (fun ω => fun p : ι => Y ω p) z.2)) := by fun_prop
      have hFmap : Measure.map (fun z : Ω × Ω =>
          ((fun ω => fun p : ι => Y ω p) z.1, (fun ω => fun p : ι => Y ω p) z.2)) (μ.prod μ)
          = (Measure.map (fun ω => fun p : ι => Y ω p) μ).prod
              (Measure.map (fun ω => fun p : ι => Y ω p) μ) :=
        (Measure.map_prod_map μ μ hYf_meas hYf_meas).symm
      have hcomp : (fun z : Ω × Ω => fun p : ι => (Y z.1 p, Y z.2 p))
          = ⇑(MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm ∘
            (fun z : Ω × Ω =>
              ((fun ω => fun p : ι => Y ω p) z.1, (fun ω => fun p : ι => Y ω p) z.2)) := by
        funext z p
        simp [MeasurableEquiv.arrowProdEquivProdArrow]
      rw [hcomp, ← Measure.map_map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm.measurable hF, hFmap]
    calc Measure.map (fun z : Ω × Ω => fun p : ι => (Y z.1 p, Y z.2 p)) (μ.prod μ)
        = Measure.map (⇑(MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm)
            ((Measure.pi (fun p : ι => Measure.map (fun ω => Y ω p) μ)).prod
              (Measure.pi (fun p : ι => Measure.map (fun ω => Y ω p) μ))) := by
          rw [hstep, hνY]
      _ = Measure.pi
            (fun p : ι => (Measure.map (fun ω => Y ω p) μ).prod (Measure.map (fun ω => Y ω p) μ)) :=
          hsymm
      _ = Measure.pi (fun p : ι => Measure.map (fun z : Ω × Ω => (Y z.1 p, Y z.2 p)) (μ.prod μ)) := by
          rw [hcoord]
  have hA : iIndepFun (fun p : ι => fun z : Ω × Ω => Y z.1 p - Y z.2 p) (μ.prod μ) := by
    have h := hpairpi.comp (fun p : ι => fun w : ℝ × ℝ => w.1 - w.2) (fun p => by fun_prop)
    simpa using h
  have hChild := statopia_math_node_547437943_24ab678f μ Y X σ hY_meas hX_meas hσ_meas hY_ind hYX_ind hσYX_ind
  refine ⟨hA, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have hfun : (fun z : Ω × Ω => -(Y z.1 p - Y z.2 p))
        = (fun z : Ω × Ω => Y z.1 p - Y z.2 p) ∘ Prod.swap := by
      funext z
      show -(Y z.1 p - Y z.2 p) = Y z.2 p - Y z.1 p
      ring
    rw [hfun, ← Measure.map_map
      (by fun_prop : Measurable (fun z : Ω × Ω => Y z.1 p - Y z.2 p))
      (by fun_prop : Measurable (Prod.swap : Ω × Ω → Ω × Ω)), Measure.prod_swap]
  · exact hChild.1
  · exact measurable_pi_iff.mpr (fun p => (measurable_pi_iff.mp hσ_meas p).comp measurable_fst)
  · exact fun z p => hσ_rad z.1 p
  · exact hChild.2
  · exact (statopia_math_node_2826286112_d80fd4e9 μ Y X σ hY_meas hX_meas hσ_meas hYX_ind hσYX_ind).1
  · exact statopia_math_node_4265748286_76280a65 μ Y X σ hY_meas hX_meas hσ_meas hYX_ind hσYX_ind
  /- @proof-region region.target-node.session.ec6b5a2d2d7569d9 end -/

end
end Statlib.Imported

