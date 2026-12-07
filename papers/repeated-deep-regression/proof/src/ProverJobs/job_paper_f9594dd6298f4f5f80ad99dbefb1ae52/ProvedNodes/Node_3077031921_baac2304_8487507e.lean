import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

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
theorem statopia_math_node_3077031921_baac2304 : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒳' : Type*} [MeasurableSpace 𝒳']
    (Z : Ω → ι → ℝ) (X : Ω → ι → 𝒳') (σ : Ω → ι → ℝ)
    (hZ_meas : ∀ p : ι, Measurable (fun ω => Z ω p))
    (hX_meas : ∀ p : ι, Measurable (fun ω => X ω p))
    (hZ_ind : iIndepFun (fun p : ι => fun ω => Z ω p) μ)
    (hZ_symm : ∀ p : ι,
      Measure.map (fun ω => Z ω p) μ = Measure.map (fun ω => -Z ω p) μ)
    (hZX_ind : Indep
      (MeasurableSpace.comap (fun ω => fun p : ι => Z ω p)
        (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p : ι => X ω p)
        (inferInstance : MeasurableSpace (ι → 𝒳'))) μ)
    (hσ_meas : Measurable σ)
    (hσ_rad : ∀ ω (p : ι), σ ω p = 1 ∨ σ ω p = -1)
    (hσ_ind : Indep
      (MeasurableSpace.comap (fun ω => fun p : ι => σ ω p)
        (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p : ι => (Z ω p, X ω p))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))) μ),
    Measure.map (fun ω =>
        (((fun p : ι => σ ω p * Z ω p), (fun p : ι => X ω p)) :
          (ι → ℝ) × (ι → 𝒳'))) μ =
      Measure.map (fun ω =>
        (((fun p : ι => Z ω p), (fun p : ι => X ω p)) :
          (ι → ℝ) × (ι → 𝒳'))) μ ∧
    ∀ (F : (ι → ℝ) × (ι → 𝒳') → ℝ), Measurable F →
      ((∀ y : (ι → ℝ) × (ι → 𝒳'), 0 ≤ F y) ∨
        Integrable F (Measure.map (fun ω =>
          (((fun p : ι => Z ω p), (fun p : ι => X ω p)) :
            (ι → ℝ) × (ι → 𝒳'))) μ)) →
      ∫ ω, F ((fun p : ι => σ ω p * Z ω p), (fun p : ι => X ω p)) ∂μ =
        ∫ ω, F ((fun p : ι => Z ω p), (fun p : ι => X ω p)) ∂μ := by
  /- @proof-region region.target-node.session.dcd8460cbb634aa2 begin -/
  intro ι _ Ω _ μ _ 𝒳' _ Z X σ hZ_meas hX_meas hZ_ind hZ_symm hZX_ind hσ_meas hσ_rad hσ_ind
  have hZmA : Measurable Z := measurable_pi_iff.mpr hZ_meas
  have hXmA : Measurable X := measurable_pi_iff.mpr hX_meas
  have hZX : Z ⟂ᵢ[μ] X := (IndepFun_iff_Indep Z X μ).mpr hZX_ind
  have hν : Measure.map (fun ω => (Z ω, X ω)) μ
      = (Measure.map Z μ).prod (Measure.map X μ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZmA.aemeasurable hXmA.aemeasurable).mp hZX
  have hZpi : Measure.map Z μ = Measure.pi (fun p => Measure.map (fun ω => Z ω p) μ) :=
    (iIndepFun_iff_map_fun_eq_pi_map (f := fun p => fun ω => Z ω p)
      (fun p => (hZ_meas p).aemeasurable)).mp hZ_ind
  have hL2 : ∀ s : ι → ℝ, (∀ p, s p = 1 ∨ s p = -1) →
      Measure.map (fun z => fun p => s p * z p) (Measure.map Z μ) = Measure.map Z μ := by
    intro s hs
    rw [hZpi]
    have hcomp : Measure.map (fun z => fun p => s p * z p)
        (Measure.pi (fun p => Measure.map (fun ω => Z ω p) μ))
        = Measure.pi (fun p => Measure.map (fun t => s p * t) (Measure.map (fun ω => Z ω p) μ)) := by
      apply Measure.pi_map_pi
      intro p
      exact (measurable_const.mul measurable_id).aemeasurable
    rw [hcomp]
    congr 1
    funext p
    rcases hs p with h1 | h1
    · rw [h1, show (fun t : ℝ => (1:ℝ) * t) = id from funext (fun t => one_mul t)]
      exact Measure.map_id
    · have hrw : Measure.map (fun t : ℝ => s p * t) (Measure.map (fun ω => Z ω p) μ)
          = Measure.map (fun ω => -(Z ω p)) μ := by
        rw [h1, show (fun t : ℝ => (-1:ℝ) * t) = (fun t => -t) from funext (fun t => neg_one_mul t)]
        rw [Measure.map_map (by fun_prop) (hZ_meas p)]
        rfl
      rw [hrw]
      exact (hZ_symm p).symm
  have hlaw : Measure.map (fun ω => ((fun p : ι => σ ω p * Z ω p), (fun p : ι => X ω p))) μ
      = Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ := by
    have hΦ0m : Measurable (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) := by fun_prop
    have hσind_fun : σ ⟂ᵢ[μ] (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) := by
      have hc : σ ⟂ᵢ[μ] (fun ω => fun p : ι => (Z ω p, X ω p)) := hσ_ind
      have he : Measurable (fun (f : ι → (ℝ × 𝒳')) => ((fun p : ι => (f p).1), (fun p : ι => (f p).2))) := by fun_prop
      have hcomp := hc.comp (measurable_id : Measurable (id : (ι → ℝ) → (ι → ℝ))) he
      simpa only [Function.id_comp] using hcomp
    have htriple : Measure.map (fun ω => (σ ω, ((fun p : ι => Z ω p), (fun p : ι => X ω p)))) μ
        = (Measure.map σ μ).prod (Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ) :=
      (indepFun_iff_map_prod_eq_prod_map_map hσ_meas.aemeasurable hΦ0m.aemeasurable).mp hσind_fun
    have hflip : ∀ s : ι → ℝ, (∀ p, s p = 1 ∨ s p = -1) →
        Measure.map (fun ω => ((fun p : ι => s p * Z ω p), (fun p : ι => X ω p))) μ
          = Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ := by
      intro s hs
      rw [hν]
      rw [show (fun ω => ((fun p : ι => s p * Z ω p), (fun p : ι => X ω p)))
          = Prod.map (fun z : ι → ℝ => fun p => s p * z p) id ∘ (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) from by funext ω; rfl]
      rw [← Measure.map_map (by fun_prop : Measurable (Prod.map (fun z : ι → ℝ => fun p => s p * z p) (id : (ι → 𝒳') → (ι → 𝒳')))) hΦ0m]
      rw [hν, ← Measure.map_prod_map (Measure.map Z μ) (Measure.map X μ) (by fun_prop : Measurable (fun z : ι → ℝ => fun p => s p * z p)) measurable_id, Measure.map_id, hL2 s hs]
    let Gfun : (ι → ℝ) → (ι → ℝ) × (ι → 𝒳') → (ι → ℝ) × (ι → 𝒳') :=
      fun s => Prod.map (fun z => fun p => s p * z p) id
    have hfib : ∀ s : ι → ℝ, (∀ p, s p = 1 ∨ s p = -1) →
        Measure.map (Gfun s) (Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ)
          = Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ := by
      intro s hs
      have hGs : Gfun s = Prod.map (fun z : ι → ℝ => fun p => s p * z p) id := rfl
      rw [hGs, Measure.map_map (by fun_prop : Measurable (Prod.map (fun z : ι → ℝ => fun p => s p * z p) (id : (ι → 𝒳') → (ι → 𝒳')))) hΦ0m]
      exact hflip s hs
    have hae_rad : ∀ᵐ s ∂(Measure.map σ μ), ∀ p, s p = 1 ∨ s p = -1 := by
      rw [MeasureTheory.ae_map_iff hσ_meas.aemeasurable]
      · exact Filter.Eventually.of_forall hσ_rad
      · rw [show {x : ι → ℝ | ∀ p, x p = 1 ∨ x p = -1} = ⋂ p, (fun x : ι → ℝ => x p) ⁻¹' ({1, -1} : Set ℝ) from by
              ext x; simp [Set.mem_iInter]]
        measurability
    have hae : ∀ᵐ s ∂(Measure.map σ μ),
        Measure.map (Gfun s) (Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ)
          = Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ :=
      hae_rad.mono (fun s hs => hfib s hs)
    have hGmeas : Measurable (Function.uncurry Gfun) := by
      show Measurable (fun (p : (ι → ℝ) × ((ι → ℝ) × (ι → 𝒳'))) => (fun q => p.1 q * p.2.1 q, p.2.2))
      fun_prop
    have hkernel : Measure.map (Function.uncurry Gfun)
        ((Measure.map σ μ).prod (Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ))
          = Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ := by
      ext A hA
      have hA' : MeasurableSet ((Function.uncurry Gfun) ⁻¹' A) := hGmeas hA
      rw [Measure.map_apply hGmeas hA, Measure.prod_apply hA']
      have hsec : ∀ s, Prod.mk s ⁻¹' ((Function.uncurry Gfun) ⁻¹' A) = (Gfun s) ⁻¹' A := fun s => rfl
      simp_rw [hsec]
      have haeA : ∀ᵐ s ∂(Measure.map σ μ),
          (Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ) ((Gfun s) ⁻¹' A)
            = (Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ) A := by
        filter_upwards [hae] with s hs
        have hGsmeas : Measurable (Gfun s) := by
          show Measurable (fun y : (ι → ℝ) × (ι → 𝒳') => (fun q => s q * y.1 q, y.2))
          fun_prop
        rw [← Measure.map_apply hGsmeas hA, hs]
      haveI : IsProbabilityMeasure (Measure.map σ μ) := MeasureTheory.Measure.isProbabilityMeasure_map hσ_meas.aemeasurable
      rw [lintegral_congr_ae haeA, lintegral_const, measure_univ, mul_one]
    have hΦ1_eq : (fun ω => ((fun p : ι => σ ω p * Z ω p), (fun p : ι => X ω p)))
        = Function.uncurry Gfun ∘ (fun ω => (σ ω, ((fun p : ι => Z ω p), (fun p : ι => X ω p)))) := by
      funext ω; rfl
    calc Measure.map (fun ω => ((fun p : ι => σ ω p * Z ω p), (fun p : ι => X ω p))) μ
        = Measure.map (Function.uncurry Gfun ∘ (fun ω => (σ ω, ((fun p : ι => Z ω p), (fun p : ι => X ω p))))) μ := by rw [hΦ1_eq]
      _ = Measure.map (Function.uncurry Gfun) (Measure.map (fun ω => (σ ω, ((fun p : ι => Z ω p), (fun p : ι => X ω p)))) μ) := by
            rw [Measure.map_map hGmeas (by fun_prop : Measurable (fun ω => (σ ω, ((fun p : ι => Z ω p), (fun p : ι => X ω p)))))]
      _ = Measure.map (Function.uncurry Gfun) ((Measure.map σ μ).prod (Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ)) := by rw [htriple]
      _ = Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ := hkernel
  refine ⟨hlaw, ?_⟩
  intro F hF hFint
  have hΦ0m : Measurable (fun ω => (Z ω, X ω)) := by fun_prop
  have hσp : ∀ p, Measurable (fun ω => σ ω p) := fun p => measurable_pi_iff.mp hσ_meas p
  have hPZm : Measurable (fun ω => fun p => σ ω p * Z ω p) :=
    measurable_pi_iff.mpr (fun p => (hσp p).mul (hZ_meas p))
  have hΦ1m : Measurable (fun ω => ((fun p : ι => σ ω p * Z ω p), (fun p : ι => X ω p))) :=
    by fun_prop
  calc ∫ ω, F ((fun p : ι => σ ω p * Z ω p), (fun p : ι => X ω p)) ∂μ
      = ∫ y, F y ∂(Measure.map (fun ω => ((fun p : ι => σ ω p * Z ω p), (fun p : ι => X ω p))) μ) :=
        (integral_map hΦ1m.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(Measure.map (fun ω => ((fun p : ι => Z ω p), (fun p : ι => X ω p))) μ) := by rw [hlaw]
    _ = ∫ ω, F ((fun p : ι => Z ω p), (fun p : ι => X ω p)) ∂μ :=
        integral_map hΦ0m.aemeasurable hF.aestronglyMeasurable
  /- @proof-region region.target-node.session.dcd8460cbb634aa2 end -/

end
end Statlib.Imported

