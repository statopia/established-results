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
theorem statopia_math_node_547437943_24ab678f : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒳' : Type*} [MeasurableSpace 𝒳']
    (Y : Ω → ι → ℝ) (X : Ω → ι → 𝒳') (σ : Ω → ι → ℝ)
    (hY_meas : ∀ p : ι, Measurable (fun ω => Y ω p))
    (hX_meas : ∀ p : ι, Measurable (fun ω => X ω p))
    (hσ_meas : Measurable σ)
    (hY_ind : iIndepFun (fun p : ι => fun ω => Y ω p) μ)
    (hYX_ind : Indep
      (MeasurableSpace.comap (fun ω => fun p : ι => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p : ι => X ω p)
        (inferInstance : MeasurableSpace (ι → 𝒳'))) μ)
    (hσYX_ind : Indep
      (MeasurableSpace.comap (fun ω => fun p : ι => σ ω p)
        (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p : ι => (Y ω p, X ω p))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))) μ),
    (Indep
      (MeasurableSpace.comap (fun z : Ω × Ω => fun p : ι => Y z.1 p - Y z.2 p)
        (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun z : Ω × Ω => fun p : ι => X z.1 p)
        (inferInstance : MeasurableSpace (ι → 𝒳'))) (μ.prod μ)) ∧
    (Indep
      (MeasurableSpace.comap (fun z : Ω × Ω => fun p : ι => σ z.1 p)
        (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap
        (fun z : Ω × Ω => fun p : ι => (Y z.1 p - Y z.2 p, X z.1 p))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))) (μ.prod μ)) := by
  /- @proof-region region.target-node.session.1616b899fe857a7c begin -/
  intro ι _ Ω _ μ _ 𝒳' _ Y X σ hY_meas hX_meas hσ_meas hY_ind hYX_ind hσYX_ind
  have hYf : Measurable fun ω : Ω => fun p : ι => Y ω p := measurable_pi_iff.mpr hY_meas
  have hXf : Measurable fun ω : Ω => fun p : ι => X ω p := measurable_pi_iff.mpr hX_meas
  have hσf : Measurable fun ω : Ω => fun p : ι => σ ω p := hσ_meas
  let νY : Measure (ι → ℝ) := Measure.map (fun ω : Ω => fun p : ι => Y ω p) μ
  let νX : Measure (ι → 𝒳') := Measure.map (fun ω : Ω => fun p : ι => X ω p) μ
  let νσ : Measure (ι → ℝ) := Measure.map (fun ω : Ω => fun p : ι => σ ω p) μ
  have hfst : Measure.map Prod.fst (μ.prod μ) = μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hA_law : Measure.map (fun z : Ω × Ω => ((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p))) (μ.prod μ) = νY.prod νY := by
    exact (Measure.map_prod_map (μa := μ) (μc := μ) (f := fun ω : Ω => fun p : ι => Y ω p)
      (g := fun ω : Ω => fun p : ι => Y ω p) hYf hYf).symm
  have hB_law : Measure.map (fun z : Ω × Ω => fun p : ι => X z.1 p) (μ.prod μ) = νX := by
    rw [show (fun z : Ω × Ω => fun p : ι => X z.1 p) = (fun ω : Ω => fun p : ι => X ω p) ∘ Prod.fst from rfl,
      ← Measure.map_map hXf measurable_fst, hfst]
  have hS_law : Measure.map (fun z : Ω × Ω => fun p : ι => σ z.1 p) (μ.prod μ) = νσ := by
    rw [show (fun z : Ω × Ω => fun p : ι => σ z.1 p) = (fun ω : Ω => fun p : ι => σ ω p) ∘ Prod.fst from rfl,
      ← Measure.map_map hσf measurable_fst, hfst]
  have hswapfun : Measurable fun p : ((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ) => ((p.1.1, p.2), p.1.2) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hswap2 : Measurable fun p : (ι → ℝ) × ((ι → 𝒳') × (ι → ℝ)) => (p.1, (p.2.2, p.2.1)) :=
    measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  let e1 : ((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ) ≃ᵐ (ι → ℝ) × ((ι → 𝒳') × (ι → ℝ)) := MeasurableEquiv.prodAssoc
  let e3 : ((ι → ℝ) × (ι → ℝ)) × (ι → 𝒳') ≃ᵐ (ι → ℝ) × ((ι → ℝ) × (ι → 𝒳')) := MeasurableEquiv.prodAssoc
  have assoc_swap₁ : Measure.map (fun p : ((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ) => ((p.1.1, p.2), p.1.2)) ((νY.prod νX).prod νY) = (νY.prod νY).prod νX := by
    have step1 : Measure.map (⇑e1) ((νY.prod νX).prod νY) = νY.prod (νX.prod νY) := Measure.prodAssoc_prod
    have step2 : Measure.map (fun p : (ι → ℝ) × ((ι → 𝒳') × (ι → ℝ)) => (p.1, (p.2.2, p.2.1))) (νY.prod (νX.prod νY)) = νY.prod (νY.prod νX) := by
      have h := Measure.map_prod_map (μa := νY) (μc := νX.prod νY) (f := id)
        (g := (Prod.swap : (ι → 𝒳') × (ι → ℝ) → (ι → ℝ) × (ι → 𝒳'))) measurable_id
        (measurable_snd.prodMk measurable_fst)
      rw [Measure.map_id, Measure.prod_swap] at h
      exact h.symm
    have step3 : Measure.map (⇑e3.symm) (νY.prod (νY.prod νX)) = (νY.prod νY).prod νX :=
      MeasurePreserving.map_eq (MeasurePreserving.symm _ (measurePreserving_prodAssoc νY νY νX))
    rw [show (fun p : ((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ) => ((p.1.1, p.2), p.1.2)) =
      (⇑e3.symm ∘ (fun p : (ι → ℝ) × ((ι → 𝒳') × (ι → ℝ)) => (p.1, (p.2.2, p.2.1))) ∘ ⇑e1) from rfl]
    rw [← Measure.map_map (g := ⇑e3.symm)
      (f := (fun p : (ι → ℝ) × ((ι → 𝒳') × (ι → ℝ)) => (p.1, (p.2.2, p.2.1))) ∘ ⇑e1)
      (MeasurableEquiv.measurable _) (hswap2.comp (MeasurableEquiv.measurable _))]
    rw [← Measure.map_map (g := fun p : (ι → ℝ) × ((ι → 𝒳') × (ι → ℝ)) => (p.1, (p.2.2, p.2.1)))
      (f := ⇑e1) hswap2 (MeasurableEquiv.measurable _)]
    rw [step1, step2, step3]
  let e4 : ((ι → ℝ) × ((ι → ℝ) × (ι → 𝒳'))) × (ι → ℝ) ≃ᵐ (ι → ℝ) × (((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ)) := MeasurableEquiv.prodAssoc
  have assoc_swap₂ : Measure.map (fun q : ((ι → ℝ) × ((ι → ℝ) × (ι → 𝒳'))) × (ι → ℝ) => (q.1.1, ((q.1.2.1, q.2), q.1.2.2))) ((νσ.prod (νY.prod νX)).prod νY) = νσ.prod ((νY.prod νY).prod νX) := by
    have stepa : Measure.map (⇑e4) ((νσ.prod (νY.prod νX)).prod νY) = νσ.prod ((νY.prod νX).prod νY) := Measure.prodAssoc_prod
    have stepb : Measure.map (fun r : (ι → ℝ) × (((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ)) => (r.1, ((r.2.1.1, r.2.2), r.2.1.2))) (νσ.prod ((νY.prod νX).prod νY)) = νσ.prod ((νY.prod νY).prod νX) := by
      have h := Measure.map_prod_map (μa := νσ) (μc := (νY.prod νX).prod νY) (f := id)
        (g := fun p : ((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ) => ((p.1.1, p.2), p.1.2)) measurable_id hswapfun
      rw [Measure.map_id, assoc_swap₁] at h
      exact h.symm
    rw [show (fun q : ((ι → ℝ) × ((ι → ℝ) × (ι → 𝒳'))) × (ι → ℝ) => (q.1.1, ((q.1.2.1, q.2), q.1.2.2))) =
      ((fun r : (ι → ℝ) × (((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ)) => (r.1, ((r.2.1.1, r.2.2), r.2.1.2))) ∘ ⇑e4) from rfl]
    rw [← Measure.map_map
      (g := fun r : (ι → ℝ) × (((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ)) => (r.1, ((r.2.1.1, r.2.2), r.2.1.2)))
      (f := ⇑e4) (measurable_fst.prodMk (hswapfun.comp measurable_snd)) (MeasurableEquiv.measurable _)]
    rw [stepa, stepb]
  have hG : Measure.map (fun ω : Ω => ((fun p : ι => Y ω p), (fun p : ι => X ω p))) μ = νY.prod νX :=
    (indepFun_iff_map_prod_eq_prod_map_map hYf.aemeasurable hXf.aemeasurable).mp hYX_ind
  have hmbleW : Measurable fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => X z.1 p)), (fun p : ι => Y z.2 p)) :=
    ((hYf.comp measurable_fst).prodMk (hXf.comp measurable_fst)).prodMk (hYf.comp measurable_snd)
  have hW : Measure.map (fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => X z.1 p)), (fun p : ι => Y z.2 p))) (μ.prod μ) = (νY.prod νX).prod νY := by
    have h := Measure.map_prod_map (μa := μ) (μc := μ)
      (f := fun ω : Ω => ((fun p : ι => Y ω p), (fun p : ι => X ω p))) (g := fun ω : Ω => fun p : ι => Y ω p)
      (hYf.prodMk hXf) hYf
    rw [hG] at h
    exact h.symm
  have hLaw1 : Measure.map (fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p))) (μ.prod μ) = (νY.prod νY).prod νX := by
    rw [show (fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p))) =
        ((fun p : ((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ) => ((p.1.1, p.2), p.1.2)) ∘
          (fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => X z.1 p)), (fun p : ι => Y z.2 p)))) from rfl,
      ← Measure.map_map (g := fun p : ((ι → ℝ) × (ι → 𝒳')) × (ι → ℝ) => ((p.1.1, p.2), p.1.2))
        (f := fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => X z.1 p)), (fun p : ι => Y z.2 p)))
        hswapfun hmbleW,
      hW, assoc_swap₁]
  have key1 : (fun z : Ω × Ω => ((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p))) ⟂ᵢ[μ.prod μ] (fun z : Ω × Ω => fun p : ι => X z.1 p) := by
    have hmA : Measurable fun z : Ω × Ω => ((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)) :=
      (hYf.comp measurable_fst).prodMk (hYf.comp measurable_snd)
    have hmB : Measurable fun z : Ω × Ω => fun p : ι => X z.1 p := hXf.comp measurable_fst
    refine (indepFun_iff_map_prod_eq_prod_map_map hmA.aemeasurable hmB.aemeasurable).mpr ?_
    show Measure.map (fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p))) (μ.prod μ) =
      (Measure.map (fun z : Ω × Ω => ((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p))) (μ.prod μ)).prod
        (Measure.map (fun z : Ω × Ω => fun p : ι => X z.1 p) (μ.prod μ))
    rw [hLaw1, hA_law, hB_law]
  have hψ : Measurable fun w : ι → (ℝ × 𝒳') => ((fun p : ι => (w p).1), (fun p : ι => (w p).2)) :=
    (measurable_pi_iff.mpr fun p => (measurable_pi_apply p).fst).prodMk
      (measurable_pi_iff.mpr fun p => (measurable_pi_apply p).snd)
  have hσpair : (fun ω : Ω => fun p : ι => σ ω p) ⟂ᵢ[μ] (fun ω : Ω => ((fun p : ι => Y ω p), (fun p : ι => X ω p))) :=
    IndepFun.comp hσYX_ind measurable_id hψ
      (φ := id) (ψ := fun w : ι → (ℝ × 𝒳') => ((fun p : ι => (w p).1), (fun p : ι => (w p).2)))
  have hG₂ : Measure.map (fun ω : Ω => ((fun p : ι => σ ω p), ((fun p : ι => Y ω p), (fun p : ι => X ω p)))) μ = νσ.prod (νY.prod νX) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hσf.aemeasurable (hYf.prodMk hXf).aemeasurable).mp hσpair
    rw [hG] at h
    exact h
  have hmbleW₂ : Measurable fun z : Ω × Ω => (((fun p : ι => σ z.1 p), ((fun p : ι => Y z.1 p), (fun p : ι => X z.1 p))), (fun p : ι => Y z.2 p)) :=
    ((hσf.comp measurable_fst).prodMk ((hYf.comp measurable_fst).prodMk (hXf.comp measurable_fst))).prodMk
      (hYf.comp measurable_snd)
  have hW₂ : Measure.map (fun z : Ω × Ω => (((fun p : ι => σ z.1 p), ((fun p : ι => Y z.1 p), (fun p : ι => X z.1 p))), (fun p : ι => Y z.2 p))) (μ.prod μ) = (νσ.prod (νY.prod νX)).prod νY := by
    have h := Measure.map_prod_map (μa := μ) (μc := μ)
      (f := fun ω : Ω => ((fun p : ι => σ ω p), ((fun p : ι => Y ω p), (fun p : ι => X ω p))))
      (g := fun ω : Ω => fun p : ι => Y ω p) (hσf.prodMk (hYf.prodMk hXf)) hYf
    rw [hG₂] at h
    exact h.symm
  have hLaw2 : Measure.map (fun z : Ω × Ω => ((fun p : ι => σ z.1 p), (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p)))) (μ.prod μ) = νσ.prod ((νY.prod νY).prod νX) := by
    rw [show (fun z : Ω × Ω => ((fun p : ι => σ z.1 p), (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p)))) =
        ((fun q : ((ι → ℝ) × ((ι → ℝ) × (ι → 𝒳'))) × (ι → ℝ) => (q.1.1, ((q.1.2.1, q.2), q.1.2.2))) ∘
          (fun z : Ω × Ω => (((fun p : ι => σ z.1 p), ((fun p : ι => Y z.1 p), (fun p : ι => X z.1 p))), (fun p : ι => Y z.2 p)))) from rfl,
      ← Measure.map_map
        (g := fun q : ((ι → ℝ) × ((ι → ℝ) × (ι → 𝒳'))) × (ι → ℝ) => (q.1.1, ((q.1.2.1, q.2), q.1.2.2)))
        (f := fun z : Ω × Ω => (((fun p : ι => σ z.1 p), ((fun p : ι => Y z.1 p), (fun p : ι => X z.1 p))), (fun p : ι => Y z.2 p)))
        (measurable_fst.fst.prodMk (hswapfun.comp (measurable_fst.snd.prodMk measurable_snd))) hmbleW₂,
      hW₂, assoc_swap₂]
  have key2 : (fun z : Ω × Ω => fun p : ι => σ z.1 p) ⟂ᵢ[μ.prod μ] (fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p))) := by
    have hmS : Measurable fun z : Ω × Ω => fun p : ι => σ z.1 p := hσf.comp measurable_fst
    have hmT : Measurable fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p)) :=
      ((hYf.comp measurable_fst).prodMk (hYf.comp measurable_snd)).prodMk (hXf.comp measurable_fst)
    refine (indepFun_iff_map_prod_eq_prod_map_map hmS.aemeasurable hmT.aemeasurable).mpr ?_
    show Measure.map (fun z : Ω × Ω => ((fun p : ι => σ z.1 p), (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p)))) (μ.prod μ) =
      (Measure.map (fun z : Ω × Ω => fun p : ι => σ z.1 p) (μ.prod μ)).prod
        (Measure.map (fun z : Ω × Ω => (((fun p : ι => Y z.1 p), (fun p : ι => Y z.2 p)), (fun p : ι => X z.1 p))) (μ.prod μ))
    rw [hLaw2, hS_law, hLaw1]
  refine ⟨?_, ?_⟩
  · have hφ₁ : Measurable fun u : (ι → ℝ) × (ι → ℝ) => fun p : ι => u.1 p - u.2 p :=
      measurable_pi_iff.mpr fun p =>
        ((measurable_pi_apply p).comp measurable_fst).sub ((measurable_pi_apply p).comp measurable_snd)
    exact IndepFun.comp key1 hφ₁ measurable_id
      (φ := fun u : (ι → ℝ) × (ι → ℝ) => fun p : ι => u.1 p - u.2 p) (ψ := id)
  · have hφ₂ : Measurable fun w : ((ι → ℝ) × (ι → ℝ)) × (ι → 𝒳') => fun p : ι => (w.1.1 p - w.1.2 p, w.2 p) :=
      measurable_pi_iff.mpr fun p =>
        (((measurable_pi_apply p).comp measurable_fst.fst).sub ((measurable_pi_apply p).comp measurable_fst.snd)).prodMk
          ((measurable_pi_apply p).comp measurable_snd)
    exact IndepFun.comp key2 measurable_id hφ₂ (φ := id)
      (ψ := fun w : ((ι → ℝ) × (ι → ℝ)) × (ι → 𝒳') => fun p : ι => (w.1.1 p - w.1.2 p, w.2 p))

  /- @proof-region region.target-node.session.1616b899fe857a7c end -/

end
end Statlib.Imported

