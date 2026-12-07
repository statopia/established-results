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
theorem statopia_math_node_1888739706_99755842 : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {β : ι → Type*} [∀ p, MeasurableSpace (β p)]
    (F : (p : ι) → Ω → β p)
    (hF : ∀ p, Measurable (F p))
    (hindep : iIndepFun F μ),
    (μ.prod μ).map (fun q : Ω × Ω => fun p : ι => (F p q.1, F p q.2)) =
        Measure.pi (fun p : ι => (μ.map (F p)).prod (μ.map (F p))) ∧
      (∀ (Ψ : ((p : ι) → β p × β p) → ℝ), Measurable Ψ →
        ((∀ z, 0 ≤ Ψ z) ∨ (∃ C : ℝ, ∀ z, |Ψ z| ≤ C)) →
        ∫ q : Ω × Ω, Ψ (fun p : ι => (F p q.1, F p q.2)) ∂(μ.prod μ)
          = ∫ z, Ψ z ∂(Measure.pi (fun p : ι => (μ.map (F p)).prod (μ.map (F p))))) ∧
      (∀ (Φ : ((p : ι) → β p) → ((p : ι) → β p) → ℝ),
        Measurable (fun z : ((p : ι) → β p) × ((p : ι) → β p) => Φ z.1 z.2) →
        ((∀ x y, 0 ≤ Φ x y) ∨ (∃ C : ℝ, ∀ x y, |Φ x y| ≤ C)) →
        ∫ q : Ω × Ω, Φ (fun p : ι => F p q.1) (fun p : ι => F p q.2) ∂(μ.prod μ)
          = ∫ z, Φ (fun p : ι => (z p).1) (fun p : ι => (z p).2)
              ∂(Measure.pi (fun p : ι => (μ.map (F p)).prod (μ.map (F p))))) := by
  /- @proof-region region.target-node.session.2378f7e071edc49b begin -/
  intro ι _ Ω _ μ _ β _ F hF hindep
  have hφ : Measurable (fun q : Ω × Ω => fun p : ι => (F p q.1, F p q.2)) := by
    refine measurable_pi_lambda _ (fun p => ?_)
    exact Measurable.prodMk (Measurable.comp (hF p) measurable_fst)
      (Measurable.comp (hF p) measurable_snd)
  have hmeasure : Measure.map (fun q : Ω × Ω => fun p : ι => (F p q.1, F p q.2)) (μ.prod μ)
      = Measure.pi (fun p : ι => (μ.map (F p)).prod (μ.map (F p))) := by
    haveI hprob : ∀ p : ι, IsProbabilityMeasure (μ.map (F p)) := fun p => ⟨by
      rw [Measure.map_apply (hF p) MeasurableSet.univ]
      simp⟩
    let C : (p : ι) → Set (Set (β p × β p)) := fun _ =>
      Set.image2 (fun x1 x2 => x1 ×ˢ x2) {s | MeasurableSet s} {t | MeasurableSet t}
    have hgen : ∀ p, MeasurableSpace.generateFrom (C p) = (inferInstance : MeasurableSpace (β p × β p)) :=
      fun _ => generateFrom_prod
    have hpiSys : ∀ p, IsPiSystem (C p) := by
      intro p
      have hpiMeas : IsPiSystem {s : Set (β p) | MeasurableSet s} := by
        intro s hs t ht _
        exact hs.inter ht
      exact IsPiSystem.prod hpiMeas hpiMeas
    have hspan : ∀ p, ((μ.map (F p)).prod (μ.map (F p))).FiniteSpanningSetsIn (C p) := by
      intro p
      refine ⟨fun _ => Set.univ, ?_, ?_, ?_⟩
      · intro n
        exact ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
      · intro n
        rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ]
        simp
      · ext x
        rw [Set.mem_iUnion]
        exact ⟨fun _ => trivial, fun _ => ⟨0, trivial⟩⟩
    have hrect : ∀ s : (p : ι) → Set (β p × β p), (∀ p, s p ∈ C p) →
        (Measure.map (fun q : Ω × Ω => fun p : ι => (F p q.1, F p q.2)) (μ.prod μ)) (Set.univ.pi s)
          = ∏ p, ((μ.map (F p)).prod (μ.map (F p))) (s p) := by
      intro s hs
      have hex : ∀ p, ∃ a b : Set (β p), MeasurableSet a ∧ MeasurableSet b ∧ s p = a ×ˢ b := by
        intro p
        obtain ⟨a, ha, b, hb, hab⟩ := hs p
        exact ⟨a, b, ha, hb, hab.symm⟩
      choose A B hA hB hAB using hex
      have hsp : ∀ p, MeasurableSet (s p) := fun p => by
        rw [hAB p]
        exact (hA p).prod (hB p)
      have hset : MeasurableSet (Set.univ.pi s) := by
        have hEq : Set.univ.pi s = ⋂ p, Function.eval p ⁻¹' s p := by
          ext z
          simp [Set.mem_pi, Set.mem_iInter]
        rw [hEq]
        exact MeasurableSet.iInter (fun p => (measurable_pi_apply p) (hsp p))
      have hIA : μ (⋂ p, F p ⁻¹' A p) = ∏ p, μ (F p ⁻¹' A p) := by
        have h : μ (⋂ p ∈ (Finset.univ : Finset ι), F p ⁻¹' A p)
            = ∏ p ∈ (Finset.univ : Finset ι), μ (F p ⁻¹' A p) :=
          (iIndepFun_iff_measure_inter_preimage_eq_mul (f := F)).mp hindep
            (Finset.univ : Finset ι) (fun p _ => hA p)
        simpa using h
      have hIB : μ (⋂ p, F p ⁻¹' B p) = ∏ p, μ (F p ⁻¹' B p) := by
        have h : μ (⋂ p ∈ (Finset.univ : Finset ι), F p ⁻¹' B p)
            = ∏ p ∈ (Finset.univ : Finset ι), μ (F p ⁻¹' B p) :=
          (iIndepFun_iff_measure_inter_preimage_eq_mul (f := F)).mp hindep
            (Finset.univ : Finset ι) (fun p _ => hB p)
        simpa using h
      have hpre : (fun q : Ω × Ω => fun p : ι => (F p q.1, F p q.2)) ⁻¹' (Set.univ.pi s)
          = (⋂ p, F p ⁻¹' A p) ×ˢ (⋂ p, F p ⁻¹' B p) := by
        ext q
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
          Set.mem_iInter, hAB]
        exact ⟨fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩,
          fun h p => ⟨h.1 p, h.2 p⟩⟩
      rw [Measure.map_apply hφ hset, hpre, Measure.prod_prod, hIA, hIB,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [← Measure.map_apply (hF p) (hA p), ← Measure.map_apply (hF p) (hB p), hAB p,
        Measure.prod_prod]
    exact (Measure.pi_eq_generateFrom (C := C)
      (μ := fun p : ι => (μ.map (F p)).prod (μ.map (F p))) hgen hpiSys hspan hrect).symm
  have hΨall : ∀ (Ψ : ((p : ι) → β p × β p) → ℝ), Measurable Ψ →
      ∫ q : Ω × Ω, Ψ (fun p : ι => (F p q.1, F p q.2)) ∂(μ.prod μ)
        = ∫ z, Ψ z ∂(Measure.pi (fun p : ι => (μ.map (F p)).prod (μ.map (F p)))) := by
    intro Ψ hΨ
    have h := integral_map (μ := μ.prod μ)
      (φ := fun q : Ω × Ω => fun p : ι => (F p q.1, F p q.2))
      hφ.aemeasurable (f := Ψ) hΨ.aestronglyMeasurable
    rw [hmeasure] at h
    exact h.symm
  refine ⟨hmeasure, ?_, ?_⟩
  · intro Ψ hΨ hcond
    exact hΨall Ψ hΨ
  · intro Φ hΦ hcond
    have h1 : Measurable (fun z : ((p : ι) → β p × β p) => fun p : ι => (z p).1) :=
      measurable_pi_lambda _ (fun p => measurable_fst.comp (measurable_pi_apply p))
    have h2 : Measurable (fun z : ((p : ι) → β p × β p) => fun p : ι => (z p).2) :=
      measurable_pi_lambda _ (fun p => measurable_snd.comp (measurable_pi_apply p))
    have hΨ : Measurable
        (fun z : ((p : ι) → β p × β p) => Φ (fun p : ι => (z p).1) (fun p : ι => (z p).2)) :=
      Measurable.comp hΦ (Measurable.prodMk h1 h2)
    have hres := hΨall
      (fun z : ((p : ι) → β p × β p) => Φ (fun p : ι => (z p).1) (fun p : ι => (z p).2)) hΨ
    simpa using hres
  /- @proof-region region.target-node.session.2378f7e071edc49b end -/

end
end Statlib.Imported

