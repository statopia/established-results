import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_1015406047_98a00a87 : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → H) (lam : ℝ) (hlam : 0 < lam)
    (hf_meas : Measurable f) (hf_int : Integrable f μ)
    (hf_exp : Integrable (fun ω => Real.exp (lam * ‖f ω‖)) μ)
    (hf_center : ∫ ω, f ω ∂μ = 0),
    (Integrable (fun x : H => Real.exp (lam * ‖x‖)) (Measure.map f μ)) ∧
    (Integrable (fun x : H => x) (Measure.map f μ)) ∧
    (∫ x, x ∂(Measure.map f μ) = 0) ∧
    (∫ x, (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) ∂(Measure.map f μ) =
      ∫ ω, (Real.exp (lam * ‖f ω‖) - 1 - lam * ‖f ω‖) ∂μ) := by
  /- @proof-region region.target-node.session.db63907fa4441d21 begin -/
  intro H _ _ _ _ _ Ω _ μ _ f lam hlam hf_meas hf_int hf_exp hf_center
  have h1asm : AEStronglyMeasurable (fun x : H => Real.exp (lam * ‖x‖)) (Measure.map f μ) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have h4asm :
      AEStronglyMeasurable (fun x : H => Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖)
        (Measure.map f μ) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hid_asm : AEStronglyMeasurable (fun x : H => x) (Measure.map f μ) := by
    have hf_aesm : AEStronglyMeasurable f μ := hf_int.aestronglyMeasurable
    obtain ⟨t, ht_sep, ht_ae⟩ := hf_aesm.isSeparable_ae_range
    have hS_cl : IsClosed (closure t) := isClosed_closure
    have hS_meas : MeasurableSet (closure t) := hS_cl.measurableSet
    have ht_ae' : ∀ᵐ ω ∂μ, f ω ∈ closure t := ht_ae.mono fun ω hω => subset_closure hω
    have hne : (closure t).Nonempty := by
      have hne' : t.Nonempty := by
        rcases Set.eq_empty_or_nonempty t with h | h
        · exfalso
          rw [h] at ht_ae
          rw [MeasureTheory.ae_iff] at ht_ae
          have hset : {ω : Ω | ¬ f ω ∈ (∅ : Set H)} = Set.univ := by simp
          rw [hset, measure_univ] at ht_ae
          exact one_ne_zero ht_ae
        · exact h
      exact hne'.mono subset_closure
    obtain ⟨g, hg_sm, hg_mem, hf_eq_g⟩ :=
      hf_aesm.exists_stronglyMeasurable_range_subset hS_meas hne ht_ae'
    have hg_meas : Measurable g := (stronglyMeasurable_iff_measurable_separable.mp hg_sm).1
    set g' : Ω → Subtype (fun x : H => x ∈ closure t) := fun ω => ⟨g ω, hg_mem ω⟩
    have hg'_meas : Measurable g' := hg_meas.subtype_mk (h := hg_mem)
    have hval_meas : Measurable (Subtype.val : Subtype (fun x : H => x ∈ closure t) → H) :=
      continuous_subtype_val.measurable
    have hmap1 : Measure.map f μ = Measure.map g μ := Measure.map_congr hf_eq_g
    have hmap2 : Measure.map g μ =
        Measure.map (Subtype.val : Subtype (fun x : H => x ∈ closure t) → H)
          (Measure.map g' μ) := by
      rw [MeasureTheory.Measure.map_map hval_meas hg'_meas]
      rfl
    have hsub : AEStronglyMeasurable
        ((fun x : H => x) ∘ (Subtype.val : Subtype (fun x : H => x ∈ closure t) → H))
        (Measure.map g' μ) := by
      have hsm : StronglyMeasurable
          ((fun x : H => x) ∘ (Subtype.val : Subtype (fun x : H => x ∈ closure t) → H)) := by
        rw [stronglyMeasurable_iff_measurable_separable]
        refine ⟨?_, ?_⟩
        · simpa using hval_meas
        · have hr : Set.range
              ((fun x : H => x) ∘ (Subtype.val : Subtype (fun x : H => x ∈ closure t) → H))
              = closure t := by
            ext x
            constructor
            · rintro ⟨s, rfl⟩
              exact s.2
            · intro hx
              exact ⟨⟨x, hx⟩, rfl⟩
          rw [hr]
          exact ht_sep.closure
      exact hsm.aestronglyMeasurable
    have hval_emb : MeasurableEmbedding
        (Subtype.val : Subtype (fun x : H => x ∈ closure t) → H) :=
      ⟨fun a b hab => Subtype.ext hab, hval_meas,
        fun u hu => MeasurableSet.subtype_image (s := closure t) hS_meas hu⟩
    have hkey : AEStronglyMeasurable (fun x : H => x)
        (Measure.map (Subtype.val : Subtype (fun x : H => x ∈ closure t) → H)
          (Measure.map g' μ)) :=
      (MeasurableEmbedding.aestronglyMeasurable_map_iff
        (f := (Subtype.val : Subtype (fun x : H => x ∈ closure t) → H)) hval_emb
        (g := fun x : H => x)).mpr hsub
    rw [hmap1, hmap2]
    exact hkey
  have h1 : Integrable (fun x : H => Real.exp (lam * ‖x‖)) (Measure.map f μ) := by
    rw [MeasureTheory.integrable_map_measure h1asm hf_meas.aemeasurable]
    exact hf_exp
  have h2 : Integrable (fun x : H => x) (Measure.map f μ) := by
    rw [MeasureTheory.integrable_map_measure hid_asm hf_meas.aemeasurable]
    exact hf_int
  have h3 : ∫ x, x ∂(Measure.map f μ) = 0 := by
    rw [MeasureTheory.integral_map hf_meas.aemeasurable hid_asm]
    exact hf_center
  have h4 : ∫ x, (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) ∂(Measure.map f μ)
      = ∫ ω, (Real.exp (lam * ‖f ω‖) - 1 - lam * ‖f ω‖) ∂μ := by
    rw [MeasureTheory.integral_map hf_meas.aemeasurable h4asm]
  exact ⟨h1, h2, h3, h4⟩
  /- @proof-region region.target-node.session.db63907fa4441d21 end -/

end Statlib.Imported
end

