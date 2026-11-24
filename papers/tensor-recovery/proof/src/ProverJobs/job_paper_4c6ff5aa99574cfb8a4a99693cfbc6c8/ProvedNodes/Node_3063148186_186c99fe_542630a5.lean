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
theorem statopia_math_node_3063148186_186c99fe : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (m : ℕ) (X : Fin m → Ω → H)
    (hmeas : ∀ i : Fin m, Measurable (X i))
    (hindep : iIndepFun X mu)
    (hint : ∀ i : Fin m, Integrable (X i) mu)
    (k : Fin m) (s : Finset (Fin m)) (hk : k ∉ s),
    IndepFun (fun ω => X k ω) (fun ω => ∑ i ∈ s, X i ω) mu := by
  /- @proof-region region.target-node.session.49bc82dd1b72bbd8 begin -/
  classical
  intro H _ _ _ _ _ Ω _ mu _ m X hmeas hindep hint k s hk
  let B : Ω → (↥s → H) := fun ω i => X (↑i) ω
  have htuple : IndepFun (fun ω => X k ω) B mu := by
    have hd : Disjoint ({k} : Finset (Fin m)) s := Finset.disjoint_singleton_left.mpr hk
    have h := iIndepFun.indepFun_finset ({k} : Finset (Fin m)) s hd hindep hmeas
    have hproj : Measurable (fun (u : ↥({k} : Finset (Fin m)) → H) => u ⟨k, Finset.mem_singleton_self k⟩) :=
      measurable_pi_apply _
    have h2 := h.comp hproj measurable_id
    simpa [B, Function.comp] using h2
  have hsurrogate : ∃ g : (↥s → H) → H, Measurable g ∧ (fun ω => g (B ω)) =ᵐ[mu] (fun ω => ∑ i ∈ s, X i ω) := by
    have hrange : ∀ i : ↥s, ∃ T : Set H, MeasurableSet T ∧ TopologicalSpace.IsSeparable T ∧ ∀ᵐ ω ∂mu, X (↑i) ω ∈ T := by
      intro i
      obtain ⟨t, ht_sep, ht_ae⟩ := MeasureTheory.AEStronglyMeasurable.isSeparable_ae_range ((hint (↑i)).aestronglyMeasurable)
      refine ⟨closure t, isClosed_closure.measurableSet, ht_sep.closure, ?_⟩
      filter_upwards [ht_ae] with ω hω
      exact subset_closure hω
    choose T hT_meas hT_sep hT_ae using hrange
    let g : (↥s → H) → H := fun t => ∑ i : ↥s, if t i ∈ T i then t i else 0
    have hpiece : ∀ i : ↥s, StronglyMeasurable (fun t : (↥s → H) => if t i ∈ T i then t i else 0) := by
      intro i
      rw [stronglyMeasurable_iff_measurable_separable]
      constructor
      · exact Measurable.ite ((hT_meas i).preimage (measurable_pi_apply i)) (measurable_pi_apply i) measurable_const
      · refine ((hT_sep i).union (Set.Finite.isSeparable (Set.finite_singleton (0 : H)))).mono ?_
        rintro _ ⟨t, rfl⟩
        by_cases h : t i ∈ T i
        · simp [h]
        · simp [h]
    have hg_meas : Measurable g := by
      have hsum : StronglyMeasurable g := by
        have h0 := Finset.stronglyMeasurable_sum (Finset.univ : Finset ↥s) (fun i _ => hpiece i)
        convert h0 using 1
        funext t
        simp only [g, Finset.sum_apply]
      exact hsum.measurable
    refine ⟨g, hg_meas, ?_⟩
    have hall : ∀ᵐ ω ∂mu, ∀ i : ↥s, X (↑i) ω ∈ T i := by
      rw [Filter.eventually_all]
      exact hT_ae
    filter_upwards [hall] with ω hω
    have h1 : g (B ω) = ∑ i : ↥s, X (↑i) ω := by
      simp only [g]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : (B ω) i ∈ T i
      · rw [if_pos h]
      · rw [if_neg h]; exact absurd (hω i) h
    rw [h1]
    exact Finset.sum_coe_sort s (fun i => X i ω)
  obtain ⟨g, hg_meas, hg_eq⟩ := hsurrogate
  have hcomp : IndepFun (fun ω => X k ω) (fun ω => g (B ω)) mu := by
    have h3 := htuple.comp measurable_id hg_meas
    simpa [Function.comp] using h3
  exact hcomp.congr (Filter.EventuallyEq.refl (ae mu) _) hg_eq
  /- @proof-region region.target-node.session.49bc82dd1b72bbd8 end -/

end Statlib.Imported
end

