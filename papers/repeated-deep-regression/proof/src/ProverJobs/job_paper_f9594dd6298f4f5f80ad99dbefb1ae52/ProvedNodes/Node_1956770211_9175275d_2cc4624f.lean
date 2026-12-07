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
theorem statopia_math_node_1956770211_9175275d : ∀ (ι : Type*) [Fintype ι]
    (ν : ι → Measure ℝ) (hν : ∀ p : ι, IsProbabilityMeasure (ν p)),
    Measure.map (fun u : ι ⊕ ι → ℝ => fun p : ι => (u (Sum.inl p), u (Sum.inr p)))
        (Measure.pi (Sum.elim ν ν)) =
      Measure.pi (fun p : ι => (ν p).prod (ν p)) := by
  /- @proof-region region.target-node.session.3297d66218a7e8f9 begin -/
  intro ι _ ν hν
  classical
  haveI hprob : ∀ p : ι, IsProbabilityMeasure (ν p) := hν
  haveI hSF : ∀ i : ι ⊕ ι, SigmaFinite (Sum.elim ν ν i) := by
    intro i
    cases i with
    | inl p => simpa using (inferInstance : SigmaFinite (ν p))
    | inr p => simpa using (inferInstance : SigmaFinite (ν p))
  haveI hSF2 : ∀ p : ι, SigmaFinite ((ν p).prod (ν p)) := fun p => inferInstance
  have hc : Measurable fun u : ι ⊕ ι → ℝ => fun p : ι => (u (Sum.inl p), u (Sum.inr p)) := by
    refine measurable_pi_iff.mpr (fun p => ?_)
    exact Measurable.prodMk (measurable_pi_apply (Sum.inl p)) (measurable_pi_apply (Sum.inr p))
  have hd : Measurable fun v : ι → ℝ × ℝ => Sum.elim (fun p => (v p).1) (fun p => (v p).2) := by
    refine measurable_pi_iff.mpr (fun i => ?_)
    cases i with
    | inl p => exact Measurable.comp measurable_fst (measurable_pi_apply p)
    | inr p => exact Measurable.comp measurable_snd (measurable_pi_apply p)
  have hcd : ((fun u : ι ⊕ ι → ℝ => fun p : ι => (u (Sum.inl p), u (Sum.inr p))) ∘
      fun v : ι → ℝ × ℝ => Sum.elim (fun p => (v p).1) (fun p => (v p).2)) = id := by
    funext v p
    simp
  have hbox : ∀ s : ι ⊕ ι → Set ℝ, (∀ i, MeasurableSet (s i)) →
      (Measure.map (fun v : ι → ℝ × ℝ => Sum.elim (fun p => (v p).1) (fun p => (v p).2))
          (Measure.pi (fun p : ι => (ν p).prod (ν p)))) (Set.univ.pi s) =
        ∏ i : ι ⊕ ι, Sum.elim ν ν i (s i) := by
    intro s hs
    have hpre : (fun v : ι → ℝ × ℝ => Sum.elim (fun p => (v p).1) (fun p => (v p).2)) ⁻¹'
        (Set.univ.pi s) = Set.univ.pi (fun p => s (Sum.inl p) ×ˢ s (Sum.inr p)) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h p
        exact ⟨by simpa using h (Sum.inl p), by simpa using h (Sum.inr p)⟩
      · intro h i
        cases i with
        | inl p => simpa using (h p).1
        | inr p => simpa using (h p).2
    have hmeas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    calc (Measure.map (fun v : ι → ℝ × ℝ => Sum.elim (fun p => (v p).1) (fun p => (v p).2))
              (Measure.pi (fun p : ι => (ν p).prod (ν p)))) (Set.univ.pi s)
        = (Measure.pi (fun p : ι => (ν p).prod (ν p)))
            (Set.univ.pi (fun p => s (Sum.inl p) ×ˢ s (Sum.inr p))) := by
          rw [Measure.map_apply hd hmeas, hpre]
      _ = ∏ p : ι, ((ν p).prod (ν p)) (s (Sum.inl p) ×ˢ s (Sum.inr p)) :=
          Measure.pi_pi (fun p : ι => (ν p).prod (ν p))
            (fun p => s (Sum.inl p) ×ˢ s (Sum.inr p))
      _ = ∏ p : ι, ν p (s (Sum.inl p)) * ν p (s (Sum.inr p)) := by
          simp only [Measure.prod_prod]
      _ = (∏ p : ι, ν p (s (Sum.inl p))) * ∏ p : ι, ν p (s (Sum.inr p)) :=
          Finset.prod_mul_distrib
      _ = ∏ i : ι ⊕ ι, Sum.elim ν ν i (s i) := by
          rw [Fintype.prod_sum_type]
          simp [Sum.elim]
  have h1 : Measure.pi (Sum.elim ν ν) =
      Measure.map (fun v : ι → ℝ × ℝ => Sum.elim (fun p => (v p).1) (fun p => (v p).2))
        (Measure.pi (fun p : ι => (ν p).prod (ν p))) := by
    refine Measure.pi_eq (μ := Sum.elim ν ν) ?_
    exact hbox
  rw [h1, Measure.map_map hc hd, hcd, Measure.map_id]
  /- @proof-region region.target-node.session.3297d66218a7e8f9 end -/

end
end Statlib.Imported

