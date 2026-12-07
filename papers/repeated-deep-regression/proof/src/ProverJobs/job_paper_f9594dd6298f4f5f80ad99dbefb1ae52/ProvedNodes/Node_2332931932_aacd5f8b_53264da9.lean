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
theorem statopia_math_node_2332931932_aacd5f8b : ∀ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : ι → MeasurableSpace Ω)
    (h0 : iIndep (fun p : ι => A p ⊔ B p) μ)
    (h1 : ∀ p : ι, Indep (A p) (B p) μ),
    iIndep (fun q : ι × Bool => if q.2 then B q.1 else A q.1) μ := by
  /- @proof-region region.target-node.session.9e68dc4a675b69c6 begin -/
  intro ι Ω _ _ μ _ A B h0 h1
  classical
  rw [iIndep_iff] at h0 ⊢
  intro s f hf
  set F : ι × Bool → Set Ω := fun q => if q ∈ s then f q else Set.univ with hF
  have hF_in : ∀ q : ι × Bool, q ∈ s → F q = f q := by
    intro q hq
    simp [hF, hq]
  have hF_out : ∀ q : ι × Bool, q ∉ s → F q = Set.univ := by
    intro q hq
    simp [hF, hq]
  have hF_false_A : ∀ p : ι, MeasurableSet[A p] (F (p, false)) := by
    intro p
    by_cases hp : (p, false) ∈ s
    · rw [hF_in _ hp]
      simpa using hf (p, false) hp
    · rw [hF_out _ hp]
      exact MeasurableSet.univ
  have hF_true_B : ∀ p : ι, MeasurableSet[B p] (F (p, true)) := by
    intro p
    by_cases hp : (p, true) ∈ s
    · rw [hF_in _ hp]
      simpa using hf (p, true) hp
    · rw [hF_out _ hp]
      exact MeasurableSet.univ
  have hF_false_join : ∀ p : ι, MeasurableSet[A p ⊔ B p] (F (p, false)) := by
    intro p
    exact (MeasurableSpace.le_def.mp (le_sup_left : A p ≤ A p ⊔ B p)) (F (p, false))
      (hF_false_A p)
  have hF_true_join : ∀ p : ι, MeasurableSet[A p ⊔ B p] (F (p, true)) := by
    intro p
    exact (MeasurableSpace.le_def.mp (le_sup_right : B p ≤ A p ⊔ B p)) (F (p, true))
      (hF_true_B p)
  have hStep : μ (⋂ p : ι, (F (p, false) ∩ F (p, true)))
      = ∏ p : ι, μ (F (p, false) ∩ F (p, true)) := by
    have h := h0 (Finset.univ : Finset ι) (f := fun p => F (p, false) ∩ F (p, true))
      (fun p _ => (hF_false_join p).inter (hF_true_join p))
    have huniv : (⋂ p ∈ (Finset.univ : Finset ι), (F (p, false) ∩ F (p, true)))
        = ⋂ p : ι, (F (p, false) ∩ F (p, true)) := by
      ext ω
      simp
    rw [huniv] at h
    exact h
  have hInter : ⋂ q ∈ s, f q = ⋂ p : ι, (F (p, false) ∩ F (p, true)) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro h p
      refine ⟨?_, ?_⟩
      · by_cases hp : (p, false) ∈ s
        · rw [hF_in _ hp]
          exact h (p, false) hp
        · rw [hF_out _ hp]
          exact Set.mem_univ ω
      · by_cases hp : (p, true) ∈ s
        · rw [hF_in _ hp]
          exact h (p, true) hp
        · rw [hF_out _ hp]
          exact Set.mem_univ ω
    · rintro h ⟨p, b⟩ hq
      cases b with
      | false =>
          have h' : ω ∈ F (p, false) := (h p).1
          rwa [hF_in (p, false) hq] at h'
      | true =>
          have h' : ω ∈ F (p, true) := (h p).2
          rwa [hF_in (p, true) hq] at h'
  have hFac : ∀ p : ι, μ (F (p, false) ∩ F (p, true))
      = μ (F (p, false)) * μ (F (p, true)) := by
    intro p
    have h' := h1 p (F (p, false)) (F (p, true)) (hF_false_A p) (hF_true_B p)
    simpa using h'
  have hInner : ∀ p : ι, ∏ b : Bool, μ (F (p, b))
      = μ (F (p, true)) * μ (F (p, false)) := by
    intro p
    simp
  have hProdAll : ∏ q : ι × Bool, μ (F q) = ∏ p : ι, ∏ b : Bool, μ (F (p, b)) := by
    have hpu : (Finset.univ : Finset (ι × Bool))
        = (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset Bool) :=
      Finset.univ_product_univ
    rw [hpu, Finset.prod_product]
  have hProdOut : ∏ q ∈ sᶜ, μ (F q) = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    rw [hF_out q (Finset.mem_compl.mp hq)]
    simp
  have hSplit : ∏ q : ι × Bool, μ (F q) = (∏ q ∈ s, μ (F q)) * ∏ q ∈ sᶜ, μ (F q) :=
    (Finset.prod_mul_prod_compl s (fun q => μ (F q))).symm
  calc μ (⋂ q ∈ s, f q)
      = μ (⋂ p : ι, (F (p, false) ∩ F (p, true))) := by rw [hInter]
    _ = ∏ p : ι, μ (F (p, false) ∩ F (p, true)) := hStep
    _ = ∏ p : ι, (μ (F (p, false)) * μ (F (p, true))) :=
        Finset.prod_congr rfl (fun p _ => hFac p)
    _ = (∏ p : ι, μ (F (p, false))) * (∏ p : ι, μ (F (p, true))) := Finset.prod_mul_distrib
    _ = ∏ p : ι, ∏ b : Bool, μ (F (p, b)) := by
        simp only [hInner]
        rw [Finset.prod_mul_distrib]
        exact mul_comm _ _
    _ = ∏ q : ι × Bool, μ (F q) := hProdAll.symm
    _ = (∏ q ∈ s, μ (F q)) * ∏ q ∈ sᶜ, μ (F q) := hSplit
    _ = ∏ q ∈ s, μ (f q) := by
        rw [hProdOut, mul_one]
        exact Finset.prod_congr rfl (fun q hq => by rw [hF_in q hq])
  /- @proof-region region.target-node.session.9e68dc4a675b69c6 end -/

end
end Statlib.Imported

