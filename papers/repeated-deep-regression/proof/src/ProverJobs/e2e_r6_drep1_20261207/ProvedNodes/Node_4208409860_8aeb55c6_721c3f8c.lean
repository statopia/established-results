import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary
open Classical

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_4208409860_8aeb55c6 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {ι : Type*} [Countable ι] (f : ι → Ω → ℝ) (M C : ℝ)
    (hM : ∀ (i : ι), Measurable (f i))
    (hN : ∀ (i : ι) (ω : Ω), 0 ≤ f i ω)
    (hB : ∀ (i : ι) (ω : Ω), f i ω ≤ M)
    (hF : ∀ t : Finset ι,
      (∫ ω, (if h : t.Nonempty then t.sup' h (fun i => f i ω) else 0) ∂μ) ≤ C),
    (∫ ω, (⨆ i, f i ω) ∂μ) ≤ C := by
  /- @proof-region region.target-node.session.2008c2922fd323fb begin -/
  intro Ω _ μ _ ι _ f M C hM hN hB hF
  have hC : 0 ≤ C := by simpa using hF ∅
  have hGpt : ∀ ω : Ω, 0 ≤ ⨆ i : ι, f i ω := by
    intro ω
    refine Real.sSup_nonneg ?_
    rintro x ⟨i, rfl⟩
    exact hN i ω
  have hle_iSup : ∀ (ω : Ω) (i : ι), f i ω ≤ ⨆ j : ι, f j ω := by
    intro ω i
    refine le_csSup ?_ (Set.mem_range_self i)
    exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hB j ω⟩
  have hsup_nonneg : ∀ (t : Finset ι) (ω : Ω), 0 ≤ (⨆ i : {i : ι // i ∈ t}, f i ω) := by
    intro t ω
    refine Real.sSup_nonneg ?_
    rintro x ⟨i, rfl⟩
    exact hN i.1 ω
  have hsup_le : ∀ (t : Finset ι) (ω : Ω), (⨆ i : {i : ι // i ∈ t}, f i ω) ≤ max M 0 := by
    intro t ω
    exact Real.iSup_le (fun i => le_trans (hB i.1 ω) (le_max_left M 0)) (le_max_right M 0)
  have hle_iSup_sub : ∀ (t : Finset ι) (ω : Ω) (i : {i : ι // i ∈ t}),
      f i.1 ω ≤ ⨆ j : {j : ι // j ∈ t}, f j ω := by
    intro t ω i
    refine le_csSup ?_ (Set.mem_range_self i)
    exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hB j.1 ω⟩
  have hsup'_iSup : ∀ (t : Finset ι) (ht : t.Nonempty) (ω : Ω),
      t.sup' ht (fun i => f i ω) = ⨆ i : {i : ι // i ∈ t}, f i ω := by
    intro t ht ω
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (s := t) (f := fun i => f i ω) ht (fun i hi => ?_)
      exact hle_iSup_sub t ω ⟨i, hi⟩
    · obtain ⟨i₀, hi₀⟩ := ht
      refine Real.iSup_le (fun i => Finset.le_sup' (fun j => f j ω) i.2) ?_
      exact le_trans (hN i₀ ω) (Finset.le_sup' (fun j => f j ω) hi₀)
  have hFt_eq_iSup : ∀ (t : Finset ι) (ω : Ω),
      (if h : t.Nonempty then t.sup' h (fun i => f i ω) else 0)
        = ⨆ i : {i : ι // i ∈ t}, f i ω := by
    intro t ω
    by_cases ht : t.Nonempty
    · rw [dif_pos ht]
      exact hsup'_iSup t ht ω
    · rw [dif_neg ht]
      refine Eq.symm (le_antisymm ?_ (hsup_nonneg t ω))
      exact Real.iSup_le (fun i => absurd ⟨i.1, i.2⟩ ht) (le_refl 0)
  have hF_int : ∀ t : Finset ι, ∫ ω, (⨆ i : {i : ι // i ∈ t}, f i ω) ∂μ ≤ C := by
    intro t
    have h1 : (fun ω => (if h : t.Nonempty then t.sup' h (fun i => f i ω) else 0))
        = fun ω => ⨆ i : {i : ι // i ∈ t}, f i ω := funext (hFt_eq_iSup t)
    rw [← h1]
    exact hF t
  have hsup_aem : ∀ t : Finset ι, AEMeasurable (fun ω => ⨆ i : {i : ι // i ∈ t}, f i ω) μ :=
    fun t => AEMeasurable.iSup (fun i => (hM i.1).aemeasurable)
  have hsup_int : ∀ t : Finset ι, Integrable (fun ω => ⨆ i : {i : ι // i ∈ t}, f i ω) μ := by
    intro t
    refine Integrable.of_bound (hsup_aem t).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hsup_nonneg t ω)]
    exact hsup_le t ω
  let Ψ : Finset ι → Ω → ℝ≥0∞ := fun t ω => ENNReal.ofReal (⨆ i : {i : ι // i ∈ t}, f i ω)
  have hΨ : Ψ = (fun t ω => ENNReal.ofReal (⨆ i : {i : ι // i ∈ t}, f i ω)) := rfl
  have hFt_lin : ∀ t : Finset ι, ∫⁻ ω, Ψ t ω ∂μ ≤ ENNReal.ofReal C := by
    intro t
    rw [hΨ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hsup_int t)
      (Filter.Eventually.of_forall (hsup_nonneg t))]
    exact ENNReal.ofReal_le_ofReal (hF_int t)
  have hΨ_aem : ∀ t : Finset ι, AEMeasurable (Ψ t) μ := by
    intro t
    rw [hΨ]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hsup_aem t)
  have hdirΨ : Directed (· ≤ ·) Ψ := by
    intro t₁ t₂
    refine ⟨t₁ ∪ t₂, ?_, ?_⟩
    · intro ω
      rw [hΨ]
      refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun i => ?_) (hsup_nonneg (t₁ ∪ t₂) ω))
      exact hle_iSup_sub (t₁ ∪ t₂) ω ⟨i.1, Finset.mem_union_left t₂ i.2⟩
    · intro ω
      rw [hΨ]
      refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun i => ?_) (hsup_nonneg (t₁ ∪ t₂) ω))
      exact hle_iSup_sub (t₁ ∪ t₂) ω ⟨i.1, Finset.mem_union_right t₁ i.2⟩
  have hsingle_real : ∀ (i : ι) (ω : Ω),
      (⨆ j : {j : ι // j ∈ ({i} : Finset ι)}, f j ω) = f i ω := by
    intro i ω
    refine le_antisymm ?_ ?_
    · refine Real.iSup_le (fun j => ?_) (hN i ω)
      have hj : j.1 = i := Finset.mem_singleton.mp j.2
      rw [hj]
    · exact hle_iSup_sub {i} ω ⟨i, Finset.mem_singleton_self i⟩
  have hsingle_Ψ : ∀ (i : ι) (ω : Ω), Ψ {i} ω = ENNReal.ofReal (f i ω) := by
    intro i ω
    show ENNReal.ofReal (⨆ j : {j : ι // j ∈ ({i} : Finset ι)}, f j ω)
      = ENNReal.ofReal (f i ω)
    rw [hsingle_real i ω]
  have hΨ_sup : ∀ ω : Ω, (⨆ t : Finset ι, Ψ t ω) = ENNReal.ofReal (⨆ i : ι, f i ω) := by
    intro ω
    refine le_antisymm ?_ ?_
    · refine iSup_le (fun t => ?_)
      rw [hΨ]
      refine ENNReal.ofReal_le_ofReal (Real.iSup_le (fun i => ?_) (hGpt ω))
      exact hle_iSup ω i.1
    · have hb : (⨆ t : Finset ι, Ψ t ω) ≤ ENNReal.ofReal (max M 0) := by
        refine iSup_le (fun t => ?_)
        rw [hΨ]
        exact ENNReal.ofReal_le_ofReal (hsup_le t ω)
      have hbne : (⨆ t : Finset ι, Ψ t ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
      rw [ENNReal.ofReal_le_iff_le_toReal hbne]
      refine Real.iSup_le (fun i => ?_) ENNReal.toReal_nonneg
      have h1 : ENNReal.ofReal (f i ω) ≤ ⨆ t : Finset ι, Ψ t ω := by
        rw [← hsingle_Ψ i ω]
        haveI : Nonempty (Finset ι) := ⟨∅⟩
        exact le_iSup (fun t : Finset ι => Ψ t ω) {i}
      exact (ENNReal.ofReal_le_iff_le_toReal hbne).mp h1
  have hMCT : ∫⁻ ω, (⨆ t : Finset ι, Ψ t ω) ∂μ = ⨆ t : Finset ι, ∫⁻ ω, Ψ t ω ∂μ :=
    MeasureTheory.lintegral_iSup_directed (fun t => hΨ_aem t) hdirΨ
  have hG_aem : AEMeasurable (fun ω => ⨆ i : ι, f i ω) μ :=
    AEMeasurable.iSup (fun i => (hM i).aemeasurable)
  have hGbound : ∀ ω : Ω, ‖(⨆ i : ι, f i ω)‖ ≤ max M 0 := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hGpt ω)]
    by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι
      refine le_trans (Real.iSup_le (fun j => hB j ω) ?_) (le_max_left M 0)
      exact le_trans (hN i ω) (hB i ω)
    · haveI : IsEmpty ι := not_nonempty_iff.mp hι
      exact Real.iSup_le (fun j => (IsEmpty.false j).elim) (le_max_right M 0)
  have hGint : Integrable (fun ω => ⨆ i : ι, f i ω) μ :=
    Integrable.of_bound hG_aem.aestronglyMeasurable (max M 0) (Filter.Eventually.of_forall hGbound)
  have hconv : ENNReal.ofReal (∫ ω, (⨆ i : ι, f i ω) ∂μ)
      = ∫⁻ ω, ENNReal.ofReal (⨆ i : ι, f i ω) ∂μ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall hGpt)
  have h1 : ∫⁻ ω, ENNReal.ofReal (⨆ i : ι, f i ω) ∂μ ≤ ENNReal.ofReal C := by
    have h2 : (fun ω => ENNReal.ofReal (⨆ i : ι, f i ω)) = fun ω => ⨆ t : Finset ι, Ψ t ω :=
      funext (fun ω => (hΨ_sup ω).symm)
    rw [h2, hMCT]
    exact iSup_le hFt_lin
  rw [← hconv] at h1
  rwa [ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hC] at h1
  /- @proof-region region.target-node.session.2008c2922fd323fb end -/

end

end Statlib.Imported

