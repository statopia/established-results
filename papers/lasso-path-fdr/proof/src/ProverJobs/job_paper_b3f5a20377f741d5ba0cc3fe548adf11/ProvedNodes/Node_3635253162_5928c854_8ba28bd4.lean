import Lean
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Vocabulary
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Base
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Statlib.Imported
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section

set_option autoImplicit false in
theorem design_failure_union_bound_5928c854 : ∀ (n p s : ℕ) (hn : 0 < n) (hp : 0 < p) (hs : 0 < s)
    (hs_le : s ≤ min n p)
    (hThreshold : (1 / 2 : ℝ) ≤ 1 - Real.sqrt ((s : ℝ) / (n : ℝ)) - 399 / 1000),
    (lassoDesignLaw n p).real
      ({X : LassoDesign n p |
        ∀ S : Finset (Fin p), S.card = s → lassoColumnLowerBound X S (1 / 2 : ℝ)}ᶜ) ≤
      (Nat.choose p s : ℝ) * Real.exp (-((n : ℝ) * (399 / 1000 : ℝ) ^ (2 : ℕ)) / 2) := by
  /- @proof-region region.target-node.session.aed24ac33558558f begin -/
  classical
  intro n p s hn hp hs hs_le hThreshold
  letI : IsProbabilityMeasure (lassoDesignLaw n p) := by
    unfold lassoDesignLaw
    letI : ∀ _ : Fin p, IsProbabilityMeasure (gaussianReal 0 ((n : ℝ≥0)⁻¹)) :=
      fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
    letI : ∀ _ : Fin n, IsProbabilityMeasure
        (Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹))) :=
      fun _ => Measure.pi.instIsProbabilityMeasure _
    exact Measure.pi.instIsProbabilityMeasure _
  let A := (Finset.univ : Finset (Fin p)).powersetCard s
  let B (S : Finset (Fin p)) : Set (LassoDesign n p) :=
    {X | ¬ lassoColumnLowerBound X S (1 / 2 : ℝ)}
  have hcard {S : Finset (Fin p)} (hS : S ∈ A) : S.card = s :=
    (Finset.mem_powersetCard.mp hS).2
  have htail (S : Finset (Fin p)) (hS : S ∈ A) :
      (lassoDesignLaw n p).real (B S) ≤
        Real.exp (-((n : ℝ) * (399 / 1000 : ℝ) ^ (2 : ℕ)) / 2) := by
    refine le_trans (measureReal_mono (s₁ := B S) (s₂ :=
      {X : LassoDesign n p | ¬ lassoColumnLowerBound X S
        (1 - Real.sqrt ((s : ℝ) / (n : ℝ)) - 399 / 1000)}) ?_) ?_
    · intro X hX hBound
      apply hX
      intro b
      exact le_trans (mul_le_mul_of_nonneg_right hThreshold (Real.sqrt_nonneg _)) (hBound b)
    · exact ext_gaussian_smallest_singular_value_lower_tail_6515c10a
        n p s hn hp hs hs_le S (hcard hS) (399 / 1000) (by norm_num)
  have hsub : ({X : LassoDesign n p |
      ∀ S : Finset (Fin p), S.card = s → lassoColumnLowerBound X S (1 / 2 : ℝ)}ᶜ) ⊆
      ⋃ S ∈ A, B S := by
    intro X hX
    by_contra hUnion
    apply hX
    intro S hS
    by_contra hBad
    have hmem : S ∈ A := Finset.mem_powersetCard.mpr ⟨by simp, hS⟩
    exact hUnion (Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hmem, hBad⟩⟩)
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _))
    (le_trans (measureReal_biUnion_finset_le A B) ?_)
  calc
    ∑ S ∈ A, (lassoDesignLaw n p).real (B S) ≤
        ∑ _S ∈ A, Real.exp (-((n : ℝ) * (399 / 1000 : ℝ) ^ (2 : ℕ)) / 2) :=
      Finset.sum_le_sum htail
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [A, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  /- @proof-region region.target-node.session.aed24ac33558558f end -/

end

end Statlib.Imported

