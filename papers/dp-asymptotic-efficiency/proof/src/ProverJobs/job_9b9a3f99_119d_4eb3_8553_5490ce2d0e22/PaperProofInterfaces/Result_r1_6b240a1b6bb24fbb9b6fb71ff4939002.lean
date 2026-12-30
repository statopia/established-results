import Lean
import ProverJobs.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Vocabulary
import ProverJobs.job_paper_50cde5a216c940e780cdd3ed3b2004e5.ProvedNodes
import ProverJobs.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Base

namespace PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PermutationSymmetrization then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PermutationSymmetrization))
open _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization

lemma paper_50cde5a216c940e780cdd3ed3b2004e5
    {X Z : Type*} [MeasurableSpace X] [Finite X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z] {n : ℕ}
    (epsilon delta : ℝ) (hepsilon : 0 ≤ epsilon) (hdelta : delta ∈ Set.Ico (0 : ℝ) 1)
    (M : Kernel (Fin n → X) Z) (hM : Private epsilon delta M) :
    Private epsilon delta (symmetrize M) ∧
    (∀ (x y : Fin n → X), categoryCounts x = categoryCounts y →
      symmetrize M x = symmetrize M y) ∧
    (∀ P : ProbabilityMeasure X,
      (Measure.pi (fun _ : Fin n => (P : Measure X))).bind (symmetrize M) =
        (Measure.pi (fun _ : Fin n => (P : Measure X))).bind M)
:= by
  /- @proof-region region.root.7460c06a256c begin -/
  classical
  let N : ℝ≥0∞ := n.factorial
  have hN : N⁻¹ * N = 1 := by
    apply ENNReal.inv_mul_cancel
    · dsimp [N]
      exact_mod_cast Nat.factorial_ne_zero n
    · exact ENNReal.natCast_ne_top _
  have hconst (d : ℝ≥0∞) : (∑ _p : Equiv.Perm (Fin n), d) = N * d := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, N]
  have havg (x : Fin n → X) (A : Set Z) :
      symmetrize M x A = N⁻¹ * ∑ p : Equiv.Perm (Fin n), M (fun i => x (p i)) A := by
    change (N⁻¹ • (∑ p : Equiv.Perm (Fin n), M (fun i => x (p i)))) A = _
    rw [Measure.smul_apply, Measure.finset_sum_apply]
    rfl
  letI : IsMarkovKernel M := hM.1
  refine ⟨⟨?_, ?_⟩, ?_, symmetrize_iid_output_law_01afece6 M⟩
  · constructor
    intro x
    constructor
    rw [havg]
    simp only [IsProbabilityMeasure.measure_univ, hconst, mul_one, hN]
  · intro x y A hxy hA
    let E := ENNReal.ofReal (Real.exp epsilon)
    let D := ENNReal.ofReal delta
    have hp (p : Equiv.Perm (Fin n)) :
        M (fun i => x (p i)) A ≤ E * M (fun i => y (p i)) A + D :=
      hM.2 _ _ A (fun i j hi hj => p.injective (hxy (p i) (p j) hi hj)) hA
    rw [havg, havg]
    change N⁻¹ * (∑ p : Equiv.Perm (Fin n), M (fun i => x (p i)) A) ≤
      E * (N⁻¹ * (∑ p : Equiv.Perm (Fin n), M (fun i => y (p i)) A)) + D
    calc
      _ ≤ N⁻¹ * (∑ p : Equiv.Perm (Fin n), (E * M (fun i => y (p i)) A + D)) :=
        mul_le_mul_left' (Finset.sum_le_sum (fun p _ => hp p)) _
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hconst, mul_add,
          ← mul_assoc N⁻¹ N D, hN, one_mul]
        ac_rfl
  · intro x y hxy
    obtain ⟨π, hπ⟩ := equal_counts_coordinate_permutation_c938e73b x y hxy
    change N⁻¹ • (∑ p : Equiv.Perm (Fin n), M (fun i => x (p i))) =
      N⁻¹ • (∑ p : Equiv.Perm (Fin n), M (fun i => y (p i)))
    congr 1
    simp only [hπ]
    symm
    simpa only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply] using
      (Equiv.sum_comp (Equiv.mulLeft π) (fun p : Equiv.Perm (Fin n) => M (fun i => x (p i))))
  /- @proof-region region.root.7460c06a256c end -/

end

end Statlib.Imported

