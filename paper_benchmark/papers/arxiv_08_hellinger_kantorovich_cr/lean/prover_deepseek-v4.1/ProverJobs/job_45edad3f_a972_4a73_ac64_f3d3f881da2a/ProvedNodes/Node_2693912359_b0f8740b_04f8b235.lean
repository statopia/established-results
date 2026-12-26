import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem exists_smooth_compact_radial_cutoff_sequence_b0f8740b : ∀ (d : ℕ),
    ∃ χ : ℕ → (DataSpace d → ℝ), ∀ n : ℕ,
      SmoothCompactSupport (χ n) ∧
      (∀ x : DataSpace d, Real.sqrt (euclidNormSq x) ≤ (n : ℝ) → χ n x = 1) ∧
      (∀ x : DataSpace d, (n : ℝ) + 1 ≤ Real.sqrt (euclidNormSq x) → χ n x = 0) := by
  /- @proof-region region.target-node.session.2db319676bbabf9e begin -/
  intro d
  let bump : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    { rIn := (n : ℝ) ^ 2 + 1 / 2
      rOut := (n : ℝ) ^ 2 + 3 / 4
      rIn_pos := by positivity
      rIn_lt_rOut := by norm_num }
  refine ⟨fun n x => (bump n) (euclidNormSq x), ?_⟩
  intro n
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : DataSpace d => euclidNormSq x) := by
      unfold euclidNormSq
      fun_prop
    exact (bump n).contDiff.comp hq
  · unfold HasCompactSupport
    let R : ℝ := (bump n).rOut + 1
    have hR_nonneg : 0 ≤ R := by
      dsimp [R]
      have hrOut_pos : 0 < (bump n).rOut := lt_trans (bump n).rIn_pos (bump n).rIn_lt_rOut
      linarith
    have hbound : ∀ x ∈ Function.support (fun x : DataSpace d => (bump n) (euclidNormSq x)),
        ‖x‖ ≤ R := by
      intro x hx
      have hmemSupport : euclidNormSq x ∈ Function.support (bump n) := hx
      rw [(bump n).support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmemSupport
      have hq_nonneg : 0 ≤ euclidNormSq x := by
        unfold euclidNormSq
        positivity
      rw [abs_of_nonneg hq_nonneg] at hmemSupport
      have hcoord_le : ∀ a : Fin d, ‖x a‖ ≤ R := by
        intro a
        rw [Real.norm_eq_abs]
        have hterm_le : (x a) ^ 2 ≤ euclidNormSq x := by
          unfold euclidNormSq
          exact Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a)
        have hsq_le : (x a) ^ 2 ≤ (bump n).rOut := le_of_lt (lt_of_le_of_lt hterm_le hmemSupport)
        have habs_le_sq : |x a| ≤ (x a) ^ 2 + 1 := by
          have hsqabs : |x a| ^ 2 = (x a) ^ 2 := sq_abs (x a)
          have hnonneg : 0 ≤ |x a| := abs_nonneg (x a)
          nlinarith [sq_nonneg (|x a| - 1)]
        dsimp [R]
        linarith
      exact (pi_norm_le_iff_of_nonneg hR_nonneg).2 hcoord_le
    have hsubset_support : Function.support (fun x : DataSpace d => (bump n) (euclidNormSq x)) ⊆
        Metric.closedBall (0 : DataSpace d) R := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbound x hx
    have hsubset_tsupport : tsupport (fun x : DataSpace d => (bump n) (euclidNormSq x)) ⊆
        Metric.closedBall (0 : DataSpace d) R := by
      unfold tsupport
      exact closure_minimal hsubset_support Metric.isClosed_closedBall
    have hK : IsCompact (Metric.closedBall (0 : DataSpace d) R) :=
      ProperSpace.isCompact_closedBall 0 R
    exact IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hsubset_tsupport
  · intro x hx
    apply (bump n).one_of_mem_closedBall
    have hq_nonneg : 0 ≤ euclidNormSq x := by
      unfold euclidNormSq
      positivity
    have hq_le : euclidNormSq x ≤ (n : ℝ) ^ 2 := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (euclidNormSq x) := Real.sqrt_nonneg _
      have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmul := mul_le_mul hx hx hsqrt_nonneg hn_nonneg
      have hsq_le : (Real.sqrt (euclidNormSq x)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        simpa [pow_two] using hmul
      simpa [Real.sq_sqrt hq_nonneg] using hsq_le
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hq_nonneg]
    dsimp [bump]
    linarith
  · intro x hx
    by_contra hne
    have hmem : euclidNormSq x ∈ Function.support (bump n) := hne
    rw [(bump n).support_eq] at hmem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    have hq_nonneg : 0 ≤ euclidNormSq x := by
      unfold euclidNormSq
      positivity
    rw [abs_of_nonneg hq_nonneg] at hmem
    have hbase : 0 ≤ (n : ℝ) + 1 := by positivity
    have hsqrt_nonneg : 0 ≤ Real.sqrt (euclidNormSq x) := Real.sqrt_nonneg _
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ euclidNormSq x := by
      have hmul := mul_le_mul hx hx hbase hsqrt_nonneg
      have hsq_le : ((n : ℝ) + 1) ^ 2 ≤ (Real.sqrt (euclidNormSq x)) ^ 2 := by
        simpa [pow_two] using hmul
      simpa [Real.sq_sqrt hq_nonneg] using hsq_le
    have hrOut : (bump n).rOut < ((n : ℝ) + 1) ^ 2 := by
      dsimp [bump]
      have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    linarith
  /- @proof-region region.target-node.session.2db319676bbabf9e end -/

end Statlib.Imported

