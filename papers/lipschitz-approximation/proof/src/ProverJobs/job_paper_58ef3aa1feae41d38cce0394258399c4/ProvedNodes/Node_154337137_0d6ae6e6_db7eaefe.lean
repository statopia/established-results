import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_154337137_0d6ae6e6 : ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrow : ∀ i, ∀ j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')
    (hcol : ∀ j, ∀ i i', M i j ≠ 0 → M i' j ≠ 0 → i = i')
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    submatrixNorm M I J ≤ 1 := by
  /- @proof-region region.target-node.session.59efd3cd3ce54d99 begin -/
  intro p q M h01 hrow hcol I J
  rw [submatrixNorm]
  split_ifs with h
  · unfold matOpNorm
    apply ContinuousLinearMap.opNorm_le_bound (M := 1)
    · norm_num
    · intro v
      rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Matrix.ofLp_toEuclideanLin_apply, one_mul]
      apply Real.sqrt_le_sqrt
      have hns : ∀ r : ℝ, ‖r‖ ^ 2 = r ^ 2 := fun r => by rw [Real.norm_eq_abs, sq_abs]
      have hprod : ∀ (i : ↥I) (a b : ↥J), a ≠ b → M ↑i ↑a * M ↑i ↑b = 0 := by
        intro i a b hab
        by_cases ha : M ↑i ↑a = 0
        · rw [ha, zero_mul]
        · by_cases hb : M ↑i ↑b = 0
          · rw [hb, mul_zero]
          · exact absurd (Subtype.ext (hrow ↑i ↑a ↑b ha hb)) hab
      have hmv : ∀ i : ↥I,
          (Matrix.mulVec (fun (i : ↥I) (j : ↥J) => M ↑i ↑j) v.ofLp) i
            = ∑ j : ↥J, M ↑i ↑j * v.ofLp j := fun i => rfl
      have cross_term : ∀ (f : ↥J → ℝ), (∀ a b, a ≠ b → f a * f b = 0) →
          (∑ j : ↥J, f j) ^ 2 = ∑ j : ↥J, (f j) ^ 2 := by
        intro f hf
        calc (∑ j : ↥J, f j) ^ 2 = ∑ j : ↥J, ∑ k : ↥J, f j * f k := by
              rw [pow_two, Finset.sum_mul_sum]
          _ = ∑ j : ↥J, f j * f j := by
              apply Finset.sum_congr rfl
              intro j _
              exact Finset.sum_eq_single j (fun k _ hkj => hf j k (Ne.symm hkj))
                (fun hj => absurd (Finset.mem_univ j) hj)
          _ = ∑ j : ↥J, (f j) ^ 2 := by
              apply Finset.sum_congr rfl
              intro j _; rw [pow_two]
      have hrow_sq : ∀ i : ↥I,
          (∑ j : ↥J, M ↑i ↑j * v.ofLp j) ^ 2 = ∑ j : ↥J, M ↑i ↑j * (v.ofLp j) ^ 2 := by
        intro i
        have hAB : ∀ a b : ↥J, a ≠ b →
            (M ↑i ↑a * v.ofLp a) * (M ↑i ↑b * v.ofLp b) = 0 := by
          intro a b hab
          have hz := hprod i a b hab
          calc (M ↑i ↑a * v.ofLp a) * (M ↑i ↑b * v.ofLp b)
              = (M ↑i ↑a * M ↑i ↑b) * (v.ofLp a * v.ofLp b) := by ring
            _ = 0 := by rw [hz, zero_mul]
        calc (∑ j : ↥J, M ↑i ↑j * v.ofLp j) ^ 2 = ∑ j : ↥J, (M ↑i ↑j * v.ofLp j) ^ 2 :=
              cross_term _ hAB
          _ = ∑ j : ↥J, M ↑i ↑j * (v.ofLp j) ^ 2 := by
              apply Finset.sum_congr rfl
              intro j _
              rcases h01 ↑i ↑j with h | h <;> rw [h] <;> ring
      have hcolsum : ∀ j : ↥J, ∑ i : ↥I, M ↑i ↑j ≤ 1 := by
        intro j
        have hstep : ∑ i : ↥I, M ↑i ↑j
            = ∑ i : ↥I, (if M ↑i ↑j ≠ 0 then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : M ↑i ↑j = 0
          · simp [h]
          · rcases h01 ↑i ↑j with h0 | h1
            · exact absurd h0 h
            · simp [h, h1]
        rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : (Finset.univ.filter (fun i : ↥I => M ↑i ↑j ≠ 0)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Subtype.ext (hcol ↑j ↑a ↑b ha hb)
        exact_mod_cast hc
      have hmain : ∑ i : ↥I, (∑ j : ↥J, M ↑i ↑j * v.ofLp j) ^ 2
          = ∑ j : ↥J, (∑ i : ↥I, M ↑i ↑j) * (v.ofLp j) ^ 2 := by
        calc ∑ i : ↥I, (∑ j : ↥J, M ↑i ↑j * v.ofLp j) ^ 2
            = ∑ i : ↥I, ∑ j : ↥J, M ↑i ↑j * (v.ofLp j) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _; exact hrow_sq i
          _ = ∑ j : ↥J, ∑ i : ↥I, M ↑i ↑j * (v.ofLp j) ^ 2 := Finset.sum_comm
          _ = ∑ j : ↥J, (∑ i : ↥I, M ↑i ↑j) * (v.ofLp j) ^ 2 := by
              apply Finset.sum_congr rfl
              intro j _; rw [Finset.sum_mul]
      simp only [hns, hmv]
      rw [hmain]
      apply Finset.sum_le_sum
      intro j _
      calc (∑ i : ↥I, M ↑i ↑j) * (v.ofLp j) ^ 2 ≤ 1 * (v.ofLp j) ^ 2 :=
            mul_le_mul_of_nonneg_right (hcolsum j) (sq_nonneg _)
        _ = (v.ofLp j) ^ 2 := one_mul _
  · norm_num
  /- @proof-region region.target-node.session.59efd3cd3ce54d99 end -/

end
end Statlib.Imported

