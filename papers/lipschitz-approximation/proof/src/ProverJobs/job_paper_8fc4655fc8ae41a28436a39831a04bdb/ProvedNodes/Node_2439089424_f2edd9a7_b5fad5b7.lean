import Lean
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Vocabulary
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Base

namespace PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Statlib.Imported
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2439089424_f2edd9a7 : ∀ (d k : ℕ) (A : Matrix (Fin k) (Fin d) ℝ)
    (h01 : ∀ p j, A p j = 0 ∨ A p j = 1)
    (hrow : ∀ p : Fin k, Set.Subsingleton {j : Fin d | A p j = 1}),
    matOpNorm A ≤ Real.sqrt (k : ℝ) := by
  /- @proof-region region.target-node.session.dcd5edcfca57fffb begin -/
  intro d k A h01 hrow
  change sSup {r : ℝ | ∃ x : Fin d → ℝ, l2Norm x ≤ 1 ∧ r = l2Norm (A.mulVec x)} ≤
    Real.sqrt (k : ℝ)
  apply csSup_le
  · exact ⟨l2Norm (A.mulVec (fun _ : Fin d => 0)), fun _ : Fin d => 0, by simp [l2Norm], rfl⟩
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := hr
    have hxnn : (0 : ℝ) ≤ l2Norm x := Real.sqrt_nonneg _
    have hSnn : (0 : ℝ) ≤ ∑ j : Fin d, (x j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
    have hxsq : (l2Norm x) ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
      unfold l2Norm
      exact Real.sq_sqrt hSnn
    have hx1 : (l2Norm x) ^ 2 ≤ 1 := by
      have h := mul_le_mul hx hx hxnn (by norm_num : (0 : ℝ) ≤ 1)
      simpa [pow_two] using h
    have hS1 : ∑ j : Fin d, (x j) ^ 2 ≤ 1 := by
      rw [← hxsq]
      exact hx1
    have hmv : ∀ i : Fin k, (A.mulVec x) i = ∑ j : Fin d, A i j * x j := by
      intro i
      rfl
    have key : ∀ p : Fin k, ((A.mulVec x) p) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 := by
      intro p
      have hrowp : Set.Subsingleton {j : Fin d | A p j = 1} := hrow p
      rw [hmv p]
      by_cases hex : ∃ j : Fin d, A p j = 1
      · obtain ⟨j0, hj0⟩ := hex
        have hzero : ∀ j : Fin d, j ≠ j0 → A p j = 0 := by
          intro j hj
          rcases h01 p j with h | h
          · exact h
          · exact absurd (hrowp h hj0) hj
        have hstep : ∀ j : Fin d, A p j * x j = if j = j0 then x j0 else 0 := by
          intro j
          by_cases hj : j = j0
          · rw [hj]
            simp [hj0]
          · simp [hzero j hj, hj]
        have hsum : ∑ j : Fin d, A p j * x j = x j0 := by
          calc ∑ j : Fin d, A p j * x j
              = ∑ j : Fin d, (if j = j0 then x j0 else 0) :=
                Finset.sum_congr rfl (fun j _ => hstep j)
            _ = x j0 := by simp
        rw [hsum]
        exact Finset.single_le_sum (f := fun j : Fin d => (x j) ^ 2)
          (fun j _ => sq_nonneg (x j)) (Finset.mem_univ j0)
      · have hzero : ∀ j : Fin d, A p j = 0 := by
          intro j
          rcases h01 p j with h | h
          · exact h
          · exact absurd ⟨j, h⟩ hex
        have hsum : ∑ j : Fin d, A p j * x j = 0 := by simp [hzero]
        rw [hsum]
        simpa [pow_two] using hSnn
    have hsumle : ∑ p : Fin k, ((A.mulVec x) p) ^ 2 ≤
        (k : ℝ) * ∑ j : Fin d, (x j) ^ 2 := by
      calc ∑ p : Fin k, ((A.mulVec x) p) ^ 2
          ≤ ∑ p : Fin k, ∑ j : Fin d, (x j) ^ 2 := Finset.sum_le_sum (fun p _ => key p)
        _ = (k : ℝ) * ∑ j : Fin d, (x j) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp
    have hsumle2 : ∑ p : Fin k, ((A.mulVec x) p) ^ 2 ≤ (k : ℝ) := by
      calc ∑ p : Fin k, ((A.mulVec x) p) ^ 2
          ≤ (k : ℝ) * ∑ j : Fin d, (x j) ^ 2 := hsumle
        _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hS1 (Nat.cast_nonneg k)
        _ = (k : ℝ) := mul_one _
    exact Real.sqrt_le_sqrt hsumle2
  /- @proof-region region.target-node.session.dcd5edcfca57fffb end -/

end Statlib.Imported

