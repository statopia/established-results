import Lean
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Vocabulary
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Base

namespace PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b

open scoped BigOperators
open Classical Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b.Statlib.Imported

open scoped BigOperators
open Classical Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_890515486_800d3e8b : ∀ (m : ℕ) (c ε : ℝ) (hc : 0 < c) (hc_sq : c * c = 1 / 2)
    (N : FNN1 (m + 2) (m + 4) (m + 1))
    (hb1 : ∀ j : Fin (m + 4), N.b1 j = 0)
    (hb2 : ∀ i : Fin (m + 1), N.b2 i = 0)
    (hW1_pass : ∀ (i : Fin m) (k : Fin (m + 2)),
      N.W1 ⟨i.val, by omega⟩ k = if k.val = 2 + i.val then (1 : ℝ) else 0)
    (hW1_s0 : ∀ k : Fin (m + 2),
      N.W1 ⟨m, by omega⟩ k = if (k.val = 0 ∨ k.val = 1) then c else 0)
    (hW1_s1 : ∀ k : Fin (m + 2),
      N.W1 ⟨m + 1, by omega⟩ k = if (k.val = 0 ∨ k.val = 1) then -c else 0)
    (hW1_s2 : ∀ k : Fin (m + 2),
      N.W1 ⟨m + 2, by omega⟩ k =
        if k.val = 0 then c else if k.val = 1 then -c else 0)
    (hW1_s3 : ∀ k : Fin (m + 2),
      N.W1 ⟨m + 3, by omega⟩ k =
        if k.val = 0 then -c else if k.val = 1 then c else 0)
    (hW2_out : ∀ j : Fin (m + 4),
      N.W2 ⟨0, by omega⟩ j =
        if j.val = m then c
        else if j.val = m + 1 then -c
        else if j.val = m + 2 then ε * c
        else if j.val = m + 3 then ε * c
        else 0)
    (hW2_pass : ∀ (i : Fin m) (j : Fin (m + 4)),
      N.W2 ⟨1 + i.val, by omega⟩ j = if j.val = i.val then (1 : ℝ) else 0),
    ∀ (u v : ℝ) (w : Fin m → ℝ), (∀ i : Fin m, 0 ≤ w i) →
      FNN1.eval N (inputVec u v w) = outputVec ε u v w := by
  /- @proof-region region.target-node.session.be79f18ca53cfce0 begin -/
  intro m c ε hc hc_sq N hb1 hb2 hW1_pass hW1_s0 hW1_s1 hW1_s2 hW1_s3 hW2_out hW2_pass u v w hw
  have hrelu_half : ∀ t : ℝ, reluAct t = (t + |t|) / 2 := by
    intro t
    rw [reluAct]
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    · rw [not_le] at ht
      rw [max_eq_right (le_of_lt ht), abs_of_neg ht]; ring
  have hrelu_sub : ∀ t : ℝ, reluAct t - reluAct (-t) = t := by
    intro t
    rw [hrelu_half t, hrelu_half (-t), abs_neg]; ring
  have hrelu_sum : ∀ t : ℝ, reluAct t + reluAct (-t) = |t| := by
    intro t
    rw [hrelu_half t, hrelu_half (-t), abs_neg]; ring
  have hrelu_nonneg : ∀ t : ℝ, 0 ≤ t → reluAct t = t := by
    intro t ht
    rw [reluAct, max_eq_left ht]
  have hx0 : inputVec u v w (0 : Fin (m + 2)) = u := by simp [inputVec]
  have hx1 : inputVec u v w (1 : Fin (m + 2)) = v := by
    show inputVec u v w (Fin.succ (0 : Fin (m + 1))) = v
    simp [inputVec]
  have hxi : ∀ i : Fin m, inputVec u v w ⟨2 + i.val, by omega⟩ = w i := by
    intro i
    have h : (⟨2 + i.val, by omega⟩ : Fin (m + 2)) = Fin.succ (Fin.succ i) := by
      apply Fin.ext
      show 2 + i.val = (Fin.succ (Fin.succ i)).val
      rw [Fin.val_succ, Fin.val_succ]
      omega
    rw [h]
    simp only [inputVec, Fin.cons_succ]
  have hEval : ∀ i : Fin (m + 1), FNN1.eval N (inputVec u v w) i
      = ∑ j : Fin (m + 4), N.W2 i j * reluAct (∑ k : Fin (m + 2), N.W1 j k * inputVec u v w k) := by
    intro i
    simp only [FNN1.eval, hb2, hb1, zero_add]
  have hPpass : ∀ i : Fin m, (∑ k : Fin (m + 2), N.W1 ⟨i.val, by omega⟩ k * inputVec u v w k) = w i := by
    intro i
    rw [show (∑ k : Fin (m + 2), N.W1 ⟨i.val, by omega⟩ k * inputVec u v w k)
          = ∑ k ∈ ({⟨2 + i.val, by omega⟩} : Finset (Fin (m + 2))),
              N.W1 ⟨i.val, by omega⟩ k * inputVec u v w k from
      (Finset.sum_subset (Finset.subset_univ _) (by
        intro k _ hk
        have hkv : k.val ≠ 2 + i.val := by
          intro h
          exact hk (by
            simp only [Finset.mem_singleton]
            exact Fin.ext (by simpa using h))
        simp only [hW1_pass i k, if_neg hkv, zero_mul])).symm]
    rw [Finset.sum_singleton]
    simp [hW1_pass i, hxi i]
  have hP0 : (∑ k : Fin (m + 2), N.W1 ⟨m, by omega⟩ k * inputVec u v w k) = c * (u + v) := by
    rw [show (∑ k : Fin (m + 2), N.W1 ⟨m, by omega⟩ k * inputVec u v w k)
          = ∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 2))),
              N.W1 ⟨m, by omega⟩ k * inputVec u v w k from
      (Finset.sum_subset (Finset.subset_univ _) (by
        intro k _ hk
        have hkv : ¬ (k.val = 0 ∨ k.val = 1) := by
          rintro (h | h)
          · exact hk (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact Or.inl (Fin.ext (by simpa using h)))
          · exact hk (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact Or.inr (Fin.ext (by simpa using h)))
        simp only [hW1_s0 k, if_neg hkv, zero_mul])).symm]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
    simp [hW1_s0, hx0, hx1] <;> ring
  have hP1 : (∑ k : Fin (m + 2), N.W1 ⟨m + 1, by omega⟩ k * inputVec u v w k) = -(c * (u + v)) := by
    rw [show (∑ k : Fin (m + 2), N.W1 ⟨m + 1, by omega⟩ k * inputVec u v w k)
          = ∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 2))),
              N.W1 ⟨m + 1, by omega⟩ k * inputVec u v w k from
      (Finset.sum_subset (Finset.subset_univ _) (by
        intro k _ hk
        have hkv : ¬ (k.val = 0 ∨ k.val = 1) := by
          rintro (h | h)
          · exact hk (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact Or.inl (Fin.ext (by simpa using h)))
          · exact hk (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact Or.inr (Fin.ext (by simpa using h)))
        simp only [hW1_s1 k, if_neg hkv, zero_mul])).symm]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
    simp [hW1_s1, hx0, hx1] <;> ring
  have hP2 : (∑ k : Fin (m + 2), N.W1 ⟨m + 2, by omega⟩ k * inputVec u v w k) = c * (u - v) := by
    rw [show (∑ k : Fin (m + 2), N.W1 ⟨m + 2, by omega⟩ k * inputVec u v w k)
          = ∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 2))),
              N.W1 ⟨m + 2, by omega⟩ k * inputVec u v w k from
      (Finset.sum_subset (Finset.subset_univ _) (by
        intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (Fin.ext (by simpa using h)))
        have hk1 : k.val ≠ 1 := fun h => hk (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Fin.ext (by simpa using h)))
        simp only [hW1_s2 k, if_neg hk0, if_neg hk1, zero_mul])).symm]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
    simp [hW1_s2, hx0, hx1] <;> ring
  have hP3 : (∑ k : Fin (m + 2), N.W1 ⟨m + 3, by omega⟩ k * inputVec u v w k) = -(c * (u - v)) := by
    rw [show (∑ k : Fin (m + 2), N.W1 ⟨m + 3, by omega⟩ k * inputVec u v w k)
          = ∑ k ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 2))),
              N.W1 ⟨m + 3, by omega⟩ k * inputVec u v w k from
      (Finset.sum_subset (Finset.subset_univ _) (by
        intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (Fin.ext (by simpa using h)))
        have hk1 : k.val ≠ 1 := fun h => hk (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Fin.ext (by simpa using h)))
        simp only [hW1_s3 k, if_neg hk0, if_neg hk1, zero_mul])).symm]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
    simp [hW1_s3, hx0, hx1] <;> ring

  have hout1 : ∀ i : Fin m, (FNN1.eval N (inputVec u v w)) (Fin.succ i) = w i := by
    intro i
    have hsucc_eq : (Fin.succ i : Fin (m + 1)) = ⟨1 + i.val, by omega⟩ := by
      apply Fin.ext
      show i.val + 1 = 1 + i.val
      omega
    rw [hsucc_eq, hEval]
    rw [show (∑ l : Fin (m + 4), N.W2 ⟨1 + i.val, by omega⟩ l
            * reluAct (∑ k : Fin (m + 2), N.W1 l k * inputVec u v w k))
          = ∑ l ∈ ({⟨i.val, by omega⟩} : Finset (Fin (m + 4))),
              N.W2 ⟨1 + i.val, by omega⟩ l * reluAct (∑ k : Fin (m + 2), N.W1 l k * inputVec u v w k) from
      (Finset.sum_subset (Finset.subset_univ _) (by
        intro l _ hl
        have hlv : l.val ≠ i.val := by
          intro h
          exact hl (by
            simp only [Finset.mem_singleton]
            exact Fin.ext (by simpa using h))
        simp only [hW2_pass i l, if_neg hlv, zero_mul])).symm]
    rw [Finset.sum_singleton]
    simp [hW2_pass i, hPpass i, hrelu_nonneg, hw]
  have hout0 : (FNN1.eval N (inputVec u v w)) (0 : Fin (m + 1)) = (u + v + ε * |u - v|) / 2 := by
    rw [show (0 : Fin (m + 1)) = (⟨0, by omega⟩ : Fin (m + 1)) from rfl]
    rw [hEval]
    rw [show (∑ j : Fin (m + 4), N.W2 (⟨0, by omega⟩ : Fin (m + 1)) j
            * reluAct (∑ k : Fin (m + 2), N.W1 j k * inputVec u v w k))
          = ∑ j ∈ ({⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩} :
              Finset (Fin (m + 4))),
              N.W2 (⟨0, by omega⟩ : Fin (m + 1)) j
              * reluAct (∑ k : Fin (m + 2), N.W1 j k * inputVec u v w k) from
      (Finset.sum_subset (Finset.subset_univ _) (by
        intro j _ hj
        have hm : j.val ≠ m := by
          intro h
          exact hj (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inl (Fin.ext (by simpa using h)))
        have hm1 : j.val ≠ m + 1 := by
          intro h
          exact hj (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inl (Fin.ext (by simpa using h))))
        have hm2 : j.val ≠ m + 2 := by
          intro h
          exact hj (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr (Or.inl (Fin.ext (by simpa using h)))))
        have hm3 : j.val ≠ m + 3 := by
          intro h
          exact hj (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr (Or.inr (Fin.ext (by simpa using h)))))
        simp only [hW2_out j, if_neg hm, if_neg hm1, if_neg hm2, if_neg hm3, zero_mul])).symm]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
        Finset.sum_singleton]
    have hw0 : N.W2 (⟨0, by omega⟩ : Fin (m + 1)) (⟨m, by omega⟩ : Fin (m + 4)) = c := by
      rw [hW2_out]; simp
    have hw1 : N.W2 (⟨0, by omega⟩ : Fin (m + 1)) (⟨m + 1, by omega⟩ : Fin (m + 4)) = -c := by
      rw [hW2_out]; simp
    have hw2 : N.W2 (⟨0, by omega⟩ : Fin (m + 1)) (⟨m + 2, by omega⟩ : Fin (m + 4)) = ε * c := by
      rw [hW2_out]; simp
    have hw3 : N.W2 (⟨0, by omega⟩ : Fin (m + 1)) (⟨m + 3, by omega⟩ : Fin (m + 4)) = ε * c := by
      rw [hW2_out]; simp
    rw [hw0, hw1, hw2, hw3, hP0, hP1, hP2, hP3]
    have h1 : reluAct (c * (u + v)) - reluAct (-(c * (u + v))) = c * (u + v) := hrelu_sub _
    have h2 : reluAct (c * (u - v)) + reluAct (-(c * (u - v))) = |c * (u - v)| := hrelu_sum _
    have h3 : |c * (u - v)| = c * |u - v| := by rw [abs_mul, abs_of_pos hc]
    linear_combination (u + v + ε * |u - v|) * hc_sq + c * h1 + (ε * c) * h2 + (ε * c) * h3
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [hout0]
    simp [outputVec]
  · intro j
    rw [hout1 j]
    simp [outputVec, Fin.cons_succ]

  /- @proof-region region.target-node.session.be79f18ca53cfce0 end -/

end Statlib.Imported

