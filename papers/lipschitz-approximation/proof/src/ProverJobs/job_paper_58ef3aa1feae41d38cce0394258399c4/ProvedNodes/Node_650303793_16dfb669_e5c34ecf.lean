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
theorem statopia_math_node_650303793_16dfb669 : ∀ (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range n, 0 ≤ f j),
    ∃ al mu : ℕ → ℝ,
      (∀ j ∈ Finset.range n, 0 < al j) ∧
      (∀ j ∈ Finset.range n, 0 < mu j) ∧
      (∏ j ∈ Finset.range n, al j) = 1 ∧
      (∏ j ∈ Finset.range n, mu j) = 1 ∧
      (∀ j ∈ Finset.range n, max (al j * f j) (mu j) ≤ max (1 : ℝ) (f j)) ∧
      (∏ j ∈ Finset.range n, max (al j * f j) (mu j)) ≤
        max (1 : ℝ) (∏ j ∈ Finset.range n, f j) := by
  /- @proof-region region.target-node.session.9fd8e374e0741fdb begin -/
  intro n hn f hf
  classical
  by_cases hP : (∏ j ∈ Finset.range n, f j) = 0
  · obtain ⟨j0, hj0S, hj0f⟩ := Finset.prod_eq_zero_iff.mp hP
    have hpos : ∀ j ∈ Finset.range n, f j ≠ 0 → 0 < f j := by
      intro j hj h
      rcases lt_or_eq_of_le (hf j hj) with h' | h'
      · exact h'
      · exact absurd h'.symm h
    set P' : ℝ := ∏ j ∈ Finset.range n, (if f j = 0 then (1 : ℝ) else f j) with hP'def
    have hP'pos : 0 < P' := by
      rw [hP'def]
      exact Finset.prod_pos (fun j hj => by
        by_cases h : f j = 0
        · simp [h]
        · rw [if_neg h]
          exact hpos j hj h)
    refine ⟨fun j => (if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1),
      fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      apply mul_pos
      · by_cases h : f j = 0
        · simp [h]
        · rw [if_neg h]
          exact inv_pos.mpr (hpos j hj h)
      · by_cases h : j = j0
        · rw [if_pos h]
          exact hP'pos
        · rw [if_neg h]
          exact one_pos
    · intro j hj
      exact one_pos
    · have h1 : (∏ j ∈ Finset.range n, (if f j = 0 then (1 : ℝ) else (f j)⁻¹)) = P'⁻¹ := by
        rw [hP'def, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl (fun j hj => by by_cases h : f j = 0 <;> simp [h])
      have h2 : (∏ j ∈ Finset.range n, (if j = j0 then P' else 1)) = P' := by
        rw [Finset.prod_ite_eq', if_pos hj0S]
      rw [Finset.prod_mul_distrib, h1, h2]
      exact inv_mul_cancel₀ (ne_of_gt hP'pos)
    · simp
    · intro j hj
      have hval : (if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1) * f j
          = (if f j = 0 then (0 : ℝ) else 1) := by
        by_cases h : f j = 0
        · simp [h]
        · have hj0 : j ≠ j0 := by
            intro h'
            exact h (by rw [h']; exact hj0f)
          simp [h, hj0]
      rcases lt_or_eq_of_le (hf j hj) with hlt | heq
      · rw [hval, if_neg (ne_of_gt hlt)]
        simp
      · rw [hval, if_pos heq.symm, ← heq]
        simp
    · have hfac : ∀ j ∈ Finset.range n,
          max ((if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1) * f j) 1 = 1 := by
        intro j hj
        by_cases h : f j = 0
        · simp [h]
        · have hj0 : j ≠ j0 := by
            intro h'
            exact h (by rw [h']; exact hj0f)
          simp [h, hj0]
      have hprod : (∏ j ∈ Finset.range n,
          max ((if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1) * f j) 1) = 1 := by
        calc (∏ j ∈ Finset.range n,
            max ((if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1) * f j) 1)
            = (∏ j ∈ Finset.range n, (1 : ℝ)) := Finset.prod_congr rfl hfac
          _ = 1 := by simp
      rw [hprod, hP]
      simp
  · have hne : ∀ j ∈ Finset.range n, f j ≠ 0 := by
      intro j hj h0
      exact hP (Finset.prod_eq_zero hj h0)
    have hposB : ∀ j ∈ Finset.range n, 0 < f j := by
      intro j hj
      rcases lt_or_eq_of_le (hf j hj) with h' | h'
      · exact h'
      · exact absurd h'.symm (hne j hj)
    have h0S : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    let P : ℝ := ∏ j ∈ Finset.range n, f j
    set R : ℝ := ∏ j ∈ Finset.range n, (if j = 0 then (1 : ℝ) else max 1 (f j)) with hRdef
    have hPpos : 0 < P := Finset.prod_pos hposB
    have hPne : P ≠ 0 := ne_of_gt hPpos
    have hRpos : 0 < R := by
      rw [hRdef]
      exact Finset.prod_pos (fun j hj => by
        by_cases h : j = 0
        · simp [h]
        · rw [if_neg h]
          exact lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) (f j)))
    have hRne : R ≠ 0 := ne_of_gt hRpos
    have hsplit : ∀ A : ℝ,
        (∏ j ∈ Finset.range n, (if j = 0 then A else max 1 (f j))) = A * R := by
      intro A
      have hpt : ∀ j : ℕ, (if j = 0 then A else max 1 (f j))
          = (if j = 0 then A else (1 : ℝ)) * (if j = 0 then 1 else max 1 (f j)) := by
        intro j
        by_cases h : j = 0 <;> simp [h]
      calc (∏ j ∈ Finset.range n, (if j = 0 then A else max 1 (f j)))
          = (∏ j ∈ Finset.range n,
              (if j = 0 then A else (1 : ℝ)) * (if j = 0 then 1 else max 1 (f j))) :=
            Finset.prod_congr rfl (fun j _ => hpt j)
        _ = (∏ j ∈ Finset.range n, (if j = 0 then A else (1 : ℝ))) * R := by
            rw [Finset.prod_mul_distrib, ← hRdef]
        _ = A * R := by
            rw [Finset.prod_ite_eq']
            simp [h0S]
    have hgprod : (∏ j ∈ Finset.range n, max 1 (f j)) = max 1 (f 0) * R := by
      rw [← hsplit (max 1 (f 0))]
      exact Finset.prod_congr rfl (fun j hj => by by_cases h : j = 0 <;> simp [h])
    have hPR : P ≤ max 1 (f 0) * R := by
      rw [← hgprod]
      exact Finset.prod_le_prod (fun j hj => hf j hj) (fun j hj => le_max_right (1 : ℝ) (f j))
    have h1R : (1 : ℝ) ≤ max 1 (f 0) * R := by
      rw [← hgprod]
      have h := Finset.prod_le_prod (s := Finset.range n) (f := fun _ : ℕ => (1 : ℝ))
        (g := fun j => max 1 (f j)) (fun j hj => zero_le_one)
        (fun j hj => le_max_left (1 : ℝ) (f j))
      simpa using h
    have hdivle : ∀ a b : ℝ, a ≤ b → a / R ≤ b / R := by
      intro a b hab
      have h : a / R * R = a := by field_simp
      rw [le_div_iff₀ hRpos, h]
      exact hab
    have hmu_pos : ∀ j : ℕ, 0 < (if j = 0 then (1 : ℝ) / R else max 1 (f j)) := by
      intro j
      by_cases h : j = 0
      · rw [if_pos h]
        exact div_pos one_pos hRpos
      · rw [if_neg h]
        exact lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) (f j))
    refine ⟨fun j => (if j = 0 then P / R else max 1 (f j)) / f j,
      fun j => if j = 0 then (1 : ℝ) / R else max 1 (f j), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      apply div_pos
      · by_cases h : j = 0
        · rw [if_pos h]
          exact div_pos hPpos hRpos
        · rw [if_neg h]
          exact lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) (f j))
      · exact hposB j hj
    · intro j hj
      exact hmu_pos j
    · have hnum : (∏ j ∈ Finset.range n, (if j = 0 then P / R else max 1 (f j))) = P := by
        rw [hsplit (P / R)]
        field_simp
      rw [Finset.prod_div_distrib, hnum]
      show P / P = 1
      exact div_self hPne
    · have hpt : ∀ j : ℕ, (if j = 0 then (1 : ℝ) / R else max 1 (f j))
          = (if j = 0 then (1 : ℝ) / R else (1 : ℝ)) * (if j = 0 then 1 else max 1 (f j)) := by
        intro j
        by_cases h : j = 0 <;> simp [h]
      calc (∏ j ∈ Finset.range n, (if j = 0 then (1 : ℝ) / R else max 1 (f j)))
          = (∏ j ∈ Finset.range n,
              (if j = 0 then (1 : ℝ) / R else (1 : ℝ)) * (if j = 0 then 1 else max 1 (f j))) :=
            Finset.prod_congr rfl (fun j _ => hpt j)
        _ = (∏ j ∈ Finset.range n, (if j = 0 then (1 : ℝ) / R else (1 : ℝ))) * R := by
            rw [Finset.prod_mul_distrib, ← hRdef]
        _ = (1 : ℝ) / R * R := by
            rw [Finset.prod_ite_eq']
            simp [h0S]
        _ = 1 := by field_simp
    · intro j hj
      have hfj : f j ≠ 0 := hne j hj
      by_cases h : j = 0
      · have hf0 : f 0 ≠ 0 := by rw [← h]; exact hfj
        have hval : max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
            (if j = 0 then (1 : ℝ) / R else max 1 (f j)) = max (P / R) ((1 : ℝ) / R) := by
          rw [h]
          simp [hf0]
        rw [hval, h]
        apply max_le
        · rw [div_le_iff₀ hRpos]
          exact hPR
        · rw [div_le_iff₀ hRpos]
          exact h1R
      · have hval : max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
            (if j = 0 then (1 : ℝ) / R else max 1 (f j)) = max 1 (f j) := by
          simp [h, hfj]
        rw [hval]
    · show (∏ j ∈ Finset.range n, max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
          (if j = 0 then (1 : ℝ) / R else max 1 (f j))) ≤ max 1 P
      have hT : (∏ j ∈ Finset.range n, (if j = 0 then max 1 P / R else max 1 (f j)))
          = max 1 P := by
        calc (∏ j ∈ Finset.range n, (if j = 0 then max 1 P / R else max 1 (f j)))
            = (max 1 P / R) * R := hsplit (max 1 P / R)
          _ = max 1 P := by field_simp
      have hle : ∀ j ∈ Finset.range n,
          max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
            (if j = 0 then (1 : ℝ) / R else max 1 (f j))
          ≤ (if j = 0 then max 1 P / R else max 1 (f j)) := by
        intro j hj
        have hfj : f j ≠ 0 := hne j hj
        by_cases h : j = 0
        · have hf0 : f 0 ≠ 0 := by rw [← h]; exact hfj
          have hval : max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
              (if j = 0 then (1 : ℝ) / R else max 1 (f j)) = max (P / R) ((1 : ℝ) / R) := by
            rw [h]
            simp [hf0]
          have hval2 : (if j = 0 then max 1 P / R else max 1 (f j)) = max 1 P / R := by
            rw [h]
            simp
          rw [hval, hval2]
          apply max_le
          · exact hdivle P (max 1 P) (le_max_right (1 : ℝ) P)
          · exact hdivle 1 (max 1 P) (le_max_left (1 : ℝ) P)
        · have hval : max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
              (if j = 0 then (1 : ℝ) / R else max 1 (f j)) = max 1 (f j) := by
            simp [h, hfj]
          have hval2 : (if j = 0 then max 1 P / R else max 1 (f j)) = max 1 (f j) := by
            simp [h]
          rw [hval, hval2]
      calc (∏ j ∈ Finset.range n, max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
              (if j = 0 then (1 : ℝ) / R else max 1 (f j)))
          ≤ (∏ j ∈ Finset.range n, (if j = 0 then max 1 P / R else max 1 (f j))) :=
            Finset.prod_le_prod
              (fun j hj => le_trans (le_of_lt (hmu_pos j)) (le_max_right _ _)) hle
        _ = max 1 P := hT
  /- @proof-region region.target-node.session.9fd8e374e0741fdb end -/

end
end Statlib.Imported

