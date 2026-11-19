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
theorem statopia_math_node_3874049028_3571afe4 : ∀ (n : ℕ)
    (J : Finset (Fin (3 + n))) (x : Fin (3 + n) → ℝ)
    (h : Fin.castAdd n (1 : Fin 3) ∈ J → Fin.castAdd n (2 : Fin 3) ∈ J → False),
    let s : ℝ := Real.sqrt (1 / 2)
    let Orow : Fin (3 + n) → ℝ := fun q =>
      s * (if q = Fin.castAdd n (0 : Fin 3) then (1 : ℝ) else 0) +
      (-s) * (if q = Fin.castAdd n (1 : Fin 3) then (1 : ℝ) else 0) +
      (-s) * (if q = Fin.castAdd n (2 : Fin 3) then (1 : ℝ) else 0)
    let W2 : Matrix (Fin (n + 1)) (Fin (3 + n)) ℝ :=
      Fin.cons Orow (fun k q => if q = Fin.natAdd 3 k then (1 : ℝ) else 0)
    ∑ i : Fin (n + 1), (∑ j ∈ J, W2 i j * x j) ^ 2 ≤ ∑ j ∈ J, (x j) ^ 2 := by
  /- @proof-region region.target-node.session.3aa4b552d669b0c4 begin -/
  intro n J x h
  dsimp only
  set s : ℝ := Real.sqrt (1 / 2) with hs
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [hs]
    exact Real.sq_sqrt (by norm_num)
  set c0 : Fin (3 + n) := Fin.castAdd n (0 : Fin 3) with hc0
  set c1 : Fin (3 + n) := Fin.castAdd n (1 : Fin 3) with hc1
  set c2 : Fin (3 + n) := Fin.castAdd n (2 : Fin 3) with hc2
  have h01 : c0 ≠ c1 := by
    rw [hc0, hc1]
    intro he
    exact absurd (Fin.castAdd_inj.mp he) (by decide)
  have h02 : c0 ≠ c2 := by
    rw [hc0, hc2]
    intro he
    exact absurd (Fin.castAdd_inj.mp he) (by decide)
  have h12 : c1 ≠ c2 := by
    rw [hc1, hc2]
    intro he
    exact absurd (Fin.castAdd_inj.mp he) (by decide)
  let a : ℝ := if c0 ∈ J then x c0 else 0
  let b : ℝ := if c1 ∈ J then x c1 else 0
  let d : ℝ := if c2 ∈ J then x c2 else 0
  have ha : (if c0 ∈ J then x c0 else 0) = a := rfl
  have hb : (if c1 ∈ J then x c1 else 0) = b := rfl
  have hd : (if c2 ∈ J then x c2 else 0) = d := rfl
  have hrow0 : (∑ j ∈ J, (s * (if j = c0 then (1 : ℝ) else 0) + (-s) * (if j = c1 then (1 : ℝ) else 0) + (-s) * (if j = c2 then (1 : ℝ) else 0)) * x j) = s * a - s * b - s * d := by
    have hpt : ∀ j : Fin (3 + n), (s * (if j = c0 then (1 : ℝ) else 0) + (-s) * (if j = c1 then (1 : ℝ) else 0) + (-s) * (if j = c2 then (1 : ℝ) else 0)) * x j = s * (if j = c0 then x j else 0) + (-s) * (if j = c1 then x j else 0) + (-s) * (if j = c2 then x j else 0) := by
      intro j
      by_cases e0 : j = c0 <;> by_cases e1 : j = c1 <;> by_cases e2 : j = c2 <;>
        simp [e0, e1, e2, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] <;> ring
    have hs0 : (∑ j ∈ J, s * (if j = c0 then x j else 0)) = s * a := by
      rw [← Finset.mul_sum, Finset.sum_ite_eq', ha]
    have hs1 : (∑ j ∈ J, (-s) * (if j = c1 then x j else 0)) = -s * b := by
      rw [← Finset.mul_sum, Finset.sum_ite_eq', hb]
    have hs2 : (∑ j ∈ J, (-s) * (if j = c2 then x j else 0)) = -s * d := by
      rw [← Finset.mul_sum, Finset.sum_ite_eq', hd]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_add_distrib,
      hs0, hs1, hs2]
    ring
  have hrowk : ∀ k : Fin n, (∑ j ∈ J, (if j = Fin.natAdd 3 k then (1 : ℝ) else 0) * x j) = (if Fin.natAdd 3 k ∈ J then x (Fin.natAdd 3 k) else 0) := by
    intro k
    have hpt : ∀ j : Fin (3 + n), (if j = Fin.natAdd 3 k then (1 : ℝ) else 0) * x j = (if j = Fin.natAdd 3 k then x j else 0) := by
      intro j
      by_cases e : j = Fin.natAdd 3 k
      · simp [e]
      · simp [e]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_ite_eq']
  have hrowk2 : ∀ k : Fin n, (∑ j ∈ J, (if j = Fin.natAdd 3 k then (1 : ℝ) else 0) * x j) ^ 2 = (if Fin.natAdd 3 k ∈ J then (x (Fin.natAdd 3 k)) ^ 2 else 0) := by
    intro k
    rw [hrowk k]
    by_cases hk : Fin.natAdd 3 k ∈ J
    · simp [hk]
    · simp [hk]
  have h3 : (∑ i : Fin 3, (if Fin.castAdd n i ∈ J then (x (Fin.castAdd n i)) ^ 2 else 0)) = a ^ 2 + b ^ 2 + d ^ 2 := by
    rw [Fin.sum_univ_three, ← hc0, ← hc1, ← hc2]
    have e0 : (if c0 ∈ J then (x c0) ^ 2 else 0) = a ^ 2 := by
      rw [← ha]
      by_cases h0 : c0 ∈ J <;> simp [h0]
    have e1 : (if c1 ∈ J then (x c1) ^ 2 else 0) = b ^ 2 := by
      rw [← hb]
      by_cases h1 : c1 ∈ J <;> simp [h1]
    have e2 : (if c2 ∈ J then (x c2) ^ 2 else 0) = d ^ 2 := by
      rw [← hd]
      by_cases h2 : c2 ∈ J <;> simp [h2]
    rw [e0, e1, e2]

  have hRHS : ∑ j ∈ J, (x j) ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 + ∑ k : Fin n, (if Fin.natAdd 3 k ∈ J then (x (Fin.natAdd 3 k)) ^ 2 else 0) := by
    have hstep1 : (∑ j ∈ J, (x j) ^ 2) = ∑ j : Fin (3 + n), (if j ∈ J then (x j) ^ 2 else 0) := by
      have hsub := Finset.sum_subset (f := fun j : Fin (3 + n) => if j ∈ J then (x j) ^ 2 else 0) (Finset.subset_univ J) (fun j _ hj => by simp [hj])
      rw [← hsub]
      exact Finset.sum_congr rfl (fun j hj => by simp [hj])
    rw [hstep1, Fin.sum_univ_add, h3]
  have hstep : (s * a - s * b - s * d) ^ 2 ≤ a ^ 2 + b ^ 2 + d ^ 2 := by
    have heq : s * a - s * b - s * d = s * (a - b - d) := by ring
    rw [heq]
    rcases Classical.em (c1 ∈ J) with h1 | h1
    · have h2 : c2 ∉ J := fun h2 => h h1 h2
      have hd0 : d = 0 := by
        rw [← hd]
        simp [h2]
      rw [hd0]
      have hsq : (s * (a - b - 0)) ^ 2 = (1 / 2) * (a - b) ^ 2 := by
        rw [← hs2]
        ring
      rw [hsq]
      nlinarith [sq_nonneg (a + b)]
    · have hb0 : b = 0 := by
        rw [← hb]
        simp [h1]
      rw [hb0]
      have hsq : (s * (a - 0 - d)) ^ 2 = (1 / 2) * (a - d) ^ 2 := by
        rw [← hs2]
        ring
      rw [hsq]
      nlinarith [sq_nonneg (a + d)]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hrow0, Finset.sum_congr rfl (fun k _ => hrowk2 k), hRHS]
  linarith [hstep]
  /- @proof-region region.target-node.session.3aa4b552d669b0c4 end -/

end
end Statlib.Imported

