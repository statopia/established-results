import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2336719844_605fa483_3817a72d
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_720897307_ffe20c39_73c09035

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
theorem statopia_math_node_17601390_fc1ad531 : (∀ (c t h : ℝ), 0 ≤ c → 0 < h →
        ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h1 : Θ.dim 1 = 5)
          (h2 : Θ.dim 2 = 3) (h3 : Θ.dim 3 = 2) (hout : Θ.dim (Θ.depth + 1) = 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
            ∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
              (fun i : Fin 2 =>
                  Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                    (Fin.cast hout.symm i)) =
                fun i : Fin 2 =>
                  if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
      (∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ), 0 ≤ B → (∀ k, α k < β k) →
        ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1) (h1 : Θ.dim 1 = 2 * n + 1)
          (h2 : Θ.dim 2 = n + 2) (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 3) ∧
            ∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
        (∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ), 0 ≤ c → 0 < h → (∀ k, α k < β k) →
          (∀ k, 0 ≤ M k) →
          ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h1 : Θ.dim 1 = 2 * n + 4)
            (h2 : Θ.dim 2 = n + 3) (h3 : Θ.dim 3 = n + 2) (hout : Θ.dim (Θ.depth + 1) = n + 2),
            (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
              ∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
                (fun i : Fin (n + 2) =>
                    Θ.eval
                      (fun j : Fin (Θ.dim 0) =>
                        @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                      (Fin.cast hout.symm i)) =
                  @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
                    (max H
                      (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
                    (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) := by
  /- @proof-region region.target-node.session.9f695594d2873910 begin -/
  refine ⟨?_, statopia_math_node_2336719844_605fa483, statopia_math_node_720897307_ffe20c39⟩
  intro c t h hc hh
  let W0 : Matrix (Fin 5) (Fin 2) ℝ := fun i j =>
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
    else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then (0 : ℝ) else -1)
    else if (i : ℕ) = 2 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
    else if (i : ℕ) = 3 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
    else 0
  let b0 : Fin 5 → ℝ := fun i => if (i : ℕ) = 0 then -t else if (i : ℕ) = 1 then t else 0
  let W1 : Matrix (Fin 3) (Fin 5) ℝ := fun i j =>
    if (i : ℕ) = 0 then
      (if (j : ℕ) = 0 then -c else if (j : ℕ) = 1 then -c else if (j : ℕ) = 2 then -1 else 0)
    else if (i : ℕ) = 1 then (if (j : ℕ) = 2 then (1 : ℝ) else 0)
    else (if (j : ℕ) = 3 then (1 : ℝ) else 0)
  let b1 : Fin 3 → ℝ := fun i => if (i : ℕ) = 0 then c * (h / 2) else 0
  let W2 : Matrix (Fin 2) (Fin 3) ℝ := fun i j =>
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then 1 else 0)
    else (if (j : ℕ) = 2 then (1 : ℝ) else 0)
  let b2 : Fin 2 → ℝ := fun _ => 0
  let Θ : SSNN :=
    { depth := 2
      dim := fun j =>
        if j = 0 then 2 else if j = 1 then 5 else if j = 2 then 3 else if j = 3 then 2 else 0
      weight := fun j => match j with | 0 => W0 | 1 => W1 | 2 => W2 | _ => 0
      bias := fun j => match j with | 0 => b0 | 1 => b1 | 2 => b2 | _ => fun _ => 0 }
  refine ⟨Θ, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro j hj
    interval_cases j <;> simp [Θ]
  · intro H z hH hz
    have hz0 : 0 ≤ z := hz.1
    have hmax : ∀ (Aq Bq : ℝ), 0 ≤ Aq → Aq + max (Bq - Aq) 0 = max Aq Bq := by
      intro Aq Bq hA
      rcases le_total Aq Bq with h' | h'
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ Bq - Aq), max_eq_right h']
        ring
      · rw [max_eq_right (by linarith : Bq - Aq ≤ 0), max_eq_left h']
        ring
    have habs : max (z - t) 0 + max (t - z) 0 = |z - t| := by
      rcases le_total t z with h' | h'
      · have h1 : (0 : ℝ) ≤ z - t := by linarith
        have h2 : t - z ≤ 0 := by linarith
        rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg h1]
        ring
      · have h1 : z - t ≤ 0 := by linarith
        have h2 : (0 : ℝ) ≤ t - z := by linarith
        rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith : z - t ≤ 0)]
        ring
    let x : Fin (Θ.dim 0) → ℝ := fun j => if (j : ℕ) = 0 then H else z
    let A : ℝ := max (z - t) 0
    let B : ℝ := max (t - z) 0
    let V : ℝ := max (c * (h / 2 - A - B) - H) 0
    let g1 : Fin 5 → ℝ := fun i =>
      if (i : ℕ) = 0 then A else if (i : ℕ) = 1 then B else if (i : ℕ) = 2 then H
      else if (i : ℕ) = 3 then z else 0
    have step1 : Θ.evalAux 1 x =
        fun i : Fin 5 => max ((∑ q : Fin 2, W0 i q * x q) + b0 i) 0 := rfl
    have E1 : Θ.evalAux 1 x = g1 := by
      rw [step1]
      funext i
      fin_cases i
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B]
        try (congr 1 <;> ring)
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B]
        try (congr 1 <;> ring)
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B, max_eq_left hH]
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B, max_eq_left hz0]
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B]
    let g2 : Fin 3 → ℝ := fun i => if (i : ℕ) = 0 then V else if (i : ℕ) = 1 then H else z
    have step2 : Θ.evalAux 2 x =
        fun i : Fin 3 => max ((∑ q : Fin 5, W1 i q * Θ.evalAux 1 x q) + b1 i) 0 := rfl
    have E2 : Θ.evalAux 2 x = g2 := by
      rw [step2, E1]
      funext i
      fin_cases i
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W1, b1, g1, g2, A, B, V]
        try (congr 1 <;> ring)
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W1, b1, g1, g2, A, B, V, max_eq_left hH]
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W1, b1, g1, g2, A, B, V, max_eq_left hz0]
    let g3 : Fin 2 → ℝ := fun i => if (i : ℕ) = 0 then H + V else z
    have step3 : Θ.evalAux 3 x =
        fun i : Fin 2 => (∑ q : Fin 3, W2 i q * Θ.evalAux 2 x q) + b2 i := rfl
    have E3 : Θ.evalAux 3 x = g3 := by
      rw [step3, E2]
      funext i
      fin_cases i
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W2, b2, g2, g3, V]
        try ring
      · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W2, b2, g2, g3, V]
    funext i
    fin_cases i
    · change Θ.evalAux 3 x (0 : Fin 2) = max H (c * max 0 (h / 2 - |z - t|))
      rw [E3]
      show H + max (c * (h / 2 - A - B) - H) 0 = max H (c * max 0 (h / 2 - |z - t|))
      have hAB : A + B = |z - t| := habs
      have hY : h / 2 - |z - t| = h / 2 - A - B := by rw [← hAB]; ring
      rw [hY, hmax H (c * (h / 2 - A - B)) hH]
      rcases le_total (h / 2 - A - B) 0 with hy | hy
      · have hcy : c * (h / 2 - A - B) ≤ 0 := by
          have h1 : c * (h / 2 - A - B) ≤ c * 0 := mul_le_mul_of_nonneg_left hy hc
          simpa using h1
        rw [max_eq_left hy, mul_zero, max_eq_left hH,
          max_eq_left (by linarith : c * (h / 2 - A - B) ≤ H)]
      · rw [max_eq_right hy]
    · change Θ.evalAux 3 x (1 : Fin 2) = z
      rw [E3]
      show z = z
      rfl
  /- @proof-region region.target-node.session.9f695594d2873910 end -/

end
end Statlib.Imported

