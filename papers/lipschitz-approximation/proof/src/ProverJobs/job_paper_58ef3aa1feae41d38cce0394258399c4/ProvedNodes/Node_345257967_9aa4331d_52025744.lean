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
theorem statopia_math_node_345257967_9aa4331d : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) ≠ 0),
    (let R : Fin n → ℝ := fun k => B / (β k - α k)
     let Rs : ℝ := Real.sqrt (∑ k : Fin n, R k ^ 2)
     let s : ℝ := Real.sqrt (1 / 2)
     let M1 : Fin (n + n + 1) → ℝ :=
       Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => s * (R k / Rs)))
     let M2 : Fin (n + n + 1) → ℝ :=
       Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => -(s * (R k / Rs))))
     let M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q)
     let carry : Fin n → Fin (n + n + 1) → ℝ :=
       fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0
     let W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
       Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
     ∀ (I : Finset (Fin (3 + n))) (x : Fin (n + n + 1) → ℝ),
       (∀ i ∈ I, ∀ j ∈ I, i ≠ j → W1 i ≠ -W1 j) →
       ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2 ≤
         ∑ j : Fin (n + n + 1), (x j) ^ 2) := by
  /- @proof-region region.target-node.session.806c8cd53fe98930 begin -/
  intro n B α β hR
  dsimp only
  set Rs : ℝ := Real.sqrt (∑ k : Fin n, (B / (β k - α k)) ^ 2) with hRs
  set s : ℝ := Real.sqrt (1 / 2) with hs
  set M1 : Fin (n + n + 1) → ℝ :=
    Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => s * ((B / (β k - α k)) / Rs))) with hM1
  set M2 : Fin (n + n + 1) → ℝ :=
    Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => -(s * ((B / (β k - α k)) / Rs)))) with hM2
  set M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q) with hM3
  set carry : Fin n → Fin (n + n + 1) → ℝ :=
    fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0 with hcarry
  set W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
    Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry with hW1
  intro I x hI
  have hsq : s ^ 2 = 1 / 2 := by rw [hs, Real.sq_sqrt (by norm_num)]
  have h2sq : 2 * s ^ 2 = 1 := by rw [hsq]; norm_num
  have hRs_sq : Rs ^ 2 = ∑ k : Fin n, (B / (β k - α k)) ^ 2 := by
    rw [hRs, Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _))]
  have hRs_ne : Rs ≠ 0 := by
    intro h
    apply hR
    rw [← hRs_sq, h]; norm_num
  have hsum_div : ∑ k : Fin n, ((B / (β k - α k)) / Rs) ^ 2 = 1 := by
    have hstep : ∑ k : Fin n, ((B / (β k - α k)) / Rs) ^ 2
        = (∑ k : Fin n, (B / (β k - α k)) ^ 2) / Rs ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      conv_lhs => rw [div_pow]
    rw [hstep, ← hRs_sq, div_self (pow_ne_zero 2 hRs_ne)]
  have hW1_0 : W1 (Fin.castAdd n (0 : Fin 3)) = M1 := by
    rw [hW1, Fin.append_left]; simp
  have hW1_1 : W1 (Fin.castAdd n (1 : Fin 3)) = M2 := by
    rw [hW1, Fin.append_left]; simp
  have hW1_2 : W1 (Fin.castAdd n (2 : Fin 3)) = M3 := by
    rw [hW1, Fin.append_left]; simp
  have hW1_carry : ∀ k : Fin n, W1 (Fin.natAdd 3 k) = carry k := by
    intro k; rw [hW1, Fin.append_right]
  have hM1dot : ∑ j : Fin (n + n + 1), M1 j * x j =
      s * (x 0 + ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) := by
    rw [hM1, Fin.sum_univ_succ, Fin.sum_univ_add]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right,
      zero_mul, Finset.sum_const_zero, zero_add]
    have h1 : ∑ k : Fin n, (s * ((B / (β k - α k)) / Rs)) * x (Fin.succ (Fin.natAdd n k))
        = s * ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h1, mul_add]
  have hM2dot : ∑ j : Fin (n + n + 1), M2 j * x j =
      s * (x 0 - ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) := by
    rw [hM2, Fin.sum_univ_succ, Fin.sum_univ_add]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right,
      zero_mul, Finset.sum_const_zero, zero_add]
    have h1 : ∑ k : Fin n, (-(s * ((B / (β k - α k)) / Rs))) * x (Fin.succ (Fin.natAdd n k))
        = - (s * ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h1, mul_sub]
    ring
  have hM3dot : ∑ j : Fin (n + n + 1), M3 j * x j = - (∑ j : Fin (n + n + 1), M2 j * x j) := by
    rw [hM3, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    show -(M2 j) * x j = -(M2 j * x j)
    ring
  have hcarry_dot : ∀ k : Fin n, ∑ j : Fin (n + n + 1), carry k j * x j = x (Fin.succ (Fin.castAdd n k)) := by
    intro k
    rw [hcarry]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  have hne : ¬ (Fin.castAdd n (1 : Fin 3) ∈ I ∧ Fin.castAdd n (2 : Fin 3) ∈ I) := by
    rintro ⟨h1, h2⟩
    have hne12 : Fin.castAdd n (1 : Fin 3) ≠ Fin.castAdd n (2 : Fin 3) := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have h := hI _ h1 _ h2 hne12
    rw [hW1_1, hW1_2] at h
    apply h
    funext q
    simp [hM3]
  have hCS : (∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) ^ 2
      ≤ ∑ k : Fin n, (x (Fin.succ (Fin.natAdd n k))) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun k : Fin n => (B / (β k - α k)) / Rs)
      (g := fun k : Fin n => x (Fin.succ (Fin.natAdd n k)))
    rw [hsum_div, one_mul] at h
    exact h
  have hM12sum : (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
      ≤ (x 0) ^ 2 + ∑ k : Fin n, (x (Fin.succ (Fin.natAdd n k))) ^ 2 := by
    rw [hM1dot, hM2dot]
    have h2 : (s * (x 0 + ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k)))) ^ 2
        + (s * (x 0 - ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k)))) ^ 2
        = (x 0) ^ 2 + (∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) ^ 2 := by
      nlinarith [h2sq]
    rw [h2]
    linarith [hCS]
  have hpart : ∑ j : Fin (n + n + 1), (x j) ^ 2
      = (x 0) ^ 2 + ∑ i : Fin n, (x (Fin.succ (Fin.castAdd n i))) ^ 2
        + ∑ k : Fin n, (x (Fin.succ (Fin.natAdd n k))) ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_add]
    ring
  have hFU : ∑ i : Fin (3 + n), (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
      = (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
        + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
        + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by
    rw [Fin.sum_univ_add]
    have h3 : ∑ a : Fin 3, (∑ j : Fin (n + n + 1), W1 (Fin.castAdd n a) j * x j) ^ 2
        = (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
          + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2 := by
      rw [Fin.sum_univ_three, hW1_0, hW1_1, hW1_2, hM3dot]
      ring
    have hcar : ∑ k : Fin n, (∑ j : Fin (n + n + 1), W1 (Fin.natAdd 3 k) j * x j) ^ 2
        = ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hW1_carry k, hcarry_dot k]
    rw [h3, hcar]
  have hbound : ∀ (i0 : Fin (3 + n)), i0 ∉ I →
      (∑ j : Fin (n + n + 1), W1 i0 j * x j) ^ 2 = (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2 →
      ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
        ≤ (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
          + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by
    intro i0 hi0 hfi0
    have hsub : I ⊆ Finset.univ.erase i0 := by
      intro i hi
      rw [Finset.mem_erase]
      exact ⟨fun h => hi0 (h ▸ hi), Finset.mem_univ i⟩
    have hle : ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
        ≤ ∑ i ∈ Finset.univ.erase i0, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)
    have herase := Finset.sum_erase_add (s := Finset.univ)
      (f := fun i : Fin (3 + n) => (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2)
      (Finset.mem_univ i0)
    linarith [hFU, herase, hfi0, hle]
  have hmain : ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
      ≤ (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
        + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by
    rcases not_and_or.mp hne with h | h
    · exact hbound (Fin.castAdd n (1 : Fin 3)) h (by rw [hW1_1])
    · exact hbound (Fin.castAdd n (2 : Fin 3)) h (by rw [hW1_2, hM3dot]; ring)
  calc ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
      ≤ (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
          + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := hmain
    _ ≤ ((x 0) ^ 2 + ∑ k : Fin n, (x (Fin.succ (Fin.natAdd n k))) ^ 2)
          + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by linarith [hM12sum]
    _ ≤ ∑ j : Fin (n + n + 1), (x j) ^ 2 := by rw [hpart]; linarith
  /- @proof-region region.target-node.session.806c8cd53fe98930 end -/

end
end Statlib.Imported

