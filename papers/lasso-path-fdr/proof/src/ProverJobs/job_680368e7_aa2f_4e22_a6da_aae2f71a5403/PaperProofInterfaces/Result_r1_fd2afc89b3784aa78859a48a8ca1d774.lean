import Lean
import ProverJobs.job_paper_35341d850cba43bc9908238c313b5003.Vocabulary
import ProverJobs.job_paper_35341d850cba43bc9908238c313b5003.ProvedNodes
import ProverJobs.job_paper_35341d850cba43bc9908238c313b5003.Base

namespace PaperProofTasks.job_paper_35341d850cba43bc9908238c313b5003

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_35341d850cba43bc9908238c313b5003
    (p : ℕ) (hp : 0 < p) (a : Fin p → ℝ)
    (hOrder : Antitone a) (hNonneg : ∀ i : Fin p, 0 ≤ a i)
    (hStrict : (∃ i j : Fin p, i.val + 1 = j.val ∧ a j < a i) ∨
      (∃ i : Fin p, i.val + 1 = p ∧ 0 < a i))
    (M : ℝ) (hM : 1 < M)
    (hRatio : M ≤ (p : ℝ) * (∑ i : Fin p, (a i) ^ 2) / (∑ i : Fin p, a i) ^ 2) :
    ∀ s : ℕ, 1 ≤ s → s ≤ p →
      1 - (p : ℝ) ^ 3 / (M * (s : ℝ) ^ 3) ≤
        (∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < s), (a i) ^ 2) /
          (∑ i : Fin p, (a i) ^ 2)
:= by
  /- @proof-region region.root.3524de922440 begin -/
  intro s hs hsp
  let H := Finset.univ.filter (fun i : Fin p => i.val < s)
  let T := Finset.univ.filter (fun i : Fin p => s ≤ i.val)
  let A : ℝ := ∑ i ∈ H, a i
  let B : ℝ := ∑ i : Fin p, a i
  let Qh : ℝ := ∑ i ∈ H, (a i) ^ 2
  let Qt : ℝ := ∑ i ∈ T, (a i) ^ 2
  let Q : ℝ := ∑ i : Fin p, (a i) ^ 2
  change 1 - (p : ℝ) ^ 3 / (M * (s : ℝ) ^ 3) ≤ Qh / Q
  change M ≤ (p : ℝ) * Q / B ^ 2 at hRatio
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hMpos : 0 < M := by linarith
  have hSome : ∃ i : Fin p, 0 < a i := by
    rcases hStrict with ⟨i, j, _, hij⟩ | ⟨i, _, hi⟩
    · exact ⟨i, lt_of_le_of_lt (hNonneg j) hij⟩
    · exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hSome
  have hBpos : 0 < B := by
    refine lt_of_lt_of_le hi ?_
    exact Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ i)
  have hQpos : 0 < Q := by
    have hi2 : 0 < (a i) ^ 2 := by positivity
    exact lt_of_lt_of_le hi2
      (Finset.single_le_sum (f := fun j : Fin p => (a j) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i))
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun j _ => hNonneg j)
  have hAB : A ≤ B :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hNonneg j)
  have hA2B2 : A ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hA0 hAB 2
  have hSplit : Qh + Qt = Q := by
    simpa only [H, T, Qh, Qt, Q, Nat.not_lt] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p => j.val < s)
        (fun j => (a j) ^ 2))
  have hQt0 : 0 ≤ Qt := by
    dsimp [Qt]
    exact Finset.sum_nonneg (fun j _ => by positivity)
  have hQhQ : Qh ≤ Q := by linarith only [hSplit, hQt0]
  have hMean : (s : ℝ) * Q ≤ (p : ℝ) * Qh :=
    head_mean_square_e02a5529 p s hs hsp a hOrder hNonneg
  have hMA : M * A ^ 2 ≤ (p : ℝ) * Q :=
    (mul_le_mul_of_nonneg_left hA2B2 hMpos.le).trans
      ((le_div_iff₀ (show 0 < B ^ 2 by positivity)).mp hRatio)
  have hNorm : (s : ℝ) * M * A ^ 2 ≤ (p : ℝ) ^ 2 * Qh := by
    calc
      (s : ℝ) * M * A ^ 2 = (s : ℝ) * (M * A ^ 2) := by ring
      _ ≤ (s : ℝ) * ((p : ℝ) * Q) := mul_le_mul_of_nonneg_left hMA hsR.le
      _ = (p : ℝ) * ((s : ℝ) * Q) := by ring
      _ ≤ (p : ℝ) * ((p : ℝ) * Qh) := mul_le_mul_of_nonneg_left hMean hpR.le
      _ = (p : ℝ) ^ 2 * Qh := by ring
  have hTail : Qt ≤ ((p : ℝ) - (s : ℝ)) * (A / (s : ℝ)) ^ 2 :=
    tail_square_bound_be7d2eaf p s hs hsp a hOrder hNonneg
  have hTailP : Qt ≤ (p : ℝ) * (A / (s : ℝ)) ^ 2 :=
    hTail.trans (mul_le_mul_of_nonneg_right (by linarith only [hsR]) (by positivity))
  rw [div_pow, ← mul_div_assoc] at hTailP
  have hTailSq : Qt * (s : ℝ) ^ 2 ≤ (p : ℝ) * A ^ 2 :=
    (le_div_iff₀ (by positivity)).mp hTailP
  have hCross : Qt * (M * (s : ℝ) ^ 3) ≤ (p : ℝ) ^ 3 * Q := by
    calc
      Qt * (M * (s : ℝ) ^ 3) = (Qt * (s : ℝ) ^ 2) * ((s : ℝ) * M) := by ring
      _ ≤ ((p : ℝ) * A ^ 2) * ((s : ℝ) * M) :=
        mul_le_mul_of_nonneg_right hTailSq (by positivity)
      _ = ((s : ℝ) * M * A ^ 2) * (p : ℝ) := by ring
      _ ≤ ((p : ℝ) ^ 2 * Qh) * (p : ℝ) := mul_le_mul_of_nonneg_right hNorm hpR.le
      _ = (p : ℝ) ^ 3 * Qh := by ring
      _ ≤ (p : ℝ) ^ 3 * Q := mul_le_mul_of_nonneg_left hQhQ (by positivity)
  have hD : 0 < M * (s : ℝ) ^ 3 := by positivity
  have hScaled : Qt ≤ ((p : ℝ) ^ 3 / (M * (s : ℝ) ^ 3)) * Q := by
    calc
      Qt ≤ ((p : ℝ) ^ 3 * Q) / (M * (s : ℝ) ^ 3) := (le_div_iff₀ hD).mpr hCross
      _ = ((p : ℝ) ^ 3 / (M * (s : ℝ) ^ 3)) * Q := by ring
  apply (le_div_iff₀ hQpos).mpr
  rw [sub_mul, one_mul]
  linarith only [hSplit, hScaled]
  /- @proof-region region.root.3524de922440 end -/

end Statlib.Imported

