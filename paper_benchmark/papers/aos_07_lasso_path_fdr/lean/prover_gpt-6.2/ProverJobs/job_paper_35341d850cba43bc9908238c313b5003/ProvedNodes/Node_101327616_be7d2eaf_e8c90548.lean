import Lean
import ProverJobs.job_paper_35341d850cba43bc9908238c313b5003.Vocabulary
import ProverJobs.job_paper_35341d850cba43bc9908238c313b5003.Base

namespace PaperProofTasks.job_paper_35341d850cba43bc9908238c313b5003

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_35341d850cba43bc9908238c313b5003.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem tail_square_bound_be7d2eaf : ∀ (p s : ℕ) (hs : 1 ≤ s) (hsp : s ≤ p)
    (a : Fin p → ℝ) (hOrder : Antitone a)
    (hNonneg : ∀ i : Fin p, 0 ≤ a i),
    (∑ j ∈ Finset.univ.filter (fun j : Fin p => s ≤ j.val), (a j) ^ 2) ≤
      ((p : ℝ) - (s : ℝ)) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < s), a i) / (s : ℝ)) ^ 2 := by
  /- @proof-region region.target-node.session.9ffa703a1bf09d66 begin -/
  intro p s hs hsp a hOrder hNonneg
  let H := Finset.univ.filter (fun i : Fin p => i.val < s)
  let T := Finset.univ.filter (fun j : Fin p => s ≤ j.val)
  have hH : H.card = s :=
    Fin.card_filter_val_lt.trans (Nat.min_eq_right hsp)
  have hpart : H.card + T.card = p := by
    simpa [H, T, not_lt, Fintype.card_fin] using
      (Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset (Fin p))) (fun i => i.val < s))
  have hT : T.card = p - s := by omega
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  let m : ℝ := (∑ i ∈ H, a i) / (s : ℝ)
  change (∑ j ∈ T, (a j) ^ 2) ≤ ((p : ℝ) - (s : ℝ)) * m ^ 2
  calc
    (∑ j ∈ T, (a j) ^ 2) ≤ ∑ _j ∈ T, m ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : s ≤ j.val := (Finset.mem_filter.mp hj).2
      have hsum : (∑ _i ∈ H, a j) ≤ ∑ i ∈ H, a i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i.val < s := (Finset.mem_filter.mp hi).2
        apply hOrder
        change i.val ≤ j.val
        omega
      rw [Finset.sum_const, nsmul_eq_mul, hH, mul_comm] at hsum
      exact pow_le_pow_left₀ (hNonneg j) ((le_div_iff₀ hsR).2 hsum) 2
    _ = ((p : ℝ) - (s : ℝ)) * m ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hT, Nat.cast_sub hsp]
  /- @proof-region region.target-node.session.9ffa703a1bf09d66 end -/

end Statlib.Imported

