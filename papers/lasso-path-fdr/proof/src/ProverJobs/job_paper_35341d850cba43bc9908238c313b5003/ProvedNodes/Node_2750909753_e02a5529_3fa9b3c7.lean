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
theorem head_mean_square_e02a5529 : ∀ (p s : ℕ) (hs : 1 ≤ s) (hsp : s ≤ p)
    (a : Fin p → ℝ) (hOrder : Antitone a)
    (hNonneg : ∀ i : Fin p, 0 ≤ a i),
    (s : ℝ) * (∑ i : Fin p, (a i) ^ 2) ≤
      (p : ℝ) * (∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < s), (a i) ^ 2) := by
  /- @proof-region region.target-node.session.8ef108d1f980a5f5 begin -/
  intro p s hs hsp a hOrder hNonneg
  let H := Finset.univ.filter (fun i : Fin p => i.val < s)
  let T := Finset.univ.filter (fun i : Fin p => ¬ i.val < s)
  let f : Fin p → ℝ := fun i => (a i) ^ 2
  change (s : ℝ) * (∑ i : Fin p, f i) ≤ (p : ℝ) * (∑ i ∈ H, f i)
  have hH : H.card = s := by
    calc
      H.card = min p s := Fin.card_filter_val_lt
      _ = s := min_eq_right hsp
  have hcards : H.card + T.card = p := by
    calc
      H.card + T.card = (Finset.univ : Finset (Fin p)).card :=
        Finset.card_filter_add_card_filter_not (fun i : Fin p => i.val < s)
      _ = p := Finset.card_univ.trans (Fintype.card_fin p)
  have hcardsR : (s : ℝ) + (T.card : ℝ) = (p : ℝ) := by
    rw [hH] at hcards
    exact_mod_cast hcards
  have hpartition : (∑ i ∈ H, f i) + (∑ j ∈ T, f j) = ∑ i : Fin p, f i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p => i.val < s) f
  have hpoint : ∀ i ∈ H, ∀ j ∈ T, f j ≤ f i := by
    intro i hi j hj
    have hi' : i.val < s := (Finset.mem_filter.mp hi).2
    have hj' : ¬ j.val < s := (Finset.mem_filter.mp hj).2
    have hij : i ≤ j := Fin.le_def.mpr (by omega)
    exact pow_le_pow_left₀ (hNonneg j) (hOrder hij) 2
  have hpair : (s : ℝ) * (∑ j ∈ T, f j) ≤ (T.card : ℝ) * (∑ i ∈ H, f i) := by
    calc
      (s : ℝ) * (∑ j ∈ T, f j) = ∑ i ∈ H, ∑ j ∈ T, f j := by
        rw [Finset.sum_const, nsmul_eq_mul, hH]
      _ ≤ ∑ i ∈ H, ∑ j ∈ T, f i :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hpoint i hi))
      _ = (T.card : ℝ) * (∑ i ∈ H, f i) := by
        rw [Finset.mul_sum]
        simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← hpartition, ← hcardsR, mul_add, add_mul]
  linarith
  /- @proof-region region.target-node.session.8ef108d1f980a5f5 end -/

end Statlib.Imported

