import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem inter_one_dyadic_positive_scan_sum : ∀ (j : ℕ) (a : ℕ → ℝ) (x : ℝ) (n : ℕ),
    Statlib.Imported.OneDimIntermediateManual.dyadicPositiveScan j a x n = ∑ k ∈ Finset.range n, max (Statlib.Imported.OneDimIntermediateManual.qplus j k (a k) x) 0 := by
  /- @proof-region region.native.InterOne.ScanSum begin -/
  classical
  have dyadic_tent_positive_interval : ∀ (j k : ℕ) (x : ℝ) (h : 0 < Statlib.Imported.OneDimIntermediateManual.taujk j k x),
    (k:ℝ)*Statlib.Imported.OneDimIntermediateManual.hj j < x ∧ x < ((k:ℝ)+1)*Statlib.Imported.OneDimIntermediateManual.hj j := by
    intro j k x h
    have hh : 0 < Statlib.Imported.OneDimIntermediateManual.hj j := by unfold Statlib.Imported.OneDimIntermediateManual.hj Statlib.Imported.OneDimIntermediateManual.Kj; positivity
    have h' : |x-((k:ℝ)+1/2)*Statlib.Imported.OneDimIntermediateManual.hj j| < Statlib.Imported.OneDimIntermediateManual.hj j/2 := by
      unfold Statlib.Imported.OneDimIntermediateManual.taujk Statlib.Imported.OneDimIntermediateManual.mjk at h
      linarith
    obtain ⟨hlo,hhi⟩ := abs_lt.mp h'
    constructor <;> nlinarith
  have dyadic_tents_disjoint : ∀ (j k l : ℕ) (x : ℝ) (hkl : k ≠ l),
    ¬ (0 < Statlib.Imported.OneDimIntermediateManual.taujk j k x ∧ 0 < Statlib.Imported.OneDimIntermediateManual.taujk j l x) := by
    intro j k l x hkl
    rintro ⟨hk,hl⟩
    obtain ⟨hk0,hk1⟩ := dyadic_tent_positive_interval j k x hk
    obtain ⟨hl0,hl1⟩ := dyadic_tent_positive_interval j l x hl
    have hh : 0 ≤ Statlib.Imported.OneDimIntermediateManual.hj j := by unfold Statlib.Imported.OneDimIntermediateManual.hj Statlib.Imported.OneDimIntermediateManual.Kj; positivity
    rcases lt_or_gt_of_ne hkl with h | h
    · have hn : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast h
      nlinarith
    · have hn : (l:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
      nlinarith
  have positive_qplus_tent : ∀ (j k : ℕ) (a x : ℝ) (h : 0 < Statlib.Imported.OneDimIntermediateManual.qplus j k a x),
    0 < Statlib.Imported.OneDimIntermediateManual.taujk j k x := by
    intro j k a x h
    have hc : 0 ≤ Statlib.Imported.OneDimIntermediateManual.coeffPlus a := le_max_right _ _
    unfold Statlib.Imported.OneDimIntermediateManual.qplus at h
    by_contra hn
    have : Statlib.Imported.OneDimIntermediateManual.taujk j k x ≤ 0 := le_of_not_gt hn
    nlinarith
  have dyadic_qplus_disjoint : ∀ (j k l : ℕ) (a : ℕ → ℝ) (x : ℝ) (hkl : k ≠ l),
    max (Statlib.Imported.OneDimIntermediateManual.qplus j k (a k) x) 0 * max (Statlib.Imported.OneDimIntermediateManual.qplus j l (a l) x) 0 = 0 := by
    intro j k l a x hkl
    by_cases hk : Statlib.Imported.OneDimIntermediateManual.qplus j k (a k) x ≤ 0
    · rw [max_eq_right hk,zero_mul]
    by_cases hl : Statlib.Imported.OneDimIntermediateManual.qplus j l (a l) x ≤ 0
    · rw [max_eq_right hl,mul_zero]
    exact False.elim (dyadic_tents_disjoint j k l x hkl
      ⟨positive_qplus_tent j k (a k) x (lt_of_not_ge hk),
        positive_qplus_tent j l (a l) x (lt_of_not_ge hl)⟩)
  have max_disjoint_add : ∀ (P q : ℝ) (hP : 0≤P) (h : P*max q 0=0),
    max P q = P+max q 0 := by
    intro P q hP h
    by_cases hq : q ≤ 0
    · simp only [max_eq_right hq,add_zero]
      exact max_eq_left (hq.trans hP)
    have hqpos : 0 < q := lt_of_not_ge hq
    rw [max_eq_left hqpos.le] at h ⊢
    have hP0 : P=0 := (mul_eq_zero.mp h).resolve_right (ne_of_gt hqpos)
    rw [hP0,zero_add,max_eq_right hqpos.le]
  intro j a x n
  induction n with
  | zero => simp [Statlib.Imported.OneDimIntermediateManual.dyadicPositiveScan]
  | succ n ih =>
    rw [Statlib.Imported.OneDimIntermediateManual.dyadicPositiveScan,ih,Finset.sum_range_succ]
    apply max_disjoint_add
    · exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    · rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro k hk
      exact dyadic_qplus_disjoint j k n a x (by have := Finset.mem_range.mp hk; omega)
  /- @proof-region region.native.InterOne.ScanSum end -/
end
end Statlib.Imported

