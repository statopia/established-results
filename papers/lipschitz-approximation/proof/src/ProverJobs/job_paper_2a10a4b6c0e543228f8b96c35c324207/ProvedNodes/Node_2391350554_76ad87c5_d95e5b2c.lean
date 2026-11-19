import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroUnivariate then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroUnivariate))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroUnivariate
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_2391350554_76ad87c5 : (∀ (j k : ℕ) (x : ℝ) (h : 0 < taujk j k x),
(k:ℝ)*hj j < x ∧ x < ((k:ℝ)+1)*hj j) ∧
(∀ (j k l : ℕ) (x : ℝ) (hkl : k ≠ l),
¬ (0 < taujk j k x ∧ 0 < taujk j l x)) ∧
(∀ (j k l : ℕ) (a : ℕ → ℝ) (x : ℝ) (hkl : k ≠ l),
max (qplus j k (a k) x) 0 * max (qplus j l (a l) x) 0 = 0) ∧
(∀ (j : ℕ) (a : ℕ → ℝ) (x : ℝ) (n : ℕ),
dyadicPositiveScan j a x n = ∑ k ∈ Finset.range n, max (qplus j k (a k) x) 0) ∧
(∀ (j : ℕ) (a : ℕ→ℝ) (x : ℝ) (n : ℕ),
dyadicPositiveScan j a x n-dyadicPositiveScan j (fun k=> -(a k)) x n =
      ∑ k∈Finset.range n, a k * max (taujk j k x) 0) := by
  /- @proof-region region.target-node.session.26c62fb16fa4463b begin -/
    let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
        {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
      fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
    have dyadic_tent_positive_interval : ∀ (j k : ℕ) (x : ℝ) (h : 0 < taujk j k x),
  (k:ℝ)*hj j < x ∧ x < ((k:ℝ)+1)*hj j := by
      intro j k x h
      have hh : 0 < hj j := by unfold hj Kj; positivity
      have h' : |x-((k:ℝ)+1/2)*hj j| < hj j/2 := by
        unfold taujk mjk at h
        linarith
      obtain ⟨hlo,hhi⟩ := abs_lt.mp h'
      constructor <;> nlinarith
    have dyadic_tents_disjoint : ∀ (j k l : ℕ) (x : ℝ) (hkl : k ≠ l),
  ¬ (0 < taujk j k x ∧ 0 < taujk j l x) := by
      intro j k l x hkl
      rintro ⟨hk,hl⟩
      obtain ⟨hk0,hk1⟩ := dyadic_tent_positive_interval j k x hk
      obtain ⟨hl0,hl1⟩ := dyadic_tent_positive_interval j l x hl
      have hh : 0 ≤ hj j := by unfold hj Kj; positivity
      rcases lt_or_gt_of_ne hkl with h | h
      · have hn : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast h
        nlinarith
      · have hn : (l:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
        nlinarith
    have positive_qplus_tent : ∀ (j k : ℕ) (a x : ℝ) (h : 0 < qplus j k a x),
  0 < taujk j k x := by
      intro j k a x h
      have hc : 0 ≤ coeffPlus a := le_max_right _ _
      unfold qplus at h
      by_contra hn
      have : taujk j k x ≤ 0 := le_of_not_gt hn
      nlinarith
    have dyadic_qplus_disjoint : ∀ (j k l : ℕ) (a : ℕ → ℝ) (x : ℝ) (hkl : k ≠ l),
  max (qplus j k (a k) x) 0 * max (qplus j l (a l) x) 0 = 0 := by
      intro j k l a x hkl
      by_cases hk : qplus j k (a k) x ≤ 0
      · rw [max_eq_right hk,zero_mul]
      by_cases hl : qplus j l (a l) x ≤ 0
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
    have dyadic_positive_scan_sum : ∀ (j : ℕ) (a : ℕ → ℝ) (x : ℝ) (n : ℕ),
  dyadicPositiveScan j a x n = ∑ k ∈ Finset.range n, max (qplus j k (a k) x) 0 := by
      intro j a x n
      induction n with
      | zero => simp [dyadicPositiveScan]
      | succ n ih =>
        rw [dyadicPositiveScan,ih,Finset.sum_range_succ]
        apply max_disjoint_add
        · exact Finset.sum_nonneg (fun _ _ => le_max_right _ _)
        · rw [Finset.sum_mul]
          apply Finset.sum_eq_zero
          intro k hk
          exact dyadic_qplus_disjoint j k n a x (by have := Finset.mem_range.mp hk; omega)
    have max_nonneg_mul : ∀ (c t : ℝ) (hc : 0≤c),
  max (c*t) 0 = c*max t 0 := by
      intro c t hc
      by_cases ht : 0≤t
      · rw [max_eq_left ht,max_eq_left (mul_nonneg hc ht)]
      · rw [max_eq_right (le_of_not_ge ht),mul_zero,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge ht))]
    have dyadic_scan_difference : ∀ (j : ℕ) (a : ℕ→ℝ) (x : ℝ) (n : ℕ),
  dyadicPositiveScan j a x n-dyadicPositiveScan j (fun k=> -(a k)) x n =
        ∑ k∈Finset.range n, a k * max (taujk j k x) 0 := by
      intro j a x n
      rw [dyadic_positive_scan_sum,dyadic_positive_scan_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      unfold qplus coeffPlus relu
      rw [max_nonneg_mul _ _ (le_max_right _ _),max_nonneg_mul _ _ (le_max_right _ _)]
      have hd : max (a k) 0-max (-(a k)) 0=a k := by
        rcases le_total 0 (a k) with h | h
        · rw [max_eq_left h,max_eq_right (by linarith : -(a k)≤0)]; ring
        · rw [max_eq_right h,max_eq_left (by linarith : 0≤ -(a k))]; ring
      rw [←sub_mul,hd]
    exact ⟨dyadic_tent_positive_interval,dyadic_tents_disjoint,dyadic_qplus_disjoint,dyadic_positive_scan_sum,dyadic_scan_difference⟩
  /- @proof-region region.target-node.session.26c62fb16fa4463b end -/

end

end Statlib.Imported

