import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_4040263833_74763853 : ∀ (m b M : ℕ)
    (hb : b = Nat.ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1)))),
    6 * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (-(2 * ((M + b : ℕ) : ℤ))) ≤
      (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
  /- @proof-region region.target-node.session.6880866f5bc95746 begin -/
  intro m b M hb
  have h2pos : (0:ℝ) < 2 := by norm_num
  have h21pos : (0:ℝ) < 2.1 := by norm_num
  have hone2 : ∀ n : ℕ, (1:ℝ) ≤ (2:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      nlinarith [pow_pos h2pos k]
  have hone21 : ∀ n : ℕ, (1:ℝ) ≤ (2.1:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      nlinarith [pow_pos h21pos k]
  have hbasele : ∀ n : ℕ, (2:ℝ)^n ≤ (2.1:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih (by norm_num) (by norm_num) (le_of_lt (pow_pos h21pos k))
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hz : (6:ℝ) * ((2:ℝ)^0 - 1) = 0 := by norm_num
    rw [hz, zero_mul]
    positivity
  · have hpow21 : (2.1:ℝ)^m = (2.1:ℝ)^(m-1) * 2.1 := by
      nth_rewrite 1 [← Nat.sub_add_cancel (show 1 ≤ m from hm)]
      rw [pow_succ]
    have hlt21 : (1:ℝ) < (2.1:ℝ)^m := by
      have h1 : (1:ℝ) ≤ (2.1:ℝ)^(m-1) := hone21 (m-1)
      have h2 : (0:ℝ) < (2.1:ℝ)^(m-1) := pow_pos h21pos (m-1)
      rw [hpow21]
      nlinarith
    have hXpos : (0:ℝ) < 90 * ((2.1:ℝ)^m - 1) := by nlinarith
    have hAX : 6 * ((2:ℝ)^m - 1) ≤ 90 * ((2.1:ℝ)^m - 1) := by
      have h1 : (1:ℝ) ≤ (2:ℝ)^m := hone2 m
      have h2 : (2:ℝ)^m ≤ (2.1:ℝ)^m := hbasele m
      nlinarith
    have hlog_le : Real.logb 2 (90 * ((2.1:ℝ)^m - 1)) ≤ (b:ℝ) := by
      rw [hb]
      exact Nat.le_ceil _
    have hX_le : 90 * ((2.1:ℝ)^m - 1) ≤ (2:ℝ)^b := by
      have hr : 90 * ((2.1:ℝ)^m - 1) ≤ (2:ℝ)^(((b:ℕ)):ℝ) :=
        (Real.logb_le_iff_le_rpow (b := 2) (x := 90 * ((2.1:ℝ)^m - 1))
          (y := (((b:ℕ)):ℝ)) (by norm_num) hXpos).1 hlog_le
      rw [Real.rpow_natCast] at hr
      exact hr
    have hA_le : 6 * ((2:ℝ)^m - 1) ≤ (2:ℝ)^b := le_trans hAX hX_le
    have hA2 : 6 * ((2:ℝ)^m - 1) ≤ ((2:ℝ)^b)^2 := by
      have h1 : (0:ℝ) ≤ (2:ℝ)^b := by positivity
      have h2 : (1:ℝ) ≤ (2:ℝ)^b := hone2 b
      nlinarith
    have hQeq : (2:ℝ)^(2*b) = ((2:ℝ)^b)^2 := by
      rw [Nat.mul_comm 2 b, pow_mul]
    have hAb : 6 * ((2:ℝ)^m - 1) ≤ (2:ℝ)^(2*b) := by
      rw [hQeq]
      exact hA2
    have hS : (2:ℝ)^(-(2*((M+b:ℕ):ℤ))) = ((2:ℝ)^(2*(M+b)))⁻¹ := by
      have e : (2*((M+b:ℕ):ℤ)) = ((2*(M+b):ℕ):ℤ) := by push_cast; ring
      rw [zpow_neg, e, zpow_natCast]
    have hP : (2:ℝ)^(-(2*(M:ℤ))) = ((2:ℝ)^(2*M))⁻¹ := by
      have e : (2*(M:ℤ)) = ((2*M:ℕ):ℤ) := by push_cast; ring
      rw [zpow_neg, e, zpow_natCast]
    have hSQ : (2:ℝ)^(2*(M+b)) = (2:ℝ)^(2*M) * (2:ℝ)^(2*b) := by
      rw [Nat.mul_add, pow_add]
    rw [hS, hP, hSQ]
    have hPpos : (0:ℝ) < (2:ℝ)^(2*M) := by positivity
    have hQpos : (0:ℝ) < (2:ℝ)^(2*b) := by positivity
    have hPne : (2:ℝ)^(2*M) ≠ 0 := ne_of_gt hPpos
    have hQne : (2:ℝ)^(2*b) ≠ 0 := ne_of_gt hQpos
    have hPQne : (2:ℝ)^(2*M) * (2:ℝ)^(2*b) ≠ 0 := mul_ne_zero hPne hQne
    have htail : (2:ℝ)^(2*b) * ((2:ℝ)^(2*M) * (2:ℝ)^(2*b))⁻¹ = ((2:ℝ)^(2*M))⁻¹ := by
      field_simp
    calc 6 * ((2:ℝ)^m - 1) * ((2:ℝ)^(2*M) * (2:ℝ)^(2*b))⁻¹
        ≤ (2:ℝ)^(2*b) * ((2:ℝ)^(2*M) * (2:ℝ)^(2*b))⁻¹ :=
          mul_le_mul_of_nonneg_right hAb (by positivity)
      _ = ((2:ℝ)^(2*M))⁻¹ := htail

  /- @proof-region region.target-node.session.6880866f5bc95746 end -/

end Statlib.Imported

