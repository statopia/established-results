import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2712064903_b888e35e : ∀ (D : ℕ) (hD : 1 ≤ D),
    G D ≤ Real.sqrt 2 * Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ)) +
        (2 : ℝ) ^ (-(2 * D + 1 : ℤ))) ∧
      Real.sqrt 2 * Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ)) +
        (2 : ℝ) ^ (-(2 * D + 1 : ℤ))) < Real.sqrt (2 * Real.exp 1) ∧
      G D < Real.sqrt (2 * Real.exp 1) := by
  /- @proof-region region.target-node.session.594c6628b47bf27c begin -/
  intro D hD
  have H1 : ∀ t : ℝ, 0 ≤ t → Real.sqrt (1 + t ^ 2) + t ≤ Real.exp t := by
    intro t ht
    have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [sq_nonneg (t ^ 2 / 2)]⟩
    have hsum := Real.sum_le_exp_of_nonneg ht 3
    have hval : (∑ i ∈ Finset.range 3, t ^ i / (↑i.factorial : ℝ)) = 1 + t + t ^ 2 / 2 := by
      norm_num [Finset.sum_range_succ]
    rw [hval] at hsum
    nlinarith [hsqrt, hsum]
  have H2 : ∀ t : ℝ, 0 ≤ t → Real.sqrt (1 + t) ≤ Real.exp (t / 2) := by
    intro t ht
    have hsqrt : Real.sqrt (1 + t) ≤ 1 + t / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [sq_nonneg (t / 2)]⟩
    have hexp : 1 + t / 2 ≤ Real.exp (t / 2) := by
      have := Real.add_one_le_exp (t / 2); linarith
    linarith
  have hp : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
    intro k
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    rw [show (2 : ℝ) ⁻¹ = 1 / 2 by norm_num]
  have hfac : ∀ i : ℕ,
      (Real.sqrt (4 + (2 : ℝ) ^ (-(2 * i : ℤ))) + (2 : ℝ) ^ (-(i : ℤ))) / 2 ≤
        Real.exp ((2 : ℝ) ^ (-(i : ℤ)) / 2) := by
    intro i
    have hsq : (2 : ℝ) ^ (-(2 * i : ℤ)) = ((2 : ℝ) ^ (-(i : ℤ))) ^ 2 := by
      have e : -(2 * (↑i : ℤ)) = -↑(2 * i) := by push_cast; ring
      rw [e, hp (2 * i), hp i, mul_comm 2 i, pow_mul]
    have ha_pos : 0 < (2 : ℝ) ^ (-(i : ℤ)) := zpow_pos (by norm_num) _
    rw [hsq]
    have hsq2 : Real.sqrt (4 + ((2 : ℝ) ^ (-(i : ℤ))) ^ 2) =
        2 * Real.sqrt (1 + ((2 : ℝ) ^ (-(i : ℤ)) / 2) ^ 2) := by
      have hfac2 : (4 : ℝ) + ((2 : ℝ) ^ (-(i : ℤ))) ^ 2 = 4 * (1 + ((2 : ℝ) ^ (-(i : ℤ)) / 2) ^ 2) := by ring
      rw [hfac2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (1 + ((2 : ℝ) ^ (-(i : ℤ)) / 2) ^ 2),
        show Real.sqrt (4 : ℝ) = 2 by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    rw [hsq2]
    have hcomb : (2 * Real.sqrt (1 + ((2 : ℝ) ^ (-(i : ℤ)) / 2) ^ 2) + (2 : ℝ) ^ (-(i : ℤ))) / 2 =
        Real.sqrt (1 + ((2 : ℝ) ^ (-(i : ℤ)) / 2) ^ 2) + (2 : ℝ) ^ (-(i : ℤ)) / 2 := by ring
    rw [hcomb]
    exact H1 ((2 : ℝ) ^ (-(i : ℤ)) / 2) (by linarith [ha_pos])
  have hneg : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    intro k
    rw [zpow_neg, zpow_natCast]
  have hstep : ∀ k : ℕ, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by
    intro k
    rw [hp (k + 1), pow_succ, ← hp k]
    ring
  have hP : ∀ n : ℕ, (∏ i ∈ Finset.Icc 1 n,
        (Real.sqrt (4 + (2 : ℝ) ^ (-(2 * i : ℤ))) + (2 : ℝ) ^ (-(i : ℤ))) / 2) ≤
      Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(n : ℤ)) / 2) := by
    intro n
    induction n with
    | zero =>
      rw [hp 0]
      simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (a := 1) (b := n) (by omega)]
      refine le_trans (mul_le_mul ih (hfac (n + 1)) (by positivity) (by positivity)) ?_
      rw [← Real.exp_add]
      rw [hstep n]
      apply le_of_eq
      congr 1
      ring
  have hprod : (∏ i ∈ Finset.Icc 1 (D - 1),
        (Real.sqrt (4 + (2 : ℝ) ^ (-(2 * i : ℤ))) + (2 : ℝ) ^ (-(i : ℤ))) / 2) ≤
      Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ))) := by
    have hh := hP (D - 1)
    rw [← hstep (D - 1)] at hh
    rw [show (D - 1) + 1 = D by omega] at hh
    exact hh
  have hfacS : ∀ k : ℕ, (2 : ℝ) ^ (-(2 * (↑k : ℤ))) / 2 = (2 : ℝ) ^ (-(2 * (↑k : ℤ) + 1)) := by
    intro k
    have e1 : -(2 * (↑k : ℤ)) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
    have e2 : -(2 * (↑k : ℤ) + 1) = -((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, hp (2 * k), hp (2 * k + 1), pow_succ]
    ring
  have hS : Real.sqrt (1 + (2 : ℝ) ^ (-(2 * D : ℤ))) ≤ Real.exp ((2 : ℝ) ^ (-(2 * D + 1 : ℤ))) := by
    have ht : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * D : ℤ)) := (zpow_pos (by norm_num : (0:ℝ) < 2) _).le
    have h2 := H2 ((2 : ℝ) ^ (-(2 * D : ℤ))) ht
    rw [hfacS D] at h2
    exact h2
  have hmain : G D ≤ Real.sqrt 2 * Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ)) + (2 : ℝ) ^ (-(2 * D + 1 : ℤ))) := by
    unfold G
    calc Real.sqrt 2 *
          (∏ i ∈ Finset.Icc 1 (D - 1),
            (Real.sqrt (4 + (2 : ℝ) ^ (-(2 * i : ℤ))) + (2 : ℝ) ^ (-(i : ℤ))) / 2) *
          Real.sqrt (1 + (2 : ℝ) ^ (-(2 * D : ℤ)))
        ≤ Real.sqrt 2 * Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ))) *
            Real.exp ((2 : ℝ) ^ (-(2 * D + 1 : ℤ))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hprod (by positivity)
          · exact hS
          · positivity
          · positivity
      _ = Real.sqrt 2 * Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ)) + (2 : ℝ) ^ (-(2 * D + 1 : ℤ))) := by
          rw [mul_assoc, ← Real.exp_add]
  have hlt : (2 : ℝ) ^ (-(2 * D + 1 : ℤ)) < (2 : ℝ) ^ (-(D : ℤ)) := by
    have hb := inv_pow_lt_inv_pow_of_lt (a := (2 : ℝ)) (by norm_num : (1:ℝ) < 2) (show D < 2 * D + 1 by omega)
    rw [← hneg (2 * D + 1), ← hneg D] at hb
    rw [show (-(2 * D + 1 : ℤ)) = -((2 * D + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hb
  have hExp : (1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ)) + (2 : ℝ) ^ (-(2 * D + 1 : ℤ)) < 1 / 2 := by
    linarith [hlt]
  have hsqrt_eq : Real.sqrt (2 * Real.exp 1) = Real.sqrt 2 * Real.exp ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [pow_two, ← Real.exp_add]
    rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num]
  have hsecond : Real.sqrt 2 * Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ)) + (2 : ℝ) ^ (-(2 * D + 1 : ℤ))) < Real.sqrt (2 * Real.exp 1) := by
    rw [hsqrt_eq]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hExp) (by positivity)
  exact ⟨hmain, hsecond, lt_of_le_of_lt hmain hsecond⟩
  /- @proof-region region.target-node.session.594c6628b47bf27c end -/

end Statlib.Imported
end

