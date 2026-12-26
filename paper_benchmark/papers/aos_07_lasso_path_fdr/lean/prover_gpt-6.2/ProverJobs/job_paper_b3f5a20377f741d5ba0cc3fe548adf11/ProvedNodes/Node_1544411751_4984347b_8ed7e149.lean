import Lean
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Vocabulary
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Base

namespace PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Statlib.Imported
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section

set_option autoImplicit false in
theorem entropy_decay_bound_4984347b : ∀ (n p s : ℕ → ℕ) (hpPos : ∀ m : ℕ, 0 < p m)
    (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 (1 : ℝ)))
    (hSubsetRatio : Tendsto (fun m : ℕ => (s m : ℝ) / (p m : ℝ)) atTop
      (𝓝 (1 / 100 : ℝ))),
    Tendsto (fun m : ℕ => (Nat.choose (p m) (s m) : ℝ) *
      Real.exp (-(n m : ℝ) * (399 / 1000 : ℝ) ^ (2 : ℕ) / 2))
      atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.16a1077052aaa0ac begin -/
  intro n p s hpPos hp hRatio hSubsetRatio
  have hthree := Real.sum_le_exp_of_nonneg (x := 3) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hthree
  have hhundred : (100 : ℝ) ≤ Real.exp 6 := by
    rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.exp_add]
    calc
      (100 : ℝ) = 10 * 10 := by norm_num
      _ ≤ Real.exp 3 * Real.exp 3 := by gcongr <;> linarith
  have hone : (101 / 100 : ℝ) ≤ Real.exp (1 / 100) := by
    have hl := Real.log_le_sub_one_of_pos (x := 101 / 100) (by norm_num)
    rw [← Real.exp_log (show 0 < (101 / 100 : ℝ) by norm_num)]
    apply Real.exp_le_exp.mpr
    linarith
  have hchoose (a b : ℕ) (hab : b ≤ a) :
      (Nat.choose a b : ℝ) ≤ Real.exp ((a : ℝ) / 100 + 6 * (b : ℝ)) := by
    have ht : (1 / 100 : ℝ) ^ b * 1 ^ (a - b) * (Nat.choose a b : ℝ) ≤
        ((1 / 100 : ℝ) + 1) ^ a := by
      rw [add_pow]
      exact Finset.single_le_sum
        (f := fun i => (1 / 100 : ℝ) ^ i * 1 ^ (a - i) * (Nat.choose a i : ℝ))
        (s := Finset.range (a + 1)) (a := b) (fun i _ => by positivity)
        (by simpa using hab)
    have ht' : (1 / 100 : ℝ) ^ b * (Nat.choose a b : ℝ) ≤ (101 / 100 : ℝ) ^ a := by
      simpa only [one_pow, mul_one, show (1 / 100 : ℝ) + 1 = 101 / 100 by norm_num] using ht
    have hclear :
        (100 : ℝ) ^ b * ((1 / 100 : ℝ) ^ b * (Nat.choose a b : ℝ)) =
          (Nat.choose a b : ℝ) := by
      rw [← mul_assoc, ← mul_pow, show (100 : ℝ) * (1 / 100) = 1 by norm_num]
      simp
    calc
      (Nat.choose a b : ℝ) ≤ (100 : ℝ) ^ b * (101 / 100 : ℝ) ^ a := by
        rw [← hclear]
        exact mul_le_mul_of_nonneg_left ht' (by positivity)
      _ ≤ Real.exp 6 ^ b * Real.exp (1 / 100) ^ a := by gcongr
      _ = Real.exp ((a : ℝ) / 100 + 6 * (b : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
  have hs : ∀ᶠ m : ℕ in atTop, (s m : ℝ) / (p m : ℝ) < 11 / 1000 :=
    hSubsetRatio.eventually_lt_const (by norm_num)
  have hn : ∀ᶠ m : ℕ in atTop, (99 / 100 : ℝ) < (n m : ℝ) / (p m : ℝ) :=
    (tendsto_const_nhds (x := (99 / 100 : ℝ))).eventually_lt hRatio (by norm_num)
  have hpR : Tendsto (fun m => (p m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hp
  have hneg : Tendsto (fun m => -((1 / 500 : ℝ) * (p m : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hpR.const_mul_atTop (r := (1 / 500 : ℝ)) (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    (Real.tendsto_exp_atBot.comp hneg)
  · exact Filter.Eventually.of_forall (fun m => by positivity)
  · filter_upwards [hs, hn] with m hsm hnm
    have hpm : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    have hsp := (div_lt_iff₀ hpm).mp hsm
    have hnp := (lt_div_iff₀ hpm).mp hnm
    have hle : s m ≤ p m := by
      have : (s m : ℝ) ≤ (p m : ℝ) := by linarith
      exact_mod_cast this
    calc
      (Nat.choose (p m) (s m) : ℝ) * Real.exp (-(n m : ℝ) * (399 / 1000 : ℝ) ^ 2 / 2) ≤
          Real.exp ((p m : ℝ) / 100 + 6 * (s m : ℝ)) *
            Real.exp (-(n m : ℝ) * (399 / 1000 : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (hchoose _ _ hle) (by positivity)
      _ ≤ Real.exp (-((1 / 500 : ℝ) * (p m : ℝ))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
  /- @proof-region region.target-node.session.16a1077052aaa0ac end -/

end

end Statlib.Imported

