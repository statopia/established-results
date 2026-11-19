import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ProvedNodes.Node_992605754_84d99a29_1047b3dd

namespace PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df
open scoped BigOperators
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported.FNN

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1518798507_f2618890 : ∀ (d : ℕ) (hd : 2 ≤ d) (alpha beta : Fin (d - 1) → ℝ) (hab : ∀ k, alpha k < beta k)
    (B : ℝ) (hB : 0 ≤ B) (hR : Rstar d B alpha beta = 0),
    B = 0 ∧ (∀ k : Fin (d - 1), Rk d B alpha beta k = 0) ∧
      ∃ N : FNN 2,
        (∀ n : ℕ, N.p n = d) ∧
          (∀ l : Fin 3, HEq (N.W l) (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
            (∀ l : Fin 3, N.b l = fun _ => (0 : ℝ)) ∧
              N.width = d ∧ N.width ≤ 2 * d + 1 ∧ N.rho ≤ 1 ∧
                N.Realizes d d reluVec := by
  /- @proof-region region.target-node.session.f1adb30dfa498931 begin -/
  intro d hd alpha beta hab B hB hR
  have hrad : ∑ k : Fin (d - 1), Rk d B alpha beta k ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ k : Fin (d - 1), Rk d B alpha beta k ^ 2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hR' : Real.sqrt (∑ k : Fin (d - 1), Rk d B alpha beta k ^ 2) = 0 := hR
    exact (Real.sqrt_eq_zero hnn).mp hR'
  have hRk : ∀ k : Fin (d - 1), Rk d B alpha beta k = 0 := by
    intro k
    have hterm : Rk d B alpha beta k ^ 2 = 0 := by
      have hle : Rk d B alpha beta k ^ 2 ≤ ∑ i : Fin (d - 1), Rk d B alpha beta i ^ 2 :=
        Finset.single_le_sum (f := fun i => Rk d B alpha beta i ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ k)
      rw [hrad] at hle
      exact le_antisymm hle (sq_nonneg _)
    have h2 : Rk d B alpha beta k * Rk d B alpha beta k = 0 := by
      simpa [pow_two] using hterm
    exact mul_self_eq_zero.mp h2
  have hB0 : B = 0 := by
    have hk : (0 : ℕ) < d - 1 := by omega
    have hzero : Rk d B alpha beta ⟨0, hk⟩ = 0 := hRk ⟨0, hk⟩
    have hden : beta ⟨0, hk⟩ - alpha ⟨0, hk⟩ ≠ 0 := by
      have hh := hab ⟨0, hk⟩
      linarith
    rw [Rk, div_eq_zero_iff] at hzero
    rcases hzero with h | h
    · exact h
    · exact absurd h hden
  refine ⟨hB0, hRk, ?_⟩
  let N : FNN 2 :=
    { p := fun _ => d, W := fun _ => (1 : Matrix (Fin d) (Fin d) ℝ), b := fun _ => fun _ => 0 }
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; rfl
  · intro l; rfl
  · intro l; rfl
  · show (Finset.range 4).sup (fun _ => d) = d
    exact Finset.sup_const (s := Finset.range 4) ⟨0, by simp⟩ d
  · have hw : N.width = d := by
      show (Finset.range 4).sup (fun _ => d) = d
      exact Finset.sup_const (s := Finset.range 4) ⟨0, by simp⟩ d
    omega
  · exact statopia_math_node_992605754_84d99a29 d hd
  · refine ⟨rfl, rfl, ?_⟩
    intro x
    have hreluidem : reluVec (reluVec x) = reluVec x := by
      funext i
      show max (max (x i) 0) 0 = max (x i) 0
      exact max_eq_left (le_max_right (x i) 0)
    have hstep0 : ∀ (v : Fin d → ℝ), N.step 0 (by norm_num) v = reluVec v := by
      intro v
      simp [step, N, Matrix.one_mulVec]
    have hstep1 : ∀ (v : Fin d → ℝ), N.step 1 (by norm_num) v = reluVec v := by
      intro v
      simp [step, N, Matrix.one_mulVec]
    have hstep2 : ∀ (v : Fin d → ℝ), N.step 2 (by norm_num) v = v := by
      intro v
      simp [step, N, Matrix.one_mulVec]
    have e1 : N.traj x 1 (by norm_num) = reluVec x := by
      rw [show N.traj x 1 (by norm_num)
            = N.step 0 (by norm_num) (N.traj x 0 (by norm_num)) from rfl]
      rw [show N.traj x 0 (by norm_num) = x from rfl]
      exact hstep0 x
    have e2 : N.traj x 2 (by norm_num) = reluVec x := by
      rw [show N.traj x 2 (by norm_num)
            = N.step 1 (by norm_num) (N.traj x 1 (by norm_num)) from rfl]
      rw [e1, hstep1]
      exact hreluidem
    have e3 : N.traj x (2 + 1) (by norm_num) = reluVec x := by
      rw [show N.traj x (2 + 1) (by norm_num)
            = N.step 2 (by norm_num) (N.traj x 2 (by norm_num)) from rfl]
      rw [e2]
      exact hstep2 (reluVec x)
    have hreal : N.realize x = reluVec x := by
      unfold realize
      exact e3
    exact hreal.symm
  /- @proof-region region.target-node.session.f1adb30dfa498931 end -/

end

end Statlib.Imported

