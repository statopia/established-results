import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_2540924760_ceaf7025_848f2bca
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_2982512821_a5a355ea_89063ed7
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_3757498669_ee862f70_0c4f9d9f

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
theorem statopia_math_node_3715410128_4891d404 : ∀ (i : ℕ) (x : ℝ) (hi : 1 ≤ i)
    (hx : x ∈ Set.Icc (0 : ℝ) 1),
    (let z : ℕ → ℝ := fun n =>
        (2 : ℝ) ^ (-(n : ℤ)) *
          (if Even (Nat.floor (x * (2 : ℝ) ^ n)) then
            x * (2 : ℝ) ^ n - (Nat.floor (x * (2 : ℝ) ^ n) : ℝ)
          else
            1 - (x * (2 : ℝ) ^ n - (Nat.floor (x * (2 : ℝ) ^ n) : ℝ)));
      0 ≤ z i ∧
        z i ≤ (2 : ℝ) ^ (-(i : ℤ)) ∧
          z (i + 1) = (2 : ℝ) ^ (-((i : ℤ) + 1)) - |z i - (2 : ℝ) ^ (-((i : ℤ) + 1))| ∧
            dyadicInterp (i - 1) x - dyadicInterp i x = (2 : ℝ) ^ (-(i : ℤ)) * z i ∧
              ∀ s : ℕ, dyadicInterp s x = x - ∑ j ∈ Finset.Icc 1 s, (2 : ℝ) ^ (-(j : ℤ)) * z j) := by
  /- @proof-region region.target-node.session.6fead8ee94fa234a begin -/
  intro i x hi hx
  let z : ℕ → ℝ := fun n =>
    (2:ℝ)^(-(n:ℤ)) * (if Even (Nat.floor (x*(2:ℝ)^n)) then
      x*(2:ℝ)^n - (Nat.floor (x*(2:ℝ)^n):ℝ) else
      1 - (x*(2:ℝ)^n - (Nat.floor (x*(2:ℝ)^n):ℝ)))
  change 0 ≤ z i ∧ z i ≤ (2:ℝ)^(-(i:ℤ)) ∧
    z (i+1) = (2:ℝ)^(-((i:ℤ)+1)) - |z i - (2:ℝ)^(-((i:ℤ)+1))| ∧
    dyadicInterp (i - 1) x - dyadicInterp i x = (2:ℝ)^(-(i:ℤ)) * z i ∧
    ∀ s : ℕ, dyadicInterp s x = x - ∑ j ∈ Finset.Icc 1 s, (2:ℝ)^(-(j:ℤ)) * z j
  have hzdef : ∀ n : ℕ, z n = (2:ℝ)^(-(n:ℤ)) * (if Even (Nat.floor (x*(2:ℝ)^n)) then x*(2:ℝ)^n - (Nat.floor (x*(2:ℝ)^n):ℝ) else 1 - (x*(2:ℝ)^n - (Nat.floor (x*(2:ℝ)^n):ℝ))) := fun n => rfl
  have hth : ∀ n : ℕ, 0 ≤ x*(2:ℝ)^n - (Nat.floor (x*(2:ℝ)^n):ℝ) ∧ x*(2:ℝ)^n - (Nat.floor (x*(2:ℝ)^n):ℝ) < 1 := by
    intro n
    have hnn : 0 ≤ x*(2:ℝ)^n := mul_nonneg hx.1 (by positivity)
    have hle : (Nat.floor (x*(2:ℝ)^n):ℝ) ≤ x*(2:ℝ)^n := Nat.floor_le hnn
    have hlt : x*(2:ℝ)^n < (Nat.floor (x*(2:ℝ)^n):ℝ) + 1 := Nat.lt_floor_add_one _
    constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hzdef i]
    have hc0 : (0:ℝ) ≤ (2:ℝ)^(-(i:ℤ)) := by positivity
    apply mul_nonneg hc0
    have ht := hth i
    by_cases he : Even (Nat.floor (x*(2:ℝ)^i))
    · simp only [he, if_true]; linarith [ht.1]
    · simp only [he, if_false]; linarith [ht.1]
  · rw [hzdef i]
    have hc0 : (0:ℝ) ≤ (2:ℝ)^(-(i:ℤ)) := by positivity
    have ht := hth i
    have key : (if Even (Nat.floor (x*(2:ℝ)^i)) then x*(2:ℝ)^i - (Nat.floor (x*(2:ℝ)^i):ℝ) else 1 - (x*(2:ℝ)^i - (Nat.floor (x*(2:ℝ)^i):ℝ))) ≤ 1 := by
      by_cases he : Even (Nat.floor (x*(2:ℝ)^i))
      · simp only [he, if_true]; linarith [ht.2]
      · simp only [he, if_false]; linarith [ht.1]
    calc (2:ℝ)^(-(i:ℤ)) * (if Even (Nat.floor (x*(2:ℝ)^i)) then x*(2:ℝ)^i - (Nat.floor (x*(2:ℝ)^i):ℝ) else 1 - (x*(2:ℝ)^i - (Nat.floor (x*(2:ℝ)^i):ℝ)))
        ≤ (2:ℝ)^(-(i:ℤ)) * 1 := mul_le_mul_of_nonneg_left key hc0
      _ = (2:ℝ)^(-(i:ℤ)) := mul_one _
  · exact statopia_math_node_3757498669_ee862f70 i x hi hx
  · rw [hzdef i]
    exact statopia_math_node_2540924760_ceaf7025 i x hi hx
  · intro s
    have hgen : ∀ j : ℕ, 1 ≤ j → dyadicInterp (j-1) x - dyadicInterp j x = (2:ℝ)^(-(j:ℤ)) * z j := by
      intro j hj
      rw [hzdef j]
      exact statopia_math_node_2540924760_ceaf7025 j x hj hx
    induction s with
    | zero => simp [dyadicInterp]
    | succ s ih =>
        have hstep := hgen (s+1) (Nat.succ_le_succ (Nat.zero_le s))
        have h1 : (s+1) - 1 = s := by omega
        rw [h1] at hstep
        have hd : dyadicInterp (s+1) x = dyadicInterp s x - (2:ℝ)^(-(((s+1:ℕ):ℤ))) * z (s+1) := by linarith [hstep]
        have hsum : (∑ j ∈ Finset.Icc 1 (s+1), (2:ℝ)^(-(j:ℤ)) * z j) = (∑ j ∈ Finset.Icc 1 s, (2:ℝ)^(-(j:ℤ)) * z j) + (2:ℝ)^(-(((s+1:ℕ):ℤ))) * z (s+1) := by
          rw [Finset.sum_Icc_succ_top (show 1 ≤ s + 1 by omega) (fun j => (2:ℝ)^(-(j:ℤ)) * z j)]
        rw [hd, ih, hsum]
        ring
  /- @proof-region region.target-node.session.6fead8ee94fa234a end -/

end Statlib.Imported
end

