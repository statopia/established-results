import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_2982512821_a5a355ea_89063ed7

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
theorem statopia_math_node_2540924760_ceaf7025 : ∀ (j : ℕ) (x : ℝ) (hj : 1 ≤ j)
    (hx : x ∈ Set.Icc (0 : ℝ) 1),
    dyadicInterp (j - 1) x - dyadicInterp j x =
      (2 : ℝ) ^ (-(j : ℤ)) *
        ((2 : ℝ) ^ (-(j : ℤ)) *
          (if Even (Nat.floor (x * (2 : ℝ) ^ j)) then
            x * (2 : ℝ) ^ j - (Nat.floor (x * (2 : ℝ) ^ j) : ℝ)
          else 1 - (x * (2 : ℝ) ^ j - (Nat.floor (x * (2 : ℝ) ^ j) : ℝ)))) := by
  /- @proof-region region.target-node.session.fa74734b8d63be5e begin -/
  intro j x hj hx
  have hx0 : (0 : ℝ) ≤ x := hx.1
  set n : ℕ := Nat.floor (x * (2 : ℝ) ^ j) with hn_def
  set m : ℕ := Nat.floor (x * (2 : ℝ) ^ (j - 1)) with hm_def
  set c : ℝ := (2 : ℝ) ^ (-(j : ℤ)) with hc_def
  set cP : ℝ := (2 : ℝ) ^ (-(((j - 1 : ℕ) : ℤ))) with hcP_def
  set θ : ℝ := x * (2 : ℝ) ^ j - (n : ℝ) with hθ_def
  have d1 : dyadicInterp j x - x ^ 2 = (x - (n : ℝ) * c) * (((n : ℝ) + 1) * c - x) := by
    have h := (statopia_math_node_2982512821_a5a355ea j x hx).1
    simpa [← hn_def, ← hc_def] using h
  have d0 : dyadicInterp (j - 1) x - x ^ 2 =
      (x - (m : ℝ) * cP) * (((m : ℝ) + 1) * cP - x) := by
    have h := (statopia_math_node_2982512821_a5a355ea (j - 1) x hx).1
    simpa [← hm_def, ← hcP_def] using h
  have hP : c * (2 : ℝ) ^ j = 1 := by
    rw [hc_def, zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0))
  have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hcP2 : cP = 2 * c := by
    have hPj1 : cP * (2 : ℝ) ^ (j - 1) = 1 := by
      rw [hcP_def, zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero (j - 1) (by norm_num : (2 : ℝ) ≠ 0))
    have h2c : (2 * c) * (2 : ℝ) ^ (j - 1) = 1 := by
      have e : (2 * c) * (2 : ℝ) ^ (j - 1) = c * (2 * (2 : ℝ) ^ (j - 1)) := by ring
      rw [e, ← hpow, hP]
    calc cP = cP * 1 := by ring
      _ = cP * ((2 * c) * (2 : ℝ) ^ (j - 1)) := by rw [h2c]
      _ = (cP * (2 : ℝ) ^ (j - 1)) * (2 * c) := by ring
      _ = 1 * (2 * c) := by rw [hPj1]
      _ = 2 * c := by ring
  have hxhalf : x * (2 : ℝ) ^ (j - 1) = x * (2 : ℝ) ^ j / 2 := by
    rw [hpow]; ring
  have hn_le : (n : ℝ) ≤ x * (2 : ℝ) ^ j := by
    rw [hn_def]; exact Nat.floor_le (mul_nonneg hx0 (by positivity))
  have hn_lt : x * (2 : ℝ) ^ j < (n : ℝ) + 1 := by
    rw [hn_def]; exact Nat.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ x * (2 : ℝ) ^ (j - 1) := by
    rw [hm_def]; exact Nat.floor_le (mul_nonneg hx0 (by positivity))
  have hm_lt : x * (2 : ℝ) ^ (j - 1) < (m : ℝ) + 1 := by
    rw [hm_def]; exact Nat.lt_floor_add_one _
  have h2m_le : 2 * m ≤ n := by
    rw [hn_def]
    apply Nat.le_floor
    push_cast
    linarith [hm_le, hxhalf]
  have hn_le_2m1 : n ≤ 2 * m + 1 := by
    have hr : x * (2 : ℝ) ^ j < ((2 * m + 2 : ℕ) : ℝ) := by
      have h := hm_lt
      rw [hxhalf] at h
      push_cast
      linarith [h]
    have hlt : n < 2 * m + 2 := by
      rw [hn_def]
      exact (Nat.floor_lt (a := x * (2 : ℝ) ^ j) (n := 2 * m + 2)
        (mul_nonneg hx0 (by positivity))).2 hr
    omega
  have hx_eq : x = c * ((n : ℝ) + θ) := by
    rw [hθ_def]
    have e : c * ((n : ℝ) + (x * (2 : ℝ) ^ j - (n : ℝ))) = x * (c * (2 : ℝ) ^ j) := by ring
    rw [e, hP, mul_one]
  have hkey : dyadicInterp (j - 1) x - dyadicInterp j x = c * (c * (if Even n then θ else 1 - θ)) := by
    have hd : dyadicInterp (j - 1) x - dyadicInterp j x =
        (x - (m : ℝ) * cP) * (((m : ℝ) + 1) * cP - x)
          - (x - (n : ℝ) * c) * (((n : ℝ) + 1) * c - x) := by
      rw [← d0, ← d1]; ring
    rw [hd]
    by_cases he : Even n
    · have hn2m : n = 2 * m := by
        obtain ⟨k, hk⟩ := he
        omega
      have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by rw [hn2m]; push_cast; ring
      rw [if_pos he, hx_eq, hn_eq, hcP2]; ring
    · have hn2m1 : n = 2 * m + 1 := by
        rcases (by omega : n = 2 * m ∨ n = 2 * m + 1) with h | h
        · exact absurd (⟨m, by omega⟩ : Even n) he
        · exact h
      have hn_eq : (n : ℝ) = 2 * (m : ℝ) + 1 := by rw [hn2m1]; push_cast; ring
      rw [if_neg he, hx_eq, hn_eq, hcP2]; ring
  exact hkey
  /- @proof-region region.target-node.session.fa74734b8d63be5e end -/

end Statlib.Imported
end

