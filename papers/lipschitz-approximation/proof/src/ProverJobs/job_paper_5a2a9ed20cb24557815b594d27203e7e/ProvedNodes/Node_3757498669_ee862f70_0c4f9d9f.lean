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
theorem statopia_math_node_3757498669_ee862f70 : ∀ (i : ℕ) (x : ℝ) (hi : 1 ≤ i)
    (hx : x ∈ Set.Icc (0 : ℝ) 1),
    (let z : ℕ → ℝ := fun n =>
      (2 : ℝ) ^ (-(n : ℤ)) *
        (if Even (Nat.floor (x * (2 : ℝ) ^ n)) then
          x * (2 : ℝ) ^ n - (Nat.floor (x * (2 : ℝ) ^ n) : ℝ)
        else 1 - (x * (2 : ℝ) ^ n - (Nat.floor (x * (2 : ℝ) ^ n) : ℝ)));
      z (i + 1) = (2 : ℝ) ^ (-((i : ℤ) + 1)) - |z i - (2 : ℝ) ^ (-((i : ℤ) + 1))|) := by
  /- @proof-region region.target-node.session.400537b92d63aa90 begin -/
  intro i x hi hx
  obtain ⟨hx0, hx1⟩ := hx
  dsimp only
  rw [show ((↑(i+1) : ℤ)) = (i:ℤ) + 1 from by rw [Nat.cast_add, Nat.cast_one]]
  set c : ℝ := (2:ℝ)^(-(i:ℤ)) with hc
  set A : ℝ := (2:ℝ)^(-((i:ℤ)+1)) with hA
  set u : ℝ := x * (2:ℝ)^i with hu
  set v : ℝ := x * (2:ℝ)^(i+1) with hv
  set k : ℕ := Nat.floor u with hk
  set t : ℝ := u - k with ht
  set kj : ℕ := Nat.floor v with hkj
  set tj : ℝ := v - kj with htj
  have hA_eq : A = c / 2 := by
    rw [hA, hc, show (-((i:ℤ)+1)) = (-(i:ℤ)) + (-1) from by ring,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      show (2:ℝ)^(-1 : ℤ) = (1:ℝ)/2 from by norm_num]
    ring
  have hAexp : 2 * A = c := by rw [hA_eq]; ring
  have hApos : 0 < A := by rw [hA]; positivity
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg hx0 (by positivity)
  have hk_le : (k:ℝ) ≤ u := by rw [hk]; exact Nat.floor_le hu0
  have hk_lt : u < (k:ℝ) + 1 := by rw [hk]; exact Nat.lt_floor_add_one u
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have ht1 : t < 1 := by rw [ht]; linarith
  have hu_eq : u = (k:ℝ) + t := by rw [ht]; ring
  have hv0 : 0 ≤ v := by rw [hv]; exact mul_nonneg hx0 (by positivity)
  have hv_eq_tj : v = (kj:ℝ) + tj := by rw [htj]; ring
  have hle_floor : ∀ {n : ℕ}, ((n:ℝ) ≤ v) → n ≤ kj := by
    intro n hn; rw [hkj]; exact Nat.le_floor hn
  have hfloor_lt : ∀ {n : ℕ}, v < (n:ℝ) → kj < n := by
    intro n hn; rw [hkj]; exact (Nat.floor_lt hv0).mpr hn
  have hvu : v = 2 * u := by rw [hv, hu, pow_succ]; ring
  have hv_eq : v = 2*(k:ℝ) + 2*t := by rw [hvu, hu_eq]; ring
  by_cases ht_half : t < 1/2
  · have h1 : ((2*k:ℕ):ℝ) ≤ v := by push_cast; linarith [hv_eq, ht0]
    have h2 : v < ((2*k+1:ℕ):ℝ) := by push_cast; linarith [hv_eq, ht_half]
    have hkj_eq : kj = 2*k := by
      have a : kj ≤ 2*k := by have := hfloor_lt h2; omega
      have b : 2*k ≤ kj := hle_floor h1
      omega
    have heven_kj : Even kj := by rw [hkj_eq]; exact ⟨k, by ring⟩
    have htj_eq : tj = 2*t := by
      have h := hv_eq_tj
      rw [hkj_eq] at h
      push_cast at h
      linarith [hv_eq]
    rw [if_pos heven_kj, htj_eq]
    by_cases hk : Even k
    · rw [if_pos hk]
      have hneg : c*t - A ≤ 0 := by
        have heq : c*t - A = A*(2*t - 1) := by rw [← hAexp]; ring
        rw [heq]
        have hneg2 : 2*t - 1 < 0 := by linarith
        have := mul_neg_of_pos_of_neg hApos hneg2
        linarith
      rw [abs_of_nonpos hneg, ← hAexp]; ring
    · rw [if_neg hk]
      have hpos : 0 ≤ c*(1-t) - A := by
        have heq : c*(1-t) - A = A*(1 - 2*t) := by rw [← hAexp]; ring
        rw [heq]
        have hpos2 : 0 ≤ 1 - 2*t := by linarith
        exact mul_nonneg (le_of_lt hApos) hpos2
      rw [abs_of_nonneg hpos, ← hAexp]; ring
  · push_neg at ht_half
    have h1 : ((2*k+1:ℕ):ℝ) ≤ v := by push_cast; linarith [hv_eq, ht_half]
    have h2 : v < ((2*k+2:ℕ):ℝ) := by push_cast; linarith [hv_eq, ht1]
    have hkj_eq : kj = 2*k+1 := by
      have a : kj ≤ 2*k+1 := by have := hfloor_lt h2; omega
      have b : 2*k+1 ≤ kj := hle_floor h1
      omega
    have hnkj : ¬ Even kj := by rw [hkj_eq]; intro h; obtain ⟨r, hr⟩ := h; omega
    have htj_eq : tj = 2*t - 1 := by
      have h := hv_eq_tj
      rw [hkj_eq] at h
      push_cast at h
      linarith [hv_eq]
    rw [if_neg hnkj, htj_eq]
    by_cases hk : Even k
    · rw [if_pos hk]
      have hpos : 0 ≤ c*t - A := by
        have heq : c*t - A = A*(2*t - 1) := by rw [← hAexp]; ring
        rw [heq]
        have hpos2 : 0 ≤ 2*t - 1 := by linarith
        exact mul_nonneg (le_of_lt hApos) hpos2
      rw [abs_of_nonneg hpos, ← hAexp]; ring
    · rw [if_neg hk]
      have hneg : c*(1-t) - A ≤ 0 := by
        have heq : c*(1-t) - A = A*(1 - 2*t) := by rw [← hAexp]; ring
        rw [heq]
        have hneg2 : 1 - 2*t ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hApos) hneg2
      rw [abs_of_nonpos hneg, ← hAexp]; ring
  /- @proof-region region.target-node.session.400537b92d63aa90 end -/

end Statlib.Imported
end

