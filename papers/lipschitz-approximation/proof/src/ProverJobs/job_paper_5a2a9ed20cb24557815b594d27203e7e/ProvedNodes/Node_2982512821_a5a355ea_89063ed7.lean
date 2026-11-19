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
theorem statopia_math_node_2982512821_a5a355ea : ∀ (s : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
    dyadicInterp s x - x ^ 2 =
        (x - (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) * (2 : ℝ) ^ (-(s : ℤ))) *
          (((Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1) * (2 : ℝ) ^ (-(s : ℤ)) - x) ∧
      0 ≤ dyadicInterp s x - x ^ 2 ∧
      dyadicInterp s x - x ^ 2 ≤ (2 : ℝ) ^ (-(2 * (s + 1) : ℤ)) ∧
      x ^ 2 ≤ dyadicInterp s x ∧
      0 ≤ x ^ 2 ∧
      dyadicInterp s ((2 : ℝ) ^ (-((s : ℤ) + 1))) -
          ((2 : ℝ) ^ (-((s : ℤ) + 1))) ^ 2 = (2 : ℝ) ^ (-(2 * (s + 1) : ℤ)) := by
  /- @proof-region region.target-node.session.3c4fe438993c1b1c begin -/
  intro s x hx
  obtain ⟨hx0, hx1⟩ := hx
  by_cases hs : s = 0
  · subst hs
    have hdyad : dyadicInterp 0 x = x := by simp [dyadicInterp]
    have hdyad_half : dyadicInterp 0 (1 / 2) = 1 / 2 := by simp [dyadicInterp]
    have hz1 : (2 : ℝ) ^ (-(((0 : ℕ)) : ℤ)) = 1 := by
      rw [show -(((0 : ℕ)) : ℤ) = (0 : ℤ) by norm_num, zpow_zero]
    have hz2 : (2 : ℝ) ^ (-(2 * (((0 : ℕ) : ℤ) + 1))) = 1 / 4 := by
      rw [show -(2 * (((0 : ℕ) : ℤ) + 1)) = -((2 : ℕ) : ℤ) by norm_num]
      rw [zpow_neg, zpow_natCast]
      norm_num
    have hx0v : (2 : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1)) = 1 / 2 := by
      rw [show -(((0 : ℕ) : ℤ) + 1) = -((1 : ℕ) : ℤ) by norm_num]
      rw [zpow_neg, zpow_natCast]
      norm_num
    have hmid : dyadicInterp 0 (1 / 2) - (1 / 2) ^ 2 = 1 / 4 := by
      rw [hdyad_half]; norm_num
    have hfl : (Nat.floor (x * (2 : ℝ) ^ 0) : ℝ) ≤ 1 := by
      have h2 : x * (2 : ℝ) ^ 0 = x := by rw [pow_zero, mul_one]
      rw [h2]
      exact le_trans (Nat.floor_le hx0) hx1
    have hf01 : Nat.floor (x * (2 : ℝ) ^ 0) = 0 ∨ Nat.floor (x * (2 : ℝ) ^ 0) = 1 := by
      have h2 : Nat.floor (x * (2 : ℝ) ^ 0) ≤ 1 := by exact_mod_cast hfl
      omega
    rcases hf01 with hf | hf
    · have hfr : (Nat.floor (x * (2 : ℝ) ^ 0) : ℝ) = 0 := by rw [hf]; norm_num
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdyad, hfr, hz1]; ring
      · rw [hdyad]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
      · rw [hdyad, hz2]; nlinarith [sq_nonneg (x - 1 / 2)]
      · rw [hdyad]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
      · positivity
      · rw [hx0v, hz2]; exact hmid
    · have hxeq : x = 1 := by
        have h1 : (Nat.floor (x * (2 : ℝ) ^ 0) : ℝ) ≤ x * (2 : ℝ) ^ 0 := Nat.floor_le (by positivity)
        rw [hf] at h1
        have h2 : x * (2 : ℝ) ^ 0 = x := by rw [pow_zero, mul_one]
        rw [h2] at h1
        norm_num at h1
        linarith
      subst hxeq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdyad, hf, hz1]; norm_num
      · rw [hdyad]; norm_num
      · rw [hdyad, hz2]; norm_num
      · rw [hdyad]; norm_num
      · norm_num
      · rw [hx0v, hz2]; exact hmid
  · have ht_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    set h : ℝ := (2 : ℝ) ^ (-(s : ℤ)) with hh
    have h_eq : h = ((2 : ℝ) ^ s)⁻¹ := by rw [hh, zpow_neg, zpow_natCast]
    have hpos : 0 < h := by rw [h_eq]; exact inv_pos.mpr ht_pos
    have hmul : h * (2 : ℝ) ^ s = 1 := by rw [h_eq]; exact inv_mul_cancel₀ (ne_of_gt ht_pos)
    have hcast1 : ((2 * s : ℕ) : ℤ) = 2 * (s : ℤ) := by rw [Nat.cast_mul]; norm_num
    have hcast3 : ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    have hcast2 : ((2 * (s + 1) : ℕ) : ℤ) = 2 * ((s : ℤ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; norm_num
    have H_Eq : (2 : ℝ) ^ (-(2 * (s : ℤ))) = h * h := by
      rw [show -(2 * (s : ℤ)) = -((2 * s : ℕ) : ℤ) by rw [hcast1]]
      rw [zpow_neg, zpow_natCast]
      rw [show (2 : ℝ) ^ (2 * s) = ((2 : ℝ) ^ s) ^ 2 by rw [Nat.mul_comm (2 : ℕ) s, pow_mul]]
      rw [← inv_pow, ← h_eq]
      ring
    have hconst : (2 : ℝ) ^ (-(2 * ((s : ℤ) + 1))) = h ^ 2 / 4 := by
      rw [show -(2 * ((s : ℤ) + 1)) = -((2 * (s + 1) : ℕ) : ℤ) by rw [hcast2]]
      rw [zpow_neg, zpow_natCast]
      rw [show (2 * (s + 1) : ℕ) = 2 * s + 2 by ring]
      rw [pow_add]
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      rw [mul_inv]
      rw [← zpow_natCast (2 : ℝ) (2 * s), ← zpow_neg]
      rw [show -((2 * s : ℕ) : ℤ) = -(2 * (s : ℤ)) by rw [hcast1]]
      rw [H_Eq]
      rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
      ring
    have hdef : dyadicInterp s x = ((2 * (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1) * x) * h - ((Nat.floor (x * (2 : ℝ) ^ s) : ℝ) * ((Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1)) * (2 : ℝ) ^ (-(2 * (s : ℤ))) := by
      unfold dyadicInterp
      rw [if_neg hs]
    have hfac_x : dyadicInterp s x - x ^ 2 = (x - (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) * h) * (((Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1) * h - x) := by
      rw [hdef, H_Eq]; ring
    have hfloor_le : (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) ≤ x * (2 : ℝ) ^ s := Nat.floor_le (by positivity)
    have hfloor_lt : x * (2 : ℝ) ^ s < (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hjle : (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) * h ≤ x := by
      calc (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) * h ≤ (x * (2 : ℝ) ^ s) * h := mul_le_mul_of_nonneg_right hfloor_le (le_of_lt hpos)
        _ = x := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ s) h, hmul, mul_one]
    have hjlt : x < ((Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1) * h := by
      calc x = x * 1 := by rw [mul_one]
        _ = x * ((2 : ℝ) ^ s * h) := by rw [mul_comm ((2 : ℝ) ^ s) h, hmul]
        _ = (x * (2 : ℝ) ^ s) * h := by rw [mul_assoc]
        _ < ((Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1) * h := mul_lt_mul_of_pos_right hfloor_lt hpos
    have ha : 0 ≤ x - (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) * h := by linarith
    have hb : 0 ≤ ((Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1) * h - x := by linarith
    have hnn : 0 ≤ dyadicInterp s x - x ^ 2 := by rw [hfac_x]; exact mul_nonneg ha hb
    have hupper : dyadicInterp s x - x ^ 2 ≤ h ^ 2 / 4 := by
      rw [hfac_x]
      nlinarith [sq_nonneg ((x - (Nat.floor (x * (2 : ℝ) ^ s) : ℝ) * h) - (((Nat.floor (x * (2 : ℝ) ^ s) : ℝ) + 1) * h - x))]
    have hx2le : x ^ 2 ≤ dyadicInterp s x := by linarith
    have hx2nn : 0 ≤ x ^ 2 := by positivity
    have hx0_eq : (2 : ℝ) ^ (-((s : ℤ) + 1)) = h / 2 := by
      rw [show -((s : ℤ) + 1) = -((s + 1 : ℕ) : ℤ) by rw [hcast3]]
      rw [zpow_neg, zpow_natCast]
      rw [pow_succ]
      rw [mul_inv]
      rw [← h_eq]
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      ring
    have hx0_mul : (2 : ℝ) ^ (-((s : ℤ) + 1)) * (2 : ℝ) ^ s = 1 / 2 := by
      rw [hx0_eq]
      rw [show h / 2 * (2 : ℝ) ^ s = (h * (2 : ℝ) ^ s) / 2 by ring, hmul]
    have hx0_ge : 0 ≤ (2 : ℝ) ^ (-((s : ℤ) + 1)) * (2 : ℝ) ^ s := by rw [hx0_mul]; norm_num
    have hx0_lt : (2 : ℝ) ^ (-((s : ℤ) + 1)) * (2 : ℝ) ^ s < 1 := by rw [hx0_mul]; norm_num
    have hfloor0 : Nat.floor ((2 : ℝ) ^ (-((s : ℤ) + 1)) * (2 : ℝ) ^ s) = 0 := by
      have h1 : (Nat.floor ((2 : ℝ) ^ (-((s : ℤ) + 1)) * (2 : ℝ) ^ s) : ℝ) < 1 := lt_of_le_of_lt (Nat.floor_le hx0_ge) hx0_lt
      have h2 : Nat.floor ((2 : ℝ) ^ (-((s : ℤ) + 1)) * (2 : ℝ) ^ s) < 1 := by exact_mod_cast h1
      omega
    have hdyad_x0 : dyadicInterp s ((2 : ℝ) ^ (-((s : ℤ) + 1))) = (2 : ℝ) ^ (-((s : ℤ) + 1)) * h := by
      unfold dyadicInterp
      rw [if_neg hs]
      simp only [hfloor0, Nat.cast_zero, ← hh]
      ring
    have hmid_x0 : dyadicInterp s ((2 : ℝ) ^ (-((s : ℤ) + 1))) - ((2 : ℝ) ^ (-((s : ℤ) + 1))) ^ 2 = (2 : ℝ) ^ (-(2 * ((s : ℤ) + 1))) := by
      rw [hdyad_x0, hconst, hx0_eq]
      ring
    refine ⟨hfac_x, hnn, ?_, hx2le, hx2nn, hmid_x0⟩
    rw [hconst]
    exact hupper
  /- @proof-region region.target-node.session.3c4fe438993c1b1c end -/

end Statlib.Imported
end

