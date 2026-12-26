import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem exp_clamped_linear_affine_bound_81d9644e : ∀ (β u a : ℝ) (hβ_gt : 1 < β) (hβ_le : β ≤ 2) (ha : |a| ≤ 1),
    Real.exp (a * max (-1 : ℝ) (min u 1)) ≤ 1 + a * u + |u| ^ β := by
  /- @proof-region region.target-node.session.4b3a22ed7ed2e232 begin -/
  intro β u a hβ_gt hβ_le ha
  set ψ : ℝ := max (-1 : ℝ) (min u 1) with hψdef
  have hψ_ge : -1 ≤ ψ := by
    rw [hψdef]
    exact le_max_left _ _
  have hψ_le : ψ ≤ 1 := by
    rw [hψdef]
    exact max_le (by norm_num) (min_le_right _ _)
  have hψ_abs : |ψ| ≤ 1 := abs_le.mpr ⟨hψ_ge, hψ_le⟩
  have haψ_abs : |a * ψ| ≤ 1 := by
    rw [abs_mul]
    calc
      |a| * |ψ| ≤ 1 * |ψ| := mul_le_mul_of_nonneg_right ha (abs_nonneg ψ)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hψ_abs zero_le_one
      _ = 1 := by ring
  have hExp : Real.exp (a * ψ) ≤ 1 + a * ψ + (a * ψ) ^ 2 :=
    Statlib.StatFoundation.BasicAnalysis.ExponentialBounds.exp_le_one_add_x_add_x_sq
      (a * ψ) haψ_abs
  have ha_lower : -1 ≤ a := (abs_le.mp ha).1
  have ha_upper : a ≤ 1 := (abs_le.mp ha).2
  have ha_sq_le : a ^ 2 ≤ 1 := by
    have hprod : 0 ≤ (1 - a) * (1 + a) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  by_cases hu_abs : |u| ≤ 1
  · have hu_bounds : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu_abs
    have hψ_eq : ψ = u := by
      rw [hψdef]
      have hmin : min u 1 = u :=
        le_antisymm (min_le_left _ _) (le_min (le_refl u) hu_bounds.2)
      rw [hmin]
      exact le_antisymm (max_le hu_bounds.1 (le_refl u)) (le_max_right _ _)
    have hpow : |u| ^ 2 ≤ |u| ^ β := by
      have hnonneg : 0 ≤ |u| := abs_nonneg u
      rcases hnonneg.eq_or_lt with hzero | hpos
      · rw [← hzero]
        have hβne : β ≠ 0 := ne_of_gt (lt_trans zero_lt_one hβ_gt)
        simp [Real.zero_rpow, hβne]
      · have hrpow : |u| ^ ((2 : ℕ) : ℝ) ≤ |u| ^ β :=
          Real.rpow_le_rpow_of_exponent_ge hpos hu_abs hβ_le
        simpa only [Real.rpow_natCast] using hrpow
    have hsq : (a * u) ^ 2 ≤ |u| ^ 2 := by
      calc
        (a * u) ^ 2 = a ^ 2 * u ^ 2 := by ring
        _ ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right ha_sq_le (sq_nonneg u)
        _ = u ^ 2 := by ring
        _ = |u| ^ 2 := by rw [sq_abs]
    have hsq_pow : (a * u) ^ 2 ≤ |u| ^ β := le_trans hsq hpow
    have hE : a * ψ + (a * ψ) ^ 2 ≤ a * u + |u| ^ β := by
      rw [hψ_eq]
      linarith [hsq_pow]
    linarith [hExp, hE]
  · have hu_gt_one : 1 < |u| := lt_of_not_ge hu_abs
    by_cases hu_nonneg : 0 ≤ u
    · have hu_pos : |u| = u := abs_of_nonneg hu_nonneg
      have hu_ge_one : 1 ≤ u := by linarith
      have hψ_eq : ψ = 1 := by
        rw [hψdef]
        have hmin : min u 1 = 1 :=
          le_antisymm (min_le_right _ _) (le_min hu_ge_one (le_refl 1))
        rw [hmin]
        exact le_antisymm (max_le (by norm_num) (le_refl 1)) (le_max_right _ _)
      have hpow_ineq : u ≤ u ^ β := by
        have hrpow : u ^ (1 : ℝ) ≤ u ^ β :=
          Real.rpow_le_rpow_of_exponent_le hu_ge_one hβ_gt.le
        simpa only [Real.rpow_one] using hrpow
      have hE : a * ψ + (a * ψ) ^ 2 ≤ a * u + |u| ^ β := by
        rw [hψ_eq, hu_pos]
        by_cases ha_nonneg : 0 ≤ a
        · have hterm : 0 ≤ a * (u - 1) :=
            mul_nonneg ha_nonneg (by linarith)
          have hpow_ge_one : 1 ≤ u ^ β := le_trans hu_ge_one hpow_ineq
          nlinarith [hterm, ha_sq_le, hpow_ge_one]
        · have ha_nonpos : a ≤ 0 := by linarith
          have hprod : (a + 1) * (a - u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          nlinarith [hprod, hpow_ineq]
      linarith [hExp, hE]
    · have hu_neg : u < 0 := lt_of_not_ge hu_nonneg
      have hu_le_neg_one : u ≤ -1 := by
        have h_abs := abs_of_neg hu_neg
        linarith
      have hψ_eq : ψ = -1 := by
        rw [hψdef]
        have hmin : min u 1 = u :=
          le_antisymm (min_le_left _ _) (le_min (le_refl u) (by linarith))
        rw [hmin]
        exact le_antisymm (max_le (le_refl (-1)) hu_le_neg_one) (le_max_left _ _)
      have hu_abs_neg : |u| = -u := abs_of_neg hu_neg
      have hu_abs_ge_one : 1 ≤ |u| := by
        rw [hu_abs_neg]
        linarith
      have hpow_abs : |u| ≤ |u| ^ β := by
        have hrpow : |u| ^ (1 : ℝ) ≤ |u| ^ β :=
          Real.rpow_le_rpow_of_exponent_le hu_abs_ge_one hβ_gt.le
        simpa only [Real.rpow_one] using hrpow
      have hE : a * ψ + (a * ψ) ^ 2 ≤ a * u + |u| ^ β := by
        rw [hψ_eq]
        by_cases ha_nonneg : 0 ≤ a
        · have hfac : 0 ≤ (1 - a) * (-u + a) := by
            apply mul_nonneg
            · linarith
            · have hneg_u : 1 ≤ -u := by linarith
              linarith
          nlinarith [hfac, hu_abs_neg, hpow_abs]
        · have ha_nonpos : a ≤ 0 := by linarith
          have hterm : 0 ≤ a * (u + 1) :=
            mul_nonneg_of_nonpos_of_nonpos ha_nonpos (by linarith)
          have hpow_ge_one : 1 ≤ |u| ^ β := le_trans hu_abs_ge_one hpow_abs
          nlinarith [hterm, ha_sq_le, hpow_ge_one]
      linarith [hExp, hE]
  /- @proof-region region.target-node.session.4b3a22ed7ed2e232 end -/

end Statlib.Imported

