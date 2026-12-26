import Lean
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Vocabulary
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Base

namespace PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem huber_clipped_exp_envelope_e17070b3 : ∀ (p a u : ℝ)
    (hp_lower : 1 < p) (hp_upper : p ≤ 2) (ha : |a| ≤ 1),
    Real.exp (a * max (-1) (min 1 u)) ≤ 1 + a * u + Real.rpow |u| p := by
  /- @proof-region region.target-node.session.2a433a9969b2f475 begin -/
  intro p a u hp_lower hp_upper ha
  have hquad (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
    have ht := Real.exp_bound hx (n := 2) (by decide)
    norm_num [Finset.sum_range_succ, sq_abs] at ht
    have hh := (abs_le.mp ht).2
    nlinarith only [hh, sq_nonneg x]
  have ha_sq : a ^ 2 ≤ 1 := by
    have h := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1 + |a| by positivity)
    nlinarith only [h, sq_abs a]
  have han : -a ≤ 1 := (neg_le_abs a).trans ha
  have hap : a ≤ 1 := (le_abs_self a).trans ha
  have hbig (hu : 1 ≤ |u|) : |u| ≤ |u| ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu hp_lower.le
  by_cases hl : u < -1
  · have hc : max (-1 : ℝ) (min 1 u) = -1 := by
      rw [min_eq_right (show u ≤ 1 by linarith), max_eq_left hl.le]
    have hb := hbig (by rw [abs_of_nonpos (show u ≤ 0 by linarith)]; linarith)
    have hd := mul_le_mul_of_nonneg_right hap (show 0 ≤ -1 - u by linarith)
    rw [abs_of_nonpos (show u ≤ 0 by linarith)] at hb
    rw [hc, abs_of_nonpos (show u ≤ 0 by linarith)]
    change Real.exp (a * (-1)) ≤ 1 + a * u + (-u) ^ p
    have he := hquad (a * (-1)) (by simpa [abs_mul] using ha)
    nlinarith only [he, hd, hb, ha_sq]
  · by_cases hr : 1 < u
    · have hc : max (-1 : ℝ) (min 1 u) = 1 := by
        rw [min_eq_left hr.le, max_eq_right (by norm_num)]
      have hu0 : 0 ≤ u := by linarith
      have hb := hbig (by simpa [abs_of_nonneg hu0] using hr.le)
      rw [abs_of_nonneg hu0] at hb
      have hd := mul_le_mul_of_nonneg_right han (show 0 ≤ u - 1 by linarith)
      rw [hc, mul_one, abs_of_nonneg hu0]
      change Real.exp a ≤ 1 + a * u + u ^ p
      exact (hquad a ha).trans (by nlinarith only [hd, hb, ha_sq])
    · have hlow : -1 ≤ u := le_of_not_gt hl
      have hupp : u ≤ 1 := le_of_not_gt hr
      have hc : max (-1 : ℝ) (min 1 u) = u := by
        rw [min_eq_right hupp, max_eq_right hlow]
      have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hlow, hupp⟩
      have hsmall : u ^ 2 ≤ |u| ^ p := by
        by_cases hu : u = 0
        · subst u
          simpa using (show 0 ≤ |(0 : ℝ)| ^ p by positivity)
        · calc
            u ^ 2 = |u| ^ (2 : ℕ) := (sq_abs u).symm
            _ = |u| ^ (2 : ℝ) := (Real.rpow_natCast |u| 2).symm
            _ ≤ |u| ^ p := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu) hu_abs hp_upper
      have hx : |a * u| ≤ 1 := by
        rw [abs_mul]
        calc
          |a| * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right ha (abs_nonneg u)
          _ ≤ 1 := by simpa using hu_abs
      have hs : (a * u) ^ 2 ≤ u ^ 2 := by
        calc
          (a * u) ^ 2 = a ^ 2 * u ^ 2 := by ring
          _ ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right ha_sq (sq_nonneg u)
          _ = u ^ 2 := one_mul _
      rw [hc]
      exact (hquad (a * u) hx).trans (add_le_add_right (hs.trans hsmall) _)
  /- @proof-region region.target-node.session.2a433a9969b2f475 end -/

end Statlib.Imported

