import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ProvedNodes.Node_1069883983_3dcb641b_cabaf36f

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem angular_remainder_lt_two_8691cd8d : ∀ {d : ℕ}
    (p : ℝ) (hp_lo : 1 < p) (hp_hi : p < 2) (x y : SGDState d),
    ‖x + y‖ ^ p ≤
      ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * Inner.inner ℝ x y +
        (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p := by
  /- @proof-region region.target-node.session.08fe285065bf88d4 begin -/
  intro d p hp_lo hp_hi x y
  have hp : 0 ≤ p := by linarith
  have hc : 1 ≤ (2 : ℝ) ^ (2 - p) := by
    calc
      (1 : ℝ) = 1 ^ (2 - p) := by rw [Real.one_rpow]
      _ ≤ 2 ^ (2 - p) := by gcongr <;> linarith
  by_cases hye : y = 0
  · simp [hye, show p ≠ 0 by linarith]
  by_cases hxe : x = 0
  · simpa [hxe, show p ≠ 0 by linarith] using
      (mul_le_mul_of_nonneg_right hc (show 0 ≤ ‖y‖ ^ p by positivity))
  let b : ℝ := ‖y‖
  let w : ℝ := ‖x‖ / b
  let u : ℝ := Inner.inner ℝ x y / (‖x‖ * b)
  have hb : 0 < b := by dsimp [b]; positivity
  have hx : 0 < ‖x‖ := by positivity
  have hw : 0 < w := div_pos hx hb
  have hu : u ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one x y)
  have hxscale : w * b = ‖x‖ := (div_mul_cancel₀ _ hb.ne')
  have hinner : Inner.inner ℝ x y = u * (‖x‖ * b) := by
    exact (div_mul_cancel₀ _ (mul_pos hx hb).ne').symm
  calc
    ‖x + y‖ ^ p = ‖x + y‖ ^ p := rfl
    _ ≤ _ := by
      let A : ℝ := w ^ (2 : ℕ) + 1 + 2 * w * u
      have hAscale : A * b ^ (2 : ℕ) = ‖x + y‖ ^ (2 : ℕ) := by
        rw [norm_add_sq_real, hinner, ← hxscale]
        change (w ^ (2 : ℕ) + 1 + 2 * w * u) * b ^ (2 : ℕ) = _
        ring
      have hA : 0 ≤ A := by
        by_contra! hn
        have hh := mul_neg_of_neg_of_pos hn (sq_pos_of_pos hb)
        rw [hAscale] at hh
        exact (not_lt_of_ge (sq_nonneg _)) hh
      have hpow (t : ℝ) (ht : 0 ≤ t) : (t ^ (2 : ℕ)) ^ (p / 2) = t ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
        norm_num
        congr 1
        ring
      have hp2 (t : ℝ) (ht : 0 < t) : t ^ (p - 2) * t ^ (2 : ℕ) = t ^ p := by
        rw [Real.rpow_sub ht, Real.rpow_two]
        exact div_mul_cancel₀ _ (by positivity)
      have hp1 : w ^ (p - 2) * w = w ^ (p - 1) := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hw, Real.rpow_one]
      have hnorm : ‖x + y‖ ^ p = A ^ (p / 2) * b ^ p := by
        rw [← hpow _ (by positivity : 0 ≤ ‖x + y‖), ← hAscale,
          Real.mul_rpow hA (sq_nonneg b), hpow b hb.le]
      have hxpow : ‖x‖ ^ p = w ^ p * b ^ p := by
        rw [← hxscale, Real.mul_rpow hw.le hb.le]
      have hlin : ‖x‖ ^ (p - 2) * Inner.inner ℝ x y = w ^ (p - 1) * u * b ^ p := by
        rw [hinner, ← hxscale, Real.mul_rpow hw.le hb.le, ← hp1, ← hp2 b hb]
        ring
      have hangular : A ^ (p / 2) ≤ w ^ p + p * w ^ (p - 1) * u + (2 : ℝ) ^ (2 - p) := by
        by_cases hwsmall : w < 1 / 2
        · let psi (r : ℝ) : ℝ := (w ^ (2 : ℕ) + 1 + 2 * w * r) ^ (p / 2) -
              w ^ p - p * w ^ (p - 1) * r
          have hbase : Continuous (fun r : ℝ => w ^ (2 : ℕ) + 1 + 2 * w * r) := by
            fun_prop
          have hpowcont : ContinuousOn (fun r : ℝ =>
              (w ^ (2 : ℕ) + 1 + 2 * w * r) ^ (p / 2)) (Set.Icc (-1 : ℝ) 1) :=
            hbase.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith))
          have hsub : Continuous (fun r : ℝ => p * w ^ (p - 1) * r) := by fun_prop
          have hcpsi : ContinuousOn psi (Set.Icc (-1 : ℝ) 1) := by
            exact (hpowcont.sub (show Continuous (fun _ : ℝ => w ^ p) by fun_prop).continuousOn).sub
              hsub.continuousOn
          have hsup : BddAbove (psi '' Set.Icc (-1 : ℝ) 1) :=
            CompactIccSpace.isCompact_Icc.bddAbove_image hcpsi
          have hdep : sSup (psi '' Set.Icc (-1 : ℝ) 1) = psi (-1) ∧
              psi (-1) = (1 - w) ^ p - w ^ p + p * w ^ (p - 1) ∧
              (1 - w) ^ p - w ^ p + p * w ^ (p - 1) ≤ (2 : ℝ) ^ (2 - p) :=
            statopia_math_node_1069883983_3dcb641b p w hp_lo hp_hi hw hwsmall
          have hpsi : psi u ≤ (2 : ℝ) ^ (2 - p) := calc
            psi u ≤ sSup (psi '' Set.Icc (-1 : ℝ) 1) := le_csSup hsup (Set.mem_image_of_mem psi hu)
            _ = psi (-1) := hdep.1
            _ = _ := hdep.2.1
            _ ≤ _ := hdep.2.2
          change A ^ (p / 2) - w ^ p - p * w ^ (p - 1) * u ≤ _ at hpsi
          linarith only [hpsi]
        · have hwbig : 1 / 2 ≤ w := le_of_not_gt hwsmall
          let s : ℝ := (1 + 2 * w * u) / w ^ (2 : ℕ)
          have hratio : 1 + s = A / w ^ (2 : ℕ) := by
            dsimp [s, A]
            field_simp [hw.ne'] <;> ring
          have hs : -1 ≤ s := by
            have h := div_nonneg hA (sq_nonneg w)
            rw [← hratio] at h
            linarith
          have ht := rpow_one_add_le_one_add_mul_self hs (show 0 ≤ p / 2 by linarith)
            (show p / 2 ≤ 1 by linarith)
          rw [hratio, Real.div_rpow hA (sq_nonneg w), hpow w hw.le] at ht
          have hbound := (div_le_iff₀ (show 0 < w ^ p by positivity)).mp ht
          have hws : w ^ p * s = w ^ (p - 2) * (1 + 2 * w * u) := by
            dsimp [s]
            rw [← hp2 w hw]
            field_simp [hw.ne'] <;> ring
          have heq : (1 + p / 2 * s) * w ^ p =
              w ^ p + p * w ^ (p - 1) * u + p / 2 * w ^ (p - 2) := by
            calc
              _ = w ^ p + (p / 2) * (w ^ p * s) := by ring
              _ = _ := by rw [hws, ← hp1]; ring
          rw [heq] at hbound
          have hconst : (1 / 2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ (2 - p) := by
            rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
              ← Real.rpow_zero (2 : ℝ), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 1
            ring
          have hm := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
            hwbig (show p - 2 ≤ 0 by linarith)
          rw [hconst] at hm
          have hf : p / 2 * w ^ (p - 2) ≤ (2 : ℝ) ^ (2 - p) :=
            calc
              _ ≤ 1 * w ^ (p - 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ ≤ _ := by simpa only [one_mul] using hm
          linarith
      change ‖x + y‖ ^ p ≤ ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * Inner.inner ℝ x y +
        (2 : ℝ) ^ (2 - p) * b ^ p
      rw [hnorm, hxpow, mul_assoc p, hlin]
      convert mul_le_mul_of_nonneg_right hangular (show 0 ≤ b ^ p by positivity) using 1 <;> ring
  /- @proof-region region.target-node.session.08fe285065bf88d4 end -/

end Statlib.Imported

