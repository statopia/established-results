import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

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
theorem angular_remainder_ge_two_b5bdc3c1 : ∀ {d : ℕ} (p : ℝ) (hp : 2 ≤ p)
    (x y : SGDState d),
    |‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * Inner.inner ℝ x y| ≤
      (‖x‖ + ‖y‖) ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 1) * ‖y‖ := by
  /- @proof-region region.target-node.session.9ff4405cd3737518 begin -/
  intro d p hp x y
  by_cases hx : x = 0
  · subst x
    simp [Real.zero_rpow (by linarith : p ≠ 0),
      Real.zero_rpow (by linarith : p - 1 ≠ 0),
      abs_of_nonneg (show 0 ≤ ‖y‖ ^ p by positivity)]
  by_cases hy : y = 0
  · subst y
    simp
  let a := ‖x‖
  let b := ‖y‖
  let i := Inner.inner ℝ x y
  let s := ‖x + y‖ ^ 2
  have ha : 0 < a := norm_pos_iff.mpr hx
  have hb : 0 < b := norm_pos_iff.mpr hy
  have hs : 0 ≤ s := sq_nonneg _
  have hsq : s = a ^ 2 + 2 * i + b ^ 2 := norm_add_sq_real x y
  have hi : |i| ≤ a * b := abs_real_inner_le_norm x y
  have hstep (v : ℝ) (hv : 0 ≤ v) : v ^ (p - 2) * v = v ^ (p - 1) := by
    rcases hv.eq_or_lt with h | h
    · subst v
      simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · calc
        v ^ (p - 2) * v = v ^ (p - 2) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = v ^ (p - 1) := by rw [← Real.rpow_add h]; congr 1; ring
  have hcross := hstep a ha.le
  have hpower (z : ℝ) (hz : 0 ≤ z) : (z ^ 2) ^ (p / 2) = z ^ p := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz]
    congr 1
    ring
  have hsc : s ^ (p / 2) = ‖x + y‖ ^ p := hpower _ (norm_nonneg _)
  have hp2 : 1 ≤ p / 2 := by linarith
  have hc := convexOn_rpow hp2
  have htangent : a ^ p + (p / 2) * (a ^ 2) ^ (p / 2 - 1) * (s - a ^ 2) ≤
      s ^ (p / 2) := by
    have hder : HasDerivAt (fun z : ℝ => z ^ (p / 2))
        ((p / 2) * (a ^ 2) ^ (p / 2 - 1)) (a ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inr hp2)
    have hA : a ^ 2 ∈ Set.Ici (0 : ℝ) := sq_nonneg a
    have hS : s ∈ Set.Ici (0 : ℝ) := hs
    rcases lt_trichotomy (a ^ 2) s with h | h | h
    · have hh := hc.le_slope_of_hasDerivAt hA hS h hder
      rw [slope_def_field] at hh
      have hh' := (le_div_iff₀ (sub_pos.mpr h)).mp hh
      rw [hpower a ha.le] at hh'
      linarith
    · simp [← h, hpower a ha.le]
    · have hh := hc.slope_le_of_hasDerivAt hS hA h hder
      rw [slope_def_field] at hh
      have hh' := (div_le_iff₀ (sub_pos.mpr h)).mp hh
      rw [hpower a ha.le] at hh'
      linarith
  have hco (v : ℝ) (hv : 0 ≤ v) : (v ^ 2) ^ (p / 2 - 1) = v ^ (p - 2) := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv]
    congr 1
    ring
  have hnonneg : 0 ≤ s ^ (p / 2) - a ^ p - p * a ^ (p - 2) * i := by
    rw [hco a ha.le, show s - a ^ 2 = 2 * i + b ^ 2 by rw [hsq]; ring] at htangent
    have hprod : 0 ≤ (p / 2) * a ^ (p - 2) * b ^ 2 := by positivity
    linarith
  have habsq (v : ℝ) : v ^ 2 = |v| ^ 2 := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; ring
  have hend : |a - b| ^ p + 2 * p * a ^ (p - 1) * b ≤ (a + b) ^ p := by
    let q := p - 1
    have hq : 1 ≤ q := by dsimp [q]; linarith
    let k := 2 * p * a ^ q
    let g (z : ℝ) := (a + z) ^ p - ((a - z) ^ 2) ^ (p / 2) - k * z
    let D (z : ℝ) := p * ((a + z) ^ q + (a - z) * |a - z| ^ (p - 2) - 2 * a ^ q)
    have hpd : 1 ≤ p := by linarith
    have hder (z : ℝ) : HasDerivAt g (D z) z := by
      have h₁ : HasDerivAt (fun v : ℝ => a + v) 1 z := (hasDerivAt_id z).const_add a
      have h₂ : HasDerivAt (fun v : ℝ => a - v) (-1) z := (hasDerivAt_id z).const_sub a
      have h₂' : HasDerivAt (fun v : ℝ => (a - v) ^ 2) (-(2 * (a - z))) z := by
        convert h₂.pow 2 using 1 <;> norm_num
        <;> ring
      have h₃ := (hasDerivAt_id z).const_mul k
      have hh := ((h₁.rpow_const (Or.inr hpd)).sub (h₂'.rpow_const (Or.inr hp2))).sub h₃
      convert hh using 1
      dsimp [D, q, k]
      rw [habsq (a - z), hco _ (abs_nonneg _)]
      ring
    have hD (z : ℝ) (hz : 0 ≤ z) : 0 ≤ D z := by
      have hterm : (a - z) * |a - z| ^ (p - 2) =
          if z ≤ a then (a - z) ^ q else -((z - a) ^ q) := by
        split_ifs with h
        · rw [abs_of_nonneg (sub_nonneg.mpr h), mul_comm, hstep _ (sub_nonneg.mpr h)]
        · have hza : 0 ≤ z - a := sub_nonneg.mpr (le_of_not_ge h)
          rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)), neg_sub]
          rw [show a - z = -(z - a) by ring, neg_mul, mul_comm, hstep _ hza]
      dsimp only [D]
      rw [hterm]
      apply mul_nonneg (by linarith)
      split_ifs with h
      · have hh := (convexOn_rpow hq).2
          (show a + z ∈ Set.Ici (0 : ℝ) from add_nonneg ha.le hz)
          (show a - z ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr h)
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
        change ((1 / 2) * (a + z) + (1 / 2) * (a - z)) ^ q ≤
          (1 / 2) * (a + z) ^ q + (1 / 2) * (a - z) ^ q at hh
        rw [show (1 / 2) * (a + z) + (1 / 2) * (a - z) = a by ring] at hh
        linarith
      · have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr (le_of_not_ge h))
          (add_nonneg ha.le ha.le) hq
        rw [show z - a + (a + a) = a + z by ring] at hsum
        have hdouble := Real.add_rpow_le_rpow_add ha.le ha.le hq
        linarith
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
        (show ContinuousOn g (Set.Ici (0 : ℝ)) from fun z _ => (hder z).continuousAt.continuousWithinAt)
        (f' := D)
      · exact fun z _ => (hder z).hasDerivWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        exact hD z (le_of_lt (show 0 < z from hz))
    have hh := hmono (show 0 ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr (le_refl (0 : ℝ)))
      (show b ∈ Set.Ici (0 : ℝ) from hb.le) hb.le
    have hg0 : g 0 = 0 := by simp [g, hpower a ha.le]
    rw [hg0] at hh
    dsimp only [g, k, q] at hh
    rw [habsq (a - b), hpower _ (abs_nonneg _)] at hh
    linarith
  let t := (i + a * b) / (2 * a * b)
  have hab : 0 < 2 * a * b := by positivity
  have ht0 : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp hi).1]) hab.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith [(abs_le.mp hi).2])
  have ht : t * (2 * a * b) = i + a * b := by
    dsimp [t]
    field_simp
  have hmix : (1 - t) * (a - b) ^ 2 + t * (a + b) ^ 2 = s := by
    rw [hsq]
    linear_combination 2 * ht
  have hconv := hc.2 (show (a - b) ^ 2 ∈ Set.Ici (0 : ℝ) from sq_nonneg (a - b))
    (show (a + b) ^ 2 ∈ Set.Ici (0 : ℝ) from sq_nonneg (a + b))
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  change ((1 - t) * (a - b) ^ 2 + t * (a + b) ^ 2) ^ (p / 2) ≤
    (1 - t) * ((a - b) ^ 2) ^ (p / 2) + t * ((a + b) ^ 2) ^ (p / 2) at hconv
  rw [hmix, habsq (a - b), hpower _ (abs_nonneg _), hpower _ (add_nonneg ha.le hb.le)] at hconv
  have hbound := mul_le_mul_of_nonneg_left hend (sub_nonneg.mpr ht1)
  have hlinear : p * a ^ (p - 2) * i + (1 - t) * (2 * p * a ^ (p - 1) * b) =
      p * a ^ (p - 1) * b := by
    rw [← hcross]
    linear_combination -(p * a ^ (p - 2)) * ht
  change |‖x + y‖ ^ p - a ^ p - p * a ^ (p - 2) * i| ≤
    (a + b) ^ p - a ^ p - p * a ^ (p - 1) * b
  rw [← hsc, abs_of_nonneg hnonneg]
  linarith
  /- @proof-region region.target-node.session.9ff4405cd3737518 end -/

end Statlib.Imported

