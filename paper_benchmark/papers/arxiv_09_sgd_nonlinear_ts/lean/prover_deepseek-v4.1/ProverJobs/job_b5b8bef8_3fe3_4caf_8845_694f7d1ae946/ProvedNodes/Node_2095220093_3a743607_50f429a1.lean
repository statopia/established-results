import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem power_bound_between_1_2_3a743607 : ∀ {d : ℕ} (hd : 0 < d)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (x y : Vec d),
    0 ≤ ‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * inner ℝ x y ∧
      ‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * inner ℝ x y
        ≤ (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p := by
  /- @proof-region region.target-node.session.6f2f474f9c06f29b begin -/
  intro d hd p hp1 hp2 x y
  have hlow : 0 ≤ ‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * inner ℝ x y := by
    by_cases hx0 : ‖x‖ = 0
    · have hx : x = 0 := norm_eq_zero.mp hx0
      subst x
      have hzero : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith : p ≠ 0)
      simp [hzero, Real.rpow_nonneg (norm_nonneg y) p]
    · set a : ℝ := ‖x‖ with ha_def
      set z : ℝ := ‖x + y‖ with hz_def
      have ha : 0 < a := lt_of_le_of_ne (by simpa [ha_def] using norm_nonneg x) (Ne.symm hx0)
      have hz : 0 ≤ z := by simpa [hz_def] using norm_nonneg (x + y)
      have hza_nonneg : 0 ≤ z / a := div_nonneg hz (le_of_lt ha)
      have hs : -1 ≤ z / a - 1 := by linarith
      have ht : 1 + p * (z / a - 1) ≤ (z / a) ^ p := by
        have h0 := one_add_mul_self_le_rpow_one_add hs (le_of_lt hp1)
        have hbase : 1 + (z / a - 1) = z / a := by ring
        simpa [hbase] using h0
      have hpow_mul : a ^ p * (z / a) ^ p = z ^ p := by
        rw [← Real.mul_rpow (le_of_lt ha) hza_nonneg]
        congr 1
        field_simp [ha.ne']
      have ht' : a ^ p * (1 + p * (z / a - 1)) ≤ z ^ p := by
        rw [← hpow_mul]
        exact mul_le_mul_of_nonneg_left ht (le_of_lt (Real.rpow_pos_of_pos ha p))
      have hinner : inner ℝ x x + inner ℝ x y ≤ a * z := by
        have h1 : inner ℝ x (x + y) ≤ a * z := by
          have h2 := (abs_le.mp (abs_real_inner_le_norm x (x + y))).2
          simpa [ha_def, hz_def] using h2
        simpa [inner_add_right, real_inner_self_eq_norm_sq, ha_def] using h1
      have hinner' : a ^ 2 + inner ℝ x y ≤ a * z := by
        simpa [ha_def] using hinner
      have hrimp : 0 < a ^ (p - 2) := Real.rpow_pos_of_pos ha (p - 2)
      have hp_pos : 0 < p := by linarith
      have hmul := mul_le_mul_of_nonneg_left hinner' (le_of_lt (mul_pos hp_pos hrimp))
      have hmul' : p * a ^ p + p * a ^ (p - 2) * inner ℝ x y ≤ p * a ^ (p - 1) * z := by
        have h1 : p * a ^ (p - 2) * (a ^ 2 + inner ℝ x y)
            = p * a ^ p + p * a ^ (p - 2) * inner ℝ x y := by
          have ha2 : a ^ (p - 2) * a ^ 2 = a ^ p := by
            rw [← Real.rpow_two a, ← Real.rpow_add ha]
            congr 1
            ring
          calc
            p * a ^ (p - 2) * (a ^ 2 + inner ℝ x y)
                = p * a ^ (p - 2) * a ^ 2 + p * a ^ (p - 2) * inner ℝ x y := by
              rw [mul_add]
            _ = p * (a ^ (p - 2) * a ^ 2) + p * a ^ (p - 2) * inner ℝ x y := by
              rw [mul_assoc]
            _ = p * a ^ p + p * a ^ (p - 2) * inner ℝ x y := by
              rw [ha2]
        have h2 : p * a ^ (p - 2) * (a * z) = p * a ^ (p - 1) * z := by
          have ha1 : a ^ (p - 2) * a = a ^ (p - 1) := by
            have h := Real.rpow_add ha (p - 2) 1
            have h' : a ^ (p - 1) = a ^ (p - 2) * a := by
              simpa [Real.rpow_one, show p - 2 + 1 = p - 1 by ring] using h
            exact h'.symm
          calc
            p * a ^ (p - 2) * (a * z) = p * (a ^ (p - 2) * a) * z := by ring
            _ = p * a ^ (p - 1) * z := by rw [ha1]
        rwa [h1, h2] at hmul
      have ht'' : a ^ p + p * a ^ (p - 2) * inner ℝ x y
          ≤ a ^ p * (1 + p * (z / a - 1)) := by
        have hza_eq : z = a * (z / a) := by field_simp [ha.ne']
        have hreg : a ^ p * (1 + p * (z / a - 1))
            = (1 - p) * a ^ p + p * a ^ (p - 1) * z := by
          have hdivpow : a ^ (p - 1) = a ^ p / a := by
            have h := Real.rpow_sub ha p 1
            simpa [Real.rpow_one] using h
          rw [hza_eq, hdivpow]
          field_simp [ha.ne']
          ring
        rw [hreg]
        linarith
      have hfin : a ^ p + p * a ^ (p - 2) * inner ℝ x y ≤ z ^ p := le_trans ht'' ht'
      rw [ha_def, hz_def] at hfin
      linarith
  have hup : ‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * inner ℝ x y
      ≤ (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p := by
    by_cases hy0 : y = 0
    · subst y
      have hpne : p ≠ 0 := by linarith
      have hz2 : p - 2 ≠ 0 := by linarith
      simp [Real.zero_rpow hpne, Real.zero_rpow hz2]
    by_cases hx0 : x = 0
    · subst x
      have hpne : p ≠ 0 := by linarith
      have hzero : (0 : ℝ) ^ p = 0 := Real.zero_rpow hpne
      have hzero2 : (0 : ℝ) ^ (p - 2) = 0 := Real.zero_rpow (by linarith : p - 2 ≠ 0)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - p) :=
        Real.one_le_rpow (by norm_num) (by linarith : 0 ≤ 2 - p)
      have hnonneg : 0 ≤ ‖y‖ ^ p := Real.rpow_nonneg (norm_nonneg y) p
      have hmul : ‖y‖ ^ p ≤ (2 : ℝ) ^ (2 - p) * ‖y‖ ^ p := by
        simpa using mul_le_mul_of_nonneg_right h2 hnonneg
      simpa [hzero, hzero2] using hmul
    have hEllBound : ∀ x : ℝ, 0 < x → x < 1 →
        (1 - x) ^ p - x ^ p + p * x ^ (p - 1) < (2 : ℝ) ^ (2 - p) := by
      have hpin := ext_pinelis_2015_proposition_1_8_parts_i_and_v_6515c10a p hp1 hp2
      rcases hpin with ⟨hfirst, hsecond⟩
      rcases hfirst with ⟨xp, hroot, hxp0, hxp1, huniq, hinc, hdec, hmax⟩
      dsimp only at hsecond
      rcases hsecond with ⟨hcrit, hall⟩
      intro t ht0 ht1
      exact (hall t ht0 ht1 xp hxp0 hxp1 hroot).2
    have hconcave : ∀ q q0 : ℝ, 0 ≤ q → 0 < q0 →
        q ^ (p / 2) ≤ q0 ^ (p / 2) + (p / 2) * q0 ^ (p / 2 - 1) * (q - q0) := by
      intro q q0 hq hq0
      set s : ℝ := (q - q0) / q0 with hs_def
      have hs : -1 ≤ s := by
        have hqdiv : 0 ≤ q / q0 := div_nonneg hq (le_of_lt hq0)
        have hEq : s = q / q0 - 1 := by
          rw [hs_def]
          field_simp [hq0.ne']
        rw [hEq]
        linarith
      have hmain : (1 + s) ^ (p / 2) ≤ 1 + (p / 2) * s :=
        rpow_one_add_le_one_add_mul_self hs (by linarith : 0 ≤ p / 2)
          (by linarith : p / 2 ≤ 1)
      have hqdiv_nonneg : 0 ≤ q / q0 := div_nonneg hq (le_of_lt hq0)
      have h1s : 1 + s = q / q0 := by
        rw [hs_def]
        field_simp [hq0.ne']
        ring
      have hqeq : q0 * (q / q0) = q := by field_simp [hq0.ne']
      have hpow_eq : q ^ (p / 2) = q0 ^ (p / 2) * (q / q0) ^ (p / 2) := by
        calc
          q ^ (p / 2) = (q0 * (q / q0)) ^ (p / 2) := by rw [hqeq]
          _ = q0 ^ (p / 2) * (q / q0) ^ (p / 2) :=
            Real.mul_rpow (le_of_lt hq0) hqdiv_nonneg
      have hmul := mul_le_mul_of_nonneg_left hmain
        (Real.rpow_nonneg (le_of_lt hq0) (p / 2))
      rw [← h1s] at hpow_eq
      have hdivpow : q0 ^ (p / 2 - 1) = q0 ^ (p / 2) / q0 := by
        have h := Real.rpow_sub hq0 (p / 2) 1
        simpa [Real.rpow_one] using h
      have hright : q0 ^ (p / 2) * (1 + (p / 2) * s)
          = q0 ^ (p / 2) + (p / 2) * q0 ^ (p / 2 - 1) * (q - q0) := by
        rw [hs_def]
        calc
          q0 ^ (p / 2) * (1 + (p / 2) * ((q - q0) / q0))
              = q0 ^ (p / 2) + (p / 2) * (q0 ^ (p / 2) / q0) * (q - q0) := by
                field_simp [hq0.ne']
          _ = q0 ^ (p / 2) + (p / 2) * q0 ^ (p / 2 - 1) * (q - q0) := by
                rw [← hdivpow]
      calc
        q ^ (p / 2) = q0 ^ (p / 2) * (1 + s) ^ (p / 2) := hpow_eq
        _ ≤ q0 ^ (p / 2) * (1 + (p / 2) * s) := hmul
        _ = q0 ^ (p / 2) + (p / 2) * q0 ^ (p / 2 - 1) * (q - q0) := hright
    have hscalar : ∀ w r : ℝ, 0 < w → -1 ≤ r → r ≤ 1 →
        (w ^ 2 + 1 + 2 * w * r) ^ (p / 2) - w ^ p - p * w ^ (p - 1) * r
          ≤ (2 : ℝ) ^ (2 - p) := by
      intro w r hw hrlo hrhi
      have hq_nonneg : 0 ≤ w ^ 2 + 1 + 2 * w * r := by
        have hrprod : 0 ≤ (1 - r) * (1 + r) :=
          mul_nonneg (by linarith) (by linarith)
        have hsq : 0 ≤ (w + r) ^ 2 := sq_nonneg (w + r)
        have h2 : 0 ≤ 1 - r ^ 2 := by nlinarith
        nlinarith
      have hpm2_eq_inv : ∀ x : ℝ, 0 < x → x ^ (p - 2) = (x⁻¹) ^ (2 - p) := by
        intro x hx
        calc
          x ^ (p - 2) = x ^ (-(2 - p)) := by
            congr 1
            ring
          _ = (x ^ (2 - p))⁻¹ := Real.rpow_neg (le_of_lt hx) (2 - p)
          _ = (x⁻¹) ^ (2 - p) := (Real.inv_rpow (le_of_lt hx) (2 - p)).symm
      have hwstep : w ^ (p - 2) * w = w ^ (p - 1) := by
        have h := Real.rpow_add hw (p - 2) 1
        have h' : w ^ (p - 1) = w ^ (p - 2) * w := by
          simpa [Real.rpow_one, show p - 2 + 1 = p - 1 by ring] using h
        exact h'.symm
      by_cases hwge : (1 / 2 : ℝ) ≤ w
      · have hw2pos : 0 < w ^ 2 := by positivity
        have hwq : (w ^ 2) ^ (p / 2) = w ^ p := by
          rw [← Real.rpow_two w, ← Real.rpow_mul (le_of_lt hw) (2 : ℝ) (p / 2)]
          congr 1
          ring
        have hwexp : (w ^ 2) ^ (p / 2 - 1) = w ^ (p - 2) := by
          rw [← Real.rpow_two w, ← Real.rpow_mul (le_of_lt hw) (2 : ℝ) (p / 2 - 1)]
          congr 1
          ring
        have ht := hconcave (w ^ 2 + 1 + 2 * w * r) (w ^ 2) hq_nonneg hw2pos
        have hdiff : (w ^ 2 + 1 + 2 * w * r) - w ^ 2 = 1 + 2 * w * r := by ring
        rw [hdiff, hwq, hwexp] at ht
        have hpsi : (w ^ 2 + 1 + 2 * w * r) ^ (p / 2) - w ^ p
            - p * w ^ (p - 1) * r ≤ (p / 2) * w ^ (p - 2) := by
          have hEq : w ^ p + (p / 2) * w ^ (p - 2) * (1 + 2 * w * r)
              = w ^ p + (p / 2) * w ^ (p - 2) + p * w ^ (p - 1) * r := by
            set A : ℝ := w ^ (p - 2) with hA
            have hAstep : A * w = w ^ (p - 1) := by
              rw [hA]
              exact hwstep
            calc
              w ^ p + (p / 2) * A * (1 + 2 * w * r)
                  = w ^ p + (p / 2) * A + p * (A * w) * r := by ring
              _ = w ^ p + (p / 2) * A + p * w ^ (p - 1) * r := by rw [hAstep]
          rw [hEq] at ht
          linarith
        have hpow_le : w ^ (p - 2) ≤ (2 : ℝ) ^ (2 - p) := by
          have hinv_le : w⁻¹ ≤ 2 := by
            rw [inv_eq_one_div]
            exact (div_le_iff₀ hw).mpr (by linarith)
          have hrpow := Real.rpow_le_rpow (inv_nonneg.mpr (le_of_lt hw)) hinv_le
            (by linarith : 0 ≤ 2 - p)
          simpa [hpm2_eq_inv w hw] using hrpow
        have hpow_pos : 0 < w ^ (p - 2) := Real.rpow_pos_of_pos hw (p - 2)
        have hhalf_le : p / 2 ≤ 1 := by linarith
        have hhalf_mul := mul_le_mul_of_nonneg_right hhalf_le (le_of_lt hpow_pos)
        have hfinal : (p / 2) * w ^ (p - 2) ≤ (2 : ℝ) ^ (2 - p) := by
          have : (p / 2) * w ^ (p - 2) ≤ 1 * w ^ (p - 2) := hhalf_mul
          have h1 : w ^ (p - 2) ≤ (2 : ℝ) ^ (2 - p) := hpow_le
          nlinarith
        exact le_trans hpsi hfinal
      · have hwlt : w < 1 / 2 := lt_of_not_ge hwge
        have h1mwpos : 0 < 1 - w := by linarith
        have hq1pos : 0 < (1 - w) ^ 2 := by positivity
        have hq_q1 : ((1 - w) ^ 2) ^ (p / 2) = (1 - w) ^ p := by
          rw [← Real.rpow_two (1 - w),
            ← Real.rpow_mul (le_of_lt h1mwpos) (2 : ℝ) (p / 2)]
          congr 1
          ring
        have hq1exp : ((1 - w) ^ 2) ^ (p / 2 - 1) = (1 - w) ^ (p - 2) := by
          rw [← Real.rpow_two (1 - w),
            ← Real.rpow_mul (le_of_lt h1mwpos) (2 : ℝ) (p / 2 - 1)]
          congr 1
          ring
        have ht := hconcave (w ^ 2 + 1 + 2 * w * r) ((1 - w) ^ 2) hq_nonneg hq1pos
        have hdiff : (w ^ 2 + 1 + 2 * w * r) - (1 - w) ^ 2 = 2 * w * (r + 1) := by
          ring
        rw [hdiff, hq_q1, hq1exp] at ht
        have ht2 : (w ^ 2 + 1 + 2 * w * r) ^ (p / 2)
            ≤ (1 - w) ^ p + p * w * (1 - w) ^ (p - 2) * (r + 1) := by
          have hEq : (p / 2) * (1 - w) ^ (p - 2) * (2 * w * (r + 1))
              = p * w * (1 - w) ^ (p - 2) * (r + 1) := by ring
          rw [hEq] at ht
          exact ht
        have hB_le_A : (1 - w) ^ (p - 2) ≤ w ^ (p - 2) := by
          have hinv_le : (1 - w)⁻¹ ≤ w⁻¹ := by
            field_simp [hw.ne', h1mwpos.ne']
            linarith
          calc
            (1 - w) ^ (p - 2) = ((1 - w)⁻¹) ^ (2 - p) :=
              hpm2_eq_inv (1 - w) h1mwpos
            _ ≤ (w⁻¹) ^ (2 - p) :=
              Real.rpow_le_rpow (inv_nonneg.mpr (le_of_lt h1mwpos)) hinv_le
                (by linarith : 0 ≤ 2 - p)
            _ = w ^ (p - 2) := (hpm2_eq_inv w hw).symm
        have hpsi_le_ell : (w ^ 2 + 1 + 2 * w * r) ^ (p / 2) - w ^ p
            - p * w ^ (p - 1) * r
            ≤ (1 - w) ^ p - w ^ p + p * w ^ (p - 1) := by
          set A : ℝ := w ^ (p - 2) with hA
          set B : ℝ := (1 - w) ^ (p - 2) with hB
          have hAstep : A * w = w ^ (p - 1) := by
            rw [hA]
            exact hwstep
          have hAB : 0 ≤ A - B := sub_nonneg.mpr (by
            rw [hA, hB]
            exact hB_le_A)
          have hprod_nonneg : 0 ≤ p * w * (A - B) * (r + 1) := by
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) (le_of_lt hw)) hAB)
              (by linarith : 0 ≤ r + 1)
          have hcompare : (1 - w) ^ p + p * w * B * (r + 1) - w ^ p
              - p * w ^ (p - 1) * r
              ≤ (1 - w) ^ p - w ^ p + p * w ^ (p - 1) := by
            have hdiff_eq : ((1 - w) ^ p - w ^ p + p * w ^ (p - 1))
                - ((1 - w) ^ p + p * w * B * (r + 1) - w ^ p
                  - p * w ^ (p - 1) * r)
                = p * w * (A - B) * (r + 1) := by
              rw [← hAstep]
              ring
            linarith
          have h2le : (1 - w) ^ p + p * w * (1 - w) ^ (p - 2) * (r + 1)
              - w ^ p - p * w ^ (p - 1) * r
              ≤ (1 - w) ^ p - w ^ p + p * w ^ (p - 1) := by
            simpa [hB] using hcompare
          linarith
        exact le_of_lt (lt_of_le_of_lt hpsi_le_ell (hEllBound w hw (by linarith)))
    set a : ℝ := ‖x‖ with ha_def
    set b : ℝ := ‖y‖ with hb_def
    have ha : 0 < a := by simpa [ha_def] using norm_pos_iff.mpr hx0
    have hb : 0 < b := by simpa [hb_def] using norm_pos_iff.mpr hy0
    set w : ℝ := a / b with hw_def
    set r : ℝ := inner ℝ x y / (a * b) with hr_def
    have habpos : 0 < a * b := mul_pos ha hb
    have hw : 0 < w := by
      rw [hw_def]
      exact div_pos ha hb
    have ha_eq : a = w * b := by
      rw [hw_def]
      field_simp [hb.ne']
    have hinner_eq : inner ℝ x y = r * (a * b) := by
      rw [hr_def]
      field_simp [habpos.ne']
    have hr_abs : |r| ≤ 1 := by
      rw [hr_def, abs_div, abs_of_pos habpos]
      exact (div_le_iff₀ habpos).mpr
        (by simpa [ha_def, hb_def] using abs_real_inner_le_norm x y)
    have hrb := abs_le.mp hr_abs
    have hQ_nonneg : 0 ≤ w ^ 2 + 1 + 2 * w * r := by
      have hrprod : 0 ≤ (1 - r) * (1 + r) :=
        mul_nonneg (by linarith [hrb.1]) (by linarith [hrb.2])
      have hsq : 0 ≤ (w + r) ^ 2 := sq_nonneg (w + r)
      have h2 : 0 ≤ 1 - r ^ 2 := by nlinarith
      nlinarith
    have hinner_wb : inner ℝ x y = r * w * b ^ 2 := by
      calc
        inner ℝ x y = r * (a * b) := hinner_eq
        _ = r * ((w * b) * b) := by rw [ha_eq]
        _ = r * w * b ^ 2 := by ring
    have hnorm_sq_factor : ‖x + y‖ ^ 2
        = b ^ 2 * (w ^ 2 + 1 + 2 * w * r) := by
      calc
        ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 :=
          norm_add_sq_real x y
        _ = a ^ 2 + 2 * inner ℝ x y + b ^ 2 := by
          rw [← ha_def, ← hb_def]
        _ = (w * b) ^ 2 + 2 * (r * w * b ^ 2) + b ^ 2 := by
          rw [ha_eq, hinner_wb]
        _ = b ^ 2 * (w ^ 2 + 1 + 2 * w * r) := by ring
    have hb2pow : (b ^ 2) ^ (p / 2) = b ^ p := by
      rw [← Real.rpow_two b, ← Real.rpow_mul (le_of_lt hb) (2 : ℝ) (p / 2)]
      congr 1
      ring
    have hnorm2pow : (‖x + y‖ ^ 2) ^ (p / 2) = ‖x + y‖ ^ p := by
      rw [← Real.rpow_two (‖x + y‖),
        ← Real.rpow_mul (norm_nonneg (x + y)) (2 : ℝ) (p / 2)]
      congr 1
      ring
    have hnormpow : ‖x + y‖ ^ p
        = b ^ p * (w ^ 2 + 1 + 2 * w * r) ^ (p / 2) := by
      calc
        ‖x + y‖ ^ p = (‖x + y‖ ^ 2) ^ (p / 2) := hnorm2pow.symm
        _ = (b ^ 2 * (w ^ 2 + 1 + 2 * w * r)) ^ (p / 2) := by
          rw [hnorm_sq_factor]
        _ = (b ^ 2) ^ (p / 2) * (w ^ 2 + 1 + 2 * w * r) ^ (p / 2) :=
          Real.mul_rpow (sq_nonneg b) hQ_nonneg
        _ = b ^ p * (w ^ 2 + 1 + 2 * w * r) ^ (p / 2) := by
          rw [hb2pow]
    have ha_pow_factor : a ^ p = b ^ p * w ^ p := by
      calc
        a ^ p = (w * b) ^ p := by rw [ha_eq]
        _ = w ^ p * b ^ p := Real.mul_rpow (le_of_lt hw) (le_of_lt hb)
        _ = b ^ p * w ^ p := by ring
    have hwstep : w ^ (p - 2) * w = w ^ (p - 1) := by
      have h := Real.rpow_add hw (p - 2) 1
      have h' : w ^ (p - 1) = w ^ (p - 2) * w := by
        simpa [Real.rpow_one, show p - 2 + 1 = p - 1 by ring] using h
      exact h'.symm
    have hbstep : b ^ (p - 2) * b ^ 2 = b ^ p := by
      rw [← Real.rpow_two b, ← Real.rpow_add hb]
      congr 1
      ring
    have hcross_factor : p * a ^ (p - 2) * inner ℝ x y
        = b ^ p * (p * w ^ (p - 1) * r) := by
      have haexp : a ^ (p - 2) = w ^ (p - 2) * b ^ (p - 2) := by
        calc
          a ^ (p - 2) = (w * b) ^ (p - 2) := by rw [ha_eq]
          _ = w ^ (p - 2) * b ^ (p - 2) :=
            Real.mul_rpow (le_of_lt hw) (le_of_lt hb)
      rw [haexp, hinner_wb]
      set A : ℝ := w ^ (p - 2) with hA
      set B : ℝ := b ^ (p - 2) with hB
      have hAstep : A * w = w ^ (p - 1) := by
        rw [hA]
        exact hwstep
      have hBstep : B * b ^ 2 = b ^ p := by
        rw [hB]
        exact hbstep
      calc
        p * (A * B) * (r * w * b ^ 2)
            = p * ((A * w) * (B * b ^ 2)) * r := by ring
        _ = p * (w ^ (p - 1) * b ^ p) * r := by rw [hAstep, hBstep]
        _ = b ^ p * (p * w ^ (p - 1) * r) := by ring
    have hEfactor : ‖x + y‖ ^ p - a ^ p - p * a ^ (p - 2) * inner ℝ x y
        = b ^ p * ((w ^ 2 + 1 + 2 * w * r) ^ (p / 2) - w ^ p
          - p * w ^ (p - 1) * r) := by
      rw [hnormpow, ha_pow_factor, hcross_factor]
      ring
    have hscalarbound := hscalar w r hw hrb.1 hrb.2
    have hscalarmul := mul_le_mul_of_nonneg_left hscalarbound
      (Real.rpow_nonneg (le_of_lt hb) p)
    rw [hEfactor]
    calc
      b ^ p * ((w ^ 2 + 1 + 2 * w * r) ^ (p / 2) - w ^ p
          - p * w ^ (p - 1) * r)
          ≤ b ^ p * (2 : ℝ) ^ (2 - p) := hscalarmul
      _ = (2 : ℝ) ^ (2 - p) * b ^ p := by ring
  exact ⟨hlow, hup⟩
  /- @proof-region region.target-node.session.6f2f474f9c06f29b end -/

end Statlib.Imported

