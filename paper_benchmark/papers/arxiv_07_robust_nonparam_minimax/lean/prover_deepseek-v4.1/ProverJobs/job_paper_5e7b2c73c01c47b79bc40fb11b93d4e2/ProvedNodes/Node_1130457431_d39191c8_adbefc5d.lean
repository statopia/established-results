import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem clean_truncated_bernstein_denominator_algebra_d39191c8 : ∀ (V0 t q eta A0 tau p ell D b theta delta1 s s0 M0 Avar : ℝ)
    (hV0 : 0 < V0) (ht : 0 < t) (hq : 0 < q)
    (hq_eq : q = t ^ 2 / V0)
    (hq_le : q ≤ (1 : ℝ) / 36)
    (heta_nonneg : 0 ≤ eta)
    (heta_le : eta ≤ q / (10 : ℝ) ^ 8)
    (hA0_pos : 0 < A0)
    (hA0_le : A0 ≤ (1 : ℝ) / 192)
    (htau : tau = 8 * eta + 96 * A0 * q)
    (hp : p = ((3 : ℝ) / 2) * tau)
    (hell : ell = 2 * Real.sqrt (V0 / tau))
    (hb_eq : b = D / t)
    (hb_nonneg : 0 ≤ b)
    (hb_lt : b < (89 : ℝ) / 100)
    (hdelta1_nonneg : 0 ≤ delta1)
    (hdelta1_lt : delta1 < (11 : ℝ) / 50000)
    (hs : s = 1 - b)
    (hs0 : s0 = s - delta1)
    (htheta : (19 : ℝ) / 20 ≤ theta)
    (hM0 : M0 = ((101 : ℝ) / 100) * ell)
    (hAvar_eq : Avar = V0 - theta * D ^ 2 / p)
    (hAvar_nonneg : 0 ≤ Avar),
    (let r0 : ℝ := tau / q
     let G : ℝ :=
       1 - theta * b ^ 2 / (((3 : ℝ) / 2) * r0)
         + ((101 : ℝ) / 150) * s / Real.sqrt r0
     Avar + M0 * t * s0 / 3 ≤ V0 * G ∧ 0 < G ∧
       16 * A0 * G < s0 ^ 2) := by
  /- @proof-region region.target-node.session.1523cde58adee241 begin -/
  intro V0 t q eta A0 tau p ell D b theta delta1 s s0 M0 Avar
  intro hV0 ht hq hq_eq hq_le heta_nonneg heta_le hA0_pos hA0_le htau hp hell hb_eq hb_nonneg hb_lt hdelta1_nonneg hdelta1_lt hs hs0 htheta hM0 hAvar_eq hAvar_nonneg
  dsimp only
  let r0 : ℝ := tau / q
  let G : ℝ :=
    1 - theta * b ^ 2 / (((3 : ℝ) / 2) * r0)
      + ((101 : ℝ) / 150) * s / Real.sqrt r0
  change Avar + M0 * t * s0 / 3 ≤ V0 * G ∧ 0 < G ∧
    16 * A0 * G < s0 ^ 2
  have hA0q_pos : 0 < A0 * q := mul_pos hA0_pos hq
  have h96A0q_pos : 0 < 96 * A0 * q := by nlinarith [hA0q_pos]
  have htau_pos : 0 < tau := by
    rw [htau]
    linarith [heta_nonneg, h96A0q_pos]
  have hr0_pos : 0 < r0 := by
    dsimp [r0]
    exact div_pos htau_pos hq
  have hsqrt_pos : 0 < Real.sqrt r0 := Real.sqrt_pos.mpr hr0_pos
  have ht_sq : t ^ 2 = V0 * q := by
    rw [hq_eq]
    field_simp [hV0.ne']
  have hD_eq : D = b * t := by
    rw [hb_eq]
    field_simp [ht.ne']
  have hr0_eq : r0 = 8 * eta / q + 96 * A0 := by
    dsimp [r0]
    rw [htau]
    field_simp [hq.ne']
  have heta_div : eta / q ≤ (1 : ℝ) / (10 : ℝ) ^ 8 := by
    rw [div_le_iff₀ hq]
    simpa [div_eq_mul_inv, mul_comm] using heta_le
  have heta_div8 : 8 * (eta / q) ≤ 8 * ((1 : ℝ) / (10 : ℝ) ^ 8) := by
    exact mul_le_mul_of_nonneg_left heta_div (by norm_num : (0 : ℝ) ≤ 8)
  have hA0_bound : 96 * A0 ≤ (1 : ℝ) / 2 := by nlinarith [hA0_le]
  have hr0_lt : r0 < (501 : ℝ) / 1000 := by
    have hr0_alt : r0 = 8 * (eta / q) + 96 * A0 := by
      rw [hr0_eq]
      ring
    rw [hr0_alt]
    have hconst : 8 * ((1 : ℝ) / (10 : ℝ) ^ 8) + (1 : ℝ) / 2 < (501 : ℝ) / 1000 := by
      norm_num
    linarith [heta_div8, hA0_bound, hconst]
  have hsqrt_lt : Real.sqrt r0 < (71 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < (71 : ℝ) / 100)]
    exact lt_trans hr0_lt (by norm_num)
  have hs_pos : 0 < s := by
    rw [hs]
    linarith [hb_lt]
  have hs_gt : (11 : ℝ) / 100 < s := by
    rw [hs]
    linarith [hb_lt]
  have hs_le_one : s ≤ 1 := by
    rw [hs]
    linarith [hb_nonneg]
  have hs0_pos : 0 < s0 := by
    rw [hs0]
    linarith [hs_gt, hdelta1_lt]
  have hs0_le_s : s0 ≤ s := by
    rw [hs0]
    linarith [hdelta1_nonneg]
  have hD_sq : D ^ 2 = b ^ 2 * (V0 * q) := by
    calc
      D ^ 2 = b ^ 2 * t ^ 2 := by
        rw [hD_eq]
        ring
      _ = b ^ 2 * (V0 * q) := by rw [ht_sq]
  have hAvar_rew :
      Avar = V0 * (1 - theta * b ^ 2 / (((3 : ℝ) / 2) * r0)) := by
    rw [hAvar_eq, hp, hD_sq]
    dsimp [r0]
    field_simp [hV0.ne', hq.ne', htau_pos.ne']
  have hsq_ratio :
      (V0 / (Real.sqrt r0 * t)) * (V0 / (Real.sqrt r0 * t)) = V0 / tau := by
    have hden : (Real.sqrt r0 * t) * (Real.sqrt r0 * t) = r0 * t ^ 2 := by
      calc
        (Real.sqrt r0 * t) * (Real.sqrt r0 * t)
            = (Real.sqrt r0 * Real.sqrt r0) * t ^ 2 := by ring
        _ = r0 * t ^ 2 := by rw [Real.mul_self_sqrt hr0_pos.le]
    rw [div_mul_div_comm, hden, ht_sq]
    dsimp [r0]
    field_simp [hV0.ne', hq.ne', htau_pos.ne']
  have htemp : Real.sqrt (V0 / tau) = V0 / (Real.sqrt r0 * t) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (le_of_lt (div_pos hV0 htau_pos))
      (le_of_lt (div_pos hV0 (mul_pos hsqrt_pos ht)))]
    exact hsq_ratio.symm
  have hsqrt_mul_t : Real.sqrt (V0 / tau) * t = V0 / Real.sqrt r0 := by
    rw [htemp]
    field_simp [hsqrt_pos.ne', ht.ne']
  have hsqrt_V_pos : 0 < Real.sqrt (V0 / tau) :=
    Real.sqrt_pos.mpr (div_pos hV0 htau_pos)
  have hM0_alt : M0 = ((101 : ℝ) / 50) * Real.sqrt (V0 / tau) := by
    rw [hM0, hell]
    ring
  have hM0_pos : 0 < M0 := by
    rw [hM0_alt]
    exact mul_pos (by norm_num) hsqrt_V_pos
  have hMterm_eq :
      M0 * t * s0 / 3 = V0 * (((101 : ℝ) / 150) * s0 / Real.sqrt r0) := by
    calc
      M0 * t * s0 / 3
          = ((101 : ℝ) / 150) * (Real.sqrt (V0 / tau) * t) * s0 := by
              rw [hM0, hell]
              ring
      _ = ((101 : ℝ) / 150) * (V0 / Real.sqrt r0) * s0 := by rw [hsqrt_mul_t]
      _ = V0 * (((101 : ℝ) / 150) * s0 / Real.sqrt r0) := by
              field_simp [hsqrt_pos.ne']
  have hM_le :
      V0 * (((101 : ℝ) / 150) * s0 / Real.sqrt r0) ≤
        V0 * (((101 : ℝ) / 150) * s / Real.sqrt r0) := by
    have hnum : ((101 : ℝ) / 150) * s0 ≤ ((101 : ℝ) / 150) * s :=
      mul_le_mul_of_nonneg_left hs0_le_s (by norm_num)
    have hdiv :
        ((101 : ℝ) / 150) * s0 / Real.sqrt r0 ≤
          ((101 : ℝ) / 150) * s / Real.sqrt r0 :=
      div_le_div_of_nonneg_right hnum hsqrt_pos.le
    exact mul_le_mul_of_nonneg_left hdiv hV0.le
  have h1 : Avar + M0 * t * s0 / 3 ≤ V0 * G := by
    rw [hAvar_rew, hMterm_eq]
    calc
      V0 * (1 - theta * b ^ 2 / (((3 : ℝ) / 2) * r0))
            + V0 * (((101 : ℝ) / 150) * s0 / Real.sqrt r0)
          ≤ V0 * (1 - theta * b ^ 2 / (((3 : ℝ) / 2) * r0))
              + V0 * (((101 : ℝ) / 150) * s / Real.sqrt r0) := by
              exact add_le_add le_rfl hM_le
      _ = V0 * G := by
              dsimp [G]
              ring
  have hMterm_pos : 0 < M0 * t * s0 / 3 := by
    have hmul1 : 0 < M0 * t := mul_pos hM0_pos ht
    have hmul2 : 0 < M0 * t * s0 := mul_pos hmul1 hs0_pos
    exact div_pos hmul2 (by norm_num)
  have hden_pos : 0 < Avar + M0 * t * s0 / 3 := by
    linarith [hAvar_nonneg, hMterm_pos]
  have hVG_pos : 0 < V0 * G := lt_of_lt_of_le hden_pos h1
  have hG_pos : 0 < G := by
    by_contra hnot
    have hGle : G ≤ 0 := le_of_not_gt hnot
    have hprod_nonpos : V0 * G ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hV0.le hGle
    linarith
  let Q : ℝ :=
    r0 / 6 - theta * b ^ 2 / 9 + ((101 : ℝ) / 900) * s * Real.sqrt r0
  have hQrel_left :
      (r0 / 6) * (theta * b ^ 2 / (((3 : ℝ) / 2) * r0)) =
        theta * b ^ 2 / 9 := by
    field_simp [hr0_pos.ne']
    ring
  have hQrel_right :
      (r0 / 6) * (((101 : ℝ) / 150) * s / Real.sqrt r0) =
        ((101 : ℝ) / 900) * s * Real.sqrt r0 := by
    calc
      (r0 / 6) * (((101 : ℝ) / 150) * s / Real.sqrt r0)
          = ((Real.sqrt r0 * Real.sqrt r0) / 6) *
              (((101 : ℝ) / 150) * s / Real.sqrt r0) := by
                rw [Real.mul_self_sqrt hr0_pos.le]
      _ = ((101 : ℝ) / 900) * s * Real.sqrt r0 := by
                field_simp [hsqrt_pos.ne']
                norm_num
  have hQrel : Q = (r0 / 6) * G := by
    dsimp [Q, G]
    rw [← hQrel_left, ← hQrel_right]
    have hrhs :
        (r0 / 6) *
            (1 - theta * b ^ 2 / (((3 : ℝ) / 2) * r0) +
              ((101 : ℝ) / 150) * s / Real.sqrt r0)
          = r0 / 6 -
              (r0 / 6) * (theta * b ^ 2 / (((3 : ℝ) / 2) * r0)) +
              (r0 / 6) * (((101 : ℝ) / 150) * s / Real.sqrt r0) := by
      rw [mul_add, mul_sub, mul_one]
    rw [hrhs]
  have hQ_pos : 0 < Q := by
    rw [hQrel]
    exact mul_pos (div_pos hr0_pos (by norm_num)) hG_pos
  have hs0_sq_gt : s ^ 2 - (11 : ℝ) / 25000 < s0 ^ 2 := by
    rw [hs0]
    have h1s_nonneg : 0 ≤ 1 - s := by linarith [hs_le_one]
    have hprod_nonneg : 0 ≤ (1 - s) * delta1 :=
      mul_nonneg h1s_nonneg hdelta1_nonneg
    have hsdelta_le : s * delta1 ≤ delta1 := by nlinarith [hprod_nonneg]
    have hsdelta_lt2 : 2 * s * delta1 < (11 : ℝ) / 25000 := by
      nlinarith [hsdelta_le, hdelta1_lt]
    nlinarith [sq_nonneg delta1, hsdelta_lt2]
  have hr0_six_lt : r0 / 6 < (167 : ℝ) / 2000 := by linarith [hr0_lt]
  have htheta_term_le : -(theta * b ^ 2 / 9) ≤ -(((19 : ℝ) / 180) * b ^ 2) := by
    have hb_sq_nonneg : 0 ≤ b ^ 2 := sq_nonneg b
    have hconst : (19 : ℝ) / 180 ≤ theta / 9 := by linarith [htheta]
    have hmul : ((19 : ℝ) / 180) * b ^ 2 ≤ (theta / 9) * b ^ 2 :=
      mul_le_mul_of_nonneg_right hconst hb_sq_nonneg
    have hmul' : ((19 : ℝ) / 180) * b ^ 2 ≤ theta * b ^ 2 / 9 := by
      calc
        ((19 : ℝ) / 180) * b ^ 2 ≤ (theta / 9) * b ^ 2 := hmul
        _ = theta * b ^ 2 / 9 := by ring
    exact neg_le_neg hmul'
  have hsqrt_term_lt1 :
      ((101 : ℝ) / 900) * s * Real.sqrt r0 <
        ((101 : ℝ) / 900) * s * ((71 : ℝ) / 100) := by
    have h1s : s * Real.sqrt r0 < s * ((71 : ℝ) / 100) :=
      mul_lt_mul_of_pos_left hsqrt_lt hs_pos
    have h2s := mul_lt_mul_of_pos_left h1s (by norm_num : (0 : ℝ) < (101 : ℝ) / 900)
    simpa [mul_assoc] using h2s
  have hsqrt_term_lt2 :
      ((101 : ℝ) / 900) * s * ((71 : ℝ) / 100) < (2 : ℝ) / 25 * s := by
    have hcoef : ((101 : ℝ) / 900) * ((71 : ℝ) / 100) < (2 : ℝ) / 25 := by
      norm_num
    have h := mul_lt_mul_of_pos_right hcoef hs_pos
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hQ_upper_b :
      Q < (167 : ℝ) / 2000 + (2 : ℝ) / 25 * s - ((19 : ℝ) / 180) * b ^ 2 := by
    dsimp [Q]
    linarith [hr0_six_lt, htheta_term_le, hsqrt_term_lt1, hsqrt_term_lt2]
  have hb_eq_one_minus_s : b = 1 - s := by linarith [hs]
  have hQ_upper :
      Q < (167 : ℝ) / 2000 + (2 : ℝ) / 25 * s -
        ((19 : ℝ) / 180) * (1 - s) ^ 2 := by
    simpa [hb_eq_one_minus_s] using hQ_upper_b
  have hquad_pos :
      0 < s ^ 2 - (11 : ℝ) / 25000 -
        ((167 : ℝ) / 2000 + (2 : ℝ) / 25 * s -
          ((19 : ℝ) / 180) * (1 - s) ^ 2) := by
    have hquad_rewrite :
        s ^ 2 - (11 : ℝ) / 25000 -
            ((167 : ℝ) / 2000 + (2 : ℝ) / 25 * s -
              ((19 : ℝ) / 180) * (1 - s) ^ 2)
          = ((199 : ℝ) / 180) * s ^ 2 - ((131 : ℝ) / 450) * s +
              (48635 : ℝ) / 2250000 := by
      ring
    rw [hquad_rewrite]
    have hcomplete :
        ((199 : ℝ) / 180) * s ^ 2 - ((131 : ℝ) / 450) * s +
            (48635 : ℝ) / 2250000
          = ((199 : ℝ) / 180) * (s - (131 : ℝ) / 995) ^ 2 +
            (24397 : ℝ) / 9950000 := by
      ring
    rw [hcomplete]
    have hsq : 0 ≤ (s - (131 : ℝ) / 995) ^ 2 := sq_nonneg _
    have hmain :
        0 ≤ ((199 : ℝ) / 180) * (s - (131 : ℝ) / 995) ^ 2 :=
      mul_nonneg (by norm_num) hsq
    have hc : (0 : ℝ) < (24397 : ℝ) / 9950000 := by norm_num
    linarith
  have hQ_lt_sdiff : Q < s ^ 2 - (11 : ℝ) / 25000 := by
    linarith [hQ_upper, hquad_pos]
  have hQ_lt_s0sq : Q < s0 ^ 2 := lt_trans hQ_lt_sdiff hs0_sq_gt
  have hf_le_one : 96 * A0 * q / tau ≤ 1 := by
    rw [div_le_one htau_pos]
    linarith [heta_nonneg, htau]
  have hfQ : (96 * A0 * q / tau) * Q = 16 * A0 * G := by
    rw [hQrel]
    dsimp [r0]
    field_simp [hq.ne', htau_pos.ne']
    ring
  have hfQ_le_Q : (96 * A0 * q / tau) * Q ≤ Q := by
    have h := mul_le_mul_of_nonneg_right hf_le_one hQ_pos.le
    simpa using h
  have h3 : 16 * A0 * G < s0 ^ 2 := by
    have hle : 16 * A0 * G ≤ Q := by
      rw [← hfQ]
      exact hfQ_le_Q
    exact lt_of_le_of_lt hle hQ_lt_s0sq
  exact ⟨h1, hG_pos, h3⟩
  /- @proof-region region.target-node.session.1523cde58adee241 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

