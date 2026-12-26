import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
theorem statopia_math_node_1069883983_3dcb641b : ∀ (p omega : ℝ)
    (hp_lo : 1 < p) (hp_hi : p < 2)
    (homega_lo : 0 < omega) (homega_hi : omega < 1 / 2),
    let psi (r : ℝ) : ℝ :=
      (omega ^ (2 : ℕ) + 1 + 2 * omega * r) ^ (p / 2) -
        omega ^ p - p * omega ^ (p - 1) * r
    sSup (psi '' Set.Icc (-1 : ℝ) 1) = psi (-1) ∧
      psi (-1) = (1 - omega) ^ p - omega ^ p + p * omega ^ (p - 1) ∧
      (1 - omega) ^ p - omega ^ p + p * omega ^ (p - 1) ≤ (2 : ℝ) ^ (2 - p) := by
  /- @proof-region region.external.a233ed25e4003fe9919a7a714477f535 begin -/
  intro p omega hp_lo hp_hi homega_lo homega_hi
  let B (r : ℝ) := omega ^ (2 : ℕ) + 1 + 2 * omega * r
  let psi (r : ℝ) := B r ^ (p / 2) - omega ^ p - p * omega ^ (p - 1) * r
  change sSup (psi '' Set.Icc (-1 : ℝ) 1) = psi (-1) ∧ _
  have hB (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) : omega ^ (2 : ℕ) < B r := by
    dsimp [B]
    nlinarith [mul_nonneg homega_lo.le (show 0 ≤ r + 1 by linarith [hr.1])]
  have hpsi (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
      HasDerivAt psi (2 * omega * (p / 2) * B r ^ (p / 2 - 1) -
        p * omega ^ (p - 1) * 1) r := by
    have hd : HasDerivAt B (2 * omega * 1) r :=
      ((hasDerivAt_id r).const_mul (2 * omega)).const_add (omega ^ (2 : ℕ) + 1)
    have hbpos : 0 < B r := lt_of_le_of_lt (sq_nonneg omega) (hB r hr)
    simpa only [mul_one] using ((hd.rpow_const (Or.inl hbpos.ne')).sub_const (omega ^ p)).sub
      ((hasDerivAt_id r).const_mul (p * omega ^ (p - 1)))
  have hpow (x : ℝ) (hx : 0 ≤ x) (y : ℝ) :
      (x ^ (2 : ℕ)) ^ y = x ^ (2 * y) := by
    rw [Real.rpow_mul hx]
    norm_cast
  have hanti : AntitoneOn psi (Set.Icc (-1 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro r hr
      exact (hpsi r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hpsi r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hpsi r hr').deriv]
      have hs : 0 < omega ^ (2 : ℕ) := by positivity
      have hle := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos
        (show p / 2 - 1 ≤ 0 by linarith) hs (hs.trans (hB r hr')) (hB r hr').le
      change B r ^ (p / 2 - 1) ≤ (omega ^ (2 : ℕ)) ^ (p / 2 - 1) at hle
      rw [hpow _ homega_lo.le, show 2 * (p / 2 - 1) = (p - 1) - 1 by ring] at hle
      have hw := Real.rpow_add_one homega_lo.ne' ((p - 1) - 1)
      rw [show (p - 1) - 1 + 1 = p - 1 by ring] at hw
      rw [hw]
      have hm := mul_nonneg (show 0 ≤ p * omega by positivity) (sub_nonneg.mpr hle)
      linarith only [show p * omega * (omega ^ ((p - 1) - 1) - B r ^ (p / 2 - 1)) =
        -(2 * omega * (p / 2) * B r ^ (p / 2 - 1) - p * (omega ^ ((p - 1) - 1) * omega) * 1) by ring, hm]
  have hleft : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hmax : IsGreatest (psi '' Set.Icc (-1 : ℝ) 1) (psi (-1)) := by
    refine ⟨⟨-1, hleft, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hanti hleft hr hr.1
  refine ⟨hmax.csSup_eq, ?_, ?_⟩
  · change B (-1) ^ (p / 2) - omega ^ p - p * omega ^ (p - 1) * (-1) = _
    rw [show B (-1) = (1 - omega) ^ (2 : ℕ) by dsimp [B]; ring,
      hpow _ (by linarith : 0 ≤ 1 - omega), show 2 * (p / 2) = p by ring]
    ring
  · let q := p - 1
    let C := (2 : ℝ) ^ (1 - q)
    have hq0 : 0 < q := by dsimp [q]; linarith
    have hq1 : q ≤ 1 := by dsimp [q]; linarith
    have hC : 1 ≤ C := by
      dsimp only [C]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 0 ≤ 1 - q by linarith)
    have hCscale (t : ℝ) (ht : 0 ≤ t) : C * t ^ q = 2 * (t / 2) ^ q := by
      have ht' : t ^ q = (2 : ℝ) ^ q * (t / 2) ^ q := by
        conv_lhs => rw [show t = 2 * (t / 2) by ring]
        exact Real.mul_rpow (by norm_num) (by positivity)
      have htwo : C * (2 : ℝ) ^ q = 2 := by
        change (2 : ℝ) ^ (1 - q) * (2 : ℝ) ^ q = 2
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
          show 1 - q + q = 1 by ring, Real.rpow_one]
      calc
        C * t ^ q = (C * (2 : ℝ) ^ q) * (t / 2) ^ q := by rw [mul_assoc, ← ht']
        _ = _ := by rw [htwo]
    have hsub (t : ℝ) (ht : 0 ≤ t) (htw : t ≤ omega) :
        omega ^ q ≤ (omega - t) ^ q + C * t ^ q := by
      let a : NNReal := ⟨omega - t, sub_nonneg.mpr htw⟩
      let b : NNReal := ⟨t, ht⟩
      have h := NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_add_rpow a b hq0.le hq1)
      simp only [NNReal.coe_add, NNReal.coe_rpow] at h
      change (omega - t + t) ^ q ≤ (omega - t) ^ q + t ^ q at h
      rw [sub_add_cancel] at h
      have hm := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht q)
      linarith only [h, hm]
    have hadd (t : ℝ) (ht : omega ≤ t) :
        omega ^ q + (t - omega) ^ q ≤ C * t ^ q := by
      have h := (Real.concaveOn_rpow hq0.le hq1).2
        (show omega ∈ Set.Ici (0 : ℝ) from homega_lo.le)
        (show t - omega ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr ht)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      change 1 / 2 * omega ^ q + 1 / 2 * (t - omega) ^ q ≤
        (1 / 2 * omega + 1 / 2 * (t - omega)) ^ q at h
      rw [show 1 / 2 * omega + 1 / 2 * (t - omega) = t / 2 by ring] at h
      rw [hCscale t (homega_lo.le.trans ht)]
      linarith only [h]
    let L (t : ℝ) := (omega - t) ^ p - omega ^ p + p * omega ^ q * t - C * t ^ p
    let R (t : ℝ) := (t - omega) ^ p - omega ^ p + p * omega ^ q * t - C * t ^ p
    have hl (t : ℝ) : HasDerivAt L
        (-1 * p * (omega - t) ^ q + p * omega ^ q * 1 - C * (1 * p * t ^ q)) t := by
      have hd : HasDerivAt (fun x : ℝ => omega - x) (-1) t :=
        (hasDerivAt_id t).const_sub omega
      exact (((hd.rpow_const (Or.inr hp_lo.le)).sub_const (omega ^ p)).add
        ((hasDerivAt_id t).const_mul (p * omega ^ q))).sub
        (((hasDerivAt_id t).rpow_const (Or.inr hp_lo.le)).const_mul C)
    have hr (t : ℝ) : HasDerivAt R
        (1 * p * (t - omega) ^ q + p * omega ^ q * 1 - C * (1 * p * t ^ q)) t := by
      have hd : HasDerivAt (fun x : ℝ => x - omega) 1 t :=
        (hasDerivAt_id t).sub_const omega
      exact (((hd.rpow_const (Or.inr hp_lo.le)).sub_const (omega ^ p)).add
        ((hasDerivAt_id t).const_mul (p * omega ^ q))).sub
        (((hasDerivAt_id t).rpow_const (Or.inr hp_lo.le)).const_mul C)
    have hp0 : 0 ≤ p := by linarith
    have haL : AntitoneOn L (Set.Icc 0 omega) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro t _
        exact (hl t).continuousAt.continuousWithinAt
      · intro t _
        exact (hl t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 omega := interior_subset ht
        rw [(hl t).deriv]
        have hm := mul_le_mul_of_nonneg_left (hsub t ht'.1 ht'.2) hp0
        linarith only [hm]
    have haR : AntitoneOn R (Set.Icc omega 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro t _
        exact (hr t).continuousAt.continuousWithinAt
      · intro t _
        exact (hr t).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc omega 1 := interior_subset ht
        rw [(hr t).deriv]
        have hm := mul_le_mul_of_nonneg_left (hadd t ht'.1) hp0
        linarith only [hm]
    have hw1 : omega ≤ 1 := by linarith
    have hzero : L 0 = 0 := by
      dsimp only [L]
      rw [Real.zero_rpow (by linarith : p ≠ 0)]
      ring
    have hmatch : R omega = L omega := rfl
    have hfinal : R 1 ≤ 0 := calc
      R 1 ≤ R omega := haR ⟨le_rfl, hw1⟩ ⟨hw1, le_rfl⟩ hw1
      _ = L omega := hmatch
      _ ≤ L 0 := haL ⟨le_rfl, homega_lo.le⟩ ⟨homega_lo.le, le_rfl⟩ homega_lo.le
      _ = 0 := hzero
    change (1 - omega) ^ p - omega ^ p + p * omega ^ (p - 1) * 1 - (2 : ℝ) ^ (1 - (p - 1)) * (1 : ℝ) ^ p ≤ 0 at hfinal
    rw [Real.one_rpow, mul_one, mul_one, show 1 - (p - 1) = 2 - p by ring] at hfinal
    exact sub_nonpos.mp hfinal
  /- @proof-region region.external.a233ed25e4003fe9919a7a714477f535 end -/

end Statlib.Imported

