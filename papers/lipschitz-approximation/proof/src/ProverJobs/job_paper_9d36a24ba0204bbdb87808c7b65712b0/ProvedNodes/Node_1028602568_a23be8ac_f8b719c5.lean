import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3090801207_12b25601_75db920d

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_1028602568_a23be8ac : ∀ (d : ℕ) (hd : 0 < d) (K : ℕ) (hK : 2 ≤ K) (M : ℕ) (hM : 1 ≤ M)
    (alpha : Fin d → ℕ) (halpha_low : d + 1 ≤ miSum alpha),
    let hscale : ℝ := 1 / (K : ℝ)
    let r : ℕ := miSum alpha
    ∀ (a : {v : Fin d → ℕ // v ∈ vertIdx K d} → ℝ), (∀ tau, |a tau| ≤ 1) →
    ∀ (Phi : {v : Fin d → ℕ // v ∈ vertIdx K d} → (Fin d → ℝ) → ℝ),
      (∀ (tau : {v : Fin d → ℕ // v ∈ vertIdx K d}) (x : Fin d → ℝ),
        x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
        |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| ≤
          |a tau| * hscale ^ r * (2 : ℝ) ^ (-(2 * (M : ℤ)))) →
      (∀ (tau : {v : Fin d → ℕ // v ∈ vertIdx K d}) (x : Fin d → ℝ),
        x ∈ Set.Icc (0 : Fin d → ℝ) 1 → Psi K tau.1 x = 0 → Phi tau x = 0) →
      ∀ (x : Fin d → ℝ), x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ (R : Finset {v : Fin d → ℕ // v ∈ vertIdx K d}),
        |∑ tau ∈ R, Phi tau x| ≤ 3 / 8 := by
  /- @proof-region region.target-node.session.8acf7608ae91928d begin -/
  intro d hd K hK M hM alpha halpha_low
  dsimp only
  intro a ha Phi herr hvan x hx R
  have hI : |∑ tau ∈ R, a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| ≤ 1 / 4 := by
    obtain ⟨-, -, -, hideal⟩ :=
      statopia_math_node_3090801207_12b25601 d hd K (by omega) x hx
    have hSsub : R.image Subtype.val ⊆ vertIdx K d := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨tau, -, rfl⟩ := hv
      exact tau.2
    set a' : (Fin d → ℕ) → ℝ := (fun v => if h : v ∈ vertIdx K d then a ⟨v, h⟩ else 0) with ha'def
    have ha'val : ∀ tau ∈ R, a' tau.1 = a tau := by
      intro tau _
      show (if h : tau.1 ∈ vertIdx K d then a ⟨tau.1, h⟩ else 0) = a tau
      simp only [dif_pos tau.2]
    have ha' : ∀ v ∈ R.image Subtype.val, |a' v| ≤ 1 := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨tau, htau, rfl⟩ := hv
      rw [ha'val tau htau]
      exact ha tau
    have hideal' := hideal (R.image Subtype.val) hSsub alpha (by omega) a' ha'
    have hreindex : ∑ v ∈ R.image Subtype.val, a' v * Psi K v x * miPow (x - xGrid K v) alpha
        = ∑ tau ∈ R, a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha := by
      rw [Finset.sum_image (fun b1 _ b2 _ hb => Subtype.val_injective hb)]
      apply Finset.sum_congr rfl
      intro tau htau
      simp only [ha'val tau htau]
    rw [← hreindex]
    refine le_trans hideal' ?_
    have hKreal : (2:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
    have hKpot : (0:ℝ) < (K:ℝ) := by linarith
    have hb0 : (0:ℝ) ≤ 1/(K:ℝ) := by positivity
    have hb1 : 1/(K:ℝ) ≤ 1 := by
      rw [div_le_one hKpot]; linarith
    have hbhalf : 1/(K:ℝ) ≤ 1/2 := by
      have key : (2:ℝ) * (1/(K:ℝ)) ≤ 1 := by
        have e : (2:ℝ) * (1/(K:ℝ)) = (2:ℝ)/(K:ℝ) := by ring
        rw [e, div_le_one hKpot]
        linarith [hKreal]
      nlinarith [key]
    have hr2 : 2 ≤ miSum alpha := by omega
    have hsq : (1/(K:ℝ))^2 ≤ 1/4 := by nlinarith [hb0, hbhalf]
    exact le_trans (pow_le_pow_of_le_one hb0 hb1 hr2) hsq
  have hE : |∑ tau ∈ R, (Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha)| ≤ 1 / 8 := by
    obtain ⟨hPsi01, -, hsupp, -⟩ :=
      statopia_math_node_3090801207_12b25601 d hd K (by omega) x hx
    have hnn : (0:ℝ) ≤ (1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ))) := by positivity
    have habsum : |∑ tau ∈ R, (Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha)|
        ≤ ∑ tau ∈ R, |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| :=
      Finset.abs_sum_le_sum_abs (fun tau => Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha) R
    have hzero : ∀ tau ∈ R, ¬ (0 < Psi K tau.1 x) →
        |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| = 0 := by
      intro tau _ hp
      have hz : Psi K tau.1 x = 0 := by
        have h0 : 0 ≤ Psi K tau.1 x := (hPsi01 tau.1 tau.2).1
        linarith [not_lt.mp hp]
      have hp0 : Phi tau x = 0 := hvan tau x hx hz
      simp [hp0, hz]
    have hstep2 : ∑ tau ∈ R, |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha|
        = ∑ tau ∈ R.filter (fun tau => 0 < Psi K tau.1 x),
            |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro tau htau
      by_cases hp : 0 < Psi K tau.1 x
      · simp only [if_pos hp]
      · simp only [if_neg hp]
        exact hzero tau htau hp
    have hb : ∀ tau ∈ R.filter (fun tau => 0 < Psi K tau.1 x),
        |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha|
          ≤ (1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ))) := by
      intro tau _
      calc |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha|
          ≤ |a tau| * (1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ))) := herr tau x hx
        _ = |a tau| * ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ)))) := by ring
        _ ≤ 1 * ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ)))) :=
            mul_le_mul_of_nonneg_right (ha tau) hnn
        _ = (1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ))) := by rw [one_mul]
    have hstep3 : ∑ tau ∈ R.filter (fun tau => 0 < Psi K tau.1 x),
            |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha|
        ≤ ((R.filter (fun tau => 0 < Psi K tau.1 x)).card : ℝ)
            * ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ)))) := by
      have hconst : ∑ tau ∈ R.filter (fun tau => 0 < Psi K tau.1 x),
            ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ))))
          = ((R.filter (fun tau => 0 < Psi K tau.1 x)).card : ℝ)
            * ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum hb
    have hTimg : (R.filter (fun tau => 0 < Psi K tau.1 x)).image Subtype.val
        ⊆ (vertIdx K d).filter (fun v => 0 < Psi K v x) := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨tau, htau, rfl⟩ := hv
      rw [Finset.mem_filter] at htau ⊢
      exact ⟨tau.2, htau.2⟩
    have hcard : (R.filter (fun tau => 0 < Psi K tau.1 x)).card ≤ 2 ^ d := by
      have e := Finset.card_image_of_injective (R.filter (fun tau => 0 < Psi K tau.1 x)) Subtype.val_injective
      rw [← e]
      exact le_trans (Finset.card_le_card hTimg) hsupp
    have hcardR : ((R.filter (fun tau => 0 < Psi K tau.1 x)).card : ℝ) ≤ (2:ℝ)^d := by
      calc ((R.filter (fun tau => 0 < Psi K tau.1 x)).card : ℝ)
          ≤ ((2^d : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = (2:ℝ)^d := by push_cast; ring
    have hKreal : (2:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
    have hKpot : (0:ℝ) < (K:ℝ) := by linarith
    have hb0 : (0:ℝ) ≤ 1/(K:ℝ) := by positivity
    have hb1 : 1/(K:ℝ) ≤ 1 := by rw [div_le_one hKpot]; linarith
    have hbhalf : 1/(K:ℝ) ≤ 1/2 := by
      have key : (2:ℝ) * (1/(K:ℝ)) ≤ 1 := by
        have e : (2:ℝ) * (1/(K:ℝ)) = (2:ℝ)/(K:ℝ) := by ring
        rw [e, div_le_one hKpot]
        linarith [hKreal]
      nlinarith [key]
    have h2h : (2:ℝ) * (1/(K:ℝ)) ≤ 1 := by linarith [hbhalf]
    have h2h0 : (0:ℝ) ≤ 2 * (1/(K:ℝ)) := by positivity
    have h2hd : ((2:ℝ) * (1/(K:ℝ)))^d ≤ 1 := by
      have h := pow_le_pow_of_le_one h2h0 h2h (Nat.zero_le d)
      simpa using h
    have hA : (2:ℝ)^d * (1/(K:ℝ))^(miSum alpha) ≤ 1/2 := by
      have hpowmono := pow_le_pow_of_le_one hb0 hb1 halpha_low
      have e2 : (2:ℝ)^d * (1/(K:ℝ))^(d+1) = ((2:ℝ)*(1/(K:ℝ)))^d * (1/(K:ℝ)) := by
        rw [pow_succ, mul_pow]; ring
      calc (2:ℝ)^d * (1/(K:ℝ))^(miSum alpha)
          ≤ (2:ℝ)^d * (1/(K:ℝ))^(d+1) := mul_le_mul_of_nonneg_left hpowmono (by positivity)
        _ = ((2:ℝ)*(1/(K:ℝ)))^d * (1/(K:ℝ)) := e2
        _ ≤ 1 * (1/(K:ℝ)) := by
            apply mul_le_mul_of_nonneg_right h2hd hb0
        _ = (1/(K:ℝ)) := by rw [one_mul]
        _ ≤ 1/2 := hbhalf
    have hzm : (2:ℝ)^(-(2*(M:ℤ))) = (1/4:ℝ)^M := by
      have hexp : -(2*(M:ℤ)) = -((2*M:ℕ):ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast, pow_mul, ← inv_pow]
      congr 1
      norm_num
    have hz4 : (2:ℝ)^(-(2*(M:ℤ))) ≤ 1/4 := by
      rw [hzm]
      have hp1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1) hM
      simpa using hp1
    have hz0 : (0:ℝ) ≤ (2:ℝ)^(-(2*(M:ℤ))) := by positivity
    have hstep5 : (2:ℝ)^d * ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ)))) ≤ 1/8 := by
      have hrw : (2:ℝ)^d * ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ))))
          = ((2:ℝ)^d * (1/(K:ℝ))^(miSum alpha)) * (2:ℝ)^(-(2*(M:ℤ))) := by ring
      rw [hrw]
      calc ((2:ℝ)^d * (1/(K:ℝ))^(miSum alpha)) * (2:ℝ)^(-(2*(M:ℤ)))
          ≤ (1/2) * (1/4) := mul_le_mul hA hz4 hz0 (by norm_num)
        _ = 1/8 := by norm_num
    calc |∑ tau ∈ R, (Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha)|
        ≤ ∑ tau ∈ R, |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| := habsum
      _ = ∑ tau ∈ R.filter (fun tau => 0 < Psi K tau.1 x),
            |Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| := hstep2
      _ ≤ ((R.filter (fun tau => 0 < Psi K tau.1 x)).card : ℝ)
            * ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ)))) := hstep3
      _ ≤ (2:ℝ)^d * ((1/(K:ℝ))^(miSum alpha) * (2:ℝ)^(-(2*(M:ℤ)))) := by
          apply mul_le_mul_of_nonneg_right hcardR hnn
      _ ≤ 1/8 := hstep5
  have hsplit : ∑ tau ∈ R, Phi tau x
      = (∑ tau ∈ R, (Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha))
        + ∑ tau ∈ R, a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro tau _
    ring
  calc |∑ tau ∈ R, Phi tau x|
      = |(∑ tau ∈ R, (Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha))
          + ∑ tau ∈ R, a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| := by rw [hsplit]
    _ ≤ |∑ tau ∈ R, (Phi tau x - a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha)|
          + |∑ tau ∈ R, a tau * Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| := abs_add_le _ _
    _ ≤ 1 / 8 + 1 / 4 := add_le_add hE hI
    _ = 3 / 8 := by norm_num
  /- @proof-region region.target-node.session.8acf7608ae91928d end -/

end Statlib.Imported

