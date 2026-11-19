import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3887893880_2c0f0260 : ∀ (d : ℕ) (hd : 1 ≤ d) (D : ℕ) (hD : 1 ≤ D),
    let J : ℕ := max 1 (Nat.floor (Real.logb 2 (D : ℝ) / (d : ℝ)))
    let K : ℕ := 2 ^ J
    (2 ≤ K ∧ Real.logb 2 (2 * (K : ℝ)) = (J : ℝ) + 1) ∧
      (D : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * (K : ℝ) ∧
      (K : ℝ) ^ d * Real.logb 2 (2 * (K : ℝ))
        ≤ (2 : ℝ) ^ (d + 1) * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by
  /- @proof-region region.target-node.session.8ce560e2a02c1306 begin -/
  intro d hd D hD
  dsimp only
  set m : ℕ := Nat.floor (Real.logb 2 (D : ℝ) / (d : ℝ)) with hm
  set J : ℕ := max 1 m with hJ
  set K : ℕ := 2 ^ J with hK
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < (D : ℝ) := by linarith
  have hlogbD_nonneg : (0 : ℝ) ≤ Real.logb 2 (D : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (b := 2) (x := 0) (y := (D : ℝ)) (show (1 : ℝ) < 2 by norm_num) hD0]
    simpa using hD1
  have hfrac_nonneg : (0 : ℝ) ≤ Real.logb 2 (D : ℝ) / (d : ℝ) :=
    div_nonneg hlogbD_nonneg hd0.le
  have hm_le : (m : ℝ) ≤ Real.logb 2 (D : ℝ) / (d : ℝ) := by
    simpa [hm] using Nat.floor_le hfrac_nonneg
  have hm_lt : Real.logb 2 (D : ℝ) / (d : ℝ) < (m : ℝ) + 1 := by
    simpa [hm] using Nat.lt_floor_add_one (Real.logb 2 (D : ℝ) / (d : ℝ))
  have hJge1 : 1 ≤ J := by rw [hJ]; exact Nat.le_max_left 1 m
  have hJgem : m ≤ J := by rw [hJ]; exact Nat.le_max_right 1 m
  have hK2 : 2 ≤ K := by
    have h : 2 ^ 1 ≤ 2 ^ J := pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by norm_num) hJge1
    rw [hK]; simpa using h
  have hKcast : (K : ℝ) = (2 : ℝ) ^ J := by rw [hK]; push_cast; ring
  have hlogb_eq : Real.logb 2 (2 * (K : ℝ)) = (J : ℝ) + 1 := by
    have h2K : (2 : ℝ) * (K : ℝ) = (2 : ℝ) ^ (J + 1) := by
      rw [hKcast, pow_succ]; ring
    rw [h2K, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    push_cast
    ring
  have hlog_lt : Real.logb 2 (D : ℝ) < ((J : ℝ) + 1) * (d : ℝ) := by
    have h1 : Real.logb 2 (D : ℝ) < ((m : ℝ) + 1) * (d : ℝ) := by
      have := mul_lt_mul_of_pos_right hm_lt hd0
      rwa [div_mul_cancel₀ _ (ne_of_gt hd0)] at this
    have h2 : ((m : ℝ) + 1) * (d : ℝ) ≤ ((J : ℝ) + 1) * (d : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hd0.le
      have hcast : (m : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJgem
      linarith
    linarith
  have h2K1 : (1 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    linarith
  have hlogb2K_nonneg : (0 : ℝ) ≤ Real.logb 2 (2 * (K : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (b := 2) (x := 0) (y := 2 * (K : ℝ)) (show (1 : ℝ) < 2 by norm_num) (by linarith : (0 : ℝ) < 2 * (K : ℝ))]
    simpa using h2K1
  have hlogb2D_nonneg : (0 : ℝ) ≤ Real.logb 2 (2 * (D : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (b := 2) (x := 0) (y := 2 * (D : ℝ)) (show (1 : ℝ) < 2 by norm_num) (by linarith : (0 : ℝ) < 2 * (D : ℝ))]
    have h2D1 : (1 : ℝ) ≤ 2 * (D : ℝ) := by linarith
    simpa using h2D1
  refine ⟨⟨hK2, hlogb_eq⟩, ?_, ?_⟩
  · have hD_le : (D : ℝ) ≤ (2 * (K : ℝ)) ^ d := by
      have hpos : (0 : ℝ) < (2 * (K : ℝ)) ^ d := by
        have h2Kpos : (0 : ℝ) < 2 * (K : ℝ) := by linarith
        exact pow_pos h2Kpos d
      rw [← Real.logb_le_logb (b := 2) (x := (D : ℝ)) (y := (2 * (K : ℝ)) ^ d) (show (1 : ℝ) < 2 by norm_num) hD0 hpos]
      rw [Real.logb_pow, hlogb_eq]
      nlinarith [hlog_lt]
    calc (D : ℝ) ^ (1 / (d : ℝ)) ≤ ((2 * (K : ℝ)) ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow hD0.le hD_le (div_nonneg zero_le_one hd0.le)
      _ = 2 * (K : ℝ) := by
          rw [show ((2 * (K : ℝ)) ^ d : ℝ) = (2 * (K : ℝ)) ^ (d : ℝ) from (Real.rpow_natCast (2 * (K : ℝ)) d).symm]
          rw [← Real.rpow_mul (show (0 : ℝ) ≤ 2 * (K : ℝ) by linarith)]
          rw [mul_one_div, div_self (ne_of_gt hd0), Real.rpow_one]
  · by_cases hm1 : 1 ≤ m
    · have hJm : J = m := by rw [hJ]; exact max_eq_right hm1
      have hmd : (m : ℝ) * (d : ℝ) ≤ Real.logb 2 (D : ℝ) := by
        have := mul_le_mul_of_nonneg_right hm_le hd0.le
        rwa [div_mul_cancel₀ _ (ne_of_gt hd0)] at this
      have hKd_le_D : (K : ℝ) ^ d ≤ (D : ℝ) := by
        have hKpos : (0 : ℝ) < (K : ℝ) ^ d := by
          have hKpos' : (0 : ℝ) < (K : ℝ) := by
            have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
            linarith
          exact pow_pos hKpos' d
        rw [← Real.logb_le_logb (b := 2) (x := (K : ℝ) ^ d) (y := (D : ℝ)) (show (1 : ℝ) < 2 by norm_num) hKpos hD0]
        rw [Real.logb_pow]
        have hlogK : Real.logb 2 (K : ℝ) = (J : ℝ) := by
          rw [hKcast, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
          simp
        rw [hlogK]
        have hJd : (J : ℝ) * (d : ℝ) ≤ Real.logb 2 (D : ℝ) := by
          rw [hJm]; exact hmd
        nlinarith [hJd]
      have hKD : (K : ℝ) ≤ (D : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
          have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
          linarith
        have hpow : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ d := pow_le_pow_right₀ hK1 hd
        simpa using le_trans hpow hKd_le_D
      have h2KD : 2 * (K : ℝ) ≤ 2 * (D : ℝ) := by linarith
      have hlogmono : Real.logb 2 (2 * (K : ℝ)) ≤ Real.logb 2 (2 * (D : ℝ)) := by
        rw [Real.logb_le_logb (b := 2) (x := 2 * (K : ℝ)) (y := 2 * (D : ℝ)) (show (1 : ℝ) < 2 by norm_num) (by linarith : (0 : ℝ) < 2 * (K : ℝ)) (by linarith : (0 : ℝ) < 2 * (D : ℝ))]
        exact h2KD
      have hKd_logb : (K : ℝ) ^ d * Real.logb 2 (2 * (K : ℝ)) ≤ (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) :=
        mul_le_mul hKd_le_D hlogmono hlogb2K_nonneg hD0.le
      have hstep2 : (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) ≤ (2 : ℝ) ^ (d + 1) * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by
        have hDlogb : (0 : ℝ) ≤ (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := mul_nonneg hD0.le hlogb2D_nonneg
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
          have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ d + 1 by omega)
          have h' : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by simpa using h
          linarith
        calc (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) = 1 * ((D : ℝ) * Real.logb 2 (2 * (D : ℝ))) := by ring
          _ ≤ (2 : ℝ) ^ (d + 1) * ((D : ℝ) * Real.logb 2 (2 * (D : ℝ))) :=
              mul_le_mul_of_nonneg_right h2pow hDlogb
          _ = (2 : ℝ) ^ (d + 1) * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by ring
      exact le_trans hKd_logb hstep2
    · have hm0 : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hm1)
      have hJ1 : J = 1 := by rw [hJ, hm0]; norm_num
      have hK2' : K = 2 := by rw [hK, hJ1]; norm_num
      have hKc : (K : ℝ) = 2 := by rw [hK2']; norm_num
      have hDlogb_ge1 : (1 : ℝ) ≤ (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by
        have hlogb_ge : (1 : ℝ) ≤ Real.logb 2 (2 * (D : ℝ)) := by
          rw [Real.le_logb_iff_rpow_le (b := 2) (x := 1) (y := 2 * (D : ℝ)) (show (1 : ℝ) < 2 by norm_num) (by linarith : (0 : ℝ) < 2 * (D : ℝ))]
          rw [Real.rpow_one]
          linarith
        have h := mul_le_mul hD1 hlogb_ge (by norm_num : (0 : ℝ) ≤ 1) hD0.le
        simpa using h
      have hLHS : (K : ℝ) ^ d * Real.logb 2 (2 * (K : ℝ)) = (2 : ℝ) ^ (d + 1) := by
        rw [hKc]
        have hlogb4 : Real.logb 2 (2 * (2 : ℝ)) = 2 := by
          have h4 : (2 * (2 : ℝ)) = (2 : ℝ) ^ 2 := by norm_num
          rw [h4, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
          norm_num
        rw [hlogb4, pow_succ]
      calc (K : ℝ) ^ d * Real.logb 2 (2 * (K : ℝ)) = (2 : ℝ) ^ (d + 1) := hLHS
        _ = (2 : ℝ) ^ (d + 1) * 1 := by ring
        _ ≤ (2 : ℝ) ^ (d + 1) * ((D : ℝ) * Real.logb 2 (2 * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left hDlogb_ge1 (by positivity)
        _ = (2 : ℝ) ^ (d + 1) * (D : ℝ) * Real.logb 2 (2 * (D : ℝ)) := by ring
  /- @proof-region region.target-node.session.8ce560e2a02c1306 end -/

end Statlib.Imported

