import Mathlib

namespace LipschitzApproximation

noncomputable def gridLevel (d D : ℕ) : ℕ :=
  max 1 ⌊Real.logb 2 D / (d : ℝ)⌋₊

noncomputable def targetDepth (C : ℝ) (D : ℕ) : ℕ :=
  ⌈C * (D : ℝ) * Real.logb 2 (2 * (D : ℝ))⌉₊

theorem gridLevel_pos (d D : ℕ) : 0 < gridLevel d D :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem grid_level_bounds {d D : ℕ} (hd : 0 < d) (hD : 0 < D) :
    let J := gridLevel d D
    let K : ℝ := 2 ^ J
    (D : ℝ) ^ (1 / (d : ℝ)) / 2 ≤ K ∧
    K ≤ 2 * (D : ℝ) ^ (1 / (d : ℝ)) ∧
    (J : ℝ) + 1 ≤ 2 * Real.logb 2 (2 * (D : ℝ)) := by
  let t := Real.logb 2 D / (d : ℝ)
  let J := gridLevel d D
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hl : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) hD1
  have ht : 0 ≤ t := div_nonneg hl hd'.le
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast gridLevel_pos d D
  have hJf : (⌊t⌋₊ : ℝ) ≤ J := by
    exact_mod_cast (show ⌊t⌋₊ ≤ J from le_max_right _ _)
  have hlo : t ≤ (J : ℝ) + 1 := by linarith [Nat.lt_floor_add_one t]
  have hhi : (J : ℝ) ≤ t + 1 := by
    rcases le_total 1 ⌊t⌋₊ with h | h
    · have hJ : J = ⌊t⌋₊ := max_eq_right h
      rw [hJ]
      linarith [Nat.floor_le ht]
    · have hJ : J = 1 := max_eq_left h
      rw [hJ, Nat.cast_one]
      linarith
  have hr : (2 : ℝ) ^ t = (D : ℝ) ^ (1 / (d : ℝ)) := by
    have ht' : t = Real.logb 2 D * (1 / (d : ℝ)) := by simp [t, div_eq_mul_inv]
    rw [ht', Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hD']
  have htL : t ≤ Real.logb 2 (D : ℝ) := by
    apply (div_le_iff₀ hd').mpr
    nlinarith
  change _ / 2 ≤ (2 : ℝ) ^ J ∧ (2 : ℝ) ^ J ≤ _ ∧ _
  constructor
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [← hr, ← Real.rpow_natCast (2 : ℝ) J]
    calc
      _ ≤ (2 : ℝ) ^ ((J : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  constructor
  · rw [← hr, ← Real.rpow_natCast]
    calc
      _ ≤ (2 : ℝ) ^ ((J : ℝ) + (t + 1 - (J : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by
        rw [show (J : ℝ) + (t + 1 - (J : ℝ)) = t + 1 by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
  · rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hD'.ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    linarith

theorem grid_rate_bounds {d D : ℕ} (hd : 0 < d) (hD : 0 < D)
    {s : ℝ} (hs : 0 ≤ s) :
    let J := gridLevel d D
    let K : ℝ := 2 ^ J
    K ^ d ≤ (2 : ℝ) ^ d * D ∧
    K ^ (-s) ≤ (2 : ℝ) ^ s * (D : ℝ) ^ (-s / (d : ℝ)) := by
  let J := gridLevel d D
  let K : ℝ := 2 ^ J
  let R := (D : ℝ) ^ (1 / (d : ℝ))
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : 0 < R := Real.rpow_pos_of_pos hD' _
  obtain ⟨hlo, hhi, _⟩ := grid_level_bounds hd hD
  change R / 2 ≤ K at hlo
  change K ≤ 2 * R at hhi
  change K ^ d ≤ (2 : ℝ) ^ d * D ∧ K ^ (-s) ≤ (2 : ℝ) ^ s * (D : ℝ) ^ (-s / (d : ℝ))
  have hRd : R ^ d = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD'.le]
    rw [show 1 / (d : ℝ) * (d : ℝ) = 1 by field_simp, Real.rpow_one]
  constructor
  · calc
      _ ≤ (2 * R) ^ d := pow_le_pow_left₀ hK.le hhi _
      _ = _ := by rw [mul_pow, hRd]
  · have hlow : K⁻¹ ≤ 2 / R := by
      rw [inv_eq_one_div, div_le_div_iff₀ hK hR, one_mul]
      linarith
    calc
      K ^ (-s) = K⁻¹ ^ s := Real.rpow_neg_eq_inv_rpow _ _
      _ ≤ (2 / R) ^ s := Real.rpow_le_rpow (by positivity) hlow hs
      _ = _ := by
        rw [Real.div_rpow (by norm_num) hR.le,
          div_eq_mul_inv, ← Real.rpow_neg hR.le]
        change _ * ((D : ℝ) ^ (1 / (d : ℝ))) ^ (-s) = _
        rw [← Real.rpow_mul hD'.le]
        congr 2
        ring

theorem dyadic_linear_bound (J : ℕ) : J + 1 ≤ 2 ^ J := by
  induction J with
  | zero => decide
  | succ j ih =>
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    rw [pow_succ]
    omega

theorem grid_depth_le_target {d D L C : ℕ} (hd : 0 < d) (hD : 0 < D)
    (hL : L ≤ C * (2 ^ gridLevel d D)^d * (gridLevel d D + 1)) :
    L ≤ targetDepth ((C : ℝ) * 2^(d+1)) D := by
  let J := gridLevel d D
  have hcount := (grid_rate_bounds hd hD (s := 0) le_rfl).1
  have hlevel := (grid_level_bounds hd hD).2.2
  have hcast : (L : ℝ) ≤ (C : ℝ) * ((2 : ℝ)^J)^d * ((J : ℝ)+1) := by
    exact_mod_cast hL
  have hb : (L : ℝ) ≤ (C : ℝ) * 2^(d+1) * D * Real.logb 2 (2*D) := calc
    _ ≤ (C : ℝ) * ((2 : ℝ)^J)^d * ((J : ℝ)+1) := hcast
    _ ≤ (C : ℝ) * ((2 : ℝ)^d * D) * (2 * Real.logb 2 (2 * D)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg _)) hlevel
        (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring
  have hl : (L : ℝ) ≤ (targetDepth ((C : ℝ) * 2^(d+1)) D : ℝ) := hb.trans (Nat.le_ceil _)
  exact_mod_cast hl

theorem dyadic_quadratic_bound {J : ℕ} (hJ : 0 < J) :
    (J + 1) ^ 2 ≤ 3 * 2 ^ J := by
  induction J with
  | zero => omega
  | succ j ih =>
    by_cases h : j ≤ 1
    · interval_cases j <;> decide
    · have hj : 2 ≤ j := by omega
      have hs : (j + 2) ^ 2 ≤ 2 * (j + 1) ^ 2 := by nlinarith
      rw [pow_succ]
      exact hs.trans (by omega)

end LipschitzApproximation
