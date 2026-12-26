import Monomial

open scoped NNReal

namespace LipschitzApproximation

theorem ceil_log2_eq_clog {k : ℕ} (hk : 0 < k) :
    ⌈Real.logb 2 (k : ℝ)⌉₊ = Nat.clog 2 k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hkr).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hkr).mp
      (Nat.le_ceil (Real.logb 2 (k : ℝ)))
    rw [Real.rpow_natCast] at h
    exact_mod_cast h

theorem monomial_approximation {d k D : ℕ} (hk : 2 ≤ k) (hD : 0 < D)
    (α : MultiIndex d) (hα : order α ≤ k) :
    let m := ⌈Real.logb 2 (k : ℝ)⌉₊
    let Dk := D + ⌈(1/2 : ℝ) * Real.logb 2 (90 * ((21/10 : ℝ)^m - 1))⌉₊
    ∃ N : Network d 1, N.depth = m * Dk ∧ N.width ≤ max d (10*k) ∧
      (N.ssnp : ℝ) ≤ Real.sqrt k * (6 * Real.sqrt (2 * Real.exp 1))^m ∧
      ∀ x ∈ cube d, |N.scalar x.ofLp - monomial α x| ≤
        9 * ((21/10 : ℝ)^m - 1) * (2 : ℝ)^(-2 * (Dk : ℝ)) := by
  simp only [ceil_log2_eq_clog (show 0 < k by omega)]
  let m := Nat.clog 2 k
  let Dk := D + ⌈(1/2 : ℝ) * Real.logb 2 (90 * ((21/10 : ℝ)^m - 1))⌉₊
  have hDk : 0 < Dk := by dsimp [Dk]; omega
  have hd : Dk - 1 + 1 = Dk := Nat.sub_add_cancel hDk
  obtain ⟨N, hNd, hNw, hNs, hNerr⟩ := monomial_ssnn hk α hα (Dk-1)
  have hNd' : N.depth = m * Dk := by simpa [m, hd] using hNd
  refine ⟨N, hNd', hNw, ?_, ?_⟩
  · apply hNs.trans
    change Real.sqrt k * (3 * Real.sqrt (2 * Real.exp 1))^m ≤
      Real.sqrt k * (6 * Real.sqrt (2 * Real.exp 1))^m
    gcongr
    norm_num
  · intro x hx
    have he := hNerr x hx
    rw [hd] at he
    have hpow : mesh Dk ^ 2 = (2 : ℝ)^(-2 * (Dk : ℝ)) := by
      rw [show (-2:ℝ) * (Dk:ℝ) = -((Dk * 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      simp [mesh, pow_mul, inv_pow]
    have h21 : (2 : ℝ)^m ≤ (21/10 : ℝ)^m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h1 : (1 : ℝ) ≤ (21/10 : ℝ)^m := one_le_pow₀ (by norm_num)
    apply he.trans
    change ((2 : ℝ)^m - 1) * mesh Dk ^ 2 ≤
      9 * ((21/10 : ℝ)^m - 1) * (2 : ℝ)^(-2 * (Dk : ℝ))
    rw [← hpow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith

end LipschitzApproximation
