import Mathlib

example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 32) :
    1 + γ + 2 * γ / (1 - 2 * γ) ≤ 11 / 10 := by
  have hpos : 0 < 1 - 2 * γ := by linarith
  have h2 : 2 * γ / (1 - 2 * γ) ≤ 1 / 10 - γ := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 32) :
    2 / (1 - 2 * γ) ^ 2 ≤ 23 / 10 := by
  have hpos : 0 < 1 - 2 * γ := by linarith
  have hsq : (15 / 16 : ℝ) ≤ 1 - 2 * γ := by linarith
  have hsq2 : (225 / 256 : ℝ) ≤ (1 - 2 * γ) ^ 2 := by nlinarith
  have hpos2 : 0 < (1 - 2 * γ) ^ 2 := by positivity
  rw [div_le_iff₀ hpos2]
  nlinarith

example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 32) :
    (11 / 10 : ℝ) ^ 2 + (2 * γ) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
  nlinarith

example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 32) :
    (2 / (1 - 2 * γ) ^ 2) * (6 / 5) ≤ 3 := by
  have h1 := show 2 / (1 - 2 * γ) ^ 2 ≤ 23 / 10 by
    have hpos : 0 < 1 - 2 * γ := by linarith
    have hsq : (15 / 16 : ℝ) ≤ 1 - 2 * γ := by linarith
    have hsq2 : (225 / 256 : ℝ) ≤ (1 - 2 * γ) ^ 2 := by nlinarith
    have hpos2 : 0 < (1 - 2 * γ) ^ 2 := by positivity
    rw [div_le_iff₀ hpos2]
    nlinarith
  have h2 : (2 / (1 - 2 * γ) ^ 2) * (6 / 5) ≤ (23 / 10) * (6 / 5) :=
    mul_le_mul_of_nonneg_right h1 (by norm_num)
  norm_num at h2
  linarith

example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 32) :
    5 * γ / (1 - 5 * γ) ≤ 6 * γ := by
  have hpos : 0 < 1 - 5 * γ := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith
