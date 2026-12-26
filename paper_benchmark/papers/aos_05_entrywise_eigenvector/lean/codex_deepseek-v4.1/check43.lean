import Mathlib

example {g Δ : ℝ} (hΔ : 0 < Δ) (hg : 0 ≤ g) (hg10 : g ≤ 1 / 10) :
    (2 * g / (1 - 2 * g)) * ((1 - 2 * g) / ((1 - g) * (1 - 4 * g) * Δ)) +
      1 / ((1 - g) * Δ) = (1 - 2 * g) / ((1 - g) * (1 - 4 * g) * Δ) := by
  have h1g : 0 < 1 - g := by linarith
  have h12 : 0 < 1 - 2 * g := by linarith
  have h14 : 0 < 1 - 4 * g := by linarith
  have hc1k : (2 * g / (1 - 2 * g)) * ((1 - 2 * g) / ((1 - g) * (1 - 4 * g) * Δ)) =
      2 * g / ((1 - g) * (1 - 4 * g) * Δ) := by
    field_simp [hΔ.ne', h1g.ne', h12.ne', h14.ne']
  have hc2 : 1 / ((1 - g) * Δ) =
      (1 - 4 * g) / ((1 - g) * (1 - 4 * g) * Δ) := by
    field_simp [hΔ.ne', h1g.ne', h14.ne']
    rw [div_self (by linarith : 1 - g * 4 ≠ 0)]
  rw [hc1k, hc2, ← add_div]
  congr 1
  ring
