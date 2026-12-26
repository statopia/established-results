import AppendixB5
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator
namespace LassoFDR
noncomputable section

def FDPapprox (v t s : ℝ) : ℝ := v / max (v + t) s
def TPPapprox (t k s : ℝ) : ℝ := t / max k s

lemma FDPapprox_close_of_close
    {v0 t0 v t s bmin bmax vmax η eps : ℝ}
    (hv0 : 0 ≤ v0) (hvle : v0 ≤ vmax)
    (hbmin : 0 < bmin) (hble : bmin ≤ v0 + t0) (hble2 : v0 + t0 ≤ bmax)
    (heps : 0 < eps) (heps_b : eps ≤ bmin / 4)
    (hs0 : 0 ≤ s) (hs : s < eps)
    (hv : |v - v0| < eps) (ht : |t - t0| < eps)
    (hη : 0 < η)
    (hbound : 2 * eps * (bmax + 2 * vmax) < η * bmin ^ 2) :
    |FDPapprox v t s - FDPapprox v0 t0 0| < η := by
  let b0 : ℝ := v0 + t0
  let b : ℝ := v + t
  have hb0_pos : 0 < b0 := lt_of_lt_of_le hbmin hble
  have hb0_le : b0 ≤ bmax := by simpa [b0] using hble2
  have hb_ge : bmin / 2 ≤ b := by
    have hv1 : -(eps) < v - v0 := (abs_lt.mp hv).1
    have ht1 : -(eps) < t - t0 := (abs_lt.mp ht).1
    have hepsb : 2 * eps ≤ bmin / 2 := by linarith
    dsimp [b]
    linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_ge
  have hs_lt_b : s ≤ b := by
    have hs_le : s ≤ eps := le_of_lt hs
    have : eps ≤ bmin / 4 := heps_b
    linarith
  have hmax_b : max b s = b := max_eq_left hs_lt_b
  have hmax_b0 : max b0 (0 : ℝ) = b0 := max_eq_left hb0_pos.le
  have hF1 : FDPapprox v t s = v / b := by
    simpa [FDPapprox, b, hmax_b]
  have hF0 : FDPapprox v0 t0 0 = v0 / b0 := by
    simpa [FDPapprox, b0, hmax_b0]
  rw [hF1, hF0]
  have hden_pos : 0 < b * b0 := mul_pos hb_pos hb0_pos
  have hid : v / b - v0 / b0 = (v * b0 - v0 * b) / (b * b0) := by
    field_simp [ne_of_gt hb_pos, ne_of_gt hb0_pos]
  rw [hid, abs_div, abs_of_pos hden_pos]
  have hdiff_b : |b - b0| ≤ |v - v0| + |t - t0| := by
    have : b - b0 = (v - v0) + (t - t0) := by dsimp [b, b0]; ring
    rw [this]
    exact abs_add_le _ _
  have hdiff_b_lt : |b - b0| < 2 * eps := by
    have := hdiff_b
    linarith
  have hnum1 : |v * b0 - v0 * b| ≤ |v - v0| * |b0| + |v0| * |b - b0| := by
    have hsplit : v * b0 - v0 * b = (v - v0) * b0 + v0 * (b0 - b) := by ring
    rw [hsplit]
    calc
      |(v - v0) * b0 + v0 * (b0 - b)|
          ≤ |(v - v0) * b0| + |v0 * (b0 - b)| := abs_add_le _ _
      _ = |v - v0| * |b0| + |v0| * |b - b0| := by
            rw [abs_mul, abs_mul, abs_sub_comm b0 b]
  have hnum2 : |v * b0 - v0 * b| ≤ eps * (bmax + 2 * vmax) := by
    have hb0abs : |b0| = b0 := abs_of_pos hb0_pos
    have hv0abs : |v0| = v0 := abs_of_nonneg hv0
    rw [hb0abs, hv0abs] at hnum1
    have h1 : |v - v0| * b0 ≤ eps * bmax := by
      exact mul_le_mul (le_of_lt hv) hb0_le (le_of_lt hb0_pos) (le_of_lt heps)
    have h2 : v0 * |b - b0| ≤ vmax * (2 * eps) := by
      exact mul_le_mul hvle (le_of_lt hdiff_b_lt) (abs_nonneg _) (le_trans hv0 hvle)
    nlinarith [hnum1, h1, h2]
  have hden_lb : bmin ^ 2 / 2 ≤ b * b0 := by
    have h1 : bmin / 2 ≤ b := hb_ge
    have h2 : bmin ≤ b0 := hble
    nlinarith [hbmin, hb_pos]
  have hB_nonneg : 0 ≤ eps * (bmax + 2 * vmax) := by
    have hbmax0 : 0 ≤ bmax := le_trans (le_of_lt hb0_pos) hb0_le
    have hvmax0 : 0 ≤ vmax := le_trans hv0 hvle
    nlinarith [heps, hbmax0, hvmax0]
  have hquot : |v * b0 - v0 * b| / (b * b0) ≤
      (eps * (bmax + 2 * vmax)) / (bmin ^ 2 / 2) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    exact mul_le_mul hnum2 hden_lb (by positivity) hB_nonneg
  have hright : (eps * (bmax + 2 * vmax)) / (bmin ^ 2 / 2) < η := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hbound]
  exact lt_of_le_of_lt hquot hright

lemma TPPapprox_close_of_close
    {t0 k0 t k s tmax η eps : ℝ}
    (hk0 : 0 < k0) (htmax : |t0| ≤ tmax)
    (heps : 0 < eps) (heps_k : eps ≤ k0 / 4)
    (hs0 : 0 ≤ s) (hs : s < eps)
    (ht : |t - t0| < eps) (hk : |k - k0| < eps)
    (hη : 0 < η)
    (hbound : 4 * eps * (k0 + tmax) < 3 * η * k0 ^ 2) :
    |TPPapprox t k s - TPPapprox t0 k0 0| < η := by
  have hk_lb : k0 - eps < k := by
    have := (abs_lt.mp hk).1
    linarith
  have hk_pos : 0 < k := by
    have : eps ≤ k0 / 4 := heps_k
    linarith
  have hk_ge : k0 / 2 ≤ k := by linarith
  have hs_lt_k : s ≤ k := by
    have : s < eps := hs
    have : eps ≤ k0 / 4 := heps_k
    linarith
  have hmax_k : max k s = k := max_eq_left hs_lt_k
  have hmax_k0 : max k0 (0 : ℝ) = k0 := max_eq_left hk0.le
  have hT1 : TPPapprox t k s = t / k := by
    simpa [TPPapprox, hmax_k]
  have hT0 : TPPapprox t0 k0 0 = t0 / k0 := by
    simpa [TPPapprox, hmax_k0]
  rw [hT1, hT0]
  have hden_pos : 0 < k * k0 := mul_pos hk_pos hk0
  have hid : t / k - t0 / k0 = (t * k0 - t0 * k) / (k * k0) := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hk0]
  rw [hid, abs_div, abs_of_pos hden_pos]
  have hnum1 : |t * k0 - t0 * k| ≤ |t - t0| * k0 + |t0| * |k - k0| := by
    have hsplit : t * k0 - t0 * k = (t - t0) * k0 + t0 * (k0 - k) := by ring
    rw [hsplit]
    calc
      |(t - t0) * k0 + t0 * (k0 - k)|
          ≤ |(t - t0) * k0| + |t0 * (k0 - k)| := abs_add_le _ _
      _ = |t - t0| * k0 + |t0| * |k - k0| := by
            rw [abs_mul, abs_mul, abs_of_pos hk0, abs_sub_comm k0 k]
  have htmax0 : 0 ≤ tmax := le_trans (abs_nonneg t0) htmax
  have hnum2 : |t * k0 - t0 * k| ≤ eps * (k0 + tmax) := by
    have h1 : |t - t0| * k0 ≤ eps * k0 :=
      mul_le_mul_of_nonneg_right (le_of_lt ht) hk0.le
    have h2 : |t0| * |k - k0| ≤ tmax * eps :=
      mul_le_mul htmax (le_of_lt hk) (abs_nonneg _) htmax0
    nlinarith [hnum1, h1, h2]
  have hden_lb : 3 * k0 ^ 2 / 4 ≤ k * k0 := by
    have h1 : k0 / 2 ≤ k := hk_ge
    nlinarith [hk0]
  have hB_nonneg : 0 ≤ eps * (k0 + tmax) :=
    mul_nonneg heps.le (by linarith [hk0, htmax0])
  have hquot : |t * k0 - t0 * k| / (k * k0) ≤
      (eps * (k0 + tmax)) / (3 * k0 ^ 2 / 4) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    exact mul_le_mul hnum2 hden_lb (by positivity) hB_nonneg
  have hright : (eps * (k0 + tmax)) / (3 * k0 ^ 2 / 4) < η := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hbound]
  exact lt_of_le_of_lt hquot hright

example (est : Sample 3 4 → ℝ → Vec 4) (ω : Sample 3 4) (lam : ℝ) (h : 0 < (4 : ℕ)) :
    FDPof est ω lam = FDPapprox ((Vof est ω lam : ℝ) / (4 : ℝ)) ((Tof est ω lam : ℝ) / (4 : ℝ)) (1 / (4 : ℝ)) := by
  rw [FDPof_eq_div_of_pos est ω lam (by norm_num)]
  unfold FDPapprox
  congr 2
  push_cast
  ring

example (est : Sample 3 4 → ℝ → Vec 4) (ω : Sample 3 4) (lam : ℝ) (h : 0 < (4 : ℕ)) :
    TPPof est ω lam = TPPapprox ((Tof est ω lam : ℝ) / (4 : ℝ)) ((kOf ω : ℝ) / (4 : ℝ)) (1 / (4 : ℝ)) := by
  rw [TPPof_eq_div_of_pos est ω lam (by norm_num)]
  rfl
