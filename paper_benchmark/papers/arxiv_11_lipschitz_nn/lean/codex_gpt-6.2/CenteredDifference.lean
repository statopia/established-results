import Mathlib

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace LipschitzApproximation

noncomputable def midpointDefect (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  f x - (f (x - h/2) + f (x + h/2))/2

theorem midpointDefect_integral {f g : ℝ → ℝ} {a b x h : ℝ} (hh : 0 ≤ h)
    (hL : a ≤ x - h/2) (hR : x + h/2 ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hg : ContinuousOn g (Icc a b)) :
    midpointDefect f x h = (1/2 : ℝ) * ∫ t in (0 : ℝ)..(h/2), (g (x-t) - g (x+t)) := by
  let s := Icc (0 : ℝ) (h/2)
  have hhalf : 0 ≤ h/2 := by positivity
  have hsub : MapsTo (fun t : ℝ => x-t) s (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hadd : MapsTo (fun t : ℝ => x+t) s (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let F (t : ℝ) := f (x-t) + f (x+t)
  let G (t : ℝ) := g (x+t) - g (x-t)
  have hd (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt F (G t) s t := by
    have hs : HasDerivWithinAt (fun t : ℝ => x-t) (-1) s t := by
      simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).hasDerivWithinAt
    have ha : HasDerivWithinAt (fun t : ℝ => x+t) 1 s t := by
      simpa using ((hasDerivAt_const t x).add (hasDerivAt_id t)).hasDerivWithinAt
    have hz := ((hf _ (hsub ht)).comp t hs hsub).add ((hf _ (hadd ht)).comp t ha hadd)
    convert hz using 1
    simp [G]
    ring
  have hg' : ContinuousOn G s := (hg.comp (by fun_prop) hadd).sub (hg.comp (by fun_prop) hsub)
  have hgf : IntervalIntegrable G volume 0 (h/2) := hg'.intervalIntegrable_of_Icc hhalf
  have hI : (∫ t in (0:ℝ)..(h/2), G t) = F (h/2) - F 0 := by
    apply integral_eq_sub_of_hasDeriv_right_of_le hhalf (fun t ht => (hd t ht).continuousWithinAt) _ hgf
    intro t ht
    exact ((hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  have hneg : (fun t : ℝ => g (x-t)-g (x+t)) = fun t => -G t := by
    funext t
    dsimp [G]
    ring
  rw [hneg, intervalIntegral.integral_neg, hI]
  unfold midpointDefect F
  simp
  ring

theorem midpointDefect_holder {f g : ℝ → ℝ} {a b x h B θ : ℝ}
    (hh : 0 ≤ h) (hL : a ≤ x - h/2) (hR : x+h/2 ≤ b)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hg : ContinuousOn g (Icc a b))
    (hH : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |g u - g v| ≤ B * |u-v|^θ) :
    |midpointDefect f x h| ≤ B * h ^ (1+θ) / 4 := by
  rw [midpointDefect_integral hh hL hR hf hg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have he (t : ℝ) (ht : t ∈ Ι (0:ℝ) (h/2)) : ‖g (x-t) - g (x+t)‖ ≤ B*h^θ := by
    have hhalf : 0 ≤ h/2 := by positivity
    rw [uIoc_of_le hhalf] at ht
    have hleft : x-t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hright : x+t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.norm_eq_abs]
    apply (hH _ hleft _ hright).trans
    apply mul_le_mul_of_nonneg_left _ hB
    exact Real.rpow_le_rpow (abs_nonneg _)
      (by rw [abs_of_nonpos (by linarith [ht.1])]; linarith [ht.2]) hθ
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (show 0 ≤ h/2 by positivity)] at hnorm
  apply (mul_le_mul_of_nonneg_left hnorm (by norm_num)).trans
  rw [Real.rpow_add' hh (by linarith), Real.rpow_one]
  ring_nf
  exact le_rfl

end LipschitzApproximation
