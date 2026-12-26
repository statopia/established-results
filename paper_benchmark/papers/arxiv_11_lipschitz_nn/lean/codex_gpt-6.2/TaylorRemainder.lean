import TaylorGrid

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace LipschitzApproximation

private theorem integral_one_sub_pow (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ n) = ((n : ℝ) + 1)⁻¹ := by
  let F (t : ℝ) := -((n : ℝ) + 1)⁻¹ * (1 - t) ^ (n + 1)
  have hF (t : ℝ) : HasDerivAt F ((1 - t) ^ n) t := by
    have hbase : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    convert (hbase.pow (n + 1)).const_mul (-((n : ℝ) + 1)⁻¹) using 1
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, mul_neg, mul_one, neg_mul]
    field_simp
  have hc : Continuous (fun t : ℝ => (1 - t) ^ n) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hc.intervalIntegrable _ _)]
  simp [F]

theorem integral_taylor_remainder (n : ℕ) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g (Icc 0 1)) :
    g 1 - taylorWithinEval g (n + 1) (Icc 0 1) 0 1 =
      ∫ t in (0 : ℝ)..1,
        ((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) *
          (iteratedDerivWithin (n + 1) g (Icc 0 1) t -
            iteratedDerivWithin (n + 1) g (Icc 0 1) 0) := by
  let D := iteratedDerivWithin (n + 1) g (Icc 0 1)
  let w (t : ℝ) := (n.factorial : ℝ)⁻¹ * (1 - t) ^ n
  let F (t : ℝ) := taylorWithinEval g n (Icc 0 1) t 1
  have hu := uniqueDiffOn_Icc_zero_one
  have hdiff := hg.differentiableOn_iteratedDerivWithin (m := n)
    (by exact_mod_cast n.lt_succ_self) hu
  have hg' : ContDiffOn ℝ (n : ℕ) g (Icc 0 1) := hg.of_le (by exact_mod_cast n.le_succ)
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt F (w t * D t) (Icc 0 1) t := by
    exact hasDerivWithinAt_taylorWithinEval_at_Icc 1 zero_lt_one ht hg' hdiff
  have hw : Continuous w := by unfold w; fun_prop
  have hD : ContinuousOn D (Icc 0 1) := hg.continuousOn_iteratedDerivWithin le_rfl hu
  have hint : IntervalIntegrable (fun t => w t * D t) volume 0 1 :=
    (hw.continuousOn.mul hD).intervalIntegrable_of_Icc zero_le_one
  have hc : IntervalIntegrable (fun t => w t * D 0) volume 0 1 :=
    (hw.mul continuous_const).intervalIntegrable _ _
  have hI : (∫ t in (0 : ℝ)..1, w t * D t) = g 1 - F 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
      (fun t ht => (hF t ht).continuousWithinAt)
      (fun t ht => ((hF t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) hint]
    simp [F]
  have hwI : (∫ t in (0 : ℝ)..1, w t * D 0) =
      (((n + 1 : ℝ) * n.factorial)⁻¹) * D 0 := by
    rw [intervalIntegral.integral_mul_const]
    dsimp only [w]
    rw [intervalIntegral.integral_const_mul, integral_one_sub_pow, mul_inv_rev]
  change _ = ∫ t in (0 : ℝ)..1, w t * (D t - D 0)
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub hint hc, hI, hwI, taylorWithinEval_succ]
  simp only [sub_zero, one_pow, mul_one, smul_eq_mul]
  change g 1 - (F 0 + _) = _
  ring

theorem taylor_error_of_top_derivative_bound (n : ℕ) {g : ℝ → ℝ} {C : ℝ}
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin (n + 1) g (Icc 0 1) t -
        iteratedDerivWithin (n + 1) g (Icc 0 1) 0| ≤ C) :
    |g 1 - taylorWithinEval g (n + 1) (Icc 0 1) 0 1| ≤ C := by
  rw [integral_taylor_remainder n hg, ← Real.norm_eq_abs]
  have hbound (t : ℝ) (ht : t ∈ Ι (0 : ℝ) 1) :
      ‖((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) *
          (iteratedDerivWithin (n + 1) g (Icc 0 1) t -
            iteratedDerivWithin (n + 1) g (Icc 0 1) 0)‖ ≤ C := by
    have ht' : t ∈ Icc (0 : ℝ) 1 :=
      Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht)
    have hpow : 0 ≤ (1 - t) ^ n := pow_nonneg (sub_nonneg.mpr ht'.2) _
    have hinv : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
    have hlt : (n.factorial : ℝ)⁻¹ * (1 - t) ^ n ≤ 1 := by
      have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
      apply mul_le_one₀
      · exact inv_le_one_of_one_le₀ hf
      · exact hpow
      · exact pow_le_one₀ (sub_nonneg.mpr ht'.2) (by linarith [ht'.1])
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hinv hpow), Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hlt).trans (h _ ht')
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

end LipschitzApproximation

namespace LipschitzApproximation

noncomputable def segmentAffine {d : ℕ} (a x : Point d) : ℝ →ᴬ[ℝ] Point d :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (x - a)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ ℝ a

@[simp] theorem segmentAffine_eval {d : ℕ} (a x : Point d) (t : ℝ) :
    segmentAffine a x t = t • (x - a) + a := rfl

theorem segmentAffine_mapsTo {d : ℕ} {a x : Point d}
    (ha : a ∈ cube d) (hx : x ∈ cube d) :
    MapsTo (segmentAffine a x) (Icc (0 : ℝ) 1) (cube d) := by
  intro t ht
  have he : segmentAffine a x t = (1 - t) • a + t • x := by
    rw [segmentAffine_eval, smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  exact convex_cube d ha hx (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem taylor_along_segment {d u : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) {a x : Point d}
    (ha : a ∈ cube d) (hx : x ∈ cube d) :
    let l := segmentAffine a x
    ContDiffOn ℝ (u : ℕ) (f ∘ l) (Icc 0 1) ∧
    ∀ j ≤ u, ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin j (f ∘ l) (Icc 0 1) t =
        iteratedFDerivWithin ℝ j f (cube d) (l t) (fun _ => x - a) := by
  let l := segmentAffine a x
  have hl := segmentAffine_mapsTo ha hx
  have hft := ((hf.ftaylorSeriesWithin (uniqueDiffOn_cube d)).comp_continuousAffineMap l).mono hl
  refine ⟨hft.contDiffOn, ?_⟩
  intro j hj t ht
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    ← hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj) uniqueDiffOn_Icc_zero_one ht]
  change iteratedFDerivWithin ℝ j f (cube d) (l t) (fun _ => l.contLinear 1) = _
  have he : l.contLinear 1 = x - a := by simp [l, segmentAffine]
  rw [he]

open scoped BigOperators in
noncomputable def diagonalTaylor {d : ℕ} (u : ℕ) (f : Point d → ℝ) (a x : Point d) : ℝ :=
  ∑ j ∈ Finset.range (u + 1), iteratedFDerivWithin ℝ j f (cube d) a
    (fun _ => x - a) / (j.factorial : ℝ)

theorem taylorAlong_eq_diagonalTaylor {d u : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) {a x : Point d}
    (ha : a ∈ cube d) (hx : x ∈ cube d) :
    taylorWithinEval (f ∘ segmentAffine a x) u (Icc 0 1) 0 1 =
      diagonalTaylor u f a x := by
  rw [taylor_within_apply, diagonalTaylor]
  apply Finset.sum_congr rfl
  intro j hj
  have hju : j ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [(taylor_along_segment hf ha hx).2 j hju 0 ⟨le_rfl, zero_le_one⟩]
  simp [div_eq_mul_inv, mul_comm]

theorem diagonalTaylor_error {d u : ℕ} {f : Point d → ℝ} {C : ℝ}
    (hf : ContDiffOn ℝ (u + 1 : ℕ) f (cube d)) {a x : Point d}
    (ha : a ∈ cube d) (hx : x ∈ cube d)
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedFDerivWithin ℝ (u + 1) f (cube d) (segmentAffine a x t) (fun _ => x - a) -
        iteratedFDerivWithin ℝ (u + 1) f (cube d) a (fun _ => x - a)| ≤ C) :
    |f x - diagonalTaylor (u + 1) f a x| ≤ C := by
  rw [← taylorAlong_eq_diagonalTaylor hf ha hx]
  obtain ⟨hc, he⟩ := taylor_along_segment hf ha hx
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |iteratedDerivWithin (u + 1) (f ∘ segmentAffine a x) (Icc 0 1) t -
        iteratedDerivWithin (u + 1) (f ∘ segmentAffine a x) (Icc 0 1) 0| ≤ C := by
    rw [he (u + 1) le_rfl t ht, he (u + 1) le_rfl 0 ⟨le_rfl, zero_le_one⟩]
    simpa using h t ht
  simpa using taylor_error_of_top_derivative_bound u hc hd

end LipschitzApproximation
