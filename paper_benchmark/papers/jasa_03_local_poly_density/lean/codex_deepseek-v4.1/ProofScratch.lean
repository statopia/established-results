import LocalPolyDensity

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

namespace DGP
variable {p : ℕ} (d : DGP p)

lemma ae_mem_support_densityMeasure :
    ∀ᵐ t ∂(densityMeasure d.f), t ∈ Set.Icc d.xL d.xU := by
  let s : Set ℝ := {t | t < d.xL ∨ d.xU < t}
  have hs : MeasurableSet s := measurableSet_Iio.union measurableSet_Ioi
  have hset : {t | ¬ t ∈ Set.Icc d.xL d.xU} = s := by
    ext t
    by_cases h1 : t < d.xL
    · have hnot : ¬ d.xL ≤ t := not_le.mpr h1
      simp [s, Set.mem_Icc, h1, hnot]
    · by_cases h2 : d.xU < t
      · have hnot : ¬ t ≤ d.xU := not_le.mpr h2
        have hle : d.xL ≤ t := le_of_not_gt h1
        simp [s, Set.mem_Icc, h2, hnot, hle]
      · have hle1 : d.xL ≤ t := le_of_not_gt h1
        have hle2 : t ≤ d.xU := le_of_not_gt h2
        simp [s, Set.mem_Icc, h1, h2, hle1, hle2]
  rw [ae_iff, hset]
  rw [densityMeasure, withDensity_apply _ hs]
  change (∫⁻ t, ENNReal.ofReal (d.f t) ∂(volume.restrict s)) = 0
  have hzero : ∀ᵐ t ∂(volume.restrict s), ENNReal.ofReal (d.f t) = 0 := by
    rw [ae_restrict_iff' hs]
    filter_upwards with t ht
    simp [d.hf_support t ht]
  rw [lintegral_congr_ae hzero]
  simp

lemma integral_indicator_pair (s r : ℝ) :
    (∫ t, ((if t ≤ s then (1 : ℝ) else 0) - d.F s) *
        ((if t ≤ r then (1 : ℝ) else 0) - d.F r) * d.f t) =
      d.F (min s r) - d.F s * d.F r := by
  let I : ℝ → ℝ → ℝ := fun a t => if t ≤ a then (1 : ℝ) else 0
  have hmin : ∀ t : ℝ, I s t * I r t = I (min s r) t := by
    intro t
    rcases le_total s r with hsr | hrs
    · by_cases hs : t ≤ s
      · have hr : t ≤ r := hs.trans hsr
        simp [I, min_eq_left hsr, hs, hr]
      · simp [I, min_eq_left hsr, hs]
    · by_cases hr : t ≤ r
      · have hs : t ≤ s := hr.trans hrs
        simp [I, min_eq_right hrs, hs, hr]
      · simp [I, min_eq_right hrs, hr]
  have hpt : (fun t => (I s t - d.F s) * (I r t - d.F r) * d.f t) =
      fun t => ((I s t * I r t) * d.f t - d.F s * (I r t * d.f t)) -
        d.F r * ((I s t - d.F s) * d.f t) := by
    funext t
    ring
  rw [hpt]
  have hIsr : Integrable (fun t => (I s t * I r t) * d.f t) volume := by
    have hcongr : (fun t => (I s t * I r t) * d.f t) =
        fun t => (if t ≤ min s r then (1 : ℝ) else 0) * d.f t := by
      funext t
      rw [hmin t]
    rw [hcongr]
    exact d.integrable_indicator_mul_f (min s r)
  have hIr : Integrable (fun t => I r t * d.f t) volume := by
    simpa [I] using d.integrable_indicator_mul_f r
  have hI1 : Integrable
      (fun t => (I s t * I r t) * d.f t - d.F s * (I r t * d.f t)) volume :=
    hIsr.sub (hIr.const_mul (d.F s))
  have hIsub : Integrable (fun t => (I s t - d.F s) * d.f t) volume := by
    have hbase : Integrable (fun t => I s t * d.f t - d.F s * d.f t) volume := by
      have h1 := d.integrable_indicator_mul_f s
      have h2 := d.hf_integrable.const_mul (d.F s)
      simpa [I] using h1.sub h2
    refine hbase.congr (Eventually.of_forall ?_)
    intro t
    ring
  have hI2 : Integrable (fun t => d.F r * ((I s t - d.F s) * d.f t)) volume :=
    hIsub.const_mul (d.F r)
  rw [integral_sub hI1 hI2]
  have hfirst : (∫ t, (I s t * I r t) * d.f t) = d.F (min s r) := by
    rw [show (fun t => (I s t * I r t) * d.f t) =
        fun t => (if t ≤ min s r then (1 : ℝ) else 0) * d.f t by
      funext t; rw [hmin t]]
    exact (d.F_eq_integral_Iic (min s r)).symm
  have hIr_int : (∫ t, I r t * d.f t) = d.F r := by
    simpa [I] using (d.F_eq_integral_Iic r).symm
  have hfirst_sub : (∫ t, ((I s t * I r t) * d.f t - d.F s * (I r t * d.f t))) =
      d.F (min s r) - d.F s * d.F r := by
    rw [integral_sub hIsr (hIr.const_mul (d.F s)), integral_const_mul,
      hfirst, hIr_int]
  have hIsub_int : (∫ t, (I s t - d.F s) * d.f t) = 0 := by
    simpa [I] using d.integral_indicator_sub_F_zero s
  have hsecond : (∫ t, d.F r * ((I s t - d.F s) * d.f t)) = 0 := by
    rw [integral_const_mul]
    rw [hIsub_int, mul_zero]
  rw [hfirst_sub, hsecond, sub_zero]

end DGP

namespace Kernel
variable (hk : Kernel)

lemma abs_dotProduct_polyVec_le {p : ℕ} (w : Fin (p + 1) → ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |polyVec p u ⬝ᵥ w| ≤ ∑ j : Fin (p + 1), |w j| := by
  calc
    |polyVec p u ⬝ᵥ w| = |∑ j : Fin (p + 1), polyVec p u j * w j| := rfl
    _ ≤ ∑ j : Fin (p + 1), |polyVec p u j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (p + 1), |polyVec p u j| * |w j| := by
          simp_rw [abs_mul]
    _ ≤ ∑ j : Fin (p + 1), |w j| := by
          apply Finset.sum_le_sum
          intro j _
          have h1 : |polyVec p u j| ≤ 1 := polyVec_abs_le_one p hu j
          simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (w j))

end Kernel

namespace DGP
variable {p : ℕ} (d : DGP p)

lemma linInfluenceKernel_coord_eq (K : ℝ → ℝ) (x h : ℝ) (k : Fin (p + 1)) (t u : ℝ) :
    linInfluenceKernel d K (unitVec p k) x h t u =
      ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
        (K u * d.f (x + h * u)) * polyVec p u k := by
  unfold linInfluenceKernel
  have hdot : polyVec p u ⬝ᵥ unitVec p k = polyVec p u k :=
    dotProduct_unitVec (polyVec p u) k.isLt
  rw [hdot]

lemma linInfluence_eq_interval_kernel (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (h : ℝ) (k : Fin (p + 1)) (t : ℝ) :
    linInfluence d hk.K x pt c h k t =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        linInfluenceKernel d hk.K (unitVec p k) x h t u := by
  unfold linInfluence
  apply intervalIntegral.integral_congr
  intro u _
  exact (d.linInfluenceKernel_coord_eq hk.K x h k t u).symm

lemma abs_linInfluenceKernel_le (hk : Kernel) (MK Mf : ℝ)
    (hMK : ∀ u, |hk.K u| ≤ MK) (hMf : ∀ t, |d.f t| ≤ Mf)
    (w : Fin (p + 1) → ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (t x h : ℝ) :
    |linInfluenceKernel d hk.K w x h t u| ≤
      MK * Mf * (∑ j : Fin (p + 1), |w j|) := by
  have hK : |hk.K u| ≤ MK := hMK u
  have hf : |d.f (x + h * u)| ≤ Mf := hMf (x + h * u)
  have hMK0 : 0 ≤ MK := (abs_nonneg (hk.K u)).trans hK
  have hMf0 : 0 ≤ Mf := (abs_nonneg (d.f (x + h * u))).trans hf
  have hF1 : 0 ≤ d.F (x + h * u) := d.F_nonneg _
  have hF2 : d.F (x + h * u) ≤ 1 := d.F_le_one _
  have hind : |((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u))| ≤ 1 := by
    by_cases hle : t ≤ x + h * u
    · simp only [hle, if_true]
      rw [abs_of_nonneg (sub_nonneg.mpr hF2)]
      linarith
    · have hzero : (if t ≤ x + h * u then (1 : ℝ) else 0) = 0 := by simp [hle]
      rw [hzero]
      have hle0 : 0 - d.F (x + h * u) ≤ 0 := by linarith
      rw [abs_of_nonpos hle0]
      linarith
  have hpoly : |polyVec p u ⬝ᵥ w| ≤ ∑ j : Fin (p + 1), |w j| :=
    Kernel.abs_dotProduct_polyVec_le w hu
  unfold linInfluenceKernel
  simp_rw [abs_mul]
  calc
    |((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u))| *
        (|hk.K u| * |d.f (x + h * u)|) * |polyVec p u ⬝ᵥ w|
        ≤ 1 * (MK * Mf) * (∑ j : Fin (p + 1), |w j|) := by gcongr <;> positivity
    _ = MK * Mf * (∑ j : Fin (p + 1), |w j|) := by ring

lemma abs_intervalIntegral_le_of_measurable_bound {a b C : ℝ} (hab : a ≤ b) {G : ℝ → ℝ}
    (hmeas : Measurable G) (hC0 : 0 ≤ C) (hbound : ∀ u ∈ Set.Icc a b, |G u| ≤ C) :
    |∫ u in a..b, G u| ≤ C * (b - a) := by
  have hint : IntervalIntegrable G volume a b :=
    intervalIntegrable_of_bound_Ioc hab hmeas (fun u hu => hbound u (Set.Ioc_subset_Icc_self hu))
  have h1 : |∫ u in a..b, G u| ≤ ∫ u in a..b, |G u| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := G) (a := a) (b := b) hab
  have hint_abs : IntervalIntegrable (fun u => |G u|) volume a b := hint.abs
  have hint_const : IntervalIntegrable (fun _ : ℝ => C) volume a b := intervalIntegrable_const
  have h2 : (∫ u in a..b, |G u|) ≤ ∫ u in a..b, C := by
    apply intervalIntegral.integral_mono_on hab hint_abs hint_const
    intro u hu
    exact hbound u hu
  have h3 : (∫ u in a..b, C) = C * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

lemma abs_linInfluence_le (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x h : ℝ) (k : Fin (p + 1)) (t : ℝ) :
    ∃ C ≥ 0, |linInfluence d hk.K x pt c h k t| ≤ C := by
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  let W : Fin (p + 1) → ℝ := unitVec p k
  have hW : ∑ j : Fin (p + 1), |W j| = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [W, unitVec]
    · intro j _ hj
      have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      simp [W, unitVec, hjk]
    · intro hk'
      exact (hk' (Finset.mem_univ k)).elim
  refine ⟨MK * Mf * (b - a),
    mul_nonneg (mul_nonneg hMK0 hMf0) (sub_nonneg.mpr hab), ?_⟩
  rw [d.linInfluence_eq_interval_kernel hk x pt c h k t]
  have hmeas : Measurable (fun u => linInfluenceKernel d hk.K W x h t u) := by
    exact (measurable_linInfluenceKernel d hk W x h).comp (measurable_const.prodMk measurable_id)
  have hbound : ∀ u ∈ Set.Icc a b, |linInfluenceKernel d hk.K W x h t u| ≤ MK * Mf * (∑ j, |W j|) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    exact d.abs_linInfluenceKernel_le hk MK Mf hMK hMf W hu' t x h
  have h := abs_intervalIntegral_le_of_measurable_bound (C := MK * Mf) hab hmeas
    (mul_nonneg hMK0 hMf0)
    (fun u hu => by simpa [hW] using hbound u hu)
  simpa [a, b, hW, mul_assoc] using h

lemma linInfluence_mean_zero (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x h : ℝ) (k : Fin (p + 1)) :
    (∫ t, linInfluence d hk.K x pt c h k t ∂(densityMeasure d.f)) = 0 := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  let F : ℝ → ℝ → ℝ := fun t u => linInfluenceKernel d hk.K (unitVec p k) x h t u
  let W : ℝ → ℝ → ℝ := fun t u => d.f t * F t u
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  have hW_meas : Measurable (Function.uncurry W) := by
    have hf : Measurable (fun z : ℝ × ℝ => d.f z.1) := d.hf_meas.comp measurable_fst
    exact hf.mul (measurable_linInfluenceKernel d hk (unitVec p k) x h)
  have hKproj : ∀ u ∈ Set.Icc a b, |polyVec p u ⬝ᵥ unitVec p k| ≤ 1 := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have hpoly : |polyVec p u k| ≤ 1 := polyVec_abs_le_one p hu' k
    have hdot : polyVec p u ⬝ᵥ unitVec p k = polyVec p u k :=
      dotProduct_unitVec (polyVec p u) k.isLt
    simpa [hdot] using hpoly
  have hF_bound : ∀ t ∈ Set.univ, ∀ u ∈ Set.Icc a b, |F t u| ≤ MK * Mf := by
    intro t _ u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have hFu := d.abs_linInfluenceKernel_le hk MK Mf hMK hMf (unitVec p k) hu' t x h
    have hsum : ∑ j : Fin (p + 1), |(unitVec p k) j| = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [unitVec]
      · intro j _ hj
        have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
        simp [unitVec, hjk]
      · intro hk'
        exact (hk' (Finset.mem_univ k)).elim
    simpa [F, hsum] using hFu
  have hmem : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioc a b))),
      z.2 ∈ Set.Ioc a b := by
    rw [ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
    filter_upwards with t
    exact ae_restrict_mem measurableSet_Ioc
  have hW_bound : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioc a b))),
      ‖Function.uncurry W z‖ ≤ |d.f z.1| * (MK * Mf) := by
    filter_upwards [hmem] with z hzu
    have hle : |F z.1 z.2| ≤ MK * Mf :=
      hF_bound z.1 (Set.mem_univ _) z.2 (Set.Ioc_subset_Icc_self hzu)
    rw [Real.norm_eq_abs]
    simp only [Function.uncurry, W, abs_mul]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg (d.f z.1))
  have hprod_int : Integrable (fun z : ℝ × ℝ => |d.f z.1| * (MK * Mf))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc a b))) :=
    d.hf_integrable.abs.mul_prod (integrable_const (MK * Mf))
  have hW_int : Integrable (Function.uncurry W)
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc a b))) :=
    Integrable.mono' hprod_int hW_meas.aestronglyMeasurable hW_bound
  have hstep1 : (∫ t, linInfluence d hk.K x pt c h k t ∂(densityMeasure d.f)) =
      ∫ t, ∫ u, W t u ∂(volume.restrict (Set.Ioc a b)) ∂volume := by
    rw [d.densityIntegral]
    apply integral_congr_ae
    filter_upwards with t
    rw [d.linInfluence_eq_interval_kernel hk x pt c h k t]
    rw [intervalIntegral.integral_of_le hab]
    change d.f t * (∫ u in Set.Ioc a b, F t u) = ∫ u in Set.Ioc a b, d.f t * F t u
    rw [integral_const_mul]
  rw [hstep1]
  rw [integral_integral_swap hW_int]
  apply integral_eq_zero_of_ae
  change ∀ᵐ u ∂(volume.restrict (Set.Ioc a b)), (∫ t, W t u) = (0 : ℝ)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with u hu
  have hinner : (∫ t, W t u ∂volume) = 0 := by
    have hW_eq : (fun t => W t u) = fun t =>
        (hk.K u * d.f (x + h * u) * polyVec p u k) *
          (((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) * d.f t) := by
      funext t
      change d.f t * linInfluenceKernel d hk.K (unitVec p k) x h t u = _
      rw [d.linInfluenceKernel_coord_eq hk.K x h k t u]
      ring
    rw [hW_eq, integral_const_mul, d.integral_indicator_sub_F_zero]
    ring
  exact hinner

noncomputable def linInfluenceWeight {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (w : Fin (p + 1) → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ) (t : ℝ) : ℝ :=
  ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
    linInfluenceKernel d K w x h t u

def linInfluenceComb {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ)
    (h : ℝ) (w : Fin (p + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (p + 1), w k * linInfluence d K x pt c h k t

lemma linInfluenceKernel_eq_sum_unitVec (hk : Kernel) (x h t u : ℝ)
    (w : Fin (p + 1) → ℝ) :
    linInfluenceKernel d hk.K w x h t u =
      ∑ k : Fin (p + 1),
        w k * linInfluenceKernel d hk.K (unitVec p k) x h t u := by
  unfold linInfluenceKernel
  rw [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [dotProduct_unitVec (polyVec p u) k.isLt]
  ring

lemma intervalIntegrable_linInfluenceKernel_unitVec (hk : Kernel) (x h t : ℝ)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : Fin (p + 1)) :
    IntervalIntegrable (fun u => linInfluenceKernel d hk.K (unitVec p k) x h t u) volume
      (intervalBounds pt c).1 (intervalBounds pt c).2 := by
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  let W : Fin (p + 1) → ℝ := unitVec p k
  have hsum : ∑ j : Fin (p + 1), |W j| = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [W, unitVec]
    · intro j _ hj
      have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      simp [W, unitVec, hjk]
    · intro hk'
      exact (hk' (Finset.mem_univ k)).elim
  have hmeas : Measurable (fun u => linInfluenceKernel d hk.K W x h t u) := by
    exact (measurable_linInfluenceKernel d hk W x h).comp
      (measurable_const.prodMk measurable_id)
  have hab : (intervalBounds pt c).1 ≤ (intervalBounds pt c).2 :=
    (intervalBounds_lt pt c hc0).le
  refine intervalIntegrable_of_bound_Ioc (C := MK * Mf) hab hmeas ?_
  intro u hu
  have huIcc : u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2 :=
    Set.Ioc_subset_Icc_self hu
  have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
    mem_Icc_neg_one_one_of_mem_region hc0 hc1 huIcc
  have hb := d.abs_linInfluenceKernel_le hk MK Mf hMK hMf W hu' t x h
  simpa [W, hsum] using hb

lemma linInfluenceWeight_eq_sum (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ℝ) (w : Fin (p + 1) → ℝ) (t : ℝ) :
    linInfluenceWeight d hk.K w x pt c h t =
      ∑ k : Fin (p + 1), w k * linInfluence d hk.K x pt c h k t := by
  unfold linInfluenceWeight
  rw [show (fun u => linInfluenceKernel d hk.K w x h t u) =
      fun u => ∑ k : Fin (p + 1),
        w k * linInfluenceKernel d hk.K (unitVec p k) x h t u by
    funext u
    exact d.linInfluenceKernel_eq_sum_unitVec hk x h t u w]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
    rw [d.linInfluence_eq_interval_kernel hk x pt c h k t]
  · intro k _
    exact (intervalIntegrable_linInfluenceKernel_unitVec d hk x h t pt c hc0 hc1 k).const_mul (w k)

lemma linInfluenceComb_eq_weight (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ℝ) (w : Fin (p + 1) → ℝ) (t : ℝ) :
    linInfluenceComb d hk.K x pt c h w t =
      linInfluenceWeight d hk.K w x pt c h t := by
  rw [d.linInfluenceWeight_eq_sum hk x pt c hc0 hc1 h w t]
  rfl

lemma linInfluenceComb_measurable (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ)
    (w : Fin (p + 1) → ℝ) :
    Measurable (fun t => linInfluenceComb d hk.K x pt c h w t) := by
  unfold linInfluenceComb
  exact Finset.measurable_sum _ (fun k _ =>
    measurable_const.mul (d.linInfluence_measurable_coord hk x pt c h k))

lemma linInfluenceWeight_measurable (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ℝ) (w : Fin (p + 1) → ℝ) :
    Measurable (fun t => linInfluenceWeight d hk.K w x pt c h t) := by
  have heq : (fun t => linInfluenceWeight d hk.K w x pt c h t) =
      fun t => linInfluenceComb d hk.K x pt c h w t := by
    funext t
    exact (d.linInfluenceComb_eq_weight hk x pt c hc0 hc1 h w t).symm
  rw [heq]
  exact d.linInfluenceComb_measurable hk x pt c h w

lemma linInfluenceComb_mean_zero (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x h : ℝ) (w : Fin (p + 1) → ℝ) :
    (∫ t, linInfluenceComb d hk.K x pt c h w t ∂(densityMeasure d.f)) = 0 := by
  have hint : ∀ k : Fin (p + 1),
      Integrable (fun t => w k * linInfluence d hk.K x pt c h k t) (densityMeasure d.f) := by
    intro k
    have hmeas : Measurable (fun t => linInfluence d hk.K x pt c h k t) :=
      d.linInfluence_measurable_coord hk x pt c h k
    have hInt : Integrable (fun t => linInfluence d hk.K x pt c h k t) (densityMeasure d.f) := by
      have hIntVol : Integrable (fun t =>
          d.f t * linInfluence d hk.K x pt c h k t) volume := by
        obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
        obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
        let W : Fin (p + 1) → ℝ := unitVec p k
        have hsum : ∑ j : Fin (p + 1), |W j| = 1 := by
          rw [Finset.sum_eq_single k]
          · simp [W, unitVec]
          · intro j _ hj
            have hjk : (j : ℕ) ≠ k := fun h' => hj (Fin.ext h')
            simp [W, unitVec, hjk]
          · intro hk'
            exact (hk' (Finset.mem_univ k)).elim
        have hmeas_prod : Measurable (Function.uncurry (fun t u =>
            d.f t * linInfluenceKernel d hk.K W x h t u)) :=
          (d.hf_meas.comp measurable_fst).mul (measurable_linInfluenceKernel d hk W x h)
        let a := (intervalBounds pt c).1
        let b := (intervalBounds pt c).2
        have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
        have hdom : Integrable (fun z : ℝ × ℝ => |d.f z.1| * (MK * Mf))
            ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc a b))) :=
          d.hf_integrable.abs.mul_prod (integrable_const (MK * Mf))
        have hbound : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioc a b))),
            ‖Function.uncurry (fun t u => d.f t * linInfluenceKernel d hk.K W x h t u) z‖ ≤
              |d.f z.1| * (MK * Mf) := by
          have hmem : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioc a b))),
              z.2 ∈ Set.Ioc a b := by
            rw [ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
            filter_upwards with t
            exact ae_restrict_mem measurableSet_Ioc
          filter_upwards [hmem] with z hzu
          have huIcc : z.2 ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hzu
          have hu' : z.2 ∈ Set.Icc (-1 : ℝ) 1 :=
            mem_Icc_neg_one_one_of_mem_region hc0 hc1 huIcc
          have hb := d.abs_linInfluenceKernel_le hk MK Mf hMK hMf W hu' z.1 x h
          rw [Real.norm_eq_abs]
          simp only [Function.uncurry, abs_mul]
          have hle : |linInfluenceKernel d hk.K W x h z.1 z.2| ≤ MK * Mf := by
            simpa [W, hsum] using hb
          exact mul_le_mul_of_nonneg_left hle (abs_nonneg (d.f z.1))
        have hIntProd : Integrable
            (Function.uncurry (fun t u => d.f t * linInfluenceKernel d hk.K W x h t u))
            ((volume : Measure ℝ).prod (volume.restrict (Set.Ioc a b))) :=
          Integrable.mono' hdom hmeas_prod.aestronglyMeasurable hbound
        have hLi : (fun t => linInfluence d hk.K x pt c h k t) =
            fun t => ∫ u, linInfluenceKernel d hk.K W x h t u ∂(volume.restrict (Set.Ioc a b)) := by
          funext t
          rw [d.linInfluence_eq_interval_kernel hk x pt c h k t, intervalIntegral.integral_of_le hab]
        have hEq : (fun t => d.f t * linInfluence d hk.K x pt c h k t) =
            fun t => d.f t * (∫ u, linInfluenceKernel d hk.K W x h t u ∂
              (volume.restrict (Set.Ioc a b))) := by
          funext t
          rw [congrFun hLi t]
        rw [hEq]
        simpa [← integral_const_mul] using hIntProd.integral_prod_left
      have hIntDensity : Integrable (fun t => linInfluence d hk.K x pt c h k t)
          (densityMeasure d.f) := by
        rw [densityMeasure]
        rw [integrable_withDensity_iff (d.hf_meas.ennreal_ofReal)
          (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
        simpa [ENNReal.toReal_ofReal (d.hf_nonneg _), mul_comm] using hIntVol
      exact hIntDensity
    exact hInt.const_mul (w k)
  have hsum_int : (∫ t, linInfluenceComb d hk.K x pt c h w t ∂(densityMeasure d.f)) =
      ∑ k : Fin (p + 1), ∫ t, w k * linInfluence d hk.K x pt c h k t ∂(densityMeasure d.f) := by
    simp only [linInfluenceComb]
    rw [integral_finset_sum]
    intro k _
    exact hint k
  rw [hsum_int]
  apply Finset.sum_eq_zero
  intro k _
  rw [integral_const_mul, d.linInfluence_mean_zero hk pt c hc0 hc1 x h k, mul_zero]

lemma min_add_mul_pos {x h u v : ℝ} (hh : 0 ≤ h) :
    min (x + h * u) (x + h * v) = x + h * min u v := by
  rcases le_total u v with huv | hvu
  · have hle : x + h * u ≤ x + h * v := by gcongr
    rw [min_eq_left hle, min_eq_left huv]
  · have hle : x + h * v ≤ x + h * u := by gcongr
    rw [min_eq_right hle, min_eq_right hvu]

lemma integral_sq_linInfluenceWeight (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) {h : ℝ} (hh : 0 < h)
    (w : Fin (p + 1) → ℝ) :
    (∫ t, (linInfluenceWeight d hk.K w x pt c h t) ^ 2 ∂(densityMeasure d.f)) =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        ∫ v in (intervalBounds pt c).1..(intervalBounds pt c).2,
          hk.K u * hk.K v * d.f (x + h * u) * d.f (x + h * v) *
            (d.F (x + h * min u v) - d.F (x + h * u) * d.F (x + h * v)) *
            (polyVec p u ⬝ᵥ w) * (polyVec p v ⬝ᵥ w) := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  let μR : Measure ℝ := volume.restrict (Set.Ioc a b)
  let A : ℝ → ℝ → ℝ := fun t u => linInfluenceKernel d hk.K w x h t u
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  let S : ℝ := ∑ j : Fin (p + 1), |w j|
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg (w j))
  let C : ℝ := MK * Mf * S
  have hC0 : 0 ≤ C := by positivity
  have hA_meas : Measurable (Function.uncurry A) := by
    simpa [A] using measurable_linInfluenceKernel d hk w x h
  have hA_bound : ∀ t u, u ∈ Set.Ioc a b → |A t u| ≤ C := by
    intro t u hu
    have huIcc : u ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 huIcc
    simpa [A, C, S] using d.abs_linInfluenceKernel_le hk MK Mf hMK hMf w hu' t x h
  have hA_intR : ∀ t, Integrable (A t) μR := by
    intro t
    have hmeas : Measurable (A t) := hA_meas.comp (measurable_const.prodMk measurable_id)
    have hint : IntervalIntegrable (A t) volume a b :=
      intervalIntegrable_of_bound_Ioc (C := C) hab hmeas (fun u hu => hA_bound t u hu)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint
  have hsquare_t : ∀ t, (linInfluenceWeight d hk.K w x pt c h t) ^ 2 =
      ∫ pru : ℝ × ℝ, A t pru.1 * A t pru.2 ∂(μR.prod μR) := by
    intro t
    unfold linInfluenceWeight
    rw [intervalIntegral.integral_of_le hab]
    change (∫ u, A t u ∂μR) ^ 2 = ∫ pru : ℝ × ℝ, A t pru.1 * A t pru.2 ∂(μR.prod μR)
    rw [pow_two, ← integral_prod_mul (μ := μR) (ν := μR) (f := A t) (g := A t)]
  let G : ℝ → (ℝ × ℝ) → ℝ := fun t pru => d.f t * A t pru.1 * A t pru.2
  have hG_meas : Measurable (Function.uncurry G) := by
    have hf : Measurable (fun z : ℝ × (ℝ × ℝ) => d.f z.1) :=
      d.hf_meas.comp measurable_fst
    have hAu : Measurable (fun z : ℝ × (ℝ × ℝ) => A z.1 z.2.1) :=
      hA_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hAv : Measurable (fun z : ℝ × (ℝ × ℝ) => A z.1 z.2.2) :=
      hA_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    simpa [Function.uncurry, G] using (hf.mul hAu).mul hAv
  have hpair_mem : ∀ᵐ pru ∂(μR.prod μR),
      pru.1 ∈ Set.Ioc a b ∧ pru.2 ∈ Set.Ioc a b := by
    have h1 : ∀ᵐ pru ∂(μR.prod μR), pru.1 ∈ Set.Ioc a b := by
      rw [ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      filter_upwards with v
      exact hu
    have h2 : ∀ᵐ pru ∂(μR.prod μR), pru.2 ∈ Set.Ioc a b := by
      rw [ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
      filter_upwards with u
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hv
    exact h1.and h2
  have hmem : ∀ᵐ z ∂((volume : Measure ℝ).prod (μR.prod μR)),
      z.2.1 ∈ Set.Ioc a b ∧ z.2.2 ∈ Set.Ioc a b := by
    have hpred : MeasurableSet {z : ℝ × (ℝ × ℝ) |
        z.2.1 ∈ Set.Ioc a b ∧ z.2.2 ∈ Set.Ioc a b} := by
      exact (measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd)).inter
        (measurableSet_Ioc.preimage (measurable_snd.comp measurable_snd))
    rw [ae_prod_iff_ae_ae hpred]
    filter_upwards with t
    exact hpair_mem
  have hdom : Integrable (fun z : ℝ × (ℝ × ℝ) => |d.f z.1| * (C * C))
      ((volume : Measure ℝ).prod (μR.prod μR)) := by
    exact (d.hf_integrable.abs.comp_fst (μR.prod μR)).mul_const (C * C)
  have hG_bound : ∀ᵐ z ∂((volume : Measure ℝ).prod (μR.prod μR)),
      ‖Function.uncurry G z‖ ≤ |d.f z.1| * (C * C) := by
    filter_upwards [hmem] with z hz
    rw [Real.norm_eq_abs]
    simp only [Function.uncurry, G, abs_mul]
    have hu1 := hA_bound z.1 z.2.1 hz.1
    have hu2 := hA_bound z.1 z.2.2 hz.2
    calc
      |d.f z.1| * |A z.1 z.2.1| * |A z.1 z.2.2|
          ≤ |d.f z.1| * C * C := by gcongr
      _ = |d.f z.1| * (C * C) := by ring
  have hG_int : Integrable (Function.uncurry G) ((volume : Measure ℝ).prod (μR.prod μR)) :=
    Integrable.mono' hdom hG_meas.aestronglyMeasurable hG_bound
  have hstep1 : (∫ t, (linInfluenceWeight d hk.K w x pt c h t) ^ 2 ∂(densityMeasure d.f)) =
      ∫ t, ∫ pru, G t pru ∂(μR.prod μR) ∂volume := by
    rw [d.densityIntegral]
    apply integral_congr_ae
    filter_upwards with t
    rw [hsquare_t t]
    have hcongr : (fun pru : ℝ × ℝ => G t pru) =
        fun pru => d.f t * (A t pru.1 * A t pru.2) := by
      funext pru
      simp only [G]
      ring
    rw [hcongr, ← integral_const_mul]
  have hswap : (∫ t, ∫ pru, G t pru ∂(μR.prod μR) ∂volume) =
      ∫ pru, ∫ t, G t pru ∂volume ∂(μR.prod μR) :=
    integral_integral_swap hG_int
  have hJ_int : Integrable (fun pru : ℝ × ℝ => ∫ t, G t pru ∂volume) (μR.prod μR) :=
    hG_int.integral_prod_right
  have hstep2 : (∫ pru, ∫ t, G t pru ∂volume ∂(μR.prod μR)) =
      ∫ u, ∫ v, ∫ t, G t (u, v) ∂volume ∂μR ∂μR := by
    rw [integral_prod _ hJ_int]
  have hJ_eq : ∀ u v,
      (∫ t, G t (u, v) ∂volume) =
        hk.K u * hk.K v * d.f (x + h * u) * d.f (x + h * v) *
          (d.F (x + h * min u v) - d.F (x + h * u) * d.F (x + h * v)) *
          (polyVec p u ⬝ᵥ w) * (polyVec p v ⬝ᵥ w) := by
    intro u v
    let Cu : ℝ := hk.K u * d.f (x + h * u) * (polyVec p u ⬝ᵥ w)
    let Cv : ℝ := hk.K v * d.f (x + h * v) * (polyVec p v ⬝ᵥ w)
    have hfun : (fun t => G t (u, v)) = fun t =>
        (Cu * Cv) * (((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
          ((if t ≤ x + h * v then (1 : ℝ) else 0) - d.F (x + h * v)) * d.f t) := by
      funext t
      simp only [G, A, linInfluenceKernel, Cu, Cv]
      ring
    have hpair' : (∫ t, (((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
          ((if t ≤ x + h * v then (1 : ℝ) else 0) - d.F (x + h * v))) * d.f t ∂volume) =
        d.F (x + h * min u v) - d.F (x + h * u) * d.F (x + h * v) := by
      rw [← min_add_mul_pos hh.le]
      exact d.integral_indicator_pair (x + h * u) (x + h * v)
    rw [hfun, integral_const_mul, hpair']
    dsimp [Cu, Cv]
    ring
  calc
    (∫ t, (linInfluenceWeight d hk.K w x pt c h t) ^ 2 ∂(densityMeasure d.f))
        = ∫ t, ∫ pru, G t pru ∂(μR.prod μR) ∂volume := hstep1
    _ = ∫ pru, ∫ t, G t pru ∂volume ∂(μR.prod μR) := hswap
    _ = ∫ u, ∫ v, ∫ t, G t (u, v) ∂volume ∂μR ∂μR := hstep2
    _ = ∫ u, ∫ v,
          hk.K u * hk.K v * d.f (x + h * u) * d.f (x + h * v) *
            (d.F (x + h * min u v) - d.F (x + h * u) * d.F (x + h * v)) *
            (polyVec p u ⬝ᵥ w) * (polyVec p v ⬝ᵥ w) ∂μR ∂μR := by
            apply integral_congr_ae
            filter_upwards with u
            apply integral_congr_ae
            filter_upwards with v
            exact hJ_eq u v
    _ = ∫ u in a..b, ∫ v in a..b,
          hk.K u * hk.K v * d.f (x + h * u) * d.f (x + h * v) *
            (d.F (x + h * min u v) - d.F (x + h * u) * d.F (x + h * v)) *
            (polyVec p u ⬝ᵥ w) * (polyVec p v ⬝ᵥ w) := by
            simp [μR, intervalIntegral.integral_of_le hab, a, b]

lemma linInfluenceWeight_smul (hk : Kernel) (a : ℝ) (w : Fin (p + 1) → ℝ)
    (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ) (t : ℝ) :
    linInfluenceWeight d hk.K (a • w) x pt c h t =
      a * linInfluenceWeight d hk.K w x pt c h t := by
  unfold linInfluenceWeight
  have hfun : (fun u => linInfluenceKernel d hk.K (a • w) x h t u) =
      fun u => a * linInfluenceKernel d hk.K w x h t u := by
    funext u
    unfold linInfluenceKernel
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
    have hdot : (∑ i : Fin (p + 1), polyVec p u i * (a * w i)) =
        a * ∑ i : Fin (p + 1), polyVec p u i * w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdot]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]

lemma integral_polyVec_dot_mul_K_zero (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      (polyVec p u ⬝ᵥ baseDensityWeight hk.K p pt c) * hk.K u) = 0 := by
  rw [hk.integral_polyVec_dot_mul_K p (baseDensityWeight hk.K p pt c) pt c hc0 hc1]
  have hbw := hk.base_weight_moment p 0 (Nat.succ_pos p) pt c hc0 hc1
  have hunit0 : (unitVec p 1) (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) = 0 := by
    simp [unitVec, show (0 : ℕ) ≠ 1 by norm_num]
  simpa [hunit0] using hbw

lemma abs_F_sub_linear_le (hp : 1 ≤ p) :
    ∃ L ≥ 0, ∀ x ∈ Set.Icc d.xL d.xU, ∀ t ∈ Set.Icc d.xL d.xU,
      |d.F t - d.F x - (t - x) * d.f x| ≤ L * |t - x| ^ 2 := by
  obtain ⟨Lf, hLf0, hLf⟩ := d.lipschitz_f hp
  refine ⟨Lf, hLf0, ?_⟩
  intro x hx t ht
  by_cases hxt : x ≤ t
  · have hcont : ContinuousOn d.f (Set.Icc x t) :=
      d.continuousOn_f.mono (fun s hs => ⟨le_trans hx.1 hs.1, le_trans hs.2 ht.2⟩)
    have hint : IntervalIntegrable d.f volume x t := hcont.intervalIntegrable_of_Icc hxt
    have hint_const : IntervalIntegrable (fun _ : ℝ => d.f x) volume x t := intervalIntegrable_const
    have hEq : d.F t - d.F x - (t - x) * d.f x =
        ∫ s in x..t, (d.f s - d.f x) := by
      rw [d.F_sub_eq_intervalIntegral hx ht,
        intervalIntegral.integral_sub hint hint_const,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hEq]
    have h1 : |∫ s in x..t, (d.f s - d.f x)| ≤ ∫ s in x..t, |d.f s - d.f x| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s => d.f s - d.f x) (a := x) (b := t) hxt
    have hint_abs : IntervalIntegrable (fun s => |d.f s - d.f x|) volume x t :=
      (hint.sub hint_const).abs
    have hint_c : IntervalIntegrable (fun _ : ℝ => Lf * (t - x)) volume x t :=
      intervalIntegrable_const
    have h2 : (∫ s in x..t, |d.f s - d.f x|) ≤ ∫ s in x..t, Lf * (t - x) := by
      apply intervalIntegral.integral_mono_on hxt hint_abs hint_c
      intro s hs
      have hs_supp : s ∈ Set.Icc d.xL d.xU :=
        ⟨le_trans hx.1 hs.1, le_trans hs.2 ht.2⟩
      have hl := hLf x hx s hs_supp
      have hs0 : 0 ≤ s - x := sub_nonneg.mpr hs.1
      have hle : s - x ≤ t - x := by linarith [hs.2]
      rw [abs_of_nonneg hs0] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left hle hLf0)
    have h3 : (∫ s in x..t, Lf * (t - x)) = Lf * (t - x) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h4 : Lf * (t - x) ^ 2 = Lf * |t - x| ^ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hxt)]
    calc
      |∫ s in x..t, (d.f s - d.f x)| ≤ ∫ s in x..t, |d.f s - d.f x| := h1
      _ ≤ ∫ s in x..t, Lf * (t - x) := h2
      _ = Lf * (t - x) ^ 2 := h3
      _ = Lf * |t - x| ^ 2 := h4
  · have htx : t ≤ x := le_of_not_ge hxt
    have hcont : ContinuousOn d.f (Set.Icc t x) :=
      d.continuousOn_f.mono (fun s hs => ⟨le_trans ht.1 hs.1, le_trans hs.2 hx.2⟩)
    have hint : IntervalIntegrable d.f volume t x := hcont.intervalIntegrable_of_Icc htx
    have hint_const : IntervalIntegrable (fun _ : ℝ => d.f x) volume t x := intervalIntegrable_const
    have hEq : d.F t - d.F x - (t - x) * d.f x =
        -(∫ s in t..x, (d.f s - d.f x)) := by
      rw [show d.F t - d.F x = -(d.F x - d.F t) by ring,
        d.F_sub_eq_intervalIntegral ht hx,
        intervalIntegral.integral_sub hint hint_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hEq, abs_neg]
    have h1 : |∫ s in t..x, (d.f s - d.f x)| ≤ ∫ s in t..x, |d.f s - d.f x| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s => d.f s - d.f x) (a := t) (b := x) htx
    have hint_abs : IntervalIntegrable (fun s => |d.f s - d.f x|) volume t x :=
      (hint.sub hint_const).abs
    have hint_c : IntervalIntegrable (fun _ : ℝ => Lf * (x - t)) volume t x :=
      intervalIntegrable_const
    have h2 : (∫ s in t..x, |d.f s - d.f x|) ≤ ∫ s in t..x, Lf * (x - t) := by
      apply intervalIntegral.integral_mono_on htx hint_abs hint_c
      intro s hs
      have hs_supp : s ∈ Set.Icc d.xL d.xU :=
        ⟨le_trans ht.1 hs.1, le_trans hs.2 hx.2⟩
      have hl := hLf x hx s hs_supp
      have hxs0 : 0 ≤ x - s := sub_nonneg.mpr hs.2
      have hrewrite : |s - x| = x - s := by
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
        ring
      have hxle : x - s ≤ x - t := by linarith [hs.1]
      rw [hrewrite] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left hxle hLf0)
    have h3 : (∫ s in t..x, Lf * (x - t)) = Lf * (x - t) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h4 : Lf * (x - t) ^ 2 = Lf * |t - x| ^ 2 := by
      have : x - t = |t - x| := by
        rw [abs_of_nonpos (by linarith : t - x ≤ 0)]
        ring
      rw [this]
    calc
      |∫ s in t..x, (d.f s - d.f x)| ≤ ∫ s in t..x, |d.f s - d.f x| := h1
      _ ≤ ∫ s in t..x, Lf * (x - t) := h2
      _ = Lf * (x - t) ^ 2 := h3
      _ = Lf * |t - x| ^ 2 := h4

lemma abs_double_intervalIntegral_le_const {a b C : ℝ} (hab : a ≤ b) {J : ℝ → ℝ → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (Set.Icc a b ×ˢ Set.Icc a b))
    (hC0 : 0 ≤ C) (hbound : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |J u v| ≤ C) :
    |∫ u in a..b, ∫ v in a..b, J u v| ≤ C * (b - a) ^ 2 := by
  have hinner_cont : ContinuousOn (fun u => ∫ v in a..b, J u v) (Set.Icc a b) :=
    continuousOn_parametric_intervalIntegral hab hJ
  have hinner_bound : ∀ u ∈ Set.Icc a b, |∫ v in a..b, J u v| ≤ C * (b - a) := by
    intro u hu
    have hJu_cont : ContinuousOn (fun v => J u v) (Set.Icc a b) :=
      hJ.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hu, hv⟩)
    have hint : IntervalIntegrable (fun v => J u v) volume a b :=
      hJu_cont.intervalIntegrable_of_Icc hab
    have h1 : |∫ v in a..b, J u v| ≤ ∫ v in a..b, |J u v| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun v => J u v) (a := a) (b := b) hab
    have h2 : (∫ v in a..b, |J u v|) ≤ ∫ v in a..b, C := by
      apply intervalIntegral.integral_mono_on hab hint.abs intervalIntegrable_const
      intro v hv
      exact hbound u hu v hv
    have h3 : (∫ v in a..b, C) = C * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hinner_int : IntervalIntegrable (fun u => ∫ v in a..b, J u v) volume a b :=
    hinner_cont.intervalIntegrable_of_Icc hab
  have h1 : |∫ u in a..b, ∫ v in a..b, J u v| ≤
      ∫ u in a..b, |∫ v in a..b, J u v| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun u => ∫ v in a..b, J u v) (a := a) (b := b) hab
  have h2 : (∫ u in a..b, |∫ v in a..b, J u v|) ≤
      ∫ u in a..b, C * (b - a) := by
    apply intervalIntegral.integral_mono_on hab hinner_int.abs intervalIntegrable_const
    intro u hu
    exact hinner_bound u hu
  have h3 : (∫ u in a..b, C * (b - a)) = C * (b - a) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

lemma intervalIntegral_double_mul_factor {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hG : ContinuousOn G (Set.Icc a b)) :
    (∫ u in a..b, ∫ v in a..b, F u * G v) =
      (∫ u in a..b, F u) * (∫ v in a..b, G v) := by
  have hGint : IntervalIntegrable G volume a b := hG.intervalIntegrable_of_Icc hab
  have hFint : IntervalIntegrable F volume a b := hF.intervalIntegrable_of_Icc hab
  calc
    (∫ u in a..b, ∫ v in a..b, F u * G v)
        = ∫ u in a..b, F u * (∫ v in a..b, G v) := by
            apply intervalIntegral.integral_congr
            intro u _
            dsimp only
            rw [intervalIntegral.integral_const_mul]
    _ = (∫ u in a..b, F u) * (∫ v in a..b, G v) := by
          rw [intervalIntegral.integral_mul_const]

lemma intervalIntegrable_double_of_continuousOn {a b : ℝ} (hab : a ≤ b) {J : ℝ → ℝ → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (Set.Icc a b ×ˢ Set.Icc a b)) :
    IntervalIntegrable (fun u => ∫ v in a..b, J u v) volume a b :=
  (continuousOn_parametric_intervalIntegral hab hJ).intervalIntegrable_of_Icc hab

lemma double_intervalIntegral_add {a b : ℝ} (hab : a ≤ b) {J K : ℝ → ℝ → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b)) :
    (∫ u in a..b, ∫ v in a..b, (J u v + K u v)) =
      (∫ u in a..b, ∫ v in a..b, J u v) + (∫ u in a..b, ∫ v in a..b, K u v) := by
  have hinner : (∫ u in a..b, ∫ v in a..b, (J u v + K u v)) =
      ∫ u in a..b, ((∫ v in a..b, J u v) + ∫ v in a..b, K u v) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    dsimp only
    have hJu : ContinuousOn (fun v => J u v) (Set.Icc a b) :=
      hJ.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hu, hv⟩)
    have hKu : ContinuousOn (fun v => K u v) (Set.Icc a b) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hu, hv⟩)
    rw [intervalIntegral.integral_add
      (hJu.intervalIntegrable_of_Icc hab) (hKu.intervalIntegrable_of_Icc hab)]
  rw [hinner]
  rw [intervalIntegral.integral_add (intervalIntegrable_double_of_continuousOn hab hJ)
    (intervalIntegrable_double_of_continuousOn hab hK)]

lemma double_intervalIntegral_sub {a b : ℝ} (hab : a ≤ b) {J K : ℝ → ℝ → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (Set.Icc a b ×ˢ Set.Icc a b))
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc a b)) :
    (∫ u in a..b, ∫ v in a..b, (J u v - K u v)) =
      (∫ u in a..b, ∫ v in a..b, J u v) - (∫ u in a..b, ∫ v in a..b, K u v) := by
  have hinner : (∫ u in a..b, ∫ v in a..b, (J u v - K u v)) =
      ∫ u in a..b, ((∫ v in a..b, J u v) - ∫ v in a..b, K u v) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    dsimp only
    have hJu : ContinuousOn (fun v => J u v) (Set.Icc a b) :=
      hJ.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hu, hv⟩)
    have hKu : ContinuousOn (fun v => K u v) (Set.Icc a b) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) (fun v hv => ⟨hu, hv⟩)
    rw [intervalIntegral.integral_sub
      (hJu.intervalIntegrable_of_Icc hab) (hKu.intervalIntegrable_of_Icc hab)]
  rw [hinner]
  rw [intervalIntegral.integral_sub (intervalIntegrable_double_of_continuousOn hab hJ)
    (intervalIntegrable_double_of_continuousOn hab hK)]

lemma double_intervalIntegral_const_mul {a b c : ℝ} (hab : a ≤ b) {J : ℝ → ℝ → ℝ}
    (_hJ : ContinuousOn (Function.uncurry J) (Set.Icc a b ×ˢ Set.Icc a b)) :
    (∫ u in a..b, ∫ v in a..b, c * J u v) =
      c * (∫ u in a..b, ∫ v in a..b, J u v) := by
  have hinner : (fun u => ∫ v in a..b, c * J u v) =
      fun u => c * ∫ v in a..b, J u v := by
    funext u
    rw [intervalIntegral.integral_const_mul]
  rw [hinner, intervalIntegral.integral_const_mul]

lemma continuousOn_uncurry_finset_sum {a b : ℝ} {ι : Type*} (s : Finset ι)
    {J : ι → ℝ → ℝ → ℝ}
    (hJ : ∀ i ∈ s, ContinuousOn (Function.uncurry (J i))
      (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (Function.uncurry (fun u v => ∑ i ∈ s, J i u v))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa [Function.uncurry] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ))
          (Set.Icc a b ×ˢ Set.Icc a b))
  | insert i s hi ih =>
      have hi_cont : ContinuousOn (Function.uncurry (J i))
          (Set.Icc a b ×ˢ Set.Icc a b) :=
        hJ i (Finset.mem_insert_self i s)
      have hs_cont : ContinuousOn (Function.uncurry (fun u v => ∑ j ∈ s, J j u v))
          (Set.Icc a b ×ˢ Set.Icc a b) :=
        ih (fun j hj => hJ j (Finset.mem_insert_of_mem hj))
      have hsum := hi_cont.add hs_cont
      simpa [Function.uncurry, Finset.sum_insert hi] using hsum

lemma double_intervalIntegral_finset_sum {a b : ℝ} (hab : a ≤ b) {ι : Type*}
    (s : Finset ι) {J : ι → ℝ → ℝ → ℝ}
    (hJ : ∀ i ∈ s, ContinuousOn (Function.uncurry (J i))
      (Set.Icc a b ×ˢ Set.Icc a b)) :
    (∫ u in a..b, ∫ v in a..b, ∑ i ∈ s, J i u v) =
      ∑ i ∈ s, ∫ u in a..b, ∫ v in a..b, J i u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hi_cont : ContinuousOn (Function.uncurry (J i))
          (Set.Icc a b ×ˢ Set.Icc a b) :=
        hJ i (Finset.mem_insert_self i s)
      have hs_cont : ContinuousOn (Function.uncurry (fun u v => ∑ j ∈ s, J j u v))
          (Set.Icc a b ×ˢ Set.Icc a b) :=
        continuousOn_uncurry_finset_sum s
          (fun j hj => hJ j (Finset.mem_insert_of_mem hj))
      have hsum_fun : (fun u v => ∑ j ∈ insert i s, J j u v) =
          fun u v => J i u v + ∑ j ∈ s, J j u v := by
        funext u v
        rw [Finset.sum_insert hi]
      have hrewrite : (∫ u in a..b, ∫ v in a..b, ∑ j ∈ insert i s, J j u v) =
          ∫ u in a..b, ∫ v in a..b, (J i u v + ∑ j ∈ s, J j u v) := by
        apply intervalIntegral.integral_congr
        intro u _
        apply intervalIntegral.integral_congr
        intro v _
        exact congrFun (congrFun hsum_fun u) v
      rw [hrewrite, double_intervalIntegral_add hab hi_cont hs_cont,
        ih (fun j hj => hJ j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma double_integral_factor_zero_left {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hG : ContinuousOn G (Set.Icc a b))
    (hzero : (∫ u in a..b, F u) = 0) :
    (∫ u in a..b, ∫ v in a..b, F u * G v) = 0 := by
  rw [intervalIntegral_double_mul_factor hab hF hG, hzero, zero_mul]

lemma double_integral_factor_zero_right {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (hG : ContinuousOn G (Set.Icc a b))
    (hzero : (∫ v in a..b, G v) = 0) :
    (∫ u in a..b, ∫ v in a..b, F u * G v) = 0 := by
  rw [intervalIntegral_double_mul_factor hab hF hG, hzero, mul_zero]

lemma integral_sq_linInfluenceWeight_base_sub_variance_le
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ C ≥ 0, ∀ x ∈ Set.Icc d.xL d.xU, ∀ h, 0 < h → h ≤ 1 →
      (∀ u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2,
        x + h * u ∈ Set.Icc d.xL d.xU) →
      |(∫ t, (linInfluenceWeight d hk.K (baseDensityWeight hk.K p pt c) x pt c h t) ^ 2
          ∂(densityMeasure d.f)) -
        h * (d.f x) ^ 3 * (baseDensityWeight hk.K p pt c ⬝ᵥ
          (kernelCovMatrix hk.K p pt c *ᵥ baseDensityWeight hk.K p pt c))|
        ≤ C * h ^ 2 := by
  classical
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨Lf, hLf0, hLf⟩ := d.lipschitz_f hp
  obtain ⟨L2, hL20, hL2⟩ := d.abs_F_sub_linear_le hp
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  have ha_mem : a ∈ Set.Icc (-1 : ℝ) 1 := by
    cases pt <;> simp [a, b, intervalBounds, kernelRegion] <;> constructor <;> linarith
  have hb_mem : b ∈ Set.Icc (-1 : ℝ) 1 := by
    cases pt <;> simp [a, b, intervalBounds, kernelRegion] <;> constructor <;> linarith
  have hba_le_two : b - a ≤ 2 := by
    have h1 : -1 ≤ a := ha_mem.1
    have h2 : b ≤ 1 := hb_mem.2
    linarith
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
  have harea : (b - a) ^ 2 ≤ 4 := by nlinarith
  let w0 := baseDensityWeight hk.K p pt c
  let g : ℝ → ℝ := fun u => hk.K u * (polyVec p u ⬝ᵥ w0)
  let S : ℝ := ∑ j : Fin (p + 1), |w0 j|
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg (w0 j))
  let Gmax : ℝ := MK * S
  have hGmax0 : 0 ≤ Gmax := mul_nonneg hMK0 hS0
  have hg_zero : (∫ u in a..b, g u) = 0 := by
    have hcongr : (fun u => g u) = fun u =>
        (polyVec p u ⬝ᵥ baseDensityWeight hk.K p pt c) * hk.K u := by
      funext u
      simp [g, w0, mul_comm]
    rw [hcongr]
    simpa [a, b] using integral_polyVec_dot_mul_K_zero hk pt c hc0 hc1
  have hg_bound : ∀ u, |g u| ≤ Gmax := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have hpoly := Kernel.abs_dotProduct_polyVec_le w0 hu
      have hK := hMK u
      calc
        |g u| = |hk.K u| * |polyVec p u ⬝ᵥ w0| := by simp [g, abs_mul]
        _ ≤ MK * S := mul_le_mul hK hpoly (abs_nonneg _) hMK0
        _ = Gmax := rfl
    · have hKzero : hk.K u = 0 := by
        apply hk.h_support
        have hnot : ¬ (-1 ≤ u ∧ u ≤ 1) := by simpa [Set.mem_Icc] using hu
        simpa [not_le] using not_and_or.mp hnot
      calc
        |g u| = 0 := by simp [g, hKzero]
        _ ≤ Gmax := hGmax0
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hpoly_cont : Continuous (fun u : ℝ => polyVec p u ⬝ᵥ w0) := by
    have heq : (fun u : ℝ => polyVec p u ⬝ᵥ w0) =
        fun u => (polyOfVec p w0).eval u := by
      funext u
      exact polyVec_dotProduct w0 u
    rw [heq]
    exact Polynomial.continuous (polyOfVec p w0)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    exact hKcont.mul hpoly_cont.continuousOn
  let DB : ℝ := 3 * L2 + Mf ^ 2 + 2 * Mf * L2 + L2 ^ 2
  let Bmax : ℝ := Mf ^ 2 + 2 * Mf * Lf
  let Cdiff : ℝ := Gmax ^ 2 * (Lf ^ 2 + Bmax * DB)
  let C : ℝ := 4 * Cdiff + 24 * Mf ^ 2 * Lf * Gmax ^ 2
  have hDB0 : 0 ≤ DB := by positivity
  have hBmax0 : 0 ≤ Bmax := by positivity
  have hCdiff0 : 0 ≤ Cdiff := by positivity
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro x hx h hh hle hxreg
  let fx := d.f x
  let F0 := d.F x
  let C0 := F0 * (1 - F0)
  let A : ℝ → ℝ := fun u => d.f (x + h * u) - fx
  let B : ℝ → ℝ := fun u => d.F (x + h * u) - F0 - h * u * fx
  let D : ℝ → ℝ → ℝ := fun u v =>
    d.F (x + h * min u v) - d.F (x + h * u) * d.F (x + h * v)
  let D0 : ℝ → ℝ → ℝ := fun u v =>
    C0 + h * fx * (min u v - F0 * (u + v))
  let J0 : ℝ → ℝ → ℝ := fun u v =>
    g u * g v * d.f (x + h * u) * d.f (x + h * v) * D u v
  let Bcoef : ℝ → ℝ → ℝ := fun u v => fx ^ 2 + fx * (A u + A v)
  let J1 : ℝ → ℝ → ℝ := fun u v => g u * g v * Bcoef u v * D0 u v
  have hsq_J0 :
      (∫ t, (linInfluenceWeight d hk.K w0 x pt c h t) ^ 2 ∂(densityMeasure d.f)) =
        ∫ u in a..b, ∫ v in a..b, J0 u v := by
    rw [d.integral_sq_linInfluenceWeight hk pt c hc0 hc1 x hh w0]
    apply intervalIntegral.integral_congr
    intro u _
    apply intervalIntegral.integral_congr
    intro v _
    simp only [J0, D, g, w0]
    ring
  have hA_bound : ∀ u ∈ Set.Icc a b, |A u| ≤ Lf * h := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have ht := hxreg u hu
    have hl := hLf x hx (x + h * u) ht
    have harg : x + h * u - x = h * u := by ring
    rw [harg, abs_mul, abs_of_pos hh] at hl
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu'
    have hmul : h * |u| ≤ h := by simpa using mul_le_mul_of_nonneg_left hu_abs hh.le
    calc
      |A u| = |d.f (x + h * u) - d.f x| := rfl
      _ ≤ Lf * (h * |u|) := hl
      _ ≤ Lf * h := mul_le_mul_of_nonneg_left hmul hLf0
  have hB_bound : ∀ u ∈ Set.Icc a b, |B u| ≤ L2 * h ^ 2 := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have ht := hxreg u hu
    have hl := hL2 x hx (x + h * u) ht
    have harg : x + h * u - x = h * u := by ring
    rw [harg] at hl
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu'
    have hsq : |h * u| ^ 2 ≤ h ^ 2 := by
      rw [abs_mul, mul_pow, abs_of_pos hh]
      have hu2 : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
      nlinarith [sq_nonneg h]
    calc
      |B u| = |d.F (x + h * u) - d.F x - (h * u) * d.f x| := by
        rfl
      _ ≤ L2 * |h * u| ^ 2 := hl
      _ ≤ L2 * h ^ 2 := mul_le_mul_of_nonneg_left hsq hL20
  have hD_bound : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |D u v| ≤ 1 := by
    intro u hu v hv
    have hFm0 : 0 ≤ d.F (x + h * min u v) := d.F_nonneg _
    have hFm1 : d.F (x + h * min u v) ≤ 1 := d.F_le_one _
    have hFu0 : 0 ≤ d.F (x + h * u) := d.F_nonneg _
    have hFu1 : d.F (x + h * u) ≤ 1 := d.F_le_one _
    have hFv0 : 0 ≤ d.F (x + h * v) := d.F_nonneg _
    have hFv1 : d.F (x + h * v) ≤ 1 := d.F_le_one _
    have hprod0 : 0 ≤ d.F (x + h * u) * d.F (x + h * v) := mul_nonneg hFu0 hFv0
    have hprod1 : d.F (x + h * u) * d.F (x + h * v) ≤ 1 := by
      calc
        d.F (x + h * u) * d.F (x + h * v) ≤ 1 * 1 :=
          mul_le_mul hFu1 hFv1 hFv0 (by norm_num)
        _ = 1 := by norm_num
    dsimp [D]
    rw [abs_le]
    constructor <;> nlinarith
  have hD0_bound : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |D0 u v| ≤ 1 + 3 * Mf := by
    intro u hu v hv
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have hv' : v ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hv)
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu'
    have hv_abs : |v| ≤ 1 := abs_le.mpr hv'
    have hm_abs : |min u v| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_min hu'.1 hv'.1, (min_le_left _ _).trans hu'.2⟩
    have hF0abs : |F0| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [d.F_nonneg x], d.F_le_one x⟩
    have hfxabs : |fx| ≤ Mf := hMf x
    have hC0abs : |C0| ≤ 1 := by
      have h1 : 0 ≤ C0 := mul_nonneg (d.F_nonneg x) (sub_nonneg.mpr (d.F_le_one x))
      have h2 : C0 ≤ 1 := by
        dsimp [C0]
        nlinarith [d.F_nonneg x, d.F_le_one x]
      rw [abs_of_nonneg h1]
      exact h2
    have hinner : |min u v - F0 * (u + v)| ≤ 3 := by
      calc
        |min u v - F0 * (u + v)| ≤ |min u v| + |F0 * (u + v)| := abs_sub _ _
        _ = |min u v| + |F0| * |u + v| := by rw [abs_mul]
        _ ≤ 1 + 1 * 2 := by
          have huv : |u + v| ≤ 2 := by
            calc |u + v| ≤ |u| + |v| := abs_add_le _ _
              _ ≤ 1 + 1 := add_le_add hu_abs hv_abs
              _ = 2 := by norm_num
          gcongr
        _ = 3 := by norm_num
    have hh_abs : |h| = h := abs_of_pos hh
    calc
      |D0 u v| = |C0 + h * fx * (min u v - F0 * (u + v))| := rfl
      _ ≤ |C0| + |h * fx * (min u v - F0 * (u + v))| := abs_add_le _ _
      _ = |C0| + (|h| * |fx|) * |min u v - F0 * (u + v)| := by
        dsimp [C0]
        rw [abs_mul, abs_mul, abs_mul]
      _ ≤ 1 + (1 * Mf) * 3 := by
        rw [hh_abs]
        gcongr
      _ ≤ 1 + 3 * Mf := by nlinarith
  have hDsub_bound : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      |D u v - D0 u v| ≤ DB * h ^ 2 := by
    intro u hu v hv
    have hm_mem : min u v ∈ Set.Icc a b :=
      ⟨le_min hu.1 hv.1, (min_le_left _ _).trans hu.2⟩
    have hBu := hB_bound u hu
    have hBv := hB_bound v hv
    have hBm := hB_bound (min u v) hm_mem
    have hu_abs : |u| ≤ 1 := by
      exact abs_le.mpr (mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu))
    have hv_abs : |v| ≤ 1 := by
      exact abs_le.mpr (mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hv))
    have hF0abs : |F0| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [d.F_nonneg x], d.F_le_one x⟩
    have hfx_abs : |fx| ≤ Mf := hMf x
    have hfx2 : fx ^ 2 ≤ Mf ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg fx) hfx_abs 2
      simpa [sq_abs] using this
    have hh2_nonneg : 0 ≤ h ^ 2 := sq_nonneg h
    have hh2le1 : h ^ 2 ≤ 1 := by nlinarith [hh.le, hle]
    have hh3le2 : h ^ 3 ≤ h ^ 2 := by
      have := mul_le_of_le_one_right hh2_nonneg hle
      nlinarith [this]
    have hh4le2 : h ^ 4 ≤ h ^ 2 := by
      have := mul_le_mul_of_nonneg_left hh2le1 hh2_nonneg
      nlinarith [this]
    let t1 : ℝ := B (min u v) - F0 * (B u + B v)
    let t2 : ℝ := h ^ 2 * fx ^ 2 * (u * v)
    let t3 : ℝ := h * fx * (v * B u)
    let t4 : ℝ := h * fx * (u * B v)
    let t5 : ℝ := B u * B v
    have ht1 : |t1| ≤ 3 * L2 * h ^ 2 := by
      have hsum : |B u + B v| ≤ 2 * L2 * h ^ 2 := by
        calc |B u + B v| ≤ |B u| + |B v| := abs_add_le _ _
          _ ≤ L2 * h ^ 2 + L2 * h ^ 2 := add_le_add hBu hBv
          _ = 2 * L2 * h ^ 2 := by ring
      calc
        |t1| ≤ |B (min u v)| + |F0 * (B u + B v)| := abs_sub _ _
        _ = |B (min u v)| + |F0| * |B u + B v| := by rw [abs_mul]
        _ ≤ L2 * h ^ 2 + 1 * (2 * L2 * h ^ 2) := by gcongr
        _ = 3 * L2 * h ^ 2 := by ring
    have ht2 : |t2| ≤ Mf ^ 2 * h ^ 2 := by
      have huv_abs : |u * v| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg u, abs_nonneg v, hu_abs, hv_abs]
      calc
        |t2| = h ^ 2 * fx ^ 2 * |u * v| := by
          dsimp [t2]
          rw [abs_mul, abs_mul, abs_of_nonneg hh2_nonneg, abs_of_nonneg (sq_nonneg fx)]
        _ ≤ h ^ 2 * Mf ^ 2 * 1 := by gcongr
        _ = Mf ^ 2 * h ^ 2 := by ring
    have ht3 : |t3| ≤ Mf * L2 * h ^ 2 := by
      calc
        |t3| = h * |fx| * |v| * |B u| := by
          dsimp [t3]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh]
          ring
        _ ≤ h * Mf * 1 * (L2 * h ^ 2) := by gcongr
        _ = Mf * L2 * h ^ 3 := by ring
        _ ≤ Mf * L2 * h ^ 2 := mul_le_mul_of_nonneg_left hh3le2 (mul_nonneg hMf0 hL20)
    have ht4 : |t4| ≤ Mf * L2 * h ^ 2 := by
      calc
        |t4| = h * |fx| * |u| * |B v| := by
          dsimp [t4]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh]
          ring
        _ ≤ h * Mf * 1 * (L2 * h ^ 2) := by gcongr
        _ = Mf * L2 * h ^ 3 := by ring
        _ ≤ Mf * L2 * h ^ 2 := mul_le_mul_of_nonneg_left hh3le2 (mul_nonneg hMf0 hL20)
    have ht5 : |t5| ≤ L2 ^ 2 * h ^ 2 := by
      calc
        |t5| = |B u| * |B v| := by dsimp [t5]; rw [abs_mul]
        _ ≤ (L2 * h ^ 2) * (L2 * h ^ 2) := mul_le_mul hBu hBv (abs_nonneg _) (by positivity)
        _ = L2 ^ 2 * h ^ 4 := by ring
        _ ≤ L2 ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_left hh4le2 (sq_nonneg L2)
    have hDeq : D u v - D0 u v = t1 - t2 - t3 - t4 - t5 := by
      dsimp [D, D0, B, C0, t1, t2, t3, t4, t5, F0, fx]
      ring
    rw [hDeq]
    calc
      |t1 - t2 - t3 - t4 - t5| ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by
        have h1 := abs_sub (t1 - t2 - t3 - t4) t5
        have h2 := abs_sub (t1 - t2 - t3) t4
        have h3 := abs_sub (t1 - t2) t3
        have h4 := abs_sub t1 t2
        linarith
      _ ≤ (3 * L2 + Mf ^ 2 + Mf * L2 + Mf * L2 + L2 ^ 2) * h ^ 2 := by
        nlinarith [ht1, ht2, ht3, ht4, ht5]
      _ = DB * h ^ 2 := by dsimp [DB]; ring
  have hBcoef_bound : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |Bcoef u v| ≤ Bmax := by
    intro u hu v hv
    have hAu := (hA_bound u hu).trans (mul_le_of_le_one_right hLf0 hle)
    have hAv := (hA_bound v hv).trans (mul_le_of_le_one_right hLf0 hle)
    have hfx_abs : |fx| ≤ Mf := hMf x
    have hfx2 : fx ^ 2 ≤ Mf ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg fx) hfx_abs 2
      simpa [sq_abs] using this
    have hfx2_abs : |fx ^ 2| ≤ Mf ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg fx)]
      exact hfx2
    have hsum : |A u + A v| ≤ 2 * Lf := by
      calc |A u + A v| ≤ |A u| + |A v| := abs_add_le _ _
        _ ≤ Lf + Lf := add_le_add hAu hAv
        _ = 2 * Lf := by ring
    have hprod : |fx * (A u + A v)| ≤ 2 * Mf * Lf := by
      rw [abs_mul]
      calc |fx| * |A u + A v| ≤ Mf * (2 * Lf) :=
        mul_le_mul hfx_abs hsum (abs_nonneg _) hMf0
        _ = 2 * Mf * Lf := by ring
    calc
      |Bcoef u v| = |fx ^ 2 + fx * (A u + A v)| := rfl
      _ ≤ |fx ^ 2| + |fx * (A u + A v)| := abs_add_le _ _
      _ ≤ Mf ^ 2 + 2 * Mf * Lf := add_le_add hfx2_abs hprod
      _ = Bmax := rfl
  have hJ0J1_bound : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      |J0 u v - J1 u v| ≤ Cdiff * h ^ 2 := by
    intro u hu v hv
    have hgu := hg_bound u
    have hgv := hg_bound v
    have hgprod : |g u * g v| ≤ Gmax ^ 2 := by
      rw [abs_mul]
      calc |g u| * |g v| ≤ Gmax * Gmax :=
        mul_le_mul hgu hgv (abs_nonneg _) hGmax0
        _ = Gmax ^ 2 := by ring
    have hAu := hA_bound u hu
    have hAv := hA_bound v hv
    have hAuAv : |A u * A v| ≤ Lf ^ 2 * h ^ 2 := by
      rw [abs_mul]
      calc |A u| * |A v| ≤ (Lf * h) * (Lf * h) :=
        mul_le_mul hAu hAv (abs_nonneg _) (mul_nonneg hLf0 hh.le)
        _ = Lf ^ 2 * h ^ 2 := by ring
    have hD := hD_bound u hu v hv
    have hDsub := hDsub_bound u hu v hv
    have hBc := hBcoef_bound u hu v hv
    have hpoint : J0 u v - J1 u v =
        (g u * g v) * ((A u * A v) * D u v + Bcoef u v * (D u v - D0 u v)) := by
      dsimp [J0, J1, A, Bcoef]
      ring
    have hinner : |(A u * A v) * D u v + Bcoef u v * (D u v - D0 u v)| ≤
        (Lf ^ 2 + Bmax * DB) * h ^ 2 := by
      have h1 : |(A u * A v) * D u v| ≤ Lf ^ 2 * h ^ 2 := by
        rw [abs_mul]
        calc |A u * A v| * |D u v| ≤ (Lf ^ 2 * h ^ 2) * 1 :=
          mul_le_mul hAuAv hD (abs_nonneg _) (mul_nonneg (sq_nonneg Lf) (sq_nonneg h))
          _ = Lf ^ 2 * h ^ 2 := by ring
      have h2 : |Bcoef u v * (D u v - D0 u v)| ≤ Bmax * DB * h ^ 2 := by
        rw [abs_mul]
        calc |Bcoef u v| * |D u v - D0 u v| ≤ Bmax * (DB * h ^ 2) :=
          mul_le_mul hBc hDsub (abs_nonneg _) hBmax0
          _ = Bmax * DB * h ^ 2 := by ring
      calc
        |(A u * A v) * D u v + Bcoef u v * (D u v - D0 u v)|
            ≤ |(A u * A v) * D u v| + |Bcoef u v * (D u v - D0 u v)| := abs_add_le _ _
        _ ≤ Lf ^ 2 * h ^ 2 + Bmax * DB * h ^ 2 := add_le_add h1 h2
        _ = (Lf ^ 2 + Bmax * DB) * h ^ 2 := by ring
    rw [hpoint, abs_mul]
    calc
      |g u * g v| * |(A u * A v) * D u v + Bcoef u v * (D u v - D0 u v)|
          ≤ Gmax ^ 2 * ((Lf ^ 2 + Bmax * DB) * h ^ 2) :=
            mul_le_mul hgprod hinner (abs_nonneg _) (sq_nonneg Gmax)
      _ = Cdiff * h ^ 2 := by simp [Cdiff]; ring
  have hf_comp_cont : ContinuousOn (fun u : ℝ => d.f (x + h * u)) (Set.Icc a b) :=
    d.continuousOn_f.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
      (fun u hu => hxreg u hu)
  have hF_comp_cont : ContinuousOn (fun u : ℝ => d.F (x + h * u)) (Set.Icc a b) :=
    d.continuousOn_F.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
      (fun u hu => hxreg u hu)
  have hA_cont : ContinuousOn A (Set.Icc a b) :=
    hf_comp_cont.sub continuousOn_const
  let rect : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hfst_rect : ContinuousOn (fun z : ℝ × ℝ => z.1) rect := continuous_fst.continuousOn
  have hsnd_rect : ContinuousOn (fun z : ℝ × ℝ => z.2) rect := continuous_snd.continuousOn
  have hgU : ContinuousOn (fun z : ℝ × ℝ => g z.1) rect :=
    hg_cont.comp hfst_rect (fun z hz => hz.1)
  have hgV : ContinuousOn (fun z : ℝ × ℝ => g z.2) rect :=
    hg_cont.comp hsnd_rect (fun z hz => hz.2)
  have hfU : ContinuousOn (fun z : ℝ × ℝ => d.f (x + h * z.1)) rect :=
    hf_comp_cont.comp hfst_rect (fun z hz => hz.1)
  have hfV : ContinuousOn (fun z : ℝ × ℝ => d.f (x + h * z.2)) rect :=
    hf_comp_cont.comp hsnd_rect (fun z hz => hz.2)
  have hFU : ContinuousOn (fun z : ℝ × ℝ => d.F (x + h * z.1)) rect :=
    hF_comp_cont.comp hfst_rect (fun z hz => hz.1)
  have hFV : ContinuousOn (fun z : ℝ × ℝ => d.F (x + h * z.2)) rect :=
    hF_comp_cont.comp hsnd_rect (fun z hz => hz.2)
  have hmin_rect : ContinuousOn (fun z : ℝ × ℝ => min z.1 z.2) rect :=
    continuous_min.continuousOn
  have hFm : ContinuousOn (fun z : ℝ × ℝ => d.F (x + h * min z.1 z.2)) rect :=
    hF_comp_cont.comp hmin_rect
      (fun z hz => ⟨le_min hz.1.1 hz.2.1, (min_le_left _ _).trans hz.1.2⟩)
  have hD_rect : ContinuousOn (fun z : ℝ × ℝ => D z.1 z.2) rect := by
    simpa [D, Function.uncurry] using hFm.sub (hFU.mul hFV)
  have huv_rect : ContinuousOn (fun z : ℝ × ℝ => z.1 + z.2) rect :=
    hfst_rect.add hsnd_rect
  have hD0_rect : ContinuousOn (fun z : ℝ × ℝ => D0 z.1 z.2) rect := by
    have h : ContinuousOn (fun z : ℝ × ℝ =>
        C0 + h * fx * (min z.1 z.2 - F0 * (z.1 + z.2))) rect :=
      continuousOn_const.add
        (continuousOn_const.mul (hmin_rect.sub (continuousOn_const.mul huv_rect)))
    simpa [D0, Function.uncurry] using h
  have hA1 : ContinuousOn (fun z : ℝ × ℝ => A z.1) rect :=
    hA_cont.comp hfst_rect (fun z hz => hz.1)
  have hA2 : ContinuousOn (fun z : ℝ × ℝ => A z.2) rect :=
    hA_cont.comp hsnd_rect (fun z hz => hz.2)
  have hBcoef_rect : ContinuousOn (fun z : ℝ × ℝ => Bcoef z.1 z.2) rect := by
    have h : ContinuousOn (fun z : ℝ × ℝ => fx ^ 2 + fx * (A z.1 + A z.2)) rect :=
      continuousOn_const.add (continuousOn_const.mul (hA1.add hA2))
    simpa [Bcoef, Function.uncurry] using h
  have hJ0_rect : ContinuousOn (fun z : ℝ × ℝ => J0 z.1 z.2) rect := by
    have h := (((hgU.mul hgV).mul hfU).mul hfV).mul hD_rect
    simpa [J0, Function.uncurry] using h
  have hJ1_rect : ContinuousOn (fun z : ℝ × ℝ => J1 z.1 z.2) rect := by
    have h := (((hgU.mul hgV).mul hBcoef_rect).mul hD0_rect)
    simpa [J1, Function.uncurry] using h
  have hJdiff_rect : ContinuousOn (fun z : ℝ × ℝ => J0 z.1 z.2 - J1 z.1 z.2) rect :=
    hJ0_rect.sub hJ1_rect
  have hJdiff_int_le :
      |(∫ u in a..b, ∫ v in a..b, J0 u v) - (∫ u in a..b, ∫ v in a..b, J1 u v)| ≤
        4 * Cdiff * h ^ 2 := by
    have hJ0c : ContinuousOn (Function.uncurry J0)
        (Set.Icc a b ×ˢ Set.Icc a b) := by
      simpa [rect, Function.uncurry] using hJ0_rect
    have hJ1c : ContinuousOn (Function.uncurry J1)
        (Set.Icc a b ×ˢ Set.Icc a b) := by
      simpa [rect, Function.uncurry] using hJ1_rect
    have hEq := double_intervalIntegral_sub hab hJ0c hJ1c
    rw [← hEq]
    have hCnonneg : 0 ≤ Cdiff * h ^ 2 := mul_nonneg hCdiff0 (sq_nonneg h)
    have hJdiffc : ContinuousOn (Function.uncurry (fun u v => J0 u v - J1 u v))
        (Set.Icc a b ×ˢ Set.Icc a b) := by
      simpa [rect, Function.uncurry] using hJdiff_rect
    have hAbs := abs_double_intervalIntegral_le_const hab
      hJdiffc hCnonneg (by
        intro u hu v hv
        exact hJ0J1_bound u hu v hv)
    have harea' : Cdiff * h ^ 2 * (b - a) ^ 2 ≤ Cdiff * h ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left harea hCnonneg
    exact hAbs.trans (by nlinarith)
  let uTimes : ℝ → ℝ := fun u => u * g u
  let Ag : ℝ → ℝ := fun u => A u * g u
  have huTimes_cont : ContinuousOn uTimes (Set.Icc a b) :=
    continuous_id.continuousOn.mul hg_cont
  have hAg_cont : ContinuousOn Ag (Set.Icc a b) := hA_cont.mul hg_cont
  have hgg_zero : (∫ u in a..b, ∫ v in a..b, g u * g v) = 0 :=
    double_integral_factor_zero_right hab hg_cont hg_cont hg_zero
  have hutg_zero : (∫ u in a..b, ∫ v in a..b, uTimes u * g v) = 0 :=
    double_integral_factor_zero_right hab huTimes_cont hg_cont hg_zero
  have hgtv_zero : (∫ u in a..b, ∫ v in a..b, g u * uTimes v) = 0 :=
    double_integral_factor_zero_left hab hg_cont huTimes_cont hg_zero
  have hAgg_zero : (∫ u in a..b, ∫ v in a..b, Ag u * g v) = 0 :=
    double_integral_factor_zero_right hab hAg_cont hg_cont hg_zero
  have hgAg_zero : (∫ u in a..b, ∫ v in a..b, g u * Ag v) = 0 :=
    double_integral_factor_zero_left hab hg_cont hAg_cont hg_zero
  have hgg_cont : ContinuousOn (Function.uncurry (fun u v => g u * g v)) rect := by
    simpa [Function.uncurry] using hgU.mul hgV
  have hutg_cont : ContinuousOn (Function.uncurry (fun u v => uTimes u * g v)) rect := by
    have huU : ContinuousOn (fun z : ℝ × ℝ => uTimes z.1) rect :=
      huTimes_cont.comp hfst_rect (fun z hz => hz.1)
    simpa [Function.uncurry] using huU.mul hgV
  have hgtv_cont : ContinuousOn (Function.uncurry (fun u v => g u * uTimes v)) rect := by
    have huV : ContinuousOn (fun z : ℝ × ℝ => uTimes z.2) rect :=
      huTimes_cont.comp hsnd_rect (fun z hz => hz.2)
    simpa [Function.uncurry] using hgU.mul huV
  have hAgg_cont : ContinuousOn (Function.uncurry (fun u v => Ag u * g v)) rect := by
    have hAgU : ContinuousOn (fun z : ℝ × ℝ => Ag z.1) rect :=
      hAg_cont.comp hfst_rect (fun z hz => hz.1)
    simpa [Function.uncurry] using hAgU.mul hgV
  have hgAg_cont : ContinuousOn (Function.uncurry (fun u v => g u * Ag v)) rect := by
    have hAgV : ContinuousOn (fun z : ℝ × ℝ => Ag z.2) rect :=
      hAg_cont.comp hsnd_rect (fun z hz => hz.2)
    simpa [Function.uncurry] using hgU.mul hAgV
  let T : Fin 7 → ℝ → ℝ → ℝ :=
    ![ fun u v => (fx ^ 2 * C0) * (g u * g v),
       fun u v => -(h * fx ^ 3 * F0 * (uTimes u * g v)),
       fun u v => -(h * fx ^ 3 * F0 * (g u * uTimes v)),
       fun u v => (fx * C0) * (Ag u * g v),
       fun u v => (fx * C0) * (g u * Ag v),
       fun u v => (h * fx ^ 3) * (min u v * (g u * g v)),
       fun u v => h * fx ^ 2 * (A u + A v) * (min u v - F0 * (u + v)) * g u * g v ]
  have hJ1_eq_sum : ∀ u v, J1 u v = ∑ i : Fin 7, T i u v := by
    intro u v
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.sum_univ_one, T]
    dsimp [J1, Bcoef, D0, A, uTimes, Ag, C0, F0]
    ring
  have hTcont : ∀ i : Fin 7, ContinuousOn (Function.uncurry (T i)) rect := by
    intro i
    fin_cases i <;> simp only [T, Function.uncurry, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    · simpa using continuousOn_const.mul (hgU.mul hgV)
    · have huU : ContinuousOn (fun z : ℝ × ℝ => uTimes z.1) rect :=
        huTimes_cont.comp hfst_rect (fun z hz => hz.1)
      simpa using (continuousOn_const.mul (huU.mul hgV)).neg
    · have huV : ContinuousOn (fun z : ℝ × ℝ => uTimes z.2) rect :=
        huTimes_cont.comp hsnd_rect (fun z hz => hz.2)
      simpa using (continuousOn_const.mul (hgU.mul huV)).neg
    · have hAgU : ContinuousOn (fun z : ℝ × ℝ => Ag z.1) rect :=
        hAg_cont.comp hfst_rect (fun z hz => hz.1)
      simpa using continuousOn_const.mul (hAgU.mul hgV)
    · have hAgV : ContinuousOn (fun z : ℝ × ℝ => Ag z.2) rect :=
        hAg_cont.comp hsnd_rect (fun z hz => hz.2)
      simpa using continuousOn_const.mul (hgU.mul hAgV)
    · simpa using continuousOn_const.mul (hmin_rect.mul (hgU.mul hgV))
    · have hminA : ContinuousOn (fun z : ℝ × ℝ => min z.1 z.2 - F0 * (z.1 + z.2)) rect :=
        hmin_rect.sub (continuousOn_const.mul huv_rect)
      have hc : ContinuousOn (fun _ : ℝ × ℝ => h * fx ^ 2) rect := continuousOn_const
      have hinner : ContinuousOn (fun z : ℝ × ℝ =>
          (A z.1 + A z.2) * ((min z.1 z.2 - F0 * (z.1 + z.2)) * (g z.1 * g z.2))) rect :=
        (hA1.add hA2).mul (hminA.mul (hgU.mul hgV))
      have hprod := hc.mul hinner
      simpa [Function.uncurry, mul_assoc] using hprod
  have hT0 : (∫ u in a..b, ∫ v in a..b, T 0 u v) = 0 := by
    have hEq : (∫ u in a..b, ∫ v in a..b, T 0 u v) =
        ∫ u in a..b, ∫ v in a..b, (fx ^ 2 * C0) * (g u * g v) := by
      apply intervalIntegral.integral_congr
      intro u _
      apply intervalIntegral.integral_congr
      intro v _
      simp [T]
    rw [hEq, double_intervalIntegral_const_mul hab hgg_cont, hgg_zero, mul_zero]
  have hT1 : (∫ u in a..b, ∫ v in a..b, T 1 u v) = 0 := by
    have hEq : (∫ u in a..b, ∫ v in a..b, T 1 u v) =
        ∫ u in a..b, ∫ v in a..b, (-h * fx ^ 3 * F0) * (uTimes u * g v) := by
      apply intervalIntegral.integral_congr
      intro u _
      apply intervalIntegral.integral_congr
      intro v _
      simp [T]
    rw [hEq, double_intervalIntegral_const_mul hab hutg_cont, hutg_zero, mul_zero]
  have hT2 : (∫ u in a..b, ∫ v in a..b, T 2 u v) = 0 := by
    have hEq : (∫ u in a..b, ∫ v in a..b, T 2 u v) =
        ∫ u in a..b, ∫ v in a..b, (-h * fx ^ 3 * F0) * (g u * uTimes v) := by
      apply intervalIntegral.integral_congr
      intro u _
      apply intervalIntegral.integral_congr
      intro v _
      simp [T]
    rw [hEq, double_intervalIntegral_const_mul hab hgtv_cont, hgtv_zero, mul_zero]
  have hT3 : (∫ u in a..b, ∫ v in a..b, T 3 u v) = 0 := by
    have hEq : (∫ u in a..b, ∫ v in a..b, T 3 u v) =
        ∫ u in a..b, ∫ v in a..b, (fx * C0) * (Ag u * g v) := by
      apply intervalIntegral.integral_congr
      intro u _
      apply intervalIntegral.integral_congr
      intro v _
      simp [T]
    rw [hEq, double_intervalIntegral_const_mul hab hAgg_cont, hAgg_zero, mul_zero]
  have hT4 : (∫ u in a..b, ∫ v in a..b, T 4 u v) = 0 := by
    have hEq : (∫ u in a..b, ∫ v in a..b, T 4 u v) =
        ∫ u in a..b, ∫ v in a..b, (fx * C0) * (g u * Ag v) := by
      apply intervalIntegral.integral_congr
      intro u _
      apply intervalIntegral.integral_congr
      intro v _
      simp [T]
    rw [hEq, double_intervalIntegral_const_mul hab hgAg_cont, hgAg_zero, mul_zero]
  let B0 : ℝ := w0 ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ w0)
  have hB0_eq : (∫ u in a..b, ∫ v in a..b, min u v * (g u * g v)) = B0 := by
    have h := (hk.kernelCovMatrix_quadratic_eq_min p pt c hc0 hc1 w0).symm
    simpa [B0, g, a, b, mul_comm, mul_left_comm, mul_assoc] using h
  have hmin_gg_cont : ContinuousOn (Function.uncurry (fun u v => min u v * (g u * g v))) rect := by
    simpa [Function.uncurry] using hmin_rect.mul (hgU.mul hgV)
  have hT5 : (∫ u in a..b, ∫ v in a..b, T 5 u v) = (h * fx ^ 3) * B0 := by
    have hEq : (∫ u in a..b, ∫ v in a..b, T 5 u v) =
        ∫ u in a..b, ∫ v in a..b, (h * fx ^ 3) * (min u v * (g u * g v)) := by
      apply intervalIntegral.integral_congr
      intro u _
      apply intervalIntegral.integral_congr
      intro v _
      simp [T]
    rw [hEq, double_intervalIntegral_const_mul hab hmin_gg_cont, hB0_eq]
  let R : ℝ → ℝ → ℝ := T 6
  have hR_cont : ContinuousOn (Function.uncurry R) rect := by
    simpa [R] using hTcont 6
  have hR_bound : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      |R u v| ≤ (6 * Mf ^ 2 * Lf * Gmax ^ 2) * h ^ 2 := by
    intro u hu v hv
    have hAu := hA_bound u hu
    have hAv := hA_bound v hv
    have hsumA : |A u + A v| ≤ 2 * Lf * h := by
      calc |A u + A v| ≤ |A u| + |A v| := abs_add_le _ _
        _ ≤ Lf * h + Lf * h := add_le_add hAu hAv
        _ = 2 * Lf * h := by ring
    have hu_abs : |u| ≤ 1 := abs_le.mpr
      (mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu))
    have hv_abs : |v| ≤ 1 := abs_le.mpr
      (mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hv))
    have hF0abs : |F0| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [d.F_nonneg x], d.F_le_one x⟩
    have hm_abs : |min u v| ≤ 1 := by
      have hu_b : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu_abs
      have hv_b : -1 ≤ v ∧ v ≤ 1 := abs_le.mp hv_abs
      exact abs_le.mpr ⟨le_min hu_b.1 hv_b.1, (min_le_left _ _).trans hu_b.2⟩
    have hfactor : |min u v - F0 * (u + v)| ≤ 3 := by
      calc
        |min u v - F0 * (u + v)| ≤ |min u v| + |F0 * (u + v)| := abs_sub _ _
        _ = |min u v| + |F0| * |u + v| := by rw [abs_mul]
        _ ≤ 1 + 1 * 2 := by
          have huv : |u + v| ≤ 2 := by
            calc |u + v| ≤ |u| + |v| := abs_add_le _ _
              _ ≤ 1 + 1 := add_le_add hu_abs hv_abs
              _ = 2 := by norm_num
          gcongr
        _ = 3 := by norm_num
    have hgg : |g u * g v| ≤ Gmax ^ 2 := by
      rw [abs_mul]
      calc |g u| * |g v| ≤ Gmax * Gmax :=
        mul_le_mul (hg_bound u) (hg_bound v) (abs_nonneg _) hGmax0
        _ = Gmax ^ 2 := by ring
    have hfx_abs : |fx| ≤ Mf := hMf x
    have hfx2 : fx ^ 2 ≤ Mf ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg fx) hfx_abs 2
      simpa [sq_abs] using this
    calc
      |R u v| = |h * fx ^ 2 * (A u + A v) * (min u v - F0 * (u + v)) * g u * g v| := by
        simp [R, T]
      _ = h * fx ^ 2 * |A u + A v| * |min u v - F0 * (u + v)| * |g u| * |g v| := by
        repeat rw [abs_mul]
        rw [abs_of_pos hh, abs_of_nonneg (sq_nonneg fx)]
      _ ≤ h * Mf ^ 2 * |A u + A v| * |min u v - F0 * (u + v)| * |g u| * |g v| := by
          gcongr
      _ ≤ h * Mf ^ 2 * (2 * Lf * h) * |min u v - F0 * (u + v)| * |g u| * |g v| := by
          gcongr
      _ ≤ h * Mf ^ 2 * (2 * Lf * h) * 3 * |g u| * |g v| := by
          gcongr
      _ ≤ h * Mf ^ 2 * (2 * Lf * h) * 3 * Gmax * |g v| := by
          gcongr
          exact hg_bound u
      _ ≤ h * Mf ^ 2 * (2 * Lf * h) * 3 * Gmax * Gmax := by
          gcongr
          exact hg_bound v
      _ = (6 * Mf ^ 2 * Lf * Gmax ^ 2) * h ^ 2 := by ring
  have hR_int_le :
      |∫ u in a..b, ∫ v in a..b, R u v| ≤
        24 * Mf ^ 2 * Lf * Gmax ^ 2 * h ^ 2 := by
    have hCnonneg : 0 ≤ 6 * Mf ^ 2 * Lf * Gmax ^ 2 * h ^ 2 := by positivity
    have hAbs := abs_double_intervalIntegral_le_const hab hR_cont hCnonneg (by
      intro u hu v hv
      exact hR_bound u hu v hv)
    have harea' : (6 * Mf ^ 2 * Lf * Gmax ^ 2 * h ^ 2) * (b - a) ^ 2 ≤
        (6 * Mf ^ 2 * Lf * Gmax ^ 2 * h ^ 2) * 4 :=
      mul_le_mul_of_nonneg_left harea hCnonneg
    calc
      |∫ u in a..b, ∫ v in a..b, R u v|
          ≤ (6 * Mf ^ 2 * Lf * Gmax ^ 2 * h ^ 2) * (b - a) ^ 2 := hAbs
      _ ≤ (6 * Mf ^ 2 * Lf * Gmax ^ 2 * h ^ 2) * 4 := harea'
      _ = 24 * Mf ^ 2 * Lf * Gmax ^ 2 * h ^ 2 := by ring
  have hJ1_int : (∫ u in a..b, ∫ v in a..b, J1 u v) =
      (h * fx ^ 3) * B0 + ∫ u in a..b, ∫ v in a..b, R u v := by
    have hJ1_sum_int : (∫ u in a..b, ∫ v in a..b, J1 u v) =
        ∑ i : Fin 7, ∫ u in a..b, ∫ v in a..b, T i u v := by
      have hEq : (∫ u in a..b, ∫ v in a..b, J1 u v) =
          ∫ u in a..b, ∫ v in a..b, ∑ i : Fin 7, T i u v := by
        apply intervalIntegral.integral_congr
        intro u _
        apply intervalIntegral.integral_congr
        intro v _
        exact hJ1_eq_sum u v
      rw [hEq]
      exact double_intervalIntegral_finset_sum hab Finset.univ
        (fun i _ => hTcont i)
    rw [hJ1_sum_int]
    have hsum7 : ∀ F : Fin 7 → ℝ,
        (∑ i : Fin 7, F i) = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 := by
      intro F
      simp [Fin.sum_univ_succ]
      ring
    rw [hsum7 (fun i => ∫ u in a..b, ∫ v in a..b, T i u v)]
    rw [hT0, hT1, hT2, hT3, hT4, hT5]
    have hR_eq : (∫ u in a..b, ∫ v in a..b, T 6 u v) =
        ∫ u in a..b, ∫ v in a..b, R u v := rfl
    rw [hR_eq]
    ring
  have hMain : (∫ t, (linInfluenceWeight d hk.K w0 x pt c h t) ^ 2
        ∂(densityMeasure d.f)) - h * fx ^ 3 * B0 =
      ((∫ u in a..b, ∫ v in a..b, J0 u v) -
        (∫ u in a..b, ∫ v in a..b, J1 u v)) +
        ∫ u in a..b, ∫ v in a..b, R u v := by
    rw [hsq_J0, hJ1_int]
    ring
  calc
    |(∫ t, (linInfluenceWeight d hk.K w0 x pt c h t) ^ 2 ∂(densityMeasure d.f)) -
        h * fx ^ 3 * B0|
        = |((∫ u in a..b, ∫ v in a..b, J0 u v) -
            (∫ u in a..b, ∫ v in a..b, J1 u v)) +
            ∫ u in a..b, ∫ v in a..b, R u v| := by rw [hMain]
    _ ≤ |(∫ u in a..b, ∫ v in a..b, J0 u v) -
          (∫ u in a..b, ∫ v in a..b, J1 u v)| +
          |∫ u in a..b, ∫ v in a..b, R u v| := abs_add_le _ _
    _ ≤ 4 * Cdiff * h ^ 2 + 24 * Mf ^ 2 * Lf * Gmax ^ 2 * h ^ 2 :=
      add_le_add hJdiff_int_le hR_int_le
    _ = C * h ^ 2 := by simp [C]; ring

end DGP

end

end LocalPolyDensity
