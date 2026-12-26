import CLT
import ProofScratch

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

namespace DGP

variable {p : ℕ} (d : DGP p)

instance instIsProbabilityMeasureDensityMeasure :
    IsProbabilityMeasure (densityMeasure d.f) := d.hprob

lemma intervalBounds_sub_le_two (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (intervalBounds pt c).2 - (intervalBounds pt c).1 ≤ 2 := by
  cases pt <;> simp [intervalBounds, kernelRegion] <;> linarith

lemma abs_linInfluenceWeight_le_of_bounds (hk : Kernel) {MK Mf : ℝ}
    (hMK0 : 0 ≤ MK) (hMf0 : 0 ≤ Mf)
    (hMK : ∀ u, |hk.K u| ≤ MK) (hMf : ∀ t, |d.f t| ≤ Mf)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (x h : ℝ) (w : Fin (p + 1) → ℝ) (t : ℝ) :
    |d.linInfluenceWeight hk.K w x pt c h t| ≤
      2 * MK * Mf * (∑ j : Fin (p + 1), |w j|) := by
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  have hS0 : 0 ≤ ∑ j : Fin (p + 1), |w j| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC0 : 0 ≤ MK * Mf * (∑ j : Fin (p + 1), |w j|) := by positivity
  have hmeas : Measurable (fun u => linInfluenceKernel d hk.K w x h t u) :=
    (measurable_linInfluenceKernel d hk w x h).comp
      (measurable_const.prodMk measurable_id)
  have hbound : ∀ u ∈ Set.Icc a b,
      |linInfluenceKernel d hk.K w x h t u| ≤
        MK * Mf * (∑ j : Fin (p + 1), |w j|) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    exact d.abs_linInfluenceKernel_le hk MK Mf hMK hMf w hu' t x h
  have hle := abs_intervalIntegral_le_of_measurable_bound (a := a) (b := b)
    (C := MK * Mf * (∑ j : Fin (p + 1), |w j|)) hab hmeas hC0 hbound
  have hba := intervalBounds_sub_le_two pt c hc0 hc1
  calc
    |d.linInfluenceWeight hk.K w x pt c h t|
        = |∫ u in a..b, linInfluenceKernel d hk.K w x h t u| := rfl
    _ ≤ (MK * Mf * (∑ j : Fin (p + 1), |w j|)) * (b - a) := hle
    _ ≤ (MK * Mf * (∑ j : Fin (p + 1), |w j|)) * 2 :=
        mul_le_mul_of_nonneg_left hba hC0
    _ = 2 * MK * Mf * (∑ j : Fin (p + 1), |w j|) := by ring

lemma abs_linInfluenceWeight_densityWeight_le (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ B ≥ (0 : ℝ), ∀ (x h t : ℝ),
      |d.linInfluenceWeight hk.K (densityWeight d hk.K x pt c) x pt c h t| ≤ B := by
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨mf, hmfpos, hmf⟩ := d.exists_f_pos_lower
  let w0 := baseDensityWeight hk.K p pt c
  let S0 := ∑ j : Fin (p + 1), |w0 j|
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let B := 2 * MK * Mf * (mf⁻¹ * S0)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB0, ?_⟩
  intro x h t
  by_cases hx : x ∈ Set.Icc d.xL d.xU
  · let w := densityWeight d hk.K x pt c
    have hw : w = (d.f x)⁻¹ • w0 :=
      d.densityWeight_eq_smul_base hk pt c hc0 hc1 hx
    have hsum_le : (∑ j : Fin (p + 1), |w j|) ≤ mf⁻¹ * S0 := by
      rw [hw]
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
        abs_of_pos (d.hf_pos x hx)]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hmfpos (hmf x hx)) hS0
    have hle := d.abs_linInfluenceWeight_le_of_bounds hk hMK0 hMf0 hMK hMf
      pt c hc0 hc1 x h w t
    have hcoef : 0 ≤ 2 * MK * Mf := by positivity
    calc
      |d.linInfluenceWeight hk.K (densityWeight d hk.K x pt c) x pt c h t|
          = |d.linInfluenceWeight hk.K w x pt c h t| := rfl
      _ ≤ 2 * MK * Mf * (∑ j : Fin (p + 1), |w j|) := hle
      _ ≤ 2 * MK * Mf * (mf⁻¹ * S0) :=
          mul_le_mul_of_nonneg_left hsum_le hcoef
      _ = B := rfl
  · have hfzero : d.f x = 0 := by
      apply d.hf_support
      have hnot : ¬ (d.xL ≤ x ∧ x ≤ d.xU) := by simpa [Set.Icc] using hx
      rcases not_and_or.mp hnot with hlt | hgt
      · exact Or.inl (not_le.mp hlt)
      · exact Or.inr (not_le.mp hgt)
    have hwzero : densityWeight d hk.K x pt c = 0 := by
      unfold densityWeight
      have hAzero : d.Amat hk.K x pt c = 0 := by
        simp [DGP.Amat, hfzero]
      rw [hAzero]
      simp
    have hgzero : d.linInfluenceWeight hk.K (densityWeight d hk.K x pt c)
        x pt c h t = 0 := by
      rw [hwzero]
      rw [d.linInfluenceWeight_eq_sum hk x pt c hc0 hc1 h (0 : Fin (p + 1) → ℝ)]
      simp
    simp [hgzero, hB0]

lemma exists_varianceScalar_upper (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ Set.Icc d.xL d.xU,
      d.varianceScalar hk.K x pt c ≤ M := by
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  let B := baseDensityWeight hk.K p pt c ⬝ᵥ
    (kernelCovMatrix hk.K p pt c *ᵥ baseDensityWeight hk.K p pt c)
  have hB0 : 0 ≤ B := (hk.baseCovariance_pos hp pt c hc0 hc1).le
  refine ⟨Mf * B, mul_nonneg hMf0 hB0, ?_⟩
  intro x hx
  rw [d.varianceScalar_eq_f_mul_base hk pt c hc0 hc1 hx]
  have hfx_le : d.f x ≤ Mf := by
    simpa [abs_of_nonneg (d.hf_nonneg x)] using hMf x
  exact mul_le_mul_of_nonneg_right hfx_le hB0

lemma sampleMean_linInfluenceWeight_eq_dotProduct (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (n : ℕ) (x h : ℝ) (w : Fin (p + 1) → ℝ) (ω : SampleSpace) :
    sampleMean n (fun t => d.linInfluenceWeight hk.K w x pt c h t) ω =
      w ⬝ᵥ linVec d hk.K x pt c n h ω := by
  let L : Fin n → Fin (p + 1) → ℝ := fun j k =>
    linInfluence d hk.K x pt c h k (obs (j : ℕ) ω)
  have hg_eq : ∀ j : Fin n,
      d.linInfluenceWeight hk.K w x pt c h (obs (j : ℕ) ω) =
        ∑ k : Fin (p + 1), w k * L j k := by
    intro j
    exact d.linInfluenceWeight_eq_sum hk x pt c hc0 hc1 h w (obs (j : ℕ) ω)
  calc
    sampleMean n (fun t => d.linInfluenceWeight hk.K w x pt c h t) ω
        = (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin (p + 1), w k * L j k := by
          simp [sampleMean, hg_eq]
    _ = ∑ j : Fin n, ∑ k : Fin (p + 1), w k * ((n : ℝ)⁻¹ * L j k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = ∑ k : Fin (p + 1), ∑ j : Fin n, w k * ((n : ℝ)⁻¹ * L j k) :=
          Finset.sum_comm
    _ = ∑ k : Fin (p + 1), w k * ((n : ℝ)⁻¹ * ∑ j : Fin n, L j k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = w ⬝ᵥ linVec d hk.K x pt c n h ω := by
          simp only [dotProduct, linVec, L]

lemma standardizedSampleSum_linInfluenceWeight_eq (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (n : ℕ) (hn : 0 < n) (x h : ℝ) (hh : 0 < h)
    (w : Fin (p + 1) → ℝ) (V : ℝ) (hV : 0 < V) (ω : SampleSpace) :
    CLT.standardizedSampleSum
        (fun _ t => d.linInfluenceWeight hk.K w x pt c h t)
        (fun _ => Real.sqrt (h * V)) n ω =
      ((w ⬝ᵥ linVec d hk.K x pt c n h ω) / h) /
        Real.sqrt (((n : ℝ) * h)⁻¹ * V) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hs_h_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hs_V_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hsqrt_hV : Real.sqrt (h * V) = Real.sqrt h * Real.sqrt V :=
    Real.sqrt_mul hh.le V
  have hsqrt_nh : Real.sqrt ((n : ℝ) * h) =
      Real.sqrt (n : ℝ) * Real.sqrt h :=
    Real.sqrt_mul hnpos.le h
  have hden_eq : Real.sqrt (((n : ℝ) * h)⁻¹ * V) =
      Real.sqrt V / (Real.sqrt (n : ℝ) * Real.sqrt h) := by
    have hEq : ((n : ℝ) * h)⁻¹ * V = V / ((n : ℝ) * h) := by
      rw [div_eq_mul_inv, mul_comm V]
    rw [hEq, Real.sqrt_div hV.le ((n : ℝ) * h), hsqrt_nh]
  have hmain := d.sampleMean_linInfluenceWeight_eq_dotProduct hk pt c hc0 hc1 n x h w ω
  rw [CLT.standardizedSampleSum_eq_sampleMean]
  change (Real.sqrt (n : ℝ) / Real.sqrt (h * V)) *
      sampleMean n (fun t => d.linInfluenceWeight hk.K w x pt c h t) ω =
    (w ⬝ᵥ linVec d hk.K x pt c n h ω) / h /
      Real.sqrt (((n : ℝ) * h)⁻¹ * V)
  rw [hmain, hsqrt_hV, hden_eq]
  have hsqrt_h_ne : Real.sqrt h ≠ 0 := hs_h_pos.ne'
  have hsqrt_n_ne : Real.sqrt (n : ℝ) ≠ 0 := hs_n_pos.ne'
  have hsqrt_V_ne : Real.sqrt V ≠ 0 := hs_V_pos.ne'
  have hh_ne : h ≠ 0 := hh.ne'
  have hsq_h : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
  field_simp [hsqrt_h_ne, hsqrt_n_ne, hsqrt_V_ne, hh_ne, hsq_h]
  rw [hsq_h]
  ring

lemma linear_influence_clt (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop) :
    TendstoInDistribution
      (fun n ω =>
        ((densityWeight d hk.K (x n) pt c ⬝ᵥ
            linVec d hk.K (x n) pt c n (h n) ω) / h n) /
          Real.sqrt (((n : ℝ) * h n)⁻¹ *
            d.varianceScalar hk.K (x n) pt c))
      atTop standardNormal (sampleMeasure (densityMeasure d.f)) := by
  let μ : Measure ℝ := densityMeasure d.f
  letI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  let w : ℕ → Fin (p + 1) → ℝ := fun n => densityWeight d hk.K (x n) pt c
  let g : ℕ → ℝ → ℝ := fun n t =>
    d.linInfluenceWeight hk.K (w n) (x n) pt c (h n) t
  let V : ℕ → ℝ := fun n => d.varianceScalar hk.K (x n) pt c
  let s : ℕ → ℝ := fun n => Real.sqrt (h n * V n)
  let Y : ℕ → SampleSpace → ℝ := fun n ω =>
    ((w n ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω) / h n) /
      Real.sqrt (((n : ℝ) * h n)⁻¹ * V n)
  have hx_event : ∀ᶠ n in atTop, x n ∈ Set.Icc d.xL d.xU :=
    DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  have hreg_event : ∀ᶠ n in atTop,
      ∀ u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2,
        x n + h n * u ∈ Set.Icc d.xL d.xU :=
    DGP.EvaluationSequence.eventually_region_mem_support d heval hh_pos hc0 hc1
  have hh_le_one : ∀ᶠ n in atTop, h n ≤ 1 :=
    hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B, hB0, hBg⟩ := d.abs_linInfluenceWeight_densityWeight_le hk hp pt c hc0 hc1
  obtain ⟨mv, hmvpos, hmv⟩ := d.exists_varianceScalar_lower hk hp pt c hc0 hc1
  obtain ⟨Mv, hMv0, hMv⟩ := d.exists_varianceScalar_upper hk hp pt c hc0 hc1
  obtain ⟨C, hC0, hCbound⟩ :=
    d.integral_sq_linInfluenceWeight_base_sub_variance_le hk hp pt c hc0 hc1
  obtain ⟨mf, hmfpos, hmf⟩ := d.exists_f_pos_lower
  let C' := C * (mf⁻¹) ^ 2
  have hC'0 : 0 ≤ C' := mul_nonneg hC0 (sq_nonneg _)
  have hg : ∀ n, Measurable (g n) := by
    intro n
    exact d.linInfluenceWeight_measurable hk (x n) pt c hc0 hc1 (h n) (w n)
  have hmean : ∀ n, ∫ t, g n t ∂μ = 0 := by
    intro n
    calc
      ∫ t, g n t ∂μ
          = ∫ t, linInfluenceComb d hk.K (x n) pt c (h n)
              (densityWeight d hk.K (x n) pt c) t ∂μ := by
            apply integral_congr_ae
            filter_upwards with t
            dsimp [g, w]
            exact (d.linInfluenceComb_eq_weight hk (x n) pt c hc0 hc1 (h n)
              (densityWeight d hk.K (x n) pt c) t).symm
      _ = 0 := d.linInfluenceComb_mean_zero hk pt c hc0 hc1 (x n) (h n)
            (densityWeight d hk.K (x n) pt c)
  have hg_bound : ∀ n t, |g n t| ≤ B := by
    intro n t
    exact hBg (x n) (h n) t
  have hV_lower_event : ∀ᶠ n in atTop, mv ≤ V n := by
    filter_upwards [hx_event] with n hx
    exact hmv (x n) hx
  have hV_pos_event : ∀ᶠ n in atTop, 0 < V n := by
    filter_upwards [hx_event] with n hx
    exact d.varianceScalar_pos hk hp pt c hc0 hc1 hx
  have hvar_eq_int : ∀ n, variance (g n) μ = ∫ t, (g n t) ^ 2 ∂μ := by
    intro n
    have hLp : MemLp (g n) 2 μ :=
      CLT.integrable_comp_of_measurable_bound (hg n) (hg_bound n)
    rw [ProbabilityTheory.variance_eq_sub hLp, hmean n]
    simp
  have hdiff_bound_eventually : ∀ᶠ n in atTop,
      |(∫ t, (g n t) ^ 2 ∂μ) - h n * V n| ≤ C' * (h n) ^ 2 := by
    filter_upwards [hh_pos, hx_event, hh_le_one, hreg_event] with n hhn hx hle hxreg
    dsimp [g, w, V]
    let w0 := baseDensityWeight hk.K p pt c
    let hb : ℝ → ℝ := fun t =>
      d.linInfluenceWeight hk.K w0 (x n) pt c (h n) t
    have hw : densityWeight d hk.K (x n) pt c = (d.f (x n))⁻¹ • w0 :=
      d.densityWeight_eq_smul_base hk pt c hc0 hc1 hx
    have hg_scale : ∀ t,
        d.linInfluenceWeight hk.K (densityWeight d hk.K (x n) pt c) (x n) pt c
            (h n) t = (d.f (x n))⁻¹ * hb t := by
      intro t
      dsimp [hb]
      rw [hw, d.linInfluenceWeight_smul hk (d.f (x n))⁻¹ w0 (x n) pt c (h n) t]
    have hI_scale : (∫ t,
          (d.linInfluenceWeight hk.K (densityWeight d hk.K (x n) pt c) (x n) pt c
            (h n) t) ^ 2 ∂μ) =
        ((d.f (x n))⁻¹) ^ 2 * (∫ t, (hb t) ^ 2 ∂μ) := by
      have hfun : (fun t =>
          (d.linInfluenceWeight hk.K (densityWeight d hk.K (x n) pt c) (x n) pt c
            (h n) t) ^ 2) =
          fun t => ((d.f (x n))⁻¹) ^ 2 * (hb t) ^ 2 := by
        funext t
        rw [hg_scale t]
        ring
      rw [hfun, integral_const_mul]
    let B0 := w0 ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ w0)
    have hV_eq : d.varianceScalar hk.K (x n) pt c = d.f (x n) * B0 := by
      dsimp [B0, w0]
      exact d.varianceScalar_eq_f_mul_base hk pt c hc0 hc1 hx
    have hbase0 := hCbound (x n) hx (h n) hhn hle hxreg
    have hbase : |(∫ t, (hb t) ^ 2 ∂μ) - h n * (d.f (x n)) ^ 3 * B0| ≤
        C * (h n) ^ 2 := by
      simpa [hb, w0, B0, μ] using hbase0
    have hdiff : (∫ t,
          (d.linInfluenceWeight hk.K (densityWeight d hk.K (x n) pt c) (x n) pt c
            (h n) t) ^ 2 ∂μ) - h n * d.varianceScalar hk.K (x n) pt c =
        ((d.f (x n))⁻¹) ^ 2 *
          ((∫ t, (hb t) ^ 2 ∂μ) - h n * (d.f (x n)) ^ 3 * B0) := by
      rw [hI_scale, hV_eq]
      have hfxne : d.f (x n) ≠ 0 := ne_of_gt (d.hf_pos (x n) hx)
      field_simp [hfxne]
    have hinv_nonneg : 0 ≤ (d.f (x n))⁻¹ :=
      inv_nonneg.mpr (d.hf_nonneg (x n))
    have hinv_le : (d.f (x n))⁻¹ ≤ mf⁻¹ := inv_anti₀ hmfpos (hmf (x n) hx)
    have hinv_sq_le : ((d.f (x n))⁻¹) ^ 2 ≤ (mf⁻¹) ^ 2 :=
      pow_le_pow_left₀ hinv_nonneg hinv_le 2
    calc
      |(∫ t,
          (d.linInfluenceWeight hk.K (densityWeight d hk.K (x n) pt c) (x n) pt c
            (h n) t) ^ 2 ∂μ) - h n * d.varianceScalar hk.K (x n) pt c|
          = |((d.f (x n))⁻¹) ^ 2 *
              ((∫ t, (hb t) ^ 2 ∂μ) - h n * (d.f (x n)) ^ 3 * B0)| := by rw [hdiff]
      _ = ((d.f (x n))⁻¹) ^ 2 *
            |(∫ t, (hb t) ^ 2 ∂μ) - h n * (d.f (x n)) ^ 3 * B0| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ((d.f (x n))⁻¹) ^ 2 * (C * (h n) ^ 2) :=
          mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
      _ ≤ (mf⁻¹) ^ 2 * (C * (h n) ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_sq_le (mul_nonneg hC0 (sq_nonneg _))
      _ = C' * (h n) ^ 2 := by dsimp [C']; ring
  have hs_pos : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hh_pos, hV_pos_event] with n hhn hVpos
    exact Real.sqrt_pos.mpr (mul_pos hhn hVpos)
  have hvar : Tendsto (fun n => variance (g n) μ / (s n) ^ 2) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (f := fun n => ‖variance (g n) μ / (s n) ^ 2 - 1‖)
      (g := fun n => (C' / mv) * h n)
      (Eventually.of_forall fun n => norm_nonneg _) ?_ ?_
    · filter_upwards [hh_pos, hV_pos_event, hV_lower_event, hdiff_bound_eventually]
        with n hhn hVpos hVlb hbnd
      have hdenpos : 0 < h n * V n := mul_pos hhn hVpos
      have hmulpos : 0 < h n * mv := mul_pos hhn hmvpos
      have hden_ge : h n * mv ≤ h n * V n :=
        mul_le_mul_of_nonneg_left hVlb hhn.le
      have hsqs : (s n) ^ 2 = h n * V n := by
        dsimp [s]
        exact Real.sq_sqrt (mul_nonneg hhn.le hVpos.le)
      have hratio : variance (g n) μ / (s n) ^ 2 - 1 =
          ((∫ t, (g n t) ^ 2 ∂μ) - h n * V n) / (h n * V n) := by
        rw [hsqs, hvar_eq_int n]
        field_simp [hdenpos.ne']
      have hAnorm : ‖variance (g n) μ / (s n) ^ 2 - 1‖ =
          |(∫ t, (g n t) ^ 2 ∂μ) - h n * V n| / (h n * V n) := by
        rw [Real.norm_eq_abs, hratio, abs_div, abs_of_pos hdenpos]
      calc
        ‖variance (g n) μ / (s n) ^ 2 - 1‖
            = |(∫ t, (g n t) ^ 2 ∂μ) - h n * V n| / (h n * V n) := hAnorm
        _ ≤ |(∫ t, (g n t) ^ 2 ∂μ) - h n * V n| / (h n * mv) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hmulpos hden_ge
        _ ≤ (C' * (h n) ^ 2) / (h n * mv) :=
            div_le_div_of_nonneg_right hbnd hmulpos.le
        _ = (C' / mv) * h n := by
            field_simp [hhn.ne', hmvpos.ne']
    · have hcoef : Tendsto (fun n : ℕ => (C' / mv) * h n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hh_zero :
          Tendsto (fun n : ℕ => (C' / mv) * h n) atTop (𝓝 ((C' / mv) * 0)))
      exact hcoef
  have hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop := by
    have hpos_nhds : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh_zero
        (hh_pos.mono fun n hn => hn)
    have hinv : Tendsto (fun n : ℕ => (h n)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero hpos_nhds
    have hprod := hnh2.atTop_mul_atTop₀ hinv
    refine hprod.congr' ?_
    filter_upwards [hh_pos] with n hn
    field_simp [hn.ne']
  have hsmall : Tendsto (fun n => B / s n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hnh_mv : Tendsto (fun n : ℕ => (n : ℝ) * h n * mv) atTop atTop :=
      hnh.atTop_mul_pos hmvpos tendsto_const_nhds
    have hsqrt_atTop : Tendsto (fun n : ℕ =>
        Real.sqrt ((n : ℝ) * h n * mv)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hnh_mv
    have hrhs : Tendsto (fun n : ℕ =>
        B / Real.sqrt ((n : ℝ) * h n * mv)) atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop hsqrt_atTop B
    refine squeeze_zero' ?_ ?_ hrhs
    · filter_upwards [hh_pos, eventually_gt_atTop 0, hV_pos_event] with n hhn hn hVpos
      have hsn_pos : 0 < s n := Real.sqrt_pos.mpr (mul_pos hhn hVpos)
      have hsrn_pos : 0 < Real.sqrt (n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      exact div_nonneg (div_nonneg hB0 hsn_pos.le) hsrn_pos.le
    · filter_upwards [hh_pos, eventually_gt_atTop 0, hV_lower_event]
        with n hhn hn hVlb
      have hVpos : 0 < V n := lt_of_lt_of_le hmvpos hVlb
      have hsn_pos : 0 < s n := Real.sqrt_pos.mpr (mul_pos hhn hVpos)
      have hnRpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsrn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnRpos
      have hden_target_pos : 0 < Real.sqrt ((n : ℝ) * h n * mv) := by
        apply Real.sqrt_pos.mpr
        exact mul_pos (mul_pos hnRpos hhn) hmvpos
      have hle_inner : (n : ℝ) * h n * mv ≤ (n : ℝ) * h n * V n :=
        mul_le_mul_of_nonneg_left hVlb (mul_nonneg hnRpos.le hhn.le)
      have hsqrt_le1 := Real.sqrt_le_sqrt hle_inner
      have hsqrt_prod : Real.sqrt ((n : ℝ) * h n * V n) =
          s n * Real.sqrt (n : ℝ) := by
        have hrew : (n : ℝ) * h n * V n = (h n * V n) * (n : ℝ) := by ring
        rw [hrew, Real.sqrt_mul (mul_nonneg hhn.le hVpos.le)]
      have hsqrt_le : Real.sqrt ((n : ℝ) * h n * mv) ≤ s n * Real.sqrt (n : ℝ) :=
        hsqrt_le1.trans_eq hsqrt_prod
      have hleft_eq : B / s n / Real.sqrt (n : ℝ) =
          B / (s n * Real.sqrt (n : ℝ)) := by
        field_simp [hsn_pos.ne', hsrn_pos.ne']
      rw [hleft_eq]
      exact div_le_div_of_nonneg_left hB0 hden_target_pos hsqrt_le
  have hclt : TendstoInDistribution (CLT.standardizedSampleSum g s) atTop
      standardNormal (sampleMeasure μ) :=
    CLT.triangular_clt (μ₀ := μ) (B := fun _ => B) hg (fun _ => hB0) hg_bound
      hmean hs_pos hvar hsmall
  have hY_ae : ∀ n, AEMeasurable (Y n) (sampleMeasure μ) := by
    intro n
    have hdot_eq : (fun ω => w n ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω) =
        sampleMean n (g n) := by
      funext ω
      exact (d.sampleMean_linInfluenceWeight_eq_dotProduct hk pt c hc0 hc1
        n (x n) (h n) (w n) ω).symm
    have hsample_meas : Measurable (sampleMean n (g n)) := by
      unfold sampleMean
      exact measurable_const.mul (Finset.measurable_sum Finset.univ
        (fun i _ => (hg n).comp (measurable_obs (i : ℕ))))
    have hYmeas : Measurable (Y n) := by
      have hdot_meas : Measurable (fun ω =>
          w n ⬝ᵥ linVec d hk.K (x n) pt c n (h n) ω) := by
        rw [hdot_eq]
        exact hsample_meas
      have hdiv := (hdot_meas.div_const (h n)).div_const
        (Real.sqrt (((n : ℝ) * h n)⁻¹ * V n))
      simpa [Y] using hdiv
    exact hYmeas.aemeasurable
  have heq_event : ∀ᶠ n in atTop, Y n = CLT.standardizedSampleSum g s n := by
    filter_upwards [hh_pos, eventually_gt_atTop 0, hV_pos_event]
        with n hhn hn hVpos
    funext ω
    have h := d.standardizedSampleSum_linInfluenceWeight_eq hk pt c hc0 hc1
      n hn (x n) (h n) hhn (w n) (V n) hVpos ω
    exact h.symm
  have hdiff : TendstoInMeasure (sampleMeasure μ)
      (fun n => Y n - CLT.standardizedSampleSum g s n) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    change Tendsto (fun n => (sampleMeasure μ).real {ω : SampleSpace |
      ε ≤ ‖(Y n - CLT.standardizedSampleSum g s n) ω - (0 : SampleSpace → ℝ) ω‖})
      atTop (𝓝 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [heq_event] with n hn
    have hzero : (fun ω => (Y n - CLT.standardizedSampleSum g s n) ω) = fun _ => 0 := by
      funext ω
      simp [Pi.sub_apply, congrFun hn ω]
    have hset : {ω : SampleSpace |
        ε ≤ ‖(Y n - CLT.standardizedSampleSum g s n) ω - (0 : SampleSpace → ℝ) ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, Pi.sub_apply,
        Pi.zero_apply, sub_zero]
      rw [show Y n ω - CLT.standardizedSampleSum g s n ω = 0 from congrFun hzero ω]
      simp [hε.not_ge]
    rw [hset]
    simp
  have htarget := MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub
    Y standardNormal hclt hdiff hY_ae
  simpa [Y, V, μ] using htarget

end DGP

end

end LocalPolyDensity
