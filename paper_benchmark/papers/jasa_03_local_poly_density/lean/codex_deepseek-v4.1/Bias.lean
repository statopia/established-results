import Common

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

/-! ### Uniform continuity on the compact support -/

lemma continuousOn_uniform_interval {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |y - x| < δ → |g y - g x| < ε := by
  have hunif : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ0, hδ⟩ := (Metric.uniformContinuousOn_iff.mp hunif) ε hε
  refine ⟨δ, hδ0, ?_⟩
  intro x hx y hy hyx
  have hlt : dist y x < δ := by simpa [Real.dist_eq] using hyx
  have hd := hδ y hy x hx hlt
  simpa [Real.dist_eq] using hd

lemma tendstoInMeasure_zero_of_eventually_sq_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {B : ℕ → ℝ}
    (hX2 : ∀ᶠ n in atTop, Integrable (fun ω => (X n ω) ^ 2) μ)
    (hB0 : ∀ᶠ n in atTop, 0 ≤ B n)
    (hle : ∀ᶠ n in atTop, ∫ ω, (X n ω) ^ 2 ∂μ ≤ B n)
    (hB : Tendsto B atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hBdiv : Tendsto (fun n => B n / ε ^ 2) atTop (𝓝 0) := by
    simpa using hB.div_const (ε ^ 2)
  refine squeeze_zero' ?_ ?_ hBdiv
  · exact Eventually.of_forall fun n => measureReal_nonneg
  · filter_upwards [hX2, hB0, hle] with n hXint hBn0 hlen
    have hnn : 0 ≤ᵐ[μ] fun ω => (X n ω) ^ 2 := ae_of_all _ fun _ => sq_nonneg _
    have hm := mul_meas_ge_le_integral_of_nonneg hnn hXint (ε ^ 2)
    have hset : {ω : Ω | ε ≤ ‖X n ω - (0 : ℝ)‖} =
        {ω : Ω | ε ^ 2 ≤ (X n ω) ^ 2} := by
      ext ω
      simp [Real.norm_eq_abs, sq_le_sq, abs_of_pos hε]
    rw [← hset] at hm
    have hle1 : μ.real {ω : Ω | ε ≤ ‖X n ω - (0 : ℝ)‖} ≤
        (∫ ω, (X n ω) ^ 2 ∂μ) / ε ^ 2 :=
      (le_div_iff₀ hε2).2 (by rwa [mul_comm] at hm)
    exact hle1.trans (div_le_div_of_nonneg_right hlen (sq_nonneg ε))

/-! ### The sample-mean kernels for the smoothing and leave-in bias -/

def bsKernel {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x h : ℝ) (k : Fin (p + 1)) (t : ℝ) : ℝ :=
  let u := (t - x) / h
  (1 / h) * K u *
    (d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t) *
    polyVec p u k

def liKernel {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x h : ℝ) (k : Fin (p + 1)) (t : ℝ) : ℝ :=
  let u := (t - x) / h
  (1 / h) * K u * (1 - d.F t) * polyVec p u k

namespace DGP
variable {p : ℕ} (d : DGP p)

lemma measurable_taylorWithinEval_comp (x h : ℝ) :
    Measurable (fun u : ℝ =>
      taylorWithinEval d.F p (Set.Icc d.xL d.xU) x (x + h * u)) := by
  simp_rw [taylor_within_apply]
  fun_prop

lemma measurable_bsKernel (hk : Kernel) (x h : ℝ) (k : Fin (p + 1)) :
    Measurable (fun t : ℝ => bsKernel d hk.K x h k t) := by
  have hK : Measurable (fun t : ℝ => hk.K ((t - x) / h)) :=
    hk.measurable.comp ((measurable_id.sub measurable_const).div_const h)
  have hF : Measurable d.F := d.measurable_F
  have hFpoly : Measurable (fun t : ℝ =>
      taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t) := by
    simp_rw [taylor_within_apply]
    fun_prop
  have hpoly : Measurable (fun t : ℝ => polyVec p ((t - x) / h) k) := by
    have hcont : Continuous (fun t : ℝ => polyVec p ((t - x) / h) k) := by
      simp only [polyVec]
      fun_prop
    exact hcont.measurable
  unfold bsKernel
  exact ((measurable_const.mul hK).mul (hF.sub hFpoly)).mul hpoly

lemma measurable_liKernel (hk : Kernel) (x h : ℝ) (k : Fin (p + 1)) :
    Measurable (fun t : ℝ => liKernel d hk.K x h k t) := by
  have hK : Measurable (fun t : ℝ => hk.K ((t - x) / h)) :=
    hk.measurable.comp ((measurable_id.sub measurable_const).div_const h)
  have hF : Measurable d.F := d.measurable_F
  have hpoly : Measurable (fun t : ℝ => polyVec p ((t - x) / h) k) := by
    have hcont : Continuous (fun t : ℝ => polyVec p ((t - x) / h) k) := by
      simp only [polyVec]
      fun_prop
    exact hcont.measurable
  unfold liKernel
  exact ((measurable_const.mul hK).mul (measurable_const.sub hF)).mul hpoly

lemma bsVec_eq_sampleMean (K : ℝ → ℝ) (x : ℝ) (n : ℕ) (h : ℝ) (ω : SampleSpace)
    (k : Fin (p + 1)) :
    bsVec d K x n h ω k = sampleMean n (bsKernel d K x h k) ω := by
  rfl

lemma liVec_eq_sampleMean (K : ℝ → ℝ) (x : ℝ) (n : ℕ) (h : ℝ) (ω : SampleSpace)
    (k : Fin (p + 1)) :
    liVec d K x n h ω k = (n : ℝ)⁻¹ * sampleMean n (liKernel d K x h k) ω := by
  unfold liVec liKernel sampleMean
  rw [mul_assoc]

lemma measurable_F_affine (x h : ℝ) :
    Measurable (fun u : ℝ => d.F (x + h * u)) :=
  d.measurable_F.comp (measurable_const.add (measurable_const.mul measurable_id))

lemma measurable_f_affine (x h : ℝ) :
    Measurable (fun u : ℝ => d.f (x + h * u)) :=
  d.hf_meas.comp (measurable_const.add (measurable_const.mul measurable_id))

lemma taylorWithinEval_affine_measurable (x h : ℝ) :
    Measurable (fun u : ℝ => taylorWithinEval d.F p (Set.Icc d.xL d.xU) x (x + h * u)) :=
  d.measurable_taylorWithinEval_comp x h

lemma bsKernel_abs_le (hk : Kernel) {x h : ℝ} (hx : x ∈ Set.Icc d.xL d.xU)
    (hh : 0 < h) (k : Fin (p + 1)) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc d.xL d.xU,
      |bsKernel d hk.K x h k t| ≤ C * h ^ p := by
  obtain ⟨M, hM0, hM⟩ := hk.exists_abs_bound
  obtain ⟨Ct, hCt0, hCt⟩ := d.taylor_remainder_abs_le
  refine ⟨M * Ct, mul_nonneg hM0 hCt0, ?_⟩
  intro t ht
  by_cases hts : |t - x| ≤ h
  · have hrem : |d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t| ≤ Ct * h ^ (p + 1) := by
      have hb := hCt x hx t ht
      have hpow : |t - x| ^ (p + 1) ≤ h ^ (p + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hts (p + 1)
      exact hb.trans (mul_le_mul_of_nonneg_left hpow hCt0)
    have hK := hM ((t - x) / h)
    have hpoly : |polyVec p ((t - x) / h) k| ≤ 1 := by
      apply polyVec_abs_le_one
      have hu : |(t - x) / h| ≤ 1 := by
        rw [abs_div, abs_of_pos hh]
        rw [div_le_one hh]
        exact hts
      exact abs_le.mp hu
    unfold bsKernel
    simp_rw [abs_mul]
    have hcoef : |1 / h| = h⁻¹ := by
      rw [one_div, abs_of_pos (inv_pos.mpr hh)]
    rw [hcoef]
    calc
      h⁻¹ * |hk.K ((t - x) / h)| *
          |d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t| *
          |polyVec p ((t - x) / h) k|
          ≤ h⁻¹ * M * (Ct * h ^ (p + 1)) * 1 := by
            gcongr
      _ = (M * Ct) * h ^ p := by
            have hhne : h ≠ 0 := hh.ne'
            field_simp [hhne]
            ring
  · have hKzero : hk.K ((t - x) / h) = 0 := by
      apply hk.h_support
      have hu : 1 < |(t - x) / h| := by
        rw [abs_div, abs_of_pos hh]
        rw [one_lt_div hh]
        exact lt_of_not_ge hts
      have hnot : ¬ (-1 ≤ (t - x) / h ∧ (t - x) / h ≤ 1) := by
        intro hmem
        have : |(t - x) / h| ≤ 1 := abs_le.mpr hmem
        linarith
      simpa [not_le] using not_and_or.mp hnot
    simp [bsKernel, hKzero]
    positivity

lemma bsKernel_ae_abs_le (hk : Kernel) {x h : ℝ} (hx : x ∈ Set.Icc d.xL d.xU)
    (hh : 0 < h) (k : Fin (p + 1)) :
    ∃ C ≥ 0, ∀ᵐ t ∂(densityMeasure d.f),
      |bsKernel d hk.K x h k t| ≤ C * h ^ p := by
  obtain ⟨C, hC0, hC⟩ := d.bsKernel_abs_le hk hx hh k
  refine ⟨C, hC0, ?_⟩
  filter_upwards [d.ae_mem_support_densityMeasure] with t ht
  exact hC t ht

lemma bsKernel_ae_abs_le_uniform (hk : Kernel) (k : Fin (p + 1)) :
    ∃ C ≥ 0, ∀ (x h : ℝ), x ∈ Set.Icc d.xL d.xU → 0 < h →
      ∀ᵐ t ∂(densityMeasure d.f), |bsKernel d hk.K x h k t| ≤ C * h ^ p := by
  obtain ⟨M, hM0, hM⟩ := hk.exists_abs_bound
  obtain ⟨Ct, hCt0, hCt⟩ := d.taylor_remainder_abs_le
  refine ⟨M * Ct, mul_nonneg hM0 hCt0, ?_⟩
  intro x h hx hh
  filter_upwards [d.ae_mem_support_densityMeasure] with t ht
  by_cases hts : |t - x| ≤ h
  · have hrem : |d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t| ≤ Ct * h ^ (p + 1) := by
      have hb := hCt x hx t ht
      have hpow : |t - x| ^ (p + 1) ≤ h ^ (p + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hts (p + 1)
      exact hb.trans (mul_le_mul_of_nonneg_left hpow hCt0)
    have hK := hM ((t - x) / h)
    have hpoly : |polyVec p ((t - x) / h) k| ≤ 1 := by
      apply polyVec_abs_le_one
      have hu : |(t - x) / h| ≤ 1 := by
        rw [abs_div, abs_of_pos hh]
        rw [div_le_one hh]
        exact hts
      exact abs_le.mp hu
    unfold bsKernel
    simp_rw [abs_mul]
    have hcoef : |1 / h| = h⁻¹ := by
      rw [one_div, abs_of_pos (inv_pos.mpr hh)]
    rw [hcoef]
    calc
      h⁻¹ * |hk.K ((t - x) / h)| *
          |d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t| *
          |polyVec p ((t - x) / h) k|
          ≤ h⁻¹ * M * (Ct * h ^ (p + 1)) * 1 := by
            gcongr
      _ = (M * Ct) * h ^ p := by
            have hhne : h ≠ 0 := hh.ne'
            field_simp [hhne]
            ring
  · have hKzero : hk.K ((t - x) / h) = 0 := by
      apply hk.h_support
      have hu : 1 < |(t - x) / h| := by
        rw [abs_div, abs_of_pos hh]
        rw [one_lt_div hh]
        exact lt_of_not_ge hts
      have hnot : ¬ (-1 ≤ (t - x) / h ∧ (t - x) / h ≤ 1) := by
        intro hmem
        have : |(t - x) / h| ≤ 1 := abs_le.mpr hmem
        linarith
      simpa [not_le] using not_and_or.mp hnot
    simp [bsKernel, hKzero]
    positivity

lemma liKernel_abs_le (hk : Kernel) {x h : ℝ} (hh : 0 < h) (k : Fin (p + 1)) :
    ∃ C ≥ 0, ∀ t : ℝ, |liKernel d hk.K x h k t| ≤ C / h := by
  obtain ⟨M, hM0, hM⟩ := hk.exists_abs_bound
  refine ⟨M, hM0, ?_⟩
  intro t
  have hF2 : d.F t ≤ 1 := d.F_le_one t
  have hind : |1 - d.F t| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hF2)]
    linarith [d.F_nonneg t]
  let u := (t - x) / h
  have hLi : liKernel d hk.K x h k t =
      (1 / h) * hk.K u * (1 - d.F t) * polyVec p u k := rfl
  rw [hLi]
  by_cases hu : |u| ≤ 1
  · have hpoly' : |polyVec p u k| ≤ 1 :=
       polyVec_abs_le_one p (abs_le.mp hu) k
    have hcoef : |(1 : ℝ) / h| = 1 / h := by
      rw [abs_of_pos (by positivity)]
    rw [abs_mul, abs_mul, abs_mul, hcoef]
    calc
      (1 / h) * |hk.K u| * |1 - d.F t| * |polyVec p u k|
          ≤ (1 / h) * M * 1 * 1 := by
            gcongr
            exact hM u
      _ = M / h := by ring
  · have hKzero : hk.K u = 0 := by
      apply hk.h_support
      have hnot : ¬ (-1 ≤ u ∧ u ≤ 1) := by
        intro hmem
        have : |u| ≤ 1 := abs_le.mpr hmem
        exact hu this
      simpa [not_le] using not_and_or.mp hnot
    simp [hKzero]
    positivity

lemma abs_sub_le_abs_of_between {a b c : ℝ}
    (h : c ∈ Set.Ioo (min a b) (max a b)) :
    |c - a| ≤ |b - a| := by
  rcases le_total a b with hab | hba
  · simp only [min_eq_left hab, max_eq_right hab, Set.mem_Ioo] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.1.le), abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith
  · simp only [min_eq_right hba, max_eq_left hba, Set.mem_Ioo] at h
    have h1 : c - a ≤ 0 := by linarith
    have h2 : b - a ≤ 0 := by linarith
    rw [abs_of_nonpos h1, abs_of_nonpos h2]
    linarith

lemma abs_taylor_centered_le {x h u η : ℝ}
    (hx : x ∈ Set.Icc d.xL d.xU) (ht : x + h * u ∈ Set.Icc d.xL d.xU)
    (hη : ∀ y ∈ Set.Icc d.xL d.xU, |y - x| ≤ |h * u| →
      |d.derivAt y (p + 1) - d.derivAt x (p + 1)| ≤ η) :
    |d.F (x + h * u) - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x (x + h * u) -
        (h * u) ^ (p + 1) * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ)|
      ≤ η * |h * u| ^ (p + 1) / ((p + 1).factorial : ℝ) := by
  have hfact : (0 : ℝ) < ((p + 1).factorial : ℝ) := by positivity
  by_cases hhu : h * u = 0
  · have ht_eq : x + h * u = x := by rw [hhu, add_zero]
    have hself := taylorWithinEval_self d.F p (Set.Icc d.xL d.xU) x
    rw [ht_eq, hself, hhu]
    simp [zero_pow (Nat.succ_ne_zero p)]
  · have hxt : x ≠ x + h * u := by
      intro heq
      apply hhu
      have hz : x + h * u - x = 0 := by linarith
      simpa using hz
    obtain ⟨ξ, hξ, hrem⟩ := d.taylor_remainder_exists hx ht hxt
    have hmin_ge : d.xL ≤ min x (x + h * u) := le_min hx.1 ht.1
    have hmax_le : max x (x + h * u) ≤ d.xU := max_le hx.2 ht.2
    have hξIcc : ξ ∈ Set.Icc d.xL d.xU :=
      ⟨le_trans hmin_ge hξ.1.le, le_trans hξ.2.le hmax_le⟩
    have hsub : x + h * u - x = h * u := by ring
    have hξdist : |ξ - x| ≤ |h * u| := by
      have h1 := abs_sub_le_abs_of_between hξ
      simpa [hsub] using h1
    have hder := hη ξ hξIcc hξdist
    rw [hrem, hsub]
    have hdiff : d.derivAt ξ (p + 1) * (h * u) ^ (p + 1) / ((p + 1).factorial : ℝ) -
        (h * u) ^ (p + 1) * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ) =
        (d.derivAt ξ (p + 1) - d.derivAt x (p + 1)) * (h * u) ^ (p + 1) /
          ((p + 1).factorial : ℝ) := by ring
    rw [hdiff, abs_div, abs_mul, abs_pow, abs_of_pos hfact]
    gcongr

lemma avec_eq_region_integral (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (k : Fin (p + 1)) :
    d.avec hk.K x pt c k =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        hk.K u * (d.f x * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1)) *
          polyVec p u k := by
  simp only [DGP.avec, kernelBiasVec, Pi.smul_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  ring

lemma bs_mean_eq_region (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x h : ℝ} (hh : 0 < h)
    (heval : EvaluationAt d pt c x h) (k : Fin (p + 1)) :
    (∫ t, bsKernel d hk.K x h k t ∂(densityMeasure d.f)) =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        hk.K u *
          ((d.F (x + h * u) - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x (x + h * u)) *
            polyVec p u k) *
          d.f (x + h * u) := by
  rw [d.densityIntegral]
  let Φ : ℝ → ℝ := fun t =>
    (d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t) * polyVec p ((t - x) / h) k
  have hEq : (fun t => d.f t * bsKernel d hk.K x h k t) =
      fun t => (1 / h) * hk.K ((t - x) / h) * Φ t * d.f t := by
    funext t
    unfold bsKernel Φ
    ring
  rw [hEq, d.kernel_integral_eq_region_fixed hk hc0 hc1 hh heval Φ]
  apply intervalIntegral.integral_congr
  intro u _
  have harg : (x + h * u - x) / h = u := by
    field_simp [hh.ne']
    ring
  simp only [Φ, harg]

lemma bs_mean_sub_avec_tendsto_zero (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (k : Fin (p + 1)) :
    Tendsto
      (fun n =>
        (∫ t, bsKernel d hk.K (x n) (h n) k t ∂(densityMeasure d.f)) / (h n) ^ (p + 1) -
          d.avec hk.K (x n) pt c k)
      atTop (𝓝 0) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨Cder, hCder0, hCder⟩ := d.exists_derivAt_abs_bound (p + 1) le_rfl
  obtain ⟨Crem, hCrem0, hCrem⟩ := d.taylor_remainder_abs_le
  have hfact : (0 : ℝ) < ((p + 1).factorial : ℝ) := by positivity
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C1 : ℝ := 2 * ((MK + 1) * (Mf + Cder + 1)) / ((p + 1).factorial : ℝ)
  have hC1_nonneg : 0 ≤ C1 := by positivity
  let η : ℝ := ε / (C1 + 1)
  have hηpos : 0 < η := div_pos hε (by positivity)
  have hC1η : C1 * η < ε := by
    have hdenpos : 0 < C1 + 1 := by linarith
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ hdenpos]
    nlinarith
  obtain ⟨δ1, hδ1pos, hδ1⟩ :=
    continuousOn_uniform_interval (d.continuousOn_derivAt (p + 1) le_rfl) hηpos
  obtain ⟨δ2, hδ2pos, hδ2⟩ :=
    continuousOn_uniform_interval d.continuousOn_f hηpos
  let δ : ℝ := min δ1 δ2
  have hδpos : 0 < δ := lt_min hδ1pos hδ2pos
  have heval_ev := DGP.EvaluationSequence.eventually_evaluationAt d heval
  have hs_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  have hreg_ev := DGP.EvaluationSequence.eventually_region_mem_support d heval hh_pos hc0 hc1
  have hhδ_ev : ∀ᶠ n in atTop, h n < δ :=
    hh_zero.eventually (Iio_mem_nhds hδpos)
  filter_upwards [hh_pos, hhδ_ev, heval_ev, hs_ev, hreg_ev] with n hhn hhδ hEv hx hReg
  have hhnδ1 : h n < δ1 := lt_of_lt_of_le hhδ (min_le_left _ _)
  have hhnδ2 : h n < δ2 := lt_of_lt_of_le hhδ (min_le_right _ _)
  have hpow_pos : 0 < (h n) ^ (p + 1) := pow_pos hhn _
  have hpow_ne : (h n) ^ (p + 1) ≠ 0 := hpow_pos.ne'
  have hmean := d.bs_mean_eq_region hk pt c hc0 hc1 hhn hEv k
  have hmeanScaled :
      (∫ t, bsKernel d hk.K (x n) (h n) k t ∂μ) / (h n) ^ (p + 1) =
        ∫ u in a..b, hk.K u *
          ((d.F (x n + h n * u) -
              taylorWithinEval d.F p (Set.Icc d.xL d.xU) (x n) (x n + h n * u)) /
            (h n) ^ (p + 1)) *
          polyVec p u k * d.f (x n + h n * u) := by
    rw [hmean]
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  let A : ℝ → ℝ := fun u =>
    hk.K u *
      ((d.F (x n + h n * u) -
          taylorWithinEval d.F p (Set.Icc d.xL d.xU) (x n) (x n + h n * u)) /
        (h n) ^ (p + 1)) *
      polyVec p u k * d.f (x n + h n * u)
  let B : ℝ → ℝ := fun u =>
    hk.K u *
      (d.f (x n) * d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1)) *
      polyVec p u k
  have hA_meas : Measurable A := by
    dsimp [A]
    have hDK : Measurable (fun u : ℝ => hk.K u) := hk.measurable
    have hF := d.measurable_F_affine (x n) (h n)
    have hT := d.taylorWithinEval_affine_measurable (p := p) (x n) (h n)
    have hpoly : Measurable (fun u : ℝ => polyVec p u k) := by
      have hcont : Continuous (fun u : ℝ => polyVec p u k) := by
        simp only [polyVec]
        fun_prop
      exact hcont.measurable
    have hf := d.measurable_f_affine (x n) (h n)
    exact (((hDK.mul ((hF.sub hT).div_const _)).mul hpoly).mul hf)
  have hB_meas : Measurable B := by
    dsimp [B]
    have hK : Measurable (fun u : ℝ => hk.K u) := hk.measurable
    have hpoly : Measurable (fun u : ℝ => polyVec p u k) := by
      have hcont : Continuous (fun u : ℝ => polyVec p u k) := by
        simp only [polyVec]
        fun_prop
      exact hcont.measurable
    have hpow : Measurable (fun u : ℝ => u ^ (p + 1)) := measurable_id.pow_const _
    exact (hK.mul (measurable_const.mul hpow)).mul hpoly
  have hA_bound : ∀ u ∈ Set.Icc a b, |A u| ≤ MK * Crem * Mf := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have hpoly : |polyVec p u k| ≤ 1 := polyVec_abs_le_one p hu' k
    have hK := hMK u
    have hf : |d.f (x n + h n * u)| ≤ Mf := hMf _
    have htu : x n + h n * u ∈ Set.Icc d.xL d.xU :=
      hReg u (by simpa [a, b] using hu)
    have hrem := hCrem (x n) hx (x n + h n * u) htu
    have harg : x n + h n * u - x n = h n * u := by ring
    rw [harg] at hrem
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu'
    have hhu_le : |h n * u| ≤ h n := by
      rw [abs_mul, abs_of_pos hhn]
      exact mul_le_of_le_one_right hhn.le hu_abs
    have hpow_le : |h n * u| ^ (p + 1) ≤ (h n) ^ (p + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hhu_le _
    have hR_le :
        |d.F (x n + h n * u) -
            taylorWithinEval d.F p (Set.Icc d.xL d.xU) (x n) (x n + h n * u)| ≤
          Crem * (h n) ^ (p + 1) :=
      hrem.trans (mul_le_mul_of_nonneg_left hpow_le hCrem0)
    have hRdiv :
        |(d.F (x n + h n * u) -
            taylorWithinEval d.F p (Set.Icc d.xL d.xU) (x n) (x n + h n * u)) /
          (h n) ^ (p + 1)| ≤ Crem := by
      rw [abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
      exact hR_le
    dsimp [A]
    simp_rw [abs_mul]
    calc
      |hk.K u| *
          |(d.F (x n + h n * u) -
              taylorWithinEval d.F p (Set.Icc d.xL d.xU) (x n) (x n + h n * u)) /
            (h n) ^ (p + 1)| *
          |polyVec p u k| * |d.f (x n + h n * u)|
          ≤ MK * Crem * 1 * Mf := by gcongr
      _ = MK * Crem * Mf := by ring
  have hB_bound : ∀ u ∈ Set.Icc a b,
      |B u| ≤ MK * (Mf * Cder) / ((p + 1).factorial : ℝ) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have hpoly : |polyVec p u k| ≤ 1 := polyVec_abs_le_one p hu' k
    have hK := hMK u
    have hfx : |d.f (x n)| ≤ Mf := hMf _
    have hdx : |d.derivAt (x n) (p + 1)| ≤ Cder := hCder (x n) hx
    have hupow : |u ^ (p + 1)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg u) (abs_le.mpr hu')
    have hcoef :
        |d.f (x n) * d.derivAt (x n) (p + 1) /
            ((p + 1).factorial : ℝ) * u ^ (p + 1)| ≤
          Mf * (Cder / ((p + 1).factorial : ℝ)) := by
      have hnum : |d.f (x n)| * |d.derivAt (x n) (p + 1)| ≤ Mf * Cder :=
        mul_le_mul hfx hdx (abs_nonneg _) hMf0
      have hdiv :
          (|d.f (x n)| * |d.derivAt (x n) (p + 1)|) / ((p + 1).factorial : ℝ) ≤
            (Mf * Cder) / ((p + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hnum hfact.le
      calc
        |d.f (x n) * d.derivAt (x n) (p + 1) /
            ((p + 1).factorial : ℝ) * u ^ (p + 1)|
            = (|d.f (x n)| * |d.derivAt (x n) (p + 1)| /
                ((p + 1).factorial : ℝ)) * |u ^ (p + 1)| := by
              rw [abs_mul, abs_div, abs_of_pos hfact, abs_mul]
        _ ≤ ((Mf * Cder) / ((p + 1).factorial : ℝ)) * 1 :=
            mul_le_mul hdiv hupow (abs_nonneg _)
              (div_nonneg (mul_nonneg hMf0 hCder0) hfact.le)
        _ = Mf * (Cder / ((p + 1).factorial : ℝ)) := by ring
    dsimp [B]
    calc
      |hk.K u *
          (d.f (x n) * d.derivAt (x n) (p + 1) /
              ((p + 1).factorial : ℝ) * u ^ (p + 1)) *
          polyVec p u k|
          = |hk.K u| *
              |d.f (x n) * d.derivAt (x n) (p + 1) /
                ((p + 1).factorial : ℝ) * u ^ (p + 1)| *
              |polyVec p u k| := by simp_rw [abs_mul]
      _ ≤ MK * (Mf * (Cder / ((p + 1).factorial : ℝ))) * 1 := by gcongr
      _ = MK * (Mf * Cder) / ((p + 1).factorial : ℝ) := by ring
  have hA_int : IntervalIntegrable A volume a b :=
    intervalIntegrable_of_bound_Ioc hab hA_meas
      (fun u hu => hA_bound u (Set.Ioc_subset_Icc_self hu))
  have hB_int : IntervalIntegrable B volume a b :=
    intervalIntegrable_of_bound_Ioc hab hB_meas
      (fun u hu => hB_bound u (Set.Ioc_subset_Icc_self hu))
  have hDiff_meas : Measurable (fun u : ℝ => A u - B u) := hA_meas.sub hB_meas
  have hval :
      (∫ t, bsKernel d hk.K (x n) (h n) k t ∂μ) / (h n) ^ (p + 1) -
          d.avec hk.K (x n) pt c k =
        ∫ u in a..b, (A u - B u) := by
    rw [hmeanScaled, d.avec_eq_region_integral hk (x n) pt c k]
    exact (intervalIntegral.integral_sub hA_int hB_int).symm
  let D : ℝ := MK * (Mf + Cder) * (η / ((p + 1).factorial : ℝ))
  have hD0 : 0 ≤ D := by
    dsimp [D]
    positivity
  have hDiff_bound : ∀ u ∈ Set.Icc a b, |A u - B u| ≤ D := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have hpoly : |polyVec p u k| ≤ 1 := polyVec_abs_le_one p hu' k
    have hK := hMK u
    have hty : x n + h n * u ∈ Set.Icc d.xL d.xU :=
      hReg u (by simpa [a, b] using hu)
    have hfy : |d.f (x n + h n * u)| ≤ Mf := hMf _
    have hdx : |d.derivAt (x n) (p + 1)| ≤ Cder := hCder (x n) hx
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu'
    have hupow_abs : |u| ^ (p + 1) ≤ 1 :=
      pow_le_one₀ (abs_nonneg u) hu_abs
    have hupow : |u ^ (p + 1)| ≤ 1 := by
      simpa [abs_pow] using hupow_abs
    have hhu_le : |h n * u| ≤ h n := by
      rw [abs_mul, abs_of_pos hhn]
      exact mul_le_of_le_one_right hhn.le hu_abs
    have hdist_deriv : |x n + h n * u - x n| < δ1 := by
      rw [show x n + h n * u - x n = h n * u by ring]
      exact lt_of_le_of_lt hhu_le hhnδ1
    have hdist_f : |x n + h n * u - x n| < δ2 := by
      rw [show x n + h n * u - x n = h n * u by ring]
      exact lt_of_le_of_lt hhu_le hhnδ2
    have hηderiv : ∀ y ∈ Set.Icc d.xL d.xU, |y - x n| ≤ |h n * u| →
        |d.derivAt y (p + 1) - d.derivAt (x n) (p + 1)| ≤ η := by
      intro y hy hdist
      have hlt : |y - x n| < δ1 :=
        lt_of_le_of_lt hdist (lt_of_le_of_lt hhu_le hhnδ1)
      exact (hδ1 (x n) hx y hy hlt).le
    let E : ℝ := d.F (x n + h n * u) -
        taylorWithinEval d.F p (Set.Icc d.xL d.xU) (x n) (x n + h n * u) -
        (h n * u) ^ (p + 1) * d.derivAt (x n) (p + 1) /
          ((p + 1).factorial : ℝ)
    have hcent :
        |E| ≤ η * |h n * u| ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      dsimp [E]
      exact d.abs_taylor_centered_le hx hty hηderiv
    have hEdiv0 :
        |E / (h n) ^ (p + 1)| ≤
          η * |u| ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      calc
        |E / (h n) ^ (p + 1)| = |E| / (h n) ^ (p + 1) := by
          rw [abs_div, abs_of_pos hpow_pos]
        _ ≤ (η * |h n * u| ^ (p + 1) / ((p + 1).factorial : ℝ)) /
              (h n) ^ (p + 1) :=
          div_le_div_of_nonneg_right hcent hpow_pos.le
        _ = η * |u| ^ (p + 1) / ((p + 1).factorial : ℝ) := by
          rw [abs_mul, abs_of_pos hhn, mul_pow]
          field_simp [hhn.ne', hfact.ne']
    have hEdiv : |E / (h n) ^ (p + 1)| ≤ η / ((p + 1).factorial : ℝ) := by
      calc
        |E / (h n) ^ (p + 1)| ≤ η * |u| ^ (p + 1) / ((p + 1).factorial : ℝ) :=
          hEdiv0
        _ ≤ η * 1 / ((p + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hupow_abs hηpos.le) hfact.le
        _ = η / ((p + 1).factorial : ℝ) := by ring
    have hf_diff : |d.f (x n + h n * u) - d.f (x n)| ≤ η :=
      (hδ2 (x n) hx (x n + h n * u) hty hdist_f).le
    have hcoef :
        (d.F (x n + h n * u) -
            taylorWithinEval d.F p (Set.Icc d.xL d.xU) (x n) (x n + h n * u)) /
            (h n) ^ (p + 1) =
          d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1) +
            E / (h n) ^ (p + 1) := by
      dsimp [E]
      rw [mul_pow]
      field_simp [hpow_ne, hfact.ne']
      ring
    have hpoint : A u - B u =
        hk.K u * polyVec p u k *
          (d.f (x n + h n * u) * (E / (h n) ^ (p + 1)) +
            (d.f (x n + h n * u) - d.f (x n)) *
              (d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1))) := by
      dsimp [A, B]
      rw [hcoef]
      ring
    have hA2 :
        |d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1)| ≤
          Cder / ((p + 1).factorial : ℝ) := by
      rw [abs_mul, abs_div, abs_of_pos hfact]
      have h1 :
          |d.derivAt (x n) (p + 1)| / ((p + 1).factorial : ℝ) ≤
            Cder / ((p + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hdx hfact.le
      calc
        |d.derivAt (x n) (p + 1)| / ((p + 1).factorial : ℝ) * |u ^ (p + 1)|
            ≤ Cder / ((p + 1).factorial : ℝ) * 1 :=
          mul_le_mul h1 hupow (abs_nonneg _) (div_nonneg hCder0 hfact.le)
        _ = Cder / ((p + 1).factorial : ℝ) := by ring
    have hterm1 :
        |d.f (x n + h n * u)| * |E / (h n) ^ (p + 1)| ≤
          Mf * (η / ((p + 1).factorial : ℝ)) :=
      mul_le_mul hfy hEdiv (abs_nonneg _) hMf0
    have hterm2 :
        |d.f (x n + h n * u) - d.f (x n)| *
            |d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1)| ≤
          η * (Cder / ((p + 1).factorial : ℝ)) :=
      mul_le_mul hf_diff hA2 (abs_nonneg _) hηpos.le
    have hinner :
        |d.f (x n + h n * u) * (E / (h n) ^ (p + 1)) +
            (d.f (x n + h n * u) - d.f (x n)) *
              (d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1))| ≤
          (Mf + Cder) * (η / ((p + 1).factorial : ℝ)) := by
      calc
        |d.f (x n + h n * u) * (E / (h n) ^ (p + 1)) +
            (d.f (x n + h n * u) - d.f (x n)) *
              (d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1))|
            ≤ |d.f (x n + h n * u)| * |E / (h n) ^ (p + 1)| +
                |d.f (x n + h n * u) - d.f (x n)| *
                  |d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1)| := by
              simpa [abs_mul] using abs_add_le
                (d.f (x n + h n * u) * (E / (h n) ^ (p + 1)))
                ((d.f (x n + h n * u) - d.f (x n)) *
                  (d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1)))
        _ ≤ Mf * (η / ((p + 1).factorial : ℝ)) +
              η * (Cder / ((p + 1).factorial : ℝ)) := add_le_add hterm1 hterm2
        _ = (Mf + Cder) * (η / ((p + 1).factorial : ℝ)) := by ring
    have hKpoly : |hk.K u * polyVec p u k| ≤ MK := by
      rw [abs_mul]
      calc
        |hk.K u| * |polyVec p u k| ≤ MK * 1 := by gcongr
        _ = MK := by ring
    calc
      |A u - B u| = |hk.K u * polyVec p u k *
          (d.f (x n + h n * u) * (E / (h n) ^ (p + 1)) +
            (d.f (x n + h n * u) - d.f (x n)) *
              (d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1)))| := by
            rw [hpoint]
      _ = |hk.K u * polyVec p u k| *
            |d.f (x n + h n * u) * (E / (h n) ^ (p + 1)) +
              (d.f (x n + h n * u) - d.f (x n)) *
                (d.derivAt (x n) (p + 1) / ((p + 1).factorial : ℝ) * u ^ (p + 1))| := by
            rw [abs_mul]
      _ ≤ MK * ((Mf + Cder) * (η / ((p + 1).factorial : ℝ))) :=
            mul_le_mul hKpoly hinner (abs_nonneg _) hMK0
      _ = D := by dsimp [D]; ring
  have hInt := abs_intervalIntegral_le_of_measurable_bound
    (a := a) (b := b) (C := D) hab hDiff_meas hD0 hDiff_bound
  have hwidth : b - a ≤ 2 := by
    simpa [a, b] using intervalBounds_width_le_two pt c hc0 hc1
  have hint_le : |∫ u in a..b, (A u - B u)| ≤ 2 * D := by
    calc
      |∫ u in a..b, (A u - B u)| ≤ D * (b - a) := hInt
      _ ≤ D * 2 := mul_le_mul_of_nonneg_left hwidth hD0
      _ = 2 * D := by ring
  have h2D_le : 2 * D ≤ C1 * η := by
    have hprod : MK * (Mf + Cder) ≤ (MK + 1) * (Mf + Cder + 1) := by
      have hsum0 : 0 ≤ Mf + Cder := add_nonneg hMf0 hCder0
      have h1 : MK * (Mf + Cder) ≤ (MK + 1) * (Mf + Cder) :=
        mul_le_mul_of_nonneg_right (by linarith : MK ≤ MK + 1) hsum0
      have h2 : (MK + 1) * (Mf + Cder) ≤ (MK + 1) * (Mf + Cder + 1) :=
        mul_le_mul_of_nonneg_left (by linarith : Mf + Cder ≤ Mf + Cder + 1)
          (by linarith : 0 ≤ MK + 1)
      exact h1.trans h2
    have h2prod :
        2 * (MK * (Mf + Cder)) ≤ 2 * ((MK + 1) * (Mf + Cder + 1)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right h2prod hfact.le
    have hmul := mul_le_mul_of_nonneg_right hdiv hηpos.le
    have heq1 :
        2 * D =
          (2 * (MK * (Mf + Cder)) / ((p + 1).factorial : ℝ)) * η := by
      dsimp [D]
      field_simp [hfact.ne']
    simpa [C1] using heq1.trans_le hmul
  have h2D_lt : 2 * D < ε := lt_of_le_of_lt h2D_le hC1η
  have hfinal : |∫ u in a..b, (A u - B u)| < ε := lt_of_le_of_lt hint_le h2D_lt
  rw [Real.dist_eq, sub_zero, hval]
  exact hfinal

lemma bs_scaled_tendstoInMeasure_zero (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (hbias_order : ∃ Cb : ℝ, ∀ᶠ (n : ℕ) in atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Cb)
    (k : Fin (p + 1)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)) *
        (bsVec d hk.K (x n) n (h n) ω k / (h n) ^ (p + 1) -
          d.avec hk.K (x n) pt c k))
      atTop (fun _ => 0) := by
  let μ := densityMeasure d.f
  letI : IsProbabilityMeasure μ := d.hprob
  letI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  obtain ⟨Cbs, hCbs0, hCbs⟩ := d.bsKernel_ae_abs_le_uniform hk k
  obtain ⟨Cb0, hbias⟩ := hbias_order
  let Cb : ℝ := max Cb0 0
  have hCb0 : 0 ≤ Cb := le_max_right _ _
  have hbias' : ∀ᶠ (n : ℕ) in atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Cb :=
    hbias.mono (fun n hn => hn.trans (le_max_left _ _))
  have hx_ev := DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1
  have hreg_ev := DGP.EvaluationSequence.eventually_region_mem_support d heval hh_pos hc0 hc1
  have hh_le_one : ∀ᶠ n in atTop, h n ≤ 1 :=
    hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hn_pos_ev : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
  let g : ℕ → ℝ → ℝ := fun n t =>
    bsKernel d hk.K (x n) (h n) k t / (h n) ^ (p + 1)
  let meanG : ℕ → ℝ := fun n => ∫ t, g n t ∂μ
  let cmean : ℕ → ℝ := fun n => meanG n - d.avec hk.K (x n) pt c k
  let Y : ℕ → SampleSpace → ℝ := fun n ω =>
    Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)) *
      (sampleMean n (g n) ω - d.avec hk.K (x n) pt c k)
  have hg_meas : ∀ n, Measurable (g n) := by
    intro n
    dsimp [g]
    exact (d.measurable_bsKernel hk (x n) (h n) k).div_const _
  have hmean_lim := d.bs_mean_sub_avec_tendsto_zero hk hp pt c hc0 hc1
    heval hh_pos hh_zero k
  have hcmean_lim : Tendsto cmean atTop (𝓝 0) := by
    simpa [cmean, meanG, g, integral_div] using hmean_lim
  have hcmean_sq : Tendsto (fun n => (cmean n) ^ 2) atTop (𝓝 0) := by
    simpa using hcmean_lim.pow 2
  have hgood : ∀ᶠ (n : ℕ) in atTop,
      0 < h n ∧ 0 < n ∧ h n ≤ 1 ∧ MemLp (g n) 2 μ ∧
        ∫ t, (g n t) ^ 2 ∂μ ≤ (Cbs / h n) ^ 2 := by
    filter_upwards [hh_pos, hn_pos_ev, hh_le_one, hx_ev] with n hhn hn hhle hx
    have hmeas : Measurable (g n) := hg_meas n
    have hbound_ae : ∀ᵐ t ∂μ, |g n t| ≤ Cbs / h n := by
      filter_upwards [hCbs (x n) (h n) hx hhn] with t ht
      dsimp [g]
      have hpowpos : 0 < (h n) ^ (p + 1) := pow_pos hhn _
      rw [abs_div, abs_of_pos hpowpos]
      calc
        |bsKernel d hk.K (x n) (h n) k t| / (h n) ^ (p + 1)
            ≤ (Cbs * (h n) ^ p) / (h n) ^ (p + 1) :=
              div_le_div_of_nonneg_right ht hpowpos.le
        _ = Cbs / h n := by
              rw [pow_succ]
              field_simp [hhn.ne']
    have hLp : MemLp (g n) 2 μ := by
      refine MemLp.of_bound hmeas.aestronglyMeasurable (Cbs / h n) ?_
      filter_upwards [hbound_ae] with t ht
      simpa [Real.norm_eq_abs] using ht
    have hconst : Integrable (fun _ : ℝ => (Cbs / h n) ^ 2) μ := integrable_const _
    have hInt_le : ∫ t, (g n t) ^ 2 ∂μ ≤ (Cbs / h n) ^ 2 := by
      have hmono : ∫ t, (g n t) ^ 2 ∂μ ≤ ∫ _ : ℝ, (Cbs / h n) ^ 2 ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) hconst
        filter_upwards [hbound_ae] with t ht
        rw [← sq_abs (g n t)]
        exact pow_le_pow_left₀ (abs_nonneg _) ht 2
      simpa using hmono
    exact ⟨hhn, hn, hhle, hLp, hInt_le⟩
  let B : ℕ → ℝ := fun n => Cbs ^ 2 * h n + Cb * (cmean n) ^ 2
  have hsq_int_event : ∀ᶠ (n : ℕ) in atTop,
      Integrable (fun ω => (Y n ω) ^ 2) (sampleMeasure μ) := by
    filter_upwards [hgood] with n hg
    rcases hg with ⟨hhn, hn, hhle, hgLp, hg2_le⟩
    have hsample_Lp : MemLp (sampleMean n (g n)) 2 (sampleMeasure μ) := by
      have hsum_Lp : ∀ i : Fin n,
          MemLp (fun ω => g n (obs (i : ℕ) ω)) 2 (sampleMeasure μ) :=
        fun i => hgLp.comp_measurePreserving (obs_measurePreserving μ (i : ℕ))
      have hsum : MemLp (fun ω => ∑ i : Fin n, g n (obs (i : ℕ) ω)) 2
          (sampleMeasure μ) := by
        simpa using memLp_finset_sum (Finset.univ : Finset (Fin n))
          (fun i _ => hsum_Lp i)
      exact hsum.const_mul (n : ℝ)⁻¹
    have hdiff_Lp : MemLp (fun ω =>
        sampleMean n (g n) ω - d.avec hk.K (x n) pt c k) 2 (sampleMeasure μ) :=
      hsample_Lp.sub (memLp_const _)
    have hY_Lp : MemLp (Y n) 2 (sampleMeasure μ) := by
      dsimp [Y]
      exact hdiff_Lp.const_mul (Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)))
    exact (memLp_two_iff_integrable_sq hY_Lp.1).mp hY_Lp
  have hle_event : ∀ᶠ (n : ℕ) in atTop,
      ∫ ω, (Y n ω) ^ 2 ∂(sampleMeasure μ) ≤ B n := by
    filter_upwards [hgood, hbias'] with n hg hbiasn
    rcases hg with ⟨hhn, hn, hhle, hgLp, hg2_le⟩
    let a : ℝ := (n : ℝ) * (h n) ^ (2 * p + 1)
    have ha0 : 0 ≤ a := by
      dsimp [a]
      exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hhn.le _)
    have hY_sq : (fun ω => (Y n ω) ^ 2) =
        fun ω => a * (sampleMean n (g n) ω - d.avec hk.K (x n) pt c k) ^ 2 := by
      funext ω
      dsimp [Y, a]
      rw [mul_pow, Real.sq_sqrt ha0]
    rw [hY_sq, integral_const_mul]
    have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
    have hsq := integral_sq_sampleMean_sub_const μ (hg_meas n) hgLp hn_ne
      (d.avec hk.K (x n) pt c k)
    rw [hsq]
    have hvar_le : variance (g n) μ ≤ Cbs ^ 2 / (h n) ^ 2 := by
      have h := (variance_le_integral_sq hgLp).trans hg2_le
      simpa [div_pow] using h
    have hexp : 3 ≤ 2 * p + 1 := by omega
    have hpow_le : (h n) ^ (2 * p + 1) ≤ (h n) ^ 3 :=
      pow_le_pow_of_le_one hhn.le hhle hexp
    have hpow_div : (h n) ^ (2 * p + 1) / (h n) ^ 2 ≤ h n := by
      rw [div_le_iff₀ (sq_pos_of_pos hhn)]
      calc
        (h n) ^ (2 * p + 1) ≤ (h n) ^ 3 := hpow_le
        _ = h n * (h n) ^ 2 := by ring
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
    have h1 : a * (variance (g n) μ / (n : ℝ)) ≤ Cbs ^ 2 * h n := by
      dsimp [a]
      have heq : (n : ℝ) * (h n) ^ (2 * p + 1) *
            (variance (g n) μ / (n : ℝ)) =
          (h n) ^ (2 * p + 1) * variance (g n) μ := by
        field_simp [hnR]
      rw [heq]
      calc
        (h n) ^ (2 * p + 1) * variance (g n) μ
            ≤ (h n) ^ (2 * p + 1) * (Cbs ^ 2 / (h n) ^ 2) :=
              mul_le_mul_of_nonneg_left hvar_le (pow_nonneg hhn.le _)
        _ = Cbs ^ 2 * ((h n) ^ (2 * p + 1) / (h n) ^ 2) := by
              field_simp [hhn.ne']
        _ ≤ Cbs ^ 2 * h n := mul_le_mul_of_nonneg_left hpow_div (sq_nonneg Cbs)
    have h2 : a * (cmean n) ^ 2 ≤ Cb * (cmean n) ^ 2 := by
      dsimp [a, cmean, meanG]
      exact mul_le_mul_of_nonneg_right hbiasn (sq_nonneg _)
    rw [mul_add]
    exact add_le_add h1 h2
  have hB_nonneg : ∀ᶠ (n : ℕ) in atTop, 0 ≤ B n := by
    filter_upwards [hh_pos] with n hhn
    dsimp [B]
    exact add_nonneg (mul_nonneg (sq_nonneg Cbs) hhn.le)
      (mul_nonneg hCb0 (sq_nonneg _))
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Cbs ^ 2 * h n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hh_zero :
        Tendsto (fun n => Cbs ^ 2 * h n) atTop (𝓝 (Cbs ^ 2 * 0)))
    have h2 : Tendsto (fun n => Cb * (cmean n) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hcmean_sq :
        Tendsto (fun n => Cb * (cmean n) ^ 2) atTop (𝓝 (Cb * 0)))
    simpa [B] using h1.add h2
  have hY_zero : TendstoInMeasure (sampleMeasure μ) Y atTop (fun _ => 0) :=
    tendstoInMeasure_zero_of_eventually_sq_integral_le hsq_int_event hB_nonneg hle_event hB_tend
  have hsample_div : ∀ (n : ℕ) ω, sampleMean n (g n) ω =
      bsVec d hk.K (x n) n (h n) ω k / (h n) ^ (p + 1) := by
    intro n ω
    simp only [g, sampleMean, d.bsVec_eq_sampleMean]
    rw [← Finset.sum_div, mul_div_assoc]
  have hY_eq : (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * (h n) ^ (2 * p + 1)) *
        (bsVec d hk.K (x n) n (h n) ω k / (h n) ^ (p + 1) -
          d.avec hk.K (x n) pt c k)) = Y := by
    funext n ω
    simp only [Y]
    rw [hsample_div n ω]
  rw [hY_eq]
  exact hY_zero

lemma liKernel_abs_le_of_bounds (hk : Kernel) {x h : ℝ} (hh : 0 < h)
    (k : Fin (p + 1)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |hk.K u| ≤ M) :
    ∀ t : ℝ, |liKernel d hk.K x h k t| ≤ M / h := by
  intro t
  have hF2 : d.F t ≤ 1 := d.F_le_one t
  have hind : |1 - d.F t| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hF2)]
    linarith [d.F_nonneg t]
  let u := (t - x) / h
  have hLi : liKernel d hk.K x h k t =
      (1 / h) * hk.K u * (1 - d.F t) * polyVec p u k := rfl
  rw [hLi]
  by_cases hu : |u| ≤ 1
  · have hpoly' : |polyVec p u k| ≤ 1 :=
       polyVec_abs_le_one p (abs_le.mp hu) k
    have hcoef : |(1 : ℝ) / h| = 1 / h := by
      rw [abs_of_pos (by positivity)]
    rw [abs_mul, abs_mul, abs_mul, hcoef]
    calc
      (1 / h) * |hk.K u| * |1 - d.F t| * |polyVec p u k|
          ≤ (1 / h) * M * 1 * 1 := by
            gcongr
            exact hM u
      _ = M / h := by ring
  · have hKzero : hk.K u = 0 := by
      apply hk.h_support
      have hnot : ¬ (-1 ≤ u ∧ u ≤ 1) := by
        intro hmem
        have : |u| ≤ 1 := abs_le.mpr hmem
        exact hu this
      simpa [not_le] using not_and_or.mp hnot
    simp [hKzero]
    positivity

lemma integral_sq_liKernel_le_of_bounds (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x h : ℝ} (hh : 0 < h)
    (heval : EvaluationAt d pt c x h) (k : Fin (p + 1))
    {MK Mf : ℝ} (hMK0 : 0 ≤ MK) (hMK : ∀ u, |hk.K u| ≤ MK)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t, |d.f t| ≤ Mf) :
    ∫ t, (liKernel d hk.K x h k t) ^ 2 ∂(densityMeasure d.f) ≤
      (2 * MK ^ 2 * Mf) / h := by
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  let Φ : ℝ → ℝ := fun t =>
    (1 / h) * hk.K ((t - x) / h) * (1 - d.F t) ^ 2 *
      (polyVec p ((t - x) / h) k) ^ 2
  have hEq : ∫ t, (liKernel d hk.K x h k t) ^ 2 ∂(densityMeasure d.f) =
      ∫ u in a..b, hk.K u * Φ (x + h * u) * d.f (x + h * u) := by
    rw [d.densityIntegral]
    have hfun : (fun t => d.f t * (liKernel d hk.K x h k t) ^ 2) =
        fun t => (1 / h) * hk.K ((t - x) / h) * Φ t * d.f t := by
      funext t
      dsimp [liKernel, Φ]
      ring
    rw [hfun]
    exact d.kernel_integral_eq_region_fixed hk hc0 hc1 hh heval Φ
  have hmeas : Measurable (fun u : ℝ =>
      hk.K u * Φ (x + h * u) * d.f (x + h * u)) := by
    dsimp [Φ]
    have harg : Measurable (fun u : ℝ => (x + h * u - x) / h) :=
      ((measurable_const.add (measurable_const.mul measurable_id)).sub
        measurable_const).div_const h
    have hK1 : Measurable (fun u : ℝ => hk.K u) := hk.measurable
    have hK2 : Measurable (fun u : ℝ => hk.K ((x + h * u - x) / h)) :=
      hk.measurable.comp harg
    have hFc : Measurable (fun u : ℝ => 1 - d.F (x + h * u)) :=
      measurable_const.sub (d.measurable_F_affine x h)
    have hpoly : Measurable (fun u : ℝ => polyVec p ((x + h * u - x) / h) k) := by
      have hcont : Continuous (fun u : ℝ => polyVec p u k) := by
        simp only [polyVec]
        fun_prop
      exact hcont.measurable.comp harg
    have hf := d.measurable_f_affine x h
    exact (hK1.mul (((measurable_const.mul hK2).mul (hFc.pow_const 2)).mul
      (hpoly.pow_const 2))).mul hf
  have hbound : ∀ u ∈ Set.Icc a b,
      |hk.K u * Φ (x + h * u) * d.f (x + h * u)| ≤ (MK ^ 2 * Mf) / h := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    have hpoly : |polyVec p u k| ≤ 1 := polyVec_abs_le_one p hu' k
    have hK := hMK u
    have hf := hMf (x + h * u)
    have harg : (x + h * u - x) / h = u := by
      field_simp [hh.ne']
      ring
    have hF_le : d.F (x + h * u) ≤ 1 := d.F_le_one _
    have hF_ge : 0 ≤ d.F (x + h * u) := d.F_nonneg _
    have hFabs : |1 - d.F (x + h * u)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hF2 : |1 - d.F (x + h * u)| ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hFabs 2
    have hp2 : |polyVec p u k| ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hpoly 2
    have hΦ : |Φ (x + h * u)| ≤ MK / h := by
      dsimp [Φ]
      rw [harg]
      simp_rw [abs_mul]
      have hcoef : |(1 : ℝ) / h| = 1 / h := abs_of_pos (by positivity)
      rw [hcoef, abs_pow, abs_pow]
      calc
        (1 / h) * |hk.K u| * |1 - d.F (x + h * u)| ^ 2 *
            |polyVec p u k| ^ 2
            ≤ (1 / h) * MK * 1 * 1 := by gcongr
        _ = MK / h := by ring
    calc
      |hk.K u * Φ (x + h * u) * d.f (x + h * u)|
          = |hk.K u| * |Φ (x + h * u)| * |d.f (x + h * u)| := by
            simp_rw [abs_mul]
      _ ≤ MK * (MK / h) * Mf := by gcongr
      _ = (MK ^ 2 * Mf) / h := by
            field_simp [hh.ne']
  have hint : IntervalIntegrable
      (fun u => hk.K u * Φ (x + h * u) * d.f (x + h * u)) volume a b :=
    intervalIntegrable_of_bound_Ioc hab hmeas
      (fun u hu => hbound u (Set.Ioc_subset_Icc_self hu))
  have hconst_int : IntervalIntegrable
      (fun _ : ℝ => (MK ^ 2 * Mf) / h) volume a b := intervalIntegrable_const
  have hmono : ∫ u in a..b, hk.K u * Φ (x + h * u) * d.f (x + h * u) ≤
      ∫ u in a..b, (MK ^ 2 * Mf) / h :=
    intervalIntegral.integral_mono_on hab hint hconst_int
      (fun u hu => (abs_le.mp (hbound u hu)).2)
  have hconst_eval : ∫ u in a..b, (MK ^ 2 * Mf) / h =
      ((MK ^ 2 * Mf) / h) * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hwidth : b - a ≤ 2 := by
    simpa [a, b] using intervalBounds_width_le_two pt c hc0 hc1
  have hC0 : 0 ≤ (MK ^ 2 * Mf) / h := by positivity
  calc
    ∫ t, (liKernel d hk.K x h k t) ^ 2 ∂(densityMeasure d.f)
        = ∫ u in a..b, hk.K u * Φ (x + h * u) * d.f (x + h * u) := hEq
    _ ≤ ((MK ^ 2 * Mf) / h) * (b - a) := by
          rw [← hconst_eval]
          exact hmono
    _ ≤ ((MK ^ 2 * Mf) / h) * 2 :=
          mul_le_mul_of_nonneg_left hwidth hC0
    _ = (2 * MK ^ 2 * Mf) / h := by ring

lemma li_scaled_tendstoInMeasure_zero (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (k : Fin (p + 1)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) / (h n)) *
        liVec d hk.K (x n) n (h n) ω k)
      atTop (fun _ => 0) := by
  let μ := densityMeasure d.f
  letI : IsProbabilityMeasure μ := d.hprob
  letI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  let Cli : ℝ := 2 * MK ^ 2 * Mf
  have hCli0 : 0 ≤ Cli := by
    dsimp [Cli]
    positivity
  let ell : ℕ → ℝ → ℝ := fun n t => liKernel d hk.K (x n) (h n) k t
  let Z : ℕ → SampleSpace → ℝ := fun n ω =>
    Real.sqrt ((n : ℝ) / (h n)) *
      liVec d hk.K (x n) n (h n) ω k
  have hell_meas : ∀ n, Measurable (ell n) := by
    intro n
    exact d.measurable_liKernel hk (x n) (h n) k
  have heval_ev := DGP.EvaluationSequence.eventually_evaluationAt d heval
  have hn_pos_ev : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
  have hgood : ∀ᶠ (n : ℕ) in atTop,
      0 < h n ∧ 0 < n ∧ MemLp (ell n) 2 μ ∧
        ∫ t, (ell n t) ^ 2 ∂μ ≤ Cli / h n := by
    filter_upwards [hh_pos, hn_pos_ev, heval_ev] with n hhn hn hEv
    have hbound : ∀ t, |ell n t| ≤ MK / h n :=
      d.liKernel_abs_le_of_bounds hk hhn k hMK0 hMK
    have hLp : MemLp (ell n) 2 μ := by
      refine MemLp.of_bound (hell_meas n).aestronglyMeasurable (MK / h n) ?_
      exact Eventually.of_forall fun t => by
        simpa [Real.norm_eq_abs] using hbound t
    have hsq : ∫ t, (ell n t) ^ 2 ∂μ ≤ Cli / h n := by
      simpa [Cli, ell] using
        d.integral_sq_liKernel_le_of_bounds hk pt c hc0 hc1 hhn hEv k
          hMK0 hMK hMf0 hMf
    exact ⟨hhn, hn, hLp, hsq⟩
  have hZsq_int_event : ∀ᶠ (n : ℕ) in atTop,
      Integrable (fun ω => (Z n ω) ^ 2) (sampleMeasure μ) := by
    filter_upwards [hgood] with n hg
    rcases hg with ⟨hhn, hn, hell_Lp, hell_sq⟩
    have hsample_Lp : MemLp (sampleMean n (ell n)) 2 (sampleMeasure μ) := by
      have hsum_Lp : ∀ i : Fin n,
          MemLp (fun ω => ell n (obs (i : ℕ) ω)) 2 (sampleMeasure μ) :=
        fun i => hell_Lp.comp_measurePreserving (obs_measurePreserving μ (i : ℕ))
      have hsum : MemLp (fun ω => ∑ i : Fin n, ell n (obs (i : ℕ) ω)) 2
          (sampleMeasure μ) := by
        simpa using memLp_finset_sum (Finset.univ : Finset (Fin n))
          (fun i _ => hsum_Lp i)
      exact hsum.const_mul (n : ℝ)⁻¹
    have hli_Lp : MemLp (fun ω => (n : ℝ)⁻¹ * sampleMean n (ell n) ω) 2
        (sampleMeasure μ) := hsample_Lp.const_mul _
    have hZ_Lp : MemLp (Z n) 2 (sampleMeasure μ) := by
      have hZ_eq : Z n = fun ω => Real.sqrt ((n : ℝ) / (h n)) *
          ((n : ℝ)⁻¹ * sampleMean n (ell n) ω) := by
        funext ω
        dsimp [Z]
        rw [d.liVec_eq_sampleMean]
      rw [hZ_eq]
      exact hli_Lp.const_mul _
    exact (memLp_two_iff_integrable_sq hZ_Lp.1).mp hZ_Lp
  let Bli : ℕ → ℝ := fun n => (2 * Cli) / ((n : ℝ) * (h n) ^ 2)
  have hle_event : ∀ᶠ (n : ℕ) in atTop,
      ∫ ω, (Z n ω) ^ 2 ∂(sampleMeasure μ) ≤ Bli n := by
    filter_upwards [hgood] with n hg
    rcases hg with ⟨hhn, hn, hell_Lp, hell_sq⟩
    have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
    have hsq := integral_sq_sampleMean_sub_const μ (hell_meas n) hell_Lp hn_ne 0
    have hsample_sq_le :
        ∫ ω, (sampleMean n (ell n) ω) ^ 2 ∂(sampleMeasure μ) ≤ 2 * Cli / h n := by
      have hv : variance (ell n) μ =
          ∫ t, (ell n t) ^ 2 ∂μ - (∫ t, ell n t ∂μ) ^ 2 := by
        simpa [Pi.pow_apply] using ProbabilityTheory.variance_eq_sub hell_Lp
      have hv0 := variance_nonneg (ell n) μ
      have hmean_sq_le : (∫ t, ell n t ∂μ) ^ 2 ≤ Cli / h n := by
        nlinarith [hv, hv0, hell_sq]
      have hvar_le : variance (ell n) μ ≤ Cli / h n :=
        (variance_le_integral_sq hell_Lp).trans hell_sq
      have hvar_div_le : variance (ell n) μ / (n : ℝ) ≤ Cli / h n := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hdiv_le : variance (ell n) μ / (n : ℝ) ≤ variance (ell n) μ := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
          nlinarith [variance_nonneg (ell n) μ, hn1]
        exact hdiv_le.trans hvar_le
      have hsq' : ∫ ω, (sampleMean n (ell n) ω) ^ 2 ∂(sampleMeasure μ) =
          variance (ell n) μ / (n : ℝ) + (∫ t, ell n t ∂μ) ^ 2 := by
        simpa using hsq
      rw [hsq']
      calc
        variance (ell n) μ / (n : ℝ) + (∫ t, ell n t ∂μ) ^ 2
            ≤ Cli / h n + Cli / h n := add_le_add hvar_div_le hmean_sq_le
        _ = 2 * Cli / h n := by ring
    have hZ_sq : (fun ω => (Z n ω) ^ 2) = fun ω =>
        ((n : ℝ) / (h n)) *
          (((n : ℝ)⁻¹) * sampleMean n (ell n) ω) ^ 2 := by
      funext ω
      dsimp [Z]
      rw [d.liVec_eq_sampleMean, mul_pow,
        Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hhn.le)]
    rw [hZ_sq, integral_const_mul]
    have hscale : ∫ ω, (((n : ℝ)⁻¹) * sampleMean n (ell n) ω) ^ 2
          ∂(sampleMeasure μ) =
        ((n : ℝ)⁻¹) ^ 2 *
          ∫ ω, (sampleMean n (ell n) ω) ^ 2 ∂(sampleMeasure μ) := by
      have hfun : (fun ω => (((n : ℝ)⁻¹) * sampleMean n (ell n) ω) ^ 2) =
          fun ω => ((n : ℝ)⁻¹) ^ 2 * (sampleMean n (ell n) ω) ^ 2 := by
        funext ω
        ring
      rw [hfun, integral_const_mul]
    rw [hscale]
    calc
      ((n : ℝ) / (h n)) *
          (((n : ℝ)⁻¹) ^ 2 *
            ∫ ω, (sampleMean n (ell n) ω) ^ 2 ∂(sampleMeasure μ))
          ≤ ((n : ℝ) / (h n)) *
              (((n : ℝ)⁻¹) ^ 2 * (2 * Cli / h n)) := by
            gcongr
      _ = Bli n := by
            dsimp [Bli]
            field_simp [hnR, hhn.ne']
  have hBli_nonneg : ∀ᶠ (n : ℕ) in atTop, 0 ≤ Bli n := by
    filter_upwards [hh_pos, hn_pos_ev] with n hhn hn
    dsimp [Bli]
    have hnRpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hBli_tend : Tendsto Bli atTop (𝓝 0) := by
    have h := Filter.Tendsto.const_div_atTop hnh2 (2 * Cli)
    simpa [Bli] using h
  exact tendstoInMeasure_zero_of_eventually_sq_integral_le
    hZsq_int_event hBli_nonneg hle_event hBli_tend

end DGP

end

end LocalPolyDensity
