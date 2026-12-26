import ProofScratch
import ProbabilityTools

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

/-! ### Pointwise evaluation predicates and kernel substitutions -/

def EvaluationAt {p : ℕ} (d : DGP p) (pt : PointType) (c x h : ℝ) : Prop :=
  match pt with
  | .interior => x ∈ Set.Icc (d.xL + h) (d.xU - h)
  | .lower => x = d.xL + c * h ∧ x + h ≤ d.xU
  | .upper => x = d.xU - c * h ∧ d.xL ≤ x - h

namespace DGP
variable {p : ℕ} (d : DGP p)

lemma intervalBounds_width_le_two (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (intervalBounds pt c).2 - (intervalBounds pt c).1 ≤ 2 := by
  cases pt <;> simp [intervalBounds, kernelRegion] <;> linarith

lemma EvaluationSequence.eventually_evaluationAt {pt : PointType} {c : ℝ}
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x) :
    ∀ᶠ n in atTop, EvaluationAt d pt c (x n) (h n) := by
  cases pt <;> simpa [EvaluationSequence, EvaluationAt] using heval

lemma EvaluationAt.mem_support {pt : PointType} {c x h : ℝ}
    (heval : EvaluationAt d pt c x h) (hh : 0 < h) (hc0 : 0 ≤ c) :
    x ∈ Set.Icc d.xL d.xU := by
  cases pt with
  | interior =>
      simp only [EvaluationAt, Set.mem_Icc] at heval ⊢
      constructor <;> linarith
  | lower =>
      simp only [EvaluationAt, Set.mem_Icc] at heval ⊢
      have hch : 0 ≤ c * h := mul_nonneg hc0 hh.le
      constructor
      · nlinarith [heval.1, hch]
      · linarith [heval.2]
  | upper =>
      simp only [EvaluationAt, Set.mem_Icc] at heval ⊢
      have hch : 0 ≤ c * h := mul_nonneg hc0 hh.le
      constructor
      · linarith [heval.2]
      · nlinarith [heval.1, hch]

lemma EvaluationAt.region_mem_support {pt : PointType} {c x h : ℝ}
    (heval : EvaluationAt d pt c x h) (hh : 0 < h) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2,
      x + h * u ∈ Set.Icc d.xL d.xU := by
  cases pt with
  | interior =>
      simp only [EvaluationAt, Set.mem_Icc, intervalBounds, kernelRegion] at heval ⊢
      intro u hu
      constructor <;> nlinarith [heval.1, heval.2, hu.1, hu.2, hh]
  | lower =>
      simp only [EvaluationAt, Set.mem_Icc, intervalBounds, kernelRegion] at heval ⊢
      intro u hu
      have hch : 0 ≤ c * h := mul_nonneg hc0 hh.le
      constructor
      · rw [heval.1]
        have hcu : 0 ≤ c * h + h * u := by nlinarith [hu.1, hh]
        nlinarith
      · have hx := heval.2
        rw [heval.1] at hx
        nlinarith [hu.2, hh, hx]
  | upper =>
      simp only [EvaluationAt, Set.mem_Icc, intervalBounds, kernelRegion] at heval ⊢
      intro u hu
      have hch : 0 ≤ c * h := mul_nonneg hc0 hh.le
      constructor
      · have hx := heval.2
        rw [heval.1] at hx
        nlinarith [hu.1, hh, hx]
      · rw [heval.1]
        have hcu : h * u ≤ c * h := by nlinarith [hu.2, hh]
        nlinarith

lemma kernel_integral_eq_region_fixed (hk : Kernel) {pt : PointType} {c x h : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hh : 0 < h)
    (heval : EvaluationAt d pt c x h) (Φ : ℝ → ℝ) :
    (∫ t, (1 / h) * hk.K ((t - x) / h) * Φ t * d.f t) =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        hk.K u * Φ (x + h * u) * d.f (x + h * u) := by
  rw [d.kernel_subst hk hh Φ]
  let G : ℝ → ℝ := fun u => Φ (x + h * u) * d.f (x + h * u)
  cases pt with
  | interior =>
      simp only [EvaluationAt, Set.mem_Icc] at heval
      have hlo : (d.xL - x) / h ≤ (-1 : ℝ) := by
        rw [div_le_iff₀ hh]
        nlinarith [heval.1]
      have hhi : (1 : ℝ) ≤ (d.xU - x) / h := by
        rw [le_div_iff₀ hh]
        nlinarith [heval.2]
      simp only [intervalBounds, kernelRegion]
      simpa [G, mul_assoc] using DGP.kernel_interval_region_interior hk hlo hhi G
  | lower =>
      simp only [EvaluationAt] at heval
      have hlo : (d.xL - x) / h = -c := by
        rw [heval.1]
        field_simp [hh.ne']
        ring
      have hhi : (1 : ℝ) ≤ (d.xU - x) / h := by
        rw [le_div_iff₀ hh]
        have := heval.2
        nlinarith
      simp only [intervalBounds, kernelRegion]
      rw [hlo]
      simpa [G, mul_assoc] using DGP.kernel_interval_region_lower hk c hc0 hc1 hhi G
  | upper =>
      simp only [EvaluationAt] at heval
      have hlo : (d.xL - x) / h ≤ (-1 : ℝ) := by
        rw [div_le_iff₀ hh]
        have := heval.2
        nlinarith
      have hhi : (d.xU - x) / h = c := by
        rw [heval.1]
        field_simp [hh.ne']
        ring
      simp only [intervalBounds, kernelRegion]
      rw [hhi]
      simpa [G, mul_assoc] using DGP.kernel_interval_region_upper hk c hc0 hc1 hlo G

/-! ### Uniform bound for the linear influence function -/

lemma exists_linInfluence_uniform_bound (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ (x h : ℝ) (k : Fin (p + 1)) (t : ℝ),
      |linInfluence d hk.K x pt c h k t| ≤ C := by
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_abs_bound_all
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  let C : ℝ := MK * Mf * (b - a)
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg hMK0 hMf0) (sub_nonneg.mpr hab)
  refine ⟨C, hC0, ?_⟩
  intro x h k t
  let W : Fin (p + 1) → ℝ := unitVec p k
  have hW : ∑ j : Fin (p + 1), |W j| = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [W, unitVec]
    · intro j _ hj
      have hjk : (j : ℕ) ≠ k := fun hh => hj (Fin.ext hh)
      simp [W, unitVec, hjk]
    · intro hnot
      exact (hnot (Finset.mem_univ k)).elim
  rw [d.linInfluence_eq_interval_kernel hk x pt c h k t]
  have hmeas : Measurable (fun u => linInfluenceKernel d hk.K W x h t u) :=
    (measurable_linInfluenceKernel d hk W x h).comp
      (measurable_const.prodMk measurable_id)
  have hbound : ∀ u ∈ Set.Icc a b,
      |linInfluenceKernel d hk.K W x h t u| ≤ MK * Mf := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 : ℝ) 1 :=
      mem_Icc_neg_one_one_of_mem_region hc0 hc1 (by simpa [a, b] using hu)
    simpa [W, hW] using
      d.abs_linInfluenceKernel_le hk MK Mf hMK hMf W hu' t x h
  have hle := abs_intervalIntegral_le_of_measurable_bound (a := a) (b := b)
    (C := MK * Mf) hab hmeas (mul_nonneg hMK0 hMf0) hbound
  simpa [C, a, b, mul_assoc] using hle

lemma exists_densityWeight_l1_bound (hk : Kernel) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ B ≥ (0 : ℝ), ∀ x ∈ Set.Icc d.xL d.xU,
      (∑ k : Fin (p + 1), |densityWeight d hk.K x pt c k|) ≤ B := by
  obtain ⟨mf, hmfpos, hmf⟩ := d.exists_f_pos_lower
  let w0 := baseDensityWeight hk.K p pt c
  let S0 := ∑ k : Fin (p + 1), |w0 k|
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨mf⁻¹ * S0, mul_nonneg (inv_nonneg.mpr hmfpos.le) hS0, ?_⟩
  intro x hx
  have hw : densityWeight d hk.K x pt c = (d.f x)⁻¹ • w0 :=
    d.densityWeight_eq_smul_base hk pt c hc0 hc1 hx
  rw [hw]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (d.hf_pos x hx)]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hmfpos (hmf x hx)) hS0

/-! ### Independence of a finite tuple of observations from a fresh one -/

lemma indepFun_obs_finset_map_last {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (S : Finset ℕ) {c : ℕ} (hc : c ∉ S)
    {β : Type*} [MeasurableSpace β] {φ : (S → ℝ) → β} (hφ : Measurable φ) :
    IndepFun (fun ω => φ (fun i : S => obs (i : ℕ) ω)) (obs c)
      (sampleMeasure μ) := by
  letI := sampleMeasure_isProbability μ
  have hdisj : Disjoint S ({c} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right]
    exact hc
  have h := (obs_iIndepFun μ).indepFun_finset S {c} hdisj measurable_obs
  let ψ : (({c} : Finset ℕ) → ℝ) → ℝ := fun z => z ⟨c, by simp⟩
  have hψ : Measurable ψ :=
    measurable_pi_apply _
  have hcomp := IndepFun.comp h hφ hψ
  simpa [Function.comp_def, ψ] using hcomp

/-! ### The pairwise U-statistic kernel -/

noncomputable def offKernel {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x h : ℝ)
    (k : Fin (p + 1)) (t s : ℝ) : ℝ :=
  let u := (t - x) / h
  (1 / h) * K u * ((if s ≤ t then (1 : ℝ) else 0) - d.F t) * polyVec p u k

lemma measurable_offKernel (d : DGP p) (hk : Kernel) (x h : ℝ) (k : Fin (p + 1)) :
    Measurable (Function.uncurry (offKernel d hk.K x h k)) := by
  have hmeas_le : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hind : Measurable (fun z : ℝ × ℝ => (if z.2 ≤ z.1 then (1 : ℝ) else 0)) :=
    Measurable.ite hmeas_le measurable_const measurable_const
  have hF : Measurable (fun z : ℝ × ℝ => d.F z.1) := d.measurable_F.comp measurable_fst
  have hK : Measurable (fun z : ℝ × ℝ => hk.K ((z.1 - x) / h)) :=
    hk.measurable.comp ((measurable_fst.sub measurable_const).div_const h)
  have hpoly : Measurable (fun z : ℝ × ℝ => polyVec p ((z.1 - x) / h) k) := by
    have hcont : Continuous (fun z : ℝ × ℝ => polyVec p ((z.1 - x) / h) k) := by
      simp only [polyVec]
      fun_prop
    exact hcont.measurable
  unfold Function.uncurry offKernel
  exact ((measurable_const.mul hK).mul (hind.sub hF)).mul hpoly

lemma offPair_eq_offKernel (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (n : ℕ) (h : ℝ) (ω : SampleSpace) (i j : Fin n) (k : Fin (p + 1)) :
    offPair d K x n h ω i j k =
      offKernel d K x h k (obs (i : ℕ) ω) (obs (j : ℕ) ω) := by
  rfl

lemma integral_offKernel_second_zero (d : DGP p) (hk : Kernel) (x h : ℝ)
    (k : Fin (p + 1)) (t : ℝ) :
    (∫ s, offKernel d hk.K x h k t s ∂(densityMeasure d.f)) = 0 := by
  rw [d.densityIntegral]
  let c : ℝ := (1 / h) * hk.K ((t - x) / h) * polyVec p ((t - x) / h) k
  have hfun : (fun s => d.f s * offKernel d hk.K x h k t s) =
      fun s => c * (((if s ≤ t then (1 : ℝ) else 0) - d.F t) * d.f s) := by
    funext s
    dsimp [offKernel, c]
    ring
  rw [hfun, integral_const_mul, d.integral_indicator_sub_F_zero t, mul_zero]

lemma integral_offKernel_first_eq_linInfluence (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {x h : ℝ} (hh : 0 < h) (heval : EvaluationAt d pt c x h) (k : Fin (p + 1)) (s : ℝ) :
    (∫ t, offKernel d hk.K x h k t s ∂(densityMeasure d.f)) =
      linInfluence d hk.K x pt c h k s := by
  rw [d.densityIntegral]
  have hrewrite : (fun t => d.f t * offKernel d hk.K x h k t s) =
      fun t => (1 / h) * hk.K ((t - x) / h) *
        (((if s ≤ t then (1 : ℝ) else 0) - d.F t) *
          polyVec p ((t - x) / h) k) * d.f t := by
    funext t
    dsimp [offKernel]
    ring
  rw [hrewrite, d.kernel_integral_eq_region_fixed hk hc0 hc1 hh heval
    (fun t => ((if s ≤ t then (1 : ℝ) else 0) - d.F t) *
      polyVec p ((t - x) / h) k)]
  rw [linInfluence]
  apply intervalIntegral.integral_congr
  intro u _
  have harg : (x + h * u - x) / h = u := by
    field_simp [hh.ne']
    ring
  simp only [harg]
  ring

end DGP

end

end LocalPolyDensity
