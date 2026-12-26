import Common
import UStat

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

namespace DGP

def uKernel {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ)
    (k : Fin (p + 1)) (t s : ℝ) : ℝ :=
  offKernel d K x h k t s + offKernel d K x h k s t
    - linInfluence d K x pt c h k s - linInfluence d K x pt c h k t

lemma uKernel_symm {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ)
    (k : Fin (p + 1)) (t s : ℝ) :
    uKernel d K x pt c h k t s = uKernel d K x pt c h k s t := by
  unfold uKernel
  ring

lemma measurable_uKernel {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (h : ℝ) (k : Fin (p + 1)) :
    Measurable (Function.uncurry (uKernel d hk.K x pt c h k)) := by
  have hoff : Measurable (Function.uncurry (offKernel d hk.K x h k)) :=
    measurable_offKernel d hk x h k
  have hoff_swap : Measurable (fun z : ℝ × ℝ => offKernel d hk.K x h k z.2 z.1) :=
    hoff.comp measurable_swap
  have hL_first : Measurable (fun z : ℝ × ℝ => linInfluence d hk.K x pt c h k z.1) :=
    (d.linInfluence_measurable_coord hk x pt c h k).comp measurable_fst
  have hL_second : Measurable (fun z : ℝ × ℝ => linInfluence d hk.K x pt c h k z.2) :=
    (d.linInfluence_measurable_coord hk x pt c h k).comp measurable_snd
  change Measurable (fun z : ℝ × ℝ =>
    offKernel d hk.K x h k z.1 z.2 + offKernel d hk.K x h k z.2 z.1
      - linInfluence d hk.K x pt c h k z.2 - linInfluence d hk.K x pt c h k z.1)
  exact ((hoff.add hoff_swap).sub hL_second).sub hL_first

lemma abs_offKernel_le {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK : ℝ} (hMK : ∀ u, |hk.K u| ≤ MK) (t s : ℝ) :
    |offKernel d hk.K x h k t s| ≤ MK / h := by
  let u := (t - x) / h
  have hF2 : d.F t ≤ 1 := d.F_le_one t
  have hF1 : 0 ≤ d.F t := d.F_nonneg t
  have hind : |((if s ≤ t then (1 : ℝ) else 0) - d.F t)| ≤ 1 := by
    by_cases hle : s ≤ t
    · simp only [hle, if_true]
      rw [abs_of_nonneg (sub_nonneg.mpr hF2)]
      linarith
    · have hzero : (if s ≤ t then (1 : ℝ) else 0) = 0 := by simp [hle]
      rw [hzero]
      have hle0 : 0 - d.F t ≤ 0 := by linarith
      rw [abs_of_nonpos hle0]
      linarith
  have hval : offKernel d hk.K x h k t s =
      (1 / h) * hk.K u * ((if s ≤ t then (1 : ℝ) else 0) - d.F t) * polyVec p u k := rfl
  rw [hval]
  by_cases hu : |u| ≤ 1
  · have hpoly : |polyVec p u k| ≤ 1 := polyVec_abs_le_one p (abs_le.mp hu) k
    have hcoef : |(1 : ℝ) / h| = 1 / h := abs_of_pos (by positivity)
    have hEq : |(1 / h) * hk.K u * ((if s ≤ t then (1 : ℝ) else 0) - d.F t) * polyVec p u k|
        = (1 / h) * |hk.K u| * |((if s ≤ t then (1 : ℝ) else 0) - d.F t)| * |polyVec p u k| := by
      simp only [abs_mul, hcoef]
    rw [hEq]
    calc
      (1 / h) * |hk.K u| * |((if s ≤ t then (1 : ℝ) else 0) - d.F t)| * |polyVec p u k|
          ≤ (1 / h) * |hk.K u| * |((if s ≤ t then (1 : ℝ) else 0) - d.F t)| * 1 := by
            gcongr
      _ ≤ (1 / h) * |hk.K u| * 1 * 1 := by gcongr
      _ ≤ (1 / h) * MK * 1 * 1 := by
            gcongr
            exact hMK u
      _ = MK / h := by ring
  · have hKzero : hk.K u = 0 := by
      apply hk.h_support
      have hnot : ¬ (-1 ≤ u ∧ u ≤ 1) := by
        intro hmem
        exact hu (abs_le.mpr hmem)
      simpa [not_le] using not_and_or.mp hnot
    rw [hKzero]
    simp
    exact div_nonneg ((abs_nonneg (hk.K 0)).trans (hMK 0)) hh.le

lemma integrable_offKernel_first {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK : ℝ} (hMK : ∀ u, |hk.K u| ≤ MK) (s : ℝ) :
    Integrable (fun t => offKernel d hk.K x h k t s) (densityMeasure d.f) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  have hmeas : Measurable (fun t => offKernel d hk.K x h k t s) :=
    (measurable_offKernel d hk x h k).comp (measurable_id.prodMk measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (MK / h) ?_
  refine Eventually.of_forall ?_
  intro t
  simpa [Real.norm_eq_abs] using abs_offKernel_le d hk x h hh k hMK t s

lemma integrable_offKernel_second {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK : ℝ} (hMK : ∀ u, |hk.K u| ≤ MK) (t : ℝ) :
    Integrable (fun s => offKernel d hk.K x h k t s) (densityMeasure d.f) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  have hmeas : Measurable (fun s => offKernel d hk.K x h k t s) :=
    (measurable_offKernel d hk x h k).comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (MK / h) ?_
  refine Eventually.of_forall ?_
  intro s
  simpa [Real.norm_eq_abs] using abs_offKernel_le d hk x h hh k hMK t s

lemma integrable_linInfluence {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (h : ℝ) (k : Fin (p + 1)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t, |linInfluence d hk.K x pt c h k t| ≤ C) :
    Integrable (fun t => linInfluence d hk.K x pt c h k t) (densityMeasure d.f) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  have hmeas : Measurable (fun t => linInfluence d hk.K x pt c h k t) :=
    d.linInfluence_measurable_coord hk x pt c h k
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  refine Eventually.of_forall ?_
  intro t
  simpa [Real.norm_eq_abs] using hC t

lemma integral_uKernel_first_zero {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ℝ) (hh : 0 < h)
    (heval : EvaluationAt d pt c x h) (k : Fin (p + 1)) (s : ℝ) :
    (∫ t, uKernel d hk.K x pt c h k t s ∂(densityMeasure d.f)) = 0 := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨CL, hCL0, hCL⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  have hA : Integrable (fun t => offKernel d hk.K x h k t s) (densityMeasure d.f) :=
    integrable_offKernel_first d hk x h hh k hMK s
  have hB : Integrable (fun t => offKernel d hk.K x h k s t) (densityMeasure d.f) :=
    integrable_offKernel_second d hk x h hh k hMK s
  have hCs : Integrable (fun _ : ℝ => linInfluence d hk.K x pt c h k s) (densityMeasure d.f) :=
    integrable_const _
  have hCt : Integrable (fun t => linInfluence d hk.K x pt c h k t) (densityMeasure d.f) :=
    integrable_linInfluence d hk x pt c h k hCL0 (fun t => hCL x h k t)
  have hAB : Integrable (fun t =>
      offKernel d hk.K x h k t s + offKernel d hk.K x h k s t) (densityMeasure d.f) := by
    simpa only [Pi.add_apply] using hA.add hB
  have hABC : Integrable (fun t =>
      offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s) (densityMeasure d.f) := by
    simpa only [Pi.sub_apply] using hAB.sub hCs
  have hstep1 : (∫ t, uKernel d hk.K x pt c h k t s ∂(densityMeasure d.f)) =
      (∫ t, (offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s) ∂(densityMeasure d.f))
        - ∫ t, linInfluence d hk.K x pt c h k t ∂(densityMeasure d.f) := by
    simpa [uKernel] using integral_sub hABC hCt
  rw [hstep1, integral_sub hAB hCs, integral_add hA hB,
    integral_const, probReal_univ, one_smul,
    integral_offKernel_first_eq_linInfluence d hk pt c hc0 hc1 hh heval k s,
    integral_offKernel_second_zero d hk x h k s,
    d.linInfluence_mean_zero hk pt c hc0 hc1 x h k]
  ring

lemma integral_uKernel_second_zero {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ℝ) (hh : 0 < h)
    (heval : EvaluationAt d pt c x h) (k : Fin (p + 1)) (t : ℝ) :
    (∫ s, uKernel d hk.K x pt c h k t s ∂(densityMeasure d.f)) = 0 := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨CL, hCL0, hCL⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  have hA : Integrable (fun s => offKernel d hk.K x h k t s) (densityMeasure d.f) :=
    integrable_offKernel_second d hk x h hh k hMK t
  have hB : Integrable (fun s => offKernel d hk.K x h k s t) (densityMeasure d.f) :=
    integrable_offKernel_first d hk x h hh k hMK t
  have hCs : Integrable (fun s => linInfluence d hk.K x pt c h k s) (densityMeasure d.f) :=
    integrable_linInfluence d hk x pt c h k hCL0 (fun u => hCL x h k u)
  have hCt : Integrable (fun _ : ℝ => linInfluence d hk.K x pt c h k t) (densityMeasure d.f) :=
    integrable_const _
  have hAB : Integrable (fun s =>
      offKernel d hk.K x h k t s + offKernel d hk.K x h k s t) (densityMeasure d.f) := by
    simpa only [Pi.add_apply] using hA.add hB
  have hABC : Integrable (fun s =>
      offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s) (densityMeasure d.f) := by
    simpa only [Pi.sub_apply] using hAB.sub hCs
  have hstep1 : (∫ s, uKernel d hk.K x pt c h k t s ∂(densityMeasure d.f)) =
      (∫ s, (offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s) ∂(densityMeasure d.f))
        - ∫ s, linInfluence d hk.K x pt c h k t ∂(densityMeasure d.f) := by
    simpa [uKernel] using integral_sub hABC hCt
  rw [hstep1, integral_sub hAB hCs, integral_add hA hB,
    integral_const, probReal_univ, one_smul,
    integral_offKernel_second_zero d hk x h k t,
    integral_offKernel_first_eq_linInfluence d hk pt c hc0 hc1 hh heval k t,
    d.linInfluence_mean_zero hk pt c hc0 hc1 x h k]
  ring

end DGP

end

end LocalPolyDensity
