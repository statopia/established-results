import Threshold
import Q2Bounds

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Symmetries of `xFn` and `yFn` -/

lemma xFn_neg (α t : ℝ) : xFn α (-t) = xFn α t := by
  unfold xFn
  have h1 : -t - α = -α - t := by ring
  have h2 : -α - -t = t - α := by ring
  rw [h1, h2, add_comm]

lemma yFn_neg {α : ℝ} (hα : 0 < α) (t : ℝ) : yFn α (-t) = yFn α t := by
  rw [yFn_eq_formula hα, yFn_eq_formula hα, xFn_neg]
  have hφ1 : phi (α - -t) = phi (α + t) := by congr 1; ring
  have hφ2 : phi (α + -t) = phi (α - t) := rfl
  rw [hφ1, hφ2]
  ring

/-! ### The upper endpoint `u*` and the parameter range -/

def uStar (δ ε : ℝ) : ℝ :=
  if δ < 1 ∧ epsStar δ < ε then
    1 - (1 - δ) * (ε - epsStar δ) / (ε * (1 - epsStar δ))
  else 1

def zetaMax (δ ε : ℝ) : ℝ := min 1 (epsStar δ / ε)

lemma epsStar_le_one {δ : ℝ} (hδ0 : 0 < δ) : epsStar δ ≤ 1 := by
  by_cases hδ1 : δ < 1
  · exact (epsStar_lt_one hδ0 hδ1).le
  · simp [epsStar, hδ1]

lemma uStar_pos {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < uStar δ ε := by
  unfold uStar
  split_ifs with h
  · obtain ⟨hδ1, hlt⟩ := h
    have hes0 : 0 < epsStar δ := epsStar_pos hδ0 hδ1
    have hes1 : epsStar δ < 1 := epsStar_lt_one hδ0 hδ1
    have hden : 0 < ε * (1 - epsStar δ) := mul_pos hε0 (by linarith)
    have hnum : 0 < ε - epsStar δ := by linarith
    have hlt1 : (1 - δ) * (ε - epsStar δ) < ε * (1 - epsStar δ) := by
      have h1 : (1 - δ) * (ε - epsStar δ) < 1 * (ε - epsStar δ) := by
        apply mul_lt_mul_of_pos_right (by linarith) hnum
      have h2 : ε - epsStar δ < ε * (1 - epsStar δ) := by
        have : ε * (1 - epsStar δ) = ε - ε * epsStar δ := by ring
        have hεs : ε * epsStar δ < epsStar δ := by
          exact mul_lt_of_lt_one_left hes0 hε1
        linarith
      linarith
    have hquot : (1 - δ) * (ε - epsStar δ) / (ε * (1 - epsStar δ)) < 1 :=
      (div_lt_one hden).mpr hlt1
    linarith
  · norm_num

lemma uStar_le_one {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    uStar δ ε ≤ 1 := by
  unfold uStar
  split_ifs with h
  · obtain ⟨hδ1, hlt⟩ := h
    have hes0 : 0 < epsStar δ := epsStar_pos hδ0 hδ1
    have hes1 : epsStar δ < 1 := epsStar_lt_one hδ0 hδ1
    have hden : 0 < ε * (1 - epsStar δ) := mul_pos hε0 (by linarith)
    have hnum : 0 ≤ (1 - δ) * (ε - epsStar δ) := by
      have : 0 ≤ 1 - δ := by linarith
      have : 0 ≤ ε - epsStar δ := by linarith
      positivity
    have hq : 0 ≤ (1 - δ) * (ε - epsStar δ) / (ε * (1 - epsStar δ)) :=
      div_nonneg hnum hden.le
    linarith
  · norm_num

lemma uStar_lt_one_of_DT {δ ε : ℝ} (hδ0 : δ < 1) (hδp : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hlt : epsStar δ < ε) :
    uStar δ ε < 1 := by
  have h0 : 0 < δ := hδp
  unfold uStar
  rw [if_pos ⟨hδ0, hlt⟩]
  have hes0 : 0 < epsStar δ := epsStar_pos h0 hδ0
  have hes1 : epsStar δ < 1 := epsStar_lt_one h0 hδ0
  have hden : 0 < ε * (1 - epsStar δ) := mul_pos hε0 (by linarith)
  have hnum : 0 < ε - epsStar δ := by linarith
  have hδpos : 0 < 1 - δ := by linarith
  have hpos : 0 < (1 - δ) * (ε - epsStar δ) / (ε * (1 - epsStar δ)) := by
    exact div_pos (mul_pos hδpos hnum) hden
  linarith

lemma zetaMax_pos {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) : 0 < zetaMax δ ε := by
  unfold zetaMax
  have hes : 0 < epsStar δ := epsStar_pos_of_pos hδ0
  exact lt_min (by norm_num) (div_pos hes hε0)

lemma zetaMax_le_one (δ ε : ℝ) : zetaMax δ ε ≤ 1 := by
  unfold zetaMax
  exact min_le_left _ _

lemma zetaMax_eq_one_of_not_DT {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : ¬ (δ < 1 ∧ epsStar δ < ε)) : zetaMax δ ε = 1 := by
  unfold zetaMax
  have hge : ε ≤ epsStar δ := by
    by_cases hδ1 : δ < 1
    · by_contra hlt
      exact h ⟨hδ1, lt_of_not_ge hlt⟩
    · have hes1 : epsStar δ = 1 := by simp [epsStar, hδ1]
      rw [hes1]
      exact hε1.le
  have hle : 1 ≤ epsStar δ / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  exact min_eq_left hle

lemma zetaMax_eq_of_DT {δ ε : ℝ} (hδpos : 0 < δ) (hδ0 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlt : epsStar δ < ε) : zetaMax δ ε = epsStar δ / ε := by
  unfold zetaMax
  have hes0 : 0 < epsStar δ := epsStar_pos hδpos hδ0
  have hdiv : epsStar δ / ε < 1 := (div_lt_one hε0).mpr hlt
  exact min_eq_right hdiv.le

lemma zetaMax_lt_one_of_DT {δ ε : ℝ} (hδpos : 0 < δ) (hδ0 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlt : epsStar δ < ε) : zetaMax δ ε < 1 := by
  rw [zetaMax_eq_of_DT hδpos hδ0 hε0 hε1 hlt]
  exact (div_lt_one hε0).mpr hlt

/-! ### Monotonicity, continuity, and limits of `tRoot` -/

lemma phiDelta_pos_of_gt_tCrit {δ t : ℝ} (hδ0 : 0 < δ) (ht : tCrit δ < t) :
    0 < phiDelta δ t := by
  have ht0 : 0 < t := by
    have hnonneg : 0 ≤ tCrit δ := tCrit_nonneg hδ0
    linarith
  have hh : 0 < hFun t := hFun_pos ht0
  unfold phiDelta
  apply div_pos _ hh
  by_cases hδ1 : δ < 1
  · have hg : 2 * gFun t < 2 * gFun (tCrit δ) := by
      have h := gFun_strictAnti ht
      linarith
    have hcritlt : 2 * gFun (tCrit δ) < δ := by
      have hF := Feps_epsStar_tCrit hδ0 hδ1
      have hpos := epsStar_pos hδ0 hδ1
      have hhcrit : 0 < hFun (tCrit δ) := hFun_pos (tCrit_pos hδ0 hδ1)
      rw [Feps_eq_two_g_add] at hF
      nlinarith [mul_pos hpos hhcrit]
    linarith
  · have h1 : 1 ≤ δ := le_of_not_gt hδ1
    have hgt : 2 * gFun t < 1 := by
      have h := gFun_strictAnti ht0
      have h0 : gFun 0 = 1 / 2 := gFun_zero
      linarith
    linarith


lemma phiDelta_lt_epsStar_of_gt_tCrit {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht : tCrit δ < t) : phiDelta δ t < epsStar δ := by
  have hcrit0 : 0 < tCrit δ := tCrit_pos hδ0 hδ1
  have hcont : ContinuousOn (phiDelta δ) (Set.Icc (tCrit δ) t) :=
    (continuousOn_phiDelta δ).mono (fun x hx => lt_of_lt_of_le hcrit0 hx.1)
  have hderiv : ∀ x ∈ interior (Set.Icc (tCrit δ) t), deriv (phiDelta δ) x < 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans hcrit0 hx.1
    have hdt : deltaCrit x < δ := by
      rw [← deltaCrit_tCrit_eq hδ0 hδ1]
      exact deltaCrit_strictAntiOn (tCrit_nonneg hδ0) hx0.le hx.1
    exact phiDelta_deriv_neg_of_gt hx0 hdt
  have hanti : StrictAntiOn (phiDelta δ) (Set.Icc (tCrit δ) t) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont hderiv
  have h := hanti ⟨le_refl (tCrit δ), ht.le⟩ ⟨ht.le, le_refl t⟩ ht
  rwa [phiDelta_at_tCrit hδ0 hδ1] at h

lemma tRoot_strictAnti_of_lt_one {δ ε1 ε2 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε1 : 0 < ε1) (hε1lt : ε1 < epsStar δ)
    (hε2 : 0 < ε2) (hε2lt : ε2 < epsStar δ) (h12 : ε1 < ε2) :
    tRoot δ ε2 < tRoot δ ε1 := by
  have ht1gt := tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hε1 hε1lt
  have ht2gt := tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hε2 hε2lt
  by_contra hnot
  push_neg at hnot
  rcases lt_or_eq_of_le hnot with hlt | heq
  · have hanti := phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 ht1gt ht2gt hlt
    rw [tRoot_phiDelta_of_lt_one hδ0 hδ1 hε1 hε1lt,
      tRoot_phiDelta_of_lt_one hδ0 hδ1 hε2 hε2lt] at hanti
    linarith
  · have h := tRoot_phiDelta_of_lt_one hδ0 hδ1 hε1 hε1lt
    rw [heq, tRoot_phiDelta_of_lt_one hδ0 hδ1 hε2 hε2lt] at h
    linarith

lemma tRoot_strictAnti_of_one_le {δ ε1 ε2 : ℝ} (hδ0 : 0 < δ) (hδ : 1 ≤ δ)
    (hε1 : 0 < ε1) (hε1lt : ε1 < 1) (hε2 : 0 < ε2) (hε2lt : ε2 < 1) (h12 : ε1 < ε2) :
    tRoot δ ε2 < tRoot δ ε1 := by
  have ht1gt := tRoot_pos_of_one_le hδ0 hδ hε1 hε1lt
  have ht2gt := tRoot_pos_of_one_le hδ0 hδ hε2 hε2lt
  by_contra hnot
  push_neg at hnot
  rcases lt_or_eq_of_le hnot with hlt | heq
  · have hanti := phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ ht1gt ht2gt hlt
    rw [tRoot_phiDelta_of_one_le hδ0 hδ hε1 hε1lt,
      tRoot_phiDelta_of_one_le hδ0 hδ hε2 hε2lt] at hanti
    linarith
  · have h := tRoot_phiDelta_of_one_le hδ0 hδ hε1 hε1lt
    rw [heq, tRoot_phiDelta_of_one_le hδ0 hδ hε2 hε2lt] at h
    linarith

lemma tRoot_strictAnti_branch {δ ε1 ε2 : ℝ} (hδ0 : 0 < δ)
    (hε1 : 0 < ε1) (hε1lt : ε1 < epsStar δ)
    (hε2 : 0 < ε2) (hε2lt : ε2 < epsStar δ) (h12 : ε1 < ε2) :
    tRoot δ ε2 < tRoot δ ε1 := by
  by_cases hδ1 : δ < 1
  · exact tRoot_strictAnti_of_lt_one hδ0 hδ1 hε1 hε1lt hε2 hε2lt h12
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
    rw [hes] at hε1lt hε2lt
    exact tRoot_strictAnti_of_one_le hδ0 hδ hε1 hε1lt hε2 hε2lt h12

lemma continuousAt_tRoot_of_one_le {δ ε0 : ℝ} (hδ0 : 0 < δ) (hδ : 1 ≤ δ)
    (hε0 : 0 < ε0) (hε1 : ε0 < 1) :
    ContinuousAt (fun ε => tRoot δ ε) ε0 := by
  rw [Metric.continuousAt_iff]
  intro η hη
  let t0 := tRoot δ ε0
  have ht0gt : 0 < t0 := tRoot_pos_of_one_le hδ0 hδ hε0 hε1
  let r : ℝ := min (η / 2) (t0 / 2)
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  let tlo : ℝ := t0 - r
  let thi : ℝ := t0 + r
  have htlo_gt : 0 < tlo := by
    have hrle : r ≤ t0 / 2 := min_le_right _ _
    dsimp [tlo]
    linarith
  have htlo_lt : tlo < t0 := by dsimp [tlo]; linarith
  have ht0_lt_thi : t0 < thi := by dsimp [thi]; linarith
  have hthi_gt : 0 < thi := lt_trans ht0gt ht0_lt_thi
  have ht0eq : phiDelta δ t0 = ε0 := tRoot_phiDelta_of_one_le hδ0 hδ hε0 hε1
  have hvhi : ε0 < phiDelta δ tlo := by
    rw [← ht0eq]
    exact phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ htlo_gt ht0gt htlo_lt
  have hvlo : phiDelta δ thi < ε0 := by
    rw [← ht0eq]
    exact phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ ht0gt hthi_gt ht0_lt_thi
  let dval : ℝ := min (min (ε0 - phiDelta δ thi) (phiDelta δ tlo - ε0)) (min ε0 (1 - ε0))
  have hdvalpos : 0 < dval := by
    apply lt_min
    · exact lt_min (by linarith) (by linarith)
    · exact lt_min hε0 (by linarith)
  refine ⟨dval, hdvalpos, ?_⟩
  intro y hy
  have hyabs : |y - ε0| < dval := by simpa [Real.dist_eq] using hy
  have hle1 : dval ≤ min (ε0 - phiDelta δ thi) (phiDelta δ tlo - ε0) := min_le_left _ _
  have hle2 : dval ≤ min ε0 (1 - ε0) := min_le_right _ _
  have hypos : 0 < y := by
    have hle : dval ≤ ε0 := le_trans hle2 (min_le_left _ _)
    linarith [(abs_lt.mp hyabs).1]
  have hylt : y < 1 := by
    have hle : dval ≤ 1 - ε0 := le_trans hle2 (min_le_right _ _)
    linarith [(abs_lt.mp hyabs).2]
  have hylow : phiDelta δ thi < y := by
    have hle : dval ≤ ε0 - phiDelta δ thi := le_trans hle1 (min_le_left _ _)
    linarith [(abs_lt.mp hyabs).1]
  have hyhigh : y < phiDelta δ tlo := by
    have hle : dval ≤ phiDelta δ tlo - ε0 := le_trans hle1 (min_le_right _ _)
    linarith [(abs_lt.mp hyabs).2]
  have htyeq : phiDelta δ (tRoot δ y) = y := tRoot_phiDelta_of_one_le hδ0 hδ hypos hylt
  have htygt : 0 < tRoot δ y := tRoot_pos_of_one_le hδ0 hδ hypos hylt
  have htlo_lt_ty : tlo < tRoot δ y := by
    by_contra hnot
    push_neg at hnot
    rcases lt_or_eq_of_le hnot with hlt | heq
    · have hanti := phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ htygt htlo_gt hlt
      rw [htyeq] at hanti
      linarith
    · rw [← heq, htyeq] at hyhigh
      exact (lt_irrefl y hyhigh).elim
  have hty_lt_thi : tRoot δ y < thi := by
    by_contra hnot
    push_neg at hnot
    rcases lt_or_eq_of_le hnot with hlt | heq
    · have hanti := phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ hthi_gt htygt hlt
      rw [htyeq] at hanti
      linarith
    · rw [heq, htyeq] at hylow
      linarith
  have hdist : dist (tRoot δ y) (tRoot δ ε0) < η := by
    rw [Real.dist_eq]
    have hrle : r ≤ η / 2 := min_le_left _ _
    have h1 : -η < tRoot δ y - t0 := by dsimp [tlo] at htlo_lt_ty; linarith
    have h2 : tRoot δ y - t0 < η := by dsimp [thi] at hty_lt_thi; linarith
    exact abs_lt.mpr ⟨h1, h2⟩
  exact hdist

lemma continuousAt_tRoot_branch {δ ε0 : ℝ} (hδ0 : 0 < δ)
    (hε0 : 0 < ε0) (hεlt : ε0 < epsStar δ) :
    ContinuousAt (fun ε => tRoot δ ε) ε0 := by
  by_cases hδ1 : δ < 1
  · exact continuousAt_tRoot_lt_one hδ0 hδ1 hε0 hεlt
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
    rw [hes] at hεlt
    exact continuousAt_tRoot_of_one_le hδ0 hδ hε0 hεlt

lemma tRoot_tendsto_atTop {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun σ : ℝ => tRoot δ σ) (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro T
  by_cases hδ1 : δ < 1
  · have hcrit0 : 0 < tCrit δ := tCrit_pos hδ0 hδ1
    have hes0 : 0 < epsStar δ := epsStar_pos hδ0 hδ1
    by_cases hT : T ≤ tCrit δ
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hes0] with σ hσ hσε
      have hσpos : 0 < σ := hσ
      exact le_trans hT (tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hσpos hσε.2).le
    · push_neg at hT
      let v : ℝ := phiDelta δ T
      have hvpos : 0 < v := phiDelta_pos_of_gt_tCrit hδ0 hT
      have hvlt : v < epsStar δ := by
        dsimp [v]
        exact phiDelta_lt_epsStar_of_gt_tCrit hδ0 hδ1 hT
      have hminpos : 0 < min v (epsStar δ) := lt_min hvpos hes0
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hminpos] with σ hσ hσm
      have hσpos : 0 < σ := hσ
      have hσlt_es : σ < epsStar δ := lt_of_lt_of_le hσm.2 (min_le_right _ _)
      have hσlt_v : σ < v := lt_of_lt_of_le hσm.2 (min_le_left _ _)
      have htgt := tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hσpos hσlt_es
      have hphi := tRoot_phiDelta_of_lt_one hδ0 hδ1 hσpos hσlt_es
      by_contra hcon
      have hle : tRoot δ σ ≤ T := le_of_not_ge hcon
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hTmem : T ∈ Set.Ioi (tCrit δ) := hT
        have hanti := phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 htgt hTmem hlt
        rw [hphi] at hanti
        dsimp [v] at hσlt_v
        linarith
      · rw [heq] at hphi
        dsimp [v] at hσlt_v
        linarith
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    have hes1 : epsStar δ = 1 := by simp [epsStar, hδ1]
    by_cases hT : T ≤ 0
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1)] with σ hσ hσε
      have hσpos : 0 < σ := hσ
      have hσlt : σ < 1 := hσε.2
      exact le_trans hT (tRoot_pos_of_one_le hδ0 hδ hσpos hσlt).le
    · push_neg at hT
      let v : ℝ := phiDelta δ T
      have hvpos : v > 0 := by
        have hh := hFun_pos hT
        unfold v phiDelta
        apply div_pos _ hh
        have hg : 2 * gFun T < 1 := by
          have h := gFun_strictAnti hT
          have h0 : gFun 0 = 1 / 2 := gFun_zero
          linarith
        linarith
      have hminpos : 0 < min v 1 := lt_min hvpos one_pos
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hminpos] with σ hσ hσm
      have hσpos : 0 < σ := hσ
      have hσlt1 : σ < 1 := lt_of_lt_of_le hσm.2 (min_le_right _ _)
      have hσlt_v : σ < v := lt_of_lt_of_le hσm.2 (min_le_left _ _)
      have htgt := tRoot_pos_of_one_le hδ0 hδ hσpos hσlt1
      have hphi := tRoot_phiDelta_of_one_le hδ0 hδ hσpos hσlt1
      by_contra hcon
      have hle : tRoot δ σ ≤ T := le_of_not_ge hcon
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hanti := phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ htgt hT hlt
        rw [hphi] at hanti
        dsimp [v] at hσlt_v
        linarith
      · rw [heq] at hphi
        dsimp [v] at hσlt_v
        linarith

lemma tRoot_tendsto_tCrit {δ σ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ0 : 0 < σ) :
    Tendsto (fun ζ : ℝ => tRoot δ (σ * ζ)) (𝓝[<] (epsStar δ / σ)) (𝓝 (tCrit δ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let s : ℝ := tCrit δ + η / 2
  have hscrit : tCrit δ < s := by dsimp [s]; linarith
  have hcrit0 : 0 < tCrit δ := tCrit_pos hδ0 hδ1
  have hs0 : 0 < s := lt_trans hcrit0 hscrit
  have hphilt : phiDelta δ s < epsStar δ :=
    phiDelta_lt_epsStar_of_gt_tCrit hδ0 hδ1 hscrit
  have hphipos : 0 < phiDelta δ s := phiDelta_pos_of_gt_tCrit hδ0 hscrit
  let e0 : ℝ := epsStar δ - phiDelta δ s
  have he0pos : 0 < e0 := sub_pos.mpr hphilt
  refine ⟨e0 / σ, div_pos he0pos hσ0, fun ζ hζlt hdist => ?_⟩
  have hζgt : epsStar δ / σ - e0 / σ < ζ := by
    have h1 : |ζ - epsStar δ / σ| < e0 / σ := by
      simpa [Real.dist_eq] using hdist
    have h2 := (abs_lt.mp h1).1
    linarith
  have hsigpos : 0 < σ * ζ := by
    have : epsStar δ / σ - e0 / σ = phiDelta δ s / σ := by dsimp [e0]; ring
    rw [this] at hζgt
    have h1 : 0 < phiDelta δ s / σ := div_pos hphipos hσ0
    have h2 : phiDelta δ s / σ < ζ := hζgt
    have h3 : 0 < ζ := lt_trans h1 h2
    exact mul_pos hσ0 h3
  have hsiglt : σ * ζ < epsStar δ := by
    have := mul_lt_mul_of_pos_left hζlt hσ0
    rwa [mul_div_cancel₀ _ hσ0.ne'] at this
  have h1 : phiDelta δ s < σ * ζ := by
    have hgt := hζgt
    have : epsStar δ / σ - e0 / σ = phiDelta δ s / σ := by dsimp [e0]; ring
    rw [this] at hgt
    have := mul_lt_mul_of_pos_left hgt hσ0
    rw [mul_div_cancel₀ _ hσ0.ne'] at this
    exact this
  have htgt := tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hsigpos hsiglt
  have hphi := tRoot_phiDelta_of_lt_one hδ0 hδ1 hsigpos hsiglt
  have hupper : tRoot δ (σ * ζ) < s := by
    by_contra hnot
    push_neg at hnot
    rcases lt_or_eq_of_le hnot with hlt | heq
    · have hanti := phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 hscrit htgt hlt
      rw [hphi] at hanti
      linarith
    · rw [← heq] at hphi
      linarith
  rw [Real.dist_eq]
  have h1 : -(η) < tRoot δ (σ * ζ) - tCrit δ := by
    have := hcrit0
    have := htgt
    linarith
  have h2 : tRoot δ (σ * ζ) - tCrit δ < η := by
    dsimp [s] at hupper
    linarith
  exact abs_lt.mpr ⟨h1, h2⟩

end
end LassoFDR
