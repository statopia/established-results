import Mathlib

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

noncomputable section

namespace LocalMinimax

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Hess (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Dual E

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Feasible decisions are represented by their continuous linear objective functionals.
In Euclidean space this is the Riesz identification of w with z ↦ wᵀz. -/
structure Problem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] where
  feasible : Set (Dual E)
  compact : IsCompact feasible
  convex : Convex ℝ feasible
  zero_mem : 0 ∈ feasible
  select : E → Dual E
  select_measurable : Measurable select
  select_mem : ∀ x, select x ∈ feasible
  select_max : ∀ x w, w ∈ feasible → w x ≤ select x x

namespace Problem
variable (P : Problem E)

def support (x : E) : ℝ := P.select x x

def regret (x : E) (w : Dual E) : ℝ := P.support x - w x

def remainder (μ u : E) : ℝ := P.support (μ + u) - P.support μ - P.select μ u

def hessian (μ : E) : Hess E := fderiv ℝ (fderiv ℝ P.support) μ

lemma support_eq_sSup (x : E) : P.support x = sSup ((fun w : Dual E => w x) '' P.feasible) := by
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨P.select x, P.select_mem x, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact P.select_max x w hw⟩

lemma regret_nonneg (x : E) {w : Dual E} (hw : w ∈ P.feasible) : 0 ≤ P.regret x w :=
  sub_nonneg.mpr (P.select_max x w hw)

lemma remainder_nonneg (μ u : E) : 0 ≤ P.remainder μ u := by
  have h := P.select_max (μ + u) (P.select μ) (P.select_mem μ)
  rw [map_add] at h
  unfold remainder support
  linarith

lemma exists_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ P.feasible, ‖w‖ ≤ R := by
  obtain ⟨R,hR⟩ := P.compact.isBounded.subset_closedBall (0 : Dual E)
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro w hw
  have := hR hw
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact this.trans (le_max_left _ _)

lemma support_lipschitz {R : ℝ} (hR : ∀ w ∈ P.feasible, ‖w‖ ≤ R) (x y : E) :
    |P.support x - P.support y| ≤ R * ‖x-y‖ := by
  have aux : ∀ x y : E, P.support x - P.support y ≤ R * ‖x-y‖ := by
    intro x y
    calc
      P.support x - P.support y ≤ P.select x x - P.select x y := by
        unfold support
        linarith [P.select_max y (P.select x) (P.select_mem x)]
      _ = P.select x (x-y) := (map_sub _ _ _).symm
      _ ≤ ‖P.select x (x-y)‖ := le_abs_self _
      _ ≤ ‖P.select x‖ * ‖x-y‖ := (P.select x).le_opNorm _
      _ ≤ R * ‖x-y‖ := mul_le_mul_of_nonneg_right (hR _ (P.select_mem x)) (norm_nonneg _)
  apply abs_le.mpr
  constructor
  · have h := aux y x
    rw [norm_sub_rev] at h
    linarith
  · exact aux x y

lemma support_continuous : Continuous P.support := by
  obtain ⟨R,hR,h⟩ := P.exists_bound
  apply LipschitzWith.continuous (K := ⟨R,hR⟩)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [Real.dist_eq, dist_eq_norm] using P.support_lipschitz h x y

lemma select_eq_fderiv {x : E} (hx : DifferentiableAt ℝ P.support x) :
    P.select x = fderiv ℝ P.support x := by
  have hmin : IsLocalMin (fun z => P.support z - P.select x z) x := by
    apply IsMinOn.isLocalMin (s := univ) _ (by simp)
    intro y hy
    change P.support x - P.select x x ≤ P.support y - P.select x y
    unfold support
    linarith [P.select_max y (P.select x) (P.select_mem x)]
  have hh := hmin.hasFDerivAt_eq_zero (hx.hasFDerivAt.sub (P.select x).hasFDerivAt)
  exact (sub_eq_zero.mp hh).symm

lemma regret_bregman {x y : E} (hy : DifferentiableAt ℝ P.support y) :
    P.regret x (P.select y) = P.support x - P.support y - fderiv ℝ P.support y (x-y) := by
  rw [← P.select_eq_fderiv hy, map_sub]
  unfold regret support
  ring

lemma regret_bound {R : ℝ} (hR : ∀ w ∈ P.feasible, ‖w‖ ≤ R) (x y : E) :
    P.regret x (P.select y) ≤ 2 * R * ‖x‖ := by
  have h₁ := (P.select x).le_opNorm x
  have h₂ := (P.select y).le_opNorm x
  rw [Real.norm_eq_abs] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right (hR _ (P.select_mem x)) (norm_nonneg x)
  have h₄ := mul_le_mul_of_nonneg_right (hR _ (P.select_mem y)) (norm_nonneg x)
  unfold regret support
  linarith [le_abs_self (P.select x x), neg_abs_le (P.select y x)]
end Problem

def quad (H : Hess E) (v : E) : ℝ := H v v

lemma quad_bound (H : Hess E) (v : E) : |quad H v| ≤ ‖H‖ * ‖v‖^2 := by
  calc
    |quad H v| ≤ ‖H v‖ * ‖v‖ := (H v).le_opNorm v
    _ ≤ (‖H‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

lemma quad_smul (H : Hess E) (a : ℝ) (v : E) : quad H (a • v) = a^2 * quad H v := by
  simp [quad, map_smul, pow_two, mul_assoc]

lemma continuous_quad (H : Hess E) : Continuous (quad H) := H.continuous.clm_apply continuous_id

/-- Taylor's exact integral remainder on a convex smooth neighborhood, the
Bregman-divergence formula used in (B.13). -/
lemma taylor_integral {f : E → ℝ} {s : Set E} (hs : Convex ℝ s)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hdd : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hcont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f y - f x - fderiv ℝ f x (y-x) =
      ∫ a in (0:ℝ)..1, (1-a) * quad (fderiv ℝ (fderiv ℝ f) (x+a • (y-x))) (y-x) := by
  let v := y-x
  let path : ℝ → E := fun a => x+a • v
  have hp (a : ℝ) : HasDerivAt path v a := by
    convert (hasDerivAt_const a x).add ((hasDerivAt_id a).smul_const v) using 1
    simp
  have hpath (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : path a ∈ s := by
    have hh := hs hx hy (show 0 ≤ 1-a by linarith [ha.2]) ha.1 (show 1-a+a=1 by ring)
    convert hh using 1
    simp only [path, v, smul_sub, sub_smul, one_smul]
    abel
  let g : ℝ → ℝ := fun a => f (path a)
  let g' : ℝ → ℝ := fun a => fderiv ℝ f (path a) v
  let g'' : ℝ → ℝ := fun a => quad (fderiv ℝ (fderiv ℝ f) (path a)) v
  have hg (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : HasDerivAt g (g' a) a :=
    (hd _ (hpath a ha)).hasFDerivAt.comp_hasDerivAt a (hp a)
  have hgg (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : HasDerivAt g' (g'' a) a := by
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt a
      ((hdd _ (hpath a ha)).hasFDerivAt.comp_hasDerivAt a (hp a))
  have hpathc : Continuous path := by unfold path; fun_prop
  have hgc' : ContinuousOn g' (Icc (0:ℝ) 1) := fun a ha => (hgg a ha).continuousAt.continuousWithinAt
  have hgc'' : ContinuousOn g'' (Icc (0:ℝ) 1) := by
    unfold g'' quad
    exact ((hcont.comp hpathc.continuousOn hpath).clm_apply continuousOn_const).clm_apply continuousOn_const
  have hgi' : IntervalIntegrable g' volume 0 1 := hgc'.intervalIntegrable_of_Icc zero_le_one
  have hgi'' : IntervalIntegrable g'' volume 0 1 := hgc''.intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun a ha => hg a (by simpa [uIcc_of_le zero_le_one] using ha)) hgi'
  have hslope (a : ℝ) : HasDerivAt (fun a : ℝ => 1-a) (-1) a := by simpa using (hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (u := fun a => 1-a) (v := g') (u' := fun _ => -1) (v' := g'')
    (by fun_prop) (by simpa [uIcc_of_le zero_le_one] using hgc') (fun a _ => hslope a)
    (fun a ha => hgg a (Ioo_subset_Icc_self (by simpa using ha))) (by simp) hgi''
  rw [intervalIntegral.integral_const_mul, hFTC] at hparts
  symm at hparts
  simp [g,g',g'',path,v] at hparts
  convert hparts using 1 <;> simp [map_sub] <;> ring

/-- Quantitative Taylor estimate obtained from the exact integral remainder. -/
lemma taylor_bound {f : E → ℝ} {s : Set E} (hs : Convex ℝ s)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hdd : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hcont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) s)
    (H : Hess E) {η : ℝ} (hη : 0 ≤ η)
    (hH : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z - H‖ ≤ η)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f y - f x - fderiv ℝ f x (y-x) - quad H (y-x)/2| ≤ η * ‖y-x‖^2 := by
  let v := y-x
  let path : ℝ → E := fun a => x+a • v
  have hpath (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : path a ∈ s := by
    have hh := hs hx hy (show 0 ≤ 1-a by linarith [ha.2]) ha.1 (show 1-a+a=1 by ring)
    convert hh using 1
    simp only [path,v,smul_sub,sub_smul,one_smul]
    abel
  let F : ℝ → ℝ := fun a => (1-a) * quad (fderiv ℝ (fderiv ℝ f) (path a)) v
  let G : ℝ → ℝ := fun a => (1-a) * quad H v
  have hFc : ContinuousOn F (Icc (0:ℝ) 1) := by
    unfold F quad
    exact (continuous_const.sub continuous_id).continuousOn.mul
      (((hcont.comp (by unfold path; fun_prop) hpath).clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hF : IntervalIntegrable F volume 0 1 := hFc.intervalIntegrable_of_Icc zero_le_one
  have hG : IntervalIntegrable G volume 0 1 := by unfold G; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have he : (∫ a in (0:ℝ)..1, 1-a) = 1/2 := by
    have hi : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
    have hid : IntervalIntegrable (fun a : ℝ => a) volume 0 1 := continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi hid, intervalIntegral.integral_const, integral_id]
    norm_num
  have heg : (∫ a in (0:ℝ)..1, G a) = quad H v/2 := by
    unfold G
    rw [intervalIntegral.integral_mul_const, he]
    ring
  rw [taylor_integral hs hd hdd hcont hx hy]
  change |(∫ a in (0:ℝ)..1, F a) - quad H v/2| ≤ η * ‖v‖^2
  rw [← heg, ← intervalIntegral.integral_sub hF hG]
  calc
    _ ≤ ∫ a in (0:ℝ)..1, |F a-G a| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun a => F a-G a) zero_le_one
    _ ≤ ∫ a in (0:ℝ)..1, (1-a)*(η*‖v‖^2) := by
      apply intervalIntegral.integral_mono_on zero_le_one ((hFc.sub (by unfold G; fun_prop)).abs.intervalIntegrable_of_Icc zero_le_one)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro a ha
      have hw : 0 ≤ 1-a := by linarith [ha.2]
      have hh : |quad (fderiv ℝ (fderiv ℝ f) (path a)) v - quad H v| ≤ η*‖v‖^2 := by
        have h := quad_bound (fderiv ℝ (fderiv ℝ f) (path a)-H) v
        simp only [quad, ContinuousLinearMap.sub_apply] at h
        exact h.trans (mul_le_mul_of_nonneg_right (hH (path a) (hpath a ha)) (sq_nonneg _))
      unfold F G
      rw [← mul_sub, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left hh hw
    _ = η*‖v‖^2/2 := by rw [intervalIntegral.integral_mul_const, he]; ring
    _ ≤ _ := by nlinarith [mul_nonneg hη (sq_nonneg ‖v‖)]

namespace Problem
variable (P : Problem E)

def SmoothAt (μ : E) : Prop := ∃ r > 0, ContDiffOn ℝ 2 P.support (Metric.ball μ r)

lemma smooth_ball {μ : E} (hs : P.SmoothAt μ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, (∀ z ∈ Metric.ball μ r, DifferentiableAt ℝ P.support z) ∧
      (∀ z ∈ Metric.ball μ r, DifferentiableAt ℝ (fderiv ℝ P.support) z) ∧
      ContinuousOn (fderiv ℝ (fderiv ℝ P.support)) (Metric.ball μ r) ∧
      (∀ z ∈ Metric.ball μ r, ‖P.hessian z - P.hessian μ‖ ≤ η) := by
  obtain ⟨R,hR,hf⟩ := hs
  have hg : ContDiffOn ℝ 1 (fderiv ℝ P.support) (Metric.ball μ R) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hh : ContinuousOn (fderiv ℝ (fderiv ℝ P.support)) (Metric.ball μ R) :=
    (hg.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by norm_num)).continuousOn
  have hsub : ContinuousOn (fun z => P.hessian z - P.hessian μ) (Metric.ball μ R) :=
    hh.sub continuousOn_const
  have hhn : ContinuousOn (fun z => ‖P.hessian z - P.hessian μ‖) (Metric.ball μ R) :=
    (continuous_norm (E := Hess E)).comp_continuousOn hsub
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousOn_iff.mp hhn μ (Metric.mem_ball_self hR) η hη
  refine ⟨min R δ, lt_min hR hδ, ?_, ?_, hh.mono (Metric.ball_subset_ball (min_le_left _ _)), ?_⟩
  · intro z hz
    exact (hf.differentiableOn (by norm_num) z (Metric.ball_subset_ball (min_le_left _ _) hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hz))
  · intro z hz
    exact (hg.differentiableOn (by norm_num) z (Metric.ball_subset_ball (min_le_left _ _) hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hz))
  · intro z hz
    have hh' := hclose z (Metric.ball_subset_ball (min_le_left _ _) hz)
      (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
    have hself : ‖P.hessian μ - P.hessian μ‖ = 0 := by
      rw [sub_self]
      exact ContinuousLinearMap.opNorm_zero
    rw [Real.dist_eq, hself, sub_zero, abs_of_nonneg (norm_nonneg (P.hessian z - P.hessian μ))] at hh'
    exact le_of_lt hh' 

lemma local_regret_taylor {μ : E} (hs : P.SmoothAt μ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ x ∈ Metric.ball μ r, ∀ y ∈ Metric.ball μ r,
      |P.regret x (P.select y) - quad (P.hessian μ) (x-y)/2| ≤ η * ‖x-y‖^2 := by
  obtain ⟨r,hr,hd,hdd,hcont,hH⟩ := P.smooth_ball hs hη
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  rw [P.regret_bregman (hd y hy)]
  exact taylor_bound (convex_ball _ _) hd hdd hcont _ hη.le hH hy hx

lemma remainder_eq_regret (μ u : E) : P.remainder μ u = P.regret (μ+u) (P.select μ) := by
  simp [remainder, regret, support, map_add]
  ring

lemma hessian_nonneg {μ : E} (hs : P.SmoothAt μ) (v : E) : 0 ≤ quad (P.hessian μ) v := by
  by_contra! hneg
  have hv : ‖v‖ > 0 := by
    by_contra! hn
    have : v = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    simp [this, quad] at hneg
  let η := -quad (P.hessian μ) v / (4 * ‖v‖^2)
  have hη : 0 < η := div_pos (neg_pos.mpr hneg) (by positivity)
  obtain ⟨r,hr,ht⟩ := P.local_regret_taylor hs hη
  let a := r / (2 * ‖v‖)
  have ha : 0 < a := by dsimp [a]; positivity
  have hx : μ + a • v ∈ Metric.ball μ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    dsimp [a]
    rw [div_mul_eq_mul_div]
    have : ‖v‖ ≠ 0 := ne_of_gt hv
    field_simp
    linarith
  have hh := ht (μ+a•v) hx μ (Metric.mem_ball_self hr)
  rw [add_sub_cancel_left, quad_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hh
  have h0 := P.regret_nonneg (μ+a•v) (P.select_mem μ)
  have hright := (abs_le.mp hh).2
  have he : η * ‖v‖^2 = -quad (P.hessian μ) v / 4 := by
    dsimp [η]
    field_simp
  have he' : η * (a * ‖v‖)^2 = a^2 * (-quad (P.hessian μ) v / 4) := by
    rw [← he]; ring
  rw [he'] at hright
  have hn : a^2 * quad (P.hessian μ) v < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos ha) hneg
  linarith
end Problem

end Geometry

/-- An expectation bound for pointwise error estimates under probability measures. -/
lemma abs_integral_sub_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g h : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν)
    (hb : ∀ᵐ x ∂ν, |f x - g x| ≤ h x) :
    |(∫ x, f x ∂ν) - (∫ x, g x ∂ν)| ≤ ∫ x, h x ∂ν := by
  rw [← integral_sub hf hg]
  exact norm_integral_le_of_norm_le (f := fun x => f x - g x) hh (by simpa [Real.norm_eq_abs] using hb)

lemma integrable_bounded {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → F} (hf : AEStronglyMeasurable f ν)
    {K : ℝ} (hK : ∀ᵐ x ∂ν, ‖f x‖ ≤ K) : Integrable f ν :=
  (integrable_const K).mono' hf hK

lemma integrable_quad {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure α} {u : α → E} (H : Hess E) (hu : MemLp u 2 ν) :
    Integrable (fun x => quad H (u x)) ν := by
  refine ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).const_mul ‖H‖ |>.mono' ?_ ?_
  · exact (continuous_quad H).comp_aestronglyMeasurable hu.aestronglyMeasurable
  · exact ae_of_all _ fun x => quad_bound H (u x)

section Posterior
variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [StandardBorelSpace E]
  {ν : Measure α} [IsProbabilityMeasure ν]

/-- Posterior expectation, defined through the regular conditional law. -/
def posteriorMean (ν : Measure α) [IsFiniteMeasure ν] (T : α → E) (Y : α → β) (y : β) : E :=
  ∫ t, t ∂condDistrib T Y ν y

lemma measurable_posteriorMean (T : α → E) (Y : α → β) :
    Measurable (posteriorMean ν T Y) := by
  exact ((measurable_snd.stronglyMeasurable : StronglyMeasurable (Prod.snd : β × E → E)).integral_condDistrib (Y := T) (X := Y) (μ := ν)).measurable

lemma posterior_condExp {T : α → E} {Y : α → β} (hT : Integrable T ν) (hY : Measurable Y) :
    ν[T | MeasurableSpace.comap Y ‹MeasurableSpace β›] =ᵐ[ν] fun a => posteriorMean ν T Y (Y a) :=
  condExp_ae_eq_integral_condDistrib' hY hT

lemma posterior_L2 [InnerProductSpace ℝ E] {T : α → E} {Y : α → β}
    (hT : MemLp T 2 ν) (hY : Measurable Y) :
    MemLp (fun a => posteriorMean ν T Y (Y a)) 2 ν := by
  exact MemLp.ae_eq (posterior_condExp (hT.integrable (by norm_num)) hY) hT.condExp

lemma posterior_tower {T : α → E} {Y : α → β} (hT : Integrable T ν) (hY : Measurable Y) :
    (∫ a, posteriorMean ν T Y (Y a) ∂ν) = ∫ a, T a ∂ν := by
  rw [← integral_congr_ae (posterior_condExp hT hY), integral_condExp hY.comap_le]

lemma posterior_bound_ae {T : α → E} {Y : α → β} (hT : Measurable T) (hY : Measurable Y)
    {M : ℝ} (hM : ∀ᵐ a ∂ν, ‖T a‖ ≤ M) :
    ∀ᵐ a ∂ν, ‖posteriorMean ν T Y (Y a)‖ ≤ M := by
  have h₁ : ∀ᵐ yt ∂ν.map (fun a => (Y a, T a)), ‖yt.2‖ ≤ M := by
    exact (ae_map_iff (hY.prodMk hT).aemeasurable (by measurability)).2 hM
  rw [← compProd_map_condDistrib hT.aemeasurable] at h₁
  have h₂ := Measure.ae_ae_of_ae_compProd h₁
  refine ae_of_ae_map (p := fun y => ‖posteriorMean ν T Y y‖ ≤ M) hY.aemeasurable ?_
  filter_upwards [h₂] with y hy
  unfold posteriorMean
  simpa using norm_integral_le_of_norm_le_const hy

/-- A version of the posterior mean taking values in the local ball everywhere. -/
def boundedPosterior (ν : Measure α) [IsFiniteMeasure ν] (T : α → E) (Y : α → β) (M : ℝ) (y : β) : E :=
  if ‖posteriorMean ν T Y y‖ ≤ M then posteriorMean ν T Y y else 0

lemma measurable_boundedPosterior (T : α → E) (Y : α → β) (M : ℝ) :
    Measurable (boundedPosterior ν T Y M) := by
  exact Measurable.ite ((measurable_posteriorMean T Y).norm (measurableSet_Iic (a := M)))
    (measurable_posteriorMean T Y) measurable_const

lemma boundedPosterior_bound (T : α → E) (Y : α → β) {M : ℝ} (hM : 0 ≤ M) (y : β) :
    ‖boundedPosterior ν T Y M y‖ ≤ M := by
  unfold boundedPosterior
  split_ifs with h
  · exact h
  · simpa using hM

lemma boundedPosterior_ae {T : α → E} {Y : α → β} (hT : Measurable T) (hY : Measurable Y)
    {M : ℝ} (hM : ∀ᵐ a ∂ν, ‖T a‖ ≤ M) :
    (fun a => boundedPosterior ν T Y M (Y a)) =ᵐ[ν] fun a => posteriorMean ν T Y (Y a) := by
  filter_upwards [posterior_bound_ae hT hY hM] with a ha
  simp [boundedPosterior, ha]

/-- Pull a data-measurable linear functional through posterior conditioning. -/
lemma posterior_linear {T : α → E} {Y : α → β} {L : β → Dual E}
    [SecondCountableTopology (Dual E)] [MeasurableSpace (Dual E)] [BorelSpace (Dual E)]
    (hT : Integrable T ν) (hY : Measurable Y) (hL : Measurable L)
    (hi : Integrable (fun a => L (Y a) (T a)) ν) :
    (∫ a, L (Y a) (T a) ∂ν) = ∫ a, L (Y a) (posteriorMean ν T Y (Y a)) ∂ν := by
  have hm := posterior_condExp hT hY
  let F : β × E → ℝ := fun p => L p.1 p.2
  have hFm : Measurable F := by
    have hc : Continuous (fun p : Dual E × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp ((hL.comp measurable_fst).prodMk measurable_snd)
  have hFi : Integrable F (ν.map fun a => (Y a,T a)) :=
    (integrable_map_measure hFm.aestronglyMeasurable (hY.aemeasurable.prodMk hT.aemeasurable)).2 hi
  have hdis := condExp_prod_ae_eq_integral_condDistrib' hY hT.aemeasurable hFi
  have hTi : Integrable (fun p : β × E => p.2) (ν.map fun a => (Y a,T a)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable (hY.aemeasurable.prodMk hT.aemeasurable)).2 hT
  have hcond := hTi.condDistrib_ae hY.aemeasurable hT.aemeasurable
  calc
    _ = ∫ a, ν[(fun a => F (Y a,T a))|MeasurableSpace.comap Y ‹MeasurableSpace β›] a ∂ν :=
      (integral_condExp hY.comap_le).symm
    _ = ∫ a, ∫ t, F (Y a,t) ∂condDistrib T Y ν (Y a) ∂ν := integral_congr_ae hdis
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hcond] with a ha
      exact (L (Y a)).integral_comp_comm ha

end Posterior

section Quadratic
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma integrable_bilin {ν : Measure α} {u v : α → E} (H : Hess E)
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) : Integrable (fun a => H (u a) (v a)) ν := by
  have h := ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).add
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
  refine (h.const_mul ‖H‖).mono' ?_ ?_
  · exact (show Continuous (fun p : E × E => H p.1 p.2) from
      (H.continuous.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
        (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  · filter_upwards with a
    calc
      ‖H (u a) (v a)‖ ≤ ‖H (u a)‖ * ‖v a‖ := (H (u a)).le_opNorm _
      _ ≤ (‖H‖ * ‖u a‖) * ‖v a‖ := mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖H‖ * (‖u a‖^2 + ‖v a‖^2) := by
        have h := sq_nonneg (‖u a‖ - ‖v a‖)
        have h' : ‖u a‖ * ‖v a‖ ≤ ‖u a‖^2 + ‖v a‖^2 := by nlinarith [sq_nonneg ‖u a‖, sq_nonneg ‖v a‖]
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h' (norm_nonneg H)

end Quadratic

section Projection
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {d : ℕ}
  {ν : Measure α} [IsProbabilityMeasure ν]

/-- Conditional orthogonality, including both orders of the bilinear cross term.
This also applies to a singular Hessian. -/
lemma posterior_pythagoras (H : Hess (Vec d)) {T : α → Vec d} {Y : α → β}
    {g : β → Vec d} (hT : MemLp T 2 ν) (hY : Measurable Y) (hg : Measurable g)
    (hg2 : MemLp (fun a => g (Y a)) 2 ν) :
    (∫ a, quad H (T a - g (Y a)) ∂ν) =
      (∫ a, quad H (T a - posteriorMean ν T Y (Y a)) ∂ν) +
      (∫ a, quad H (posteriorMean ν T Y (Y a) - g (Y a)) ∂ν) := by
  let m := posteriorMean ν T Y
  let u : α → Vec d := fun a => T a - m (Y a)
  let v : α → Vec d := fun a => m (Y a) - g (Y a)
  let k : β → Vec d := fun y => m y - g y
  have hm : Measurable m := measurable_posteriorMean T Y
  have hm2 : MemLp (fun a => m (Y a)) 2 ν := posterior_L2 hT hY
  have hu : MemLp u 2 ν := hT.sub hm2
  have hv : MemLp v 2 ν := hm2.sub hg2
  have hk : Measurable k := hm.sub hg
  have hcross (B : Hess (Vec d)) : (∫ a, B (v a) (u a) ∂ν) = 0 := by
    have hh := posterior_linear (hT.integrable (by norm_num)) hY
      (B.continuous.measurable.comp hk) (integrable_bilin B hv hT)
    change (∫ a, B (v a) (T a) ∂ν) = (∫ a, B (v a) (m (Y a)) ∂ν) at hh
    simp only [u, map_sub]
    rw [integral_sub (integrable_bilin B hv hT) (integrable_bilin B hv hm2), hh, sub_self]
  have hcross' : (∫ a, H (u a) (v a) ∂ν) = 0 := hcross H.flip
  have he (a : α) : quad H (T a - g (Y a)) =
      quad H (u a) + quad H (v a) + H (u a) (v a) + H (v a) (u a) := by
    have h : T a - g (Y a) = u a + v a := by dsimp [u,v]; abel
    rw [h]
    simp [quad, map_add]
    ring
  simp_rw [he]
  have hA : Integrable (fun a => quad H (u a) + quad H (v a)) ν :=
    (integrable_quad H hu).add (integrable_quad H hv)
  have hB : Integrable (fun a => quad H (u a) + quad H (v a) + H (u a) (v a)) ν :=
    hA.add (integrable_bilin H hu hv)
  rw [integral_add hB (integrable_bilin H hv hu), integral_add hA (integrable_bilin H hu hv),
    integral_add (integrable_quad H hu) (integrable_quad H hv), hcross H, hcross', add_zero, add_zero]

lemma posterior_quad_gap (H : Hess (Vec d)) {T : α → Vec d} {Y : α → β}
    (hT : MemLp T 2 ν) (hY : Measurable Y) :
    (∫ a, quad H (T a) ∂ν) - (∫ a, quad H (posteriorMean ν T Y (Y a)) ∂ν) =
      ∫ a, quad H (T a - posteriorMean ν T Y (Y a)) ∂ν := by
  have hh := posterior_pythagoras H hT hY (g := fun _ => 0) measurable_const (memLp_const 0)
  simp only [sub_zero] at hh
  linarith

lemma posterior_minimal (H : Hess (Vec d)) (hH : ∀ v, 0 ≤ quad H v)
    {T : α → Vec d} {Y : α → β} {g : β → Vec d}
    (hT : MemLp T 2 ν) (hY : Measurable Y) (hg : Measurable g)
    (hg2 : MemLp (fun a => g (Y a)) 2 ν) :
    (∫ a, quad H (T a - posteriorMean ν T Y (Y a)) ∂ν) ≤ ∫ a, quad H (T a - g (Y a)) ∂ν := by
  rw [posterior_pythagoras H hT hY hg hg2]
  exact le_add_of_nonneg_right (integral_nonneg fun a => hH _)

end Projection

section Gaussian
open scoped RealInnerProductSpace

/-- A centered finite-dimensional normal law, parameterized by its covariance.
The inequalities are exactly lo I ≼ cov ≼ Λ I, using the covariance bilinear form. -/
structure GaussianNoise (d : ℕ) (lo Λ : ℝ) where
  law : Measure (Vec d)
  gaussian : IsGaussian law
  centered : (∫ z, z ∂law) = 0
  lower : ∀ v, lo * ‖v‖^2 ≤ covarianceBilin law v v
  upper : ∀ v, covarianceBilin law v v ≤ Λ * ‖v‖^2

instance {d lo Λ} (cov : GaussianNoise d lo Λ) : IsGaussian cov.law := cov.gaussian

/-- The product of d independent standard real normal variables, in Euclidean coordinates. -/
def standardGaussian (d : ℕ) : Measure (Vec d) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (MeasurableEquiv.toLp 2 (Fin d → ℝ))

instance (d : ℕ) : IsProbabilityMeasure (standardGaussian d) :=
  Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable

/-- The fourth moment of the standard normal vector follows from the fourth
moments of its independent scalar coordinates. -/
lemma standardGaussian_fourth (d : ℕ) : Integrable (fun z => ‖z‖^4) (standardGaussian d) := by
  let ν := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hscalar : Integrable (fun x : ℝ => ‖x‖^4) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  have hcoord (i : Fin d) : Integrable (fun x : Fin d → ℝ => ‖x i‖^4) ν := by
    exact ((measurePreserving_eval (μ := fun _ : Fin d => gaussianReal 0 1) i).integrable_comp
      hscalar.aestronglyMeasurable).2 hscalar
  have hsum : Integrable (fun x : Fin d → ℝ => ∑ i, ‖x i‖^4) ν :=
    integrable_finset_sum _ (fun i _ => hcoord i)
  have hnorm (x : Fin d → ℝ) : ‖e x‖^4 ≤ (d:ℝ) * ∑ i, ‖x i‖^4 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1:ℝ)) (fun i => ‖x i‖^2)
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, EuclideanSpace.norm_sq_eq]
    simpa [e, ← pow_mul, (show Even (4:ℕ) by decide).pow_abs] using hh
  change Integrable (fun z : Vec d => ‖z‖^4) (ν.map e)
  apply (integrable_map_measure (by fun_prop) e.measurable.aemeasurable).2
  refine (hsum.const_mul (d:ℝ)).mono' ?_ ?_
  · exact ((continuous_norm.pow 4).measurable.comp e.measurable).aestronglyMeasurable
  · filter_upwards with x
    exact (by simpa [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖e x‖^4)] using hnorm x)

/-- Square-root representation of a centered multivariate normal.
Liese and Miescke (2008), Statistical Decision Theory, Gaussian models; used in B.4.
The represented covariance is the square of the positive self-adjoint root. -/
axiom gaussian_square_root {d lo Λ} (cov : GaussianNoise d lo Λ) :
    ∃ A : Vec d →L[ℝ] Vec d,
      (∀ v, covarianceBilin cov.law v v = ‖A v‖^2) ∧ cov.law = (standardGaussian d).map A

lemma gaussian_square_root_norm {d lo Λ} (cov : GaussianNoise d lo Λ) (hΛ : 0 ≤ Λ) :
    ∃ A : Vec d →L[ℝ] Vec d, ‖A‖ ≤ Real.sqrt Λ ∧ cov.law = (standardGaussian d).map A := by
  obtain ⟨A,hA,hlaw⟩ := gaussian_square_root cov
  refine ⟨A, A.opNorm_le_bound (Real.sqrt_nonneg _) ?_, hlaw⟩
  intro v
  have hh := cov.upper v
  rw [hA] at hh
  have h : ‖A v‖^2 ≤ (Real.sqrt Λ * ‖v‖)^2 := by rw [mul_pow, Real.sq_sqrt hΛ]; exact hh
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- Coordinate expression for tr(cov H), where H is a bilinear Hessian and cov is the
covariance matrix in the standard orthonormal basis. -/
def covarianceTrace {d lo Λ} (cov : GaussianNoise d lo Λ) (H : Hess (Vec d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    H (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j) *
      covarianceBilin cov.law (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)

lemma covarianceTrace_eq_integral {d lo Λ} (cov : GaussianNoise d lo Λ) (H : Hess (Vec d)) :
    covarianceTrace cov H = ∫ z, quad H z ∂cov.law := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h2 : MemLp id 2 cov.law := IsGaussian.memLp_two_id
  have hcov (i j : Fin d) : covarianceBilin cov.law (b i) (b j) =
      ∫ z, ⟪b i,z⟫ * ⟪b j,z⟫ ∂cov.law := by
    rw [covarianceBilin_apply h2]
    simp only [id_eq, cov.centered, sub_zero]
  have hterm (i j : Fin d) : Integrable (fun z => H (b i) (b j) * (⟪b i,z⟫ * ⟪b j,z⟫)) cov.law := by
    have hi := IsGaussian.memLp_dual cov.law (innerSL ℝ (b i)) 2 (by simp)
    have hj := IsGaussian.memLp_dual cov.law (innerSL ℝ (b j)) 2 (by simp)
    exact (hi.integrable_mul hj).const_mul _
  have hquad (z : Vec d) : quad H z = ∑ i : Fin d, ∑ j : Fin d,
      H (b i) (b j) * (⟪b i,z⟫ * ⟪b j,z⟫) := by
    have hz := b.sum_repr' z
    unfold quad
    conv_lhs => rw [← hz, map_sum]
    simp only [ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
      smul_eq_mul, map_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [hquad]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hterm i j))]
  unfold covarianceTrace
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finset_sum _ (fun j _ => hterm i j)]
  apply Finset.sum_congr rfl
  intro j hj
  change H (b i) (b j) * covarianceBilin cov.law (b i) (b j) = _
  rw [hcov, integral_const_mul]

lemma gaussian_fourth_uniform {d : ℕ} {lo Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 0, ∀ cov : GaussianNoise d lo Λ, (∫ z, ‖z‖^4 ∂cov.law) ≤ K := by
  let K := Λ^2 * ∫ z, ‖z‖^4 ∂standardGaussian d
  have hi := standardGaussian_fourth d
  refine ⟨K, mul_nonneg (sq_nonneg _) (integral_nonneg (fun z => by positivity)), ?_⟩
  intro cov
  obtain ⟨A,hA,he⟩ := gaussian_square_root_norm cov hΛ
  rw [he, integral_map (by fun_prop) (by fun_prop)]
  have hpt (z : Vec d) : ‖A z‖^4 ≤ Λ^2 * ‖z‖^4 := by
    have hn : ‖A z‖ ≤ Real.sqrt Λ * ‖z‖ :=
      (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hp := pow_le_pow_left₀ (norm_nonneg (A z)) hn 4
    convert hp using 1
    rw [mul_pow, show Real.sqrt Λ ^ 4 = Λ^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hΛ]]
  have hAi : Integrable (fun z => ‖A z‖^4) (standardGaussian d) :=
    (hi.const_mul (Λ^2)).mono' (by fun_prop) (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖A z‖^4)] using hpt z)
  calc
    _ ≤ ∫ z, Λ^2 * ‖z‖^4 ∂standardGaussian d := integral_mono_ae hAi (hi.const_mul _) (ae_of_all _ hpt)
    _ = K := by rw [integral_const_mul]

end Gaussian

/-- All probability measures supported on the specified parameter set. -/
structure Prior {E : Type*} [MeasurableSpace E] (S : Set E) where
  law : Measure E
  probability : IsProbabilityMeasure law
  supported : ∀ᵐ t ∂law, t ∈ S

instance {E : Type*} [MeasurableSpace E] {S : Set E} (π : Prior S) : IsProbabilityMeasure π.law := π.probability

lemma prior_nonempty {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {S : Set E} {t : E} (ht : t ∈ S) : Nonempty (Prior S) := by
  refine ⟨⟨Measure.dirac t, inferInstance, ?_⟩⟩
  simpa [ae_dirac_eq] using ht

abbrev LocalBall (d : ℕ) (M : ℝ) := Metric.closedBall (0 : Vec d) M
abbrev BallPoint (d : ℕ) (M : ℝ) := ↥(LocalBall d M)

lemma ballPoint_norm {d M} (t : BallPoint d M) : ‖(t : Vec d)‖ ≤ M := by
  exact (dist_zero_right (t : Vec d)) ▸ Metric.mem_closedBall.mp t.property

lemma prior_norm_ae {d M} (π : Prior (LocalBall d M)) : ∀ᵐ t ∂π.law, ‖t‖ ≤ M := by
  filter_upwards [π.supported] with t ht
  simpa [Metric.mem_closedBall, dist_zero_right] using ht

def shiftLaw {d : ℕ} (ν : Measure (Vec d)) (t : Vec d) : Measure (Vec d) := ν.map (fun z => t + z)

instance {d} (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (t : Vec d) : IsProbabilityMeasure (shiftLaw ν t) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

def observation {d : ℕ} (p : Vec d × Vec d) : Vec d := p.1 + p.2

lemma measurable_observation {d : ℕ} : Measurable (@observation d) := by unfold observation; fun_prop

/-- Joint prior/noise law in the Gaussian shift experiment with observation T + Z. -/
def joint {d} (π ν : Measure (Vec d)) : Measure (Vec d × Vec d) := π.prod ν

instance {d} (π ν : Measure (Vec d)) [IsProbabilityMeasure π] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (joint π ν) := by unfold joint; infer_instance

lemma joint_fst_ae {d} {π ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    {p : Vec d → Prop} (h : ∀ᵐ t ∂π, p t) : ∀ᵐ x ∂joint π ν, p x.1 :=
  measurePreserving_fst.quasiMeasurePreserving.ae h

lemma prior_memLp {d M} (π : Prior (LocalBall d M)) : MemLp id 2 π.law :=
  MemLp.of_bound (by fun_prop) M (prior_norm_ae π)

lemma joint_prior_L2 {d M} (π : Prior (LocalBall d M)) (ν : Measure (Vec d)) [IsProbabilityMeasure ν] :
    MemLp Prod.fst 2 (joint π.law ν) := (prior_memLp π).comp_measurePreserving measurePreserving_fst

lemma joint_noise_L2 {d} (π ν : Measure (Vec d)) [IsProbabilityMeasure π] [IsGaussian ν] :
    MemLp Prod.snd 2 (joint π ν) := (IsGaussian.memLp_two_id (μ := ν)).comp_measurePreserving measurePreserving_snd

lemma joint_observation_L2 {d M} (π : Prior (LocalBall d M)) (ν : Measure (Vec d)) [IsGaussian ν] :
    MemLp observation 2 (joint π.law ν) := (joint_prior_L2 π ν).add (joint_noise_L2 π.law ν)

section Decision
variable {d : ℕ}

/-- Deterministic measurable policies, with their actual feasible action space. -/
structure Policy (P : Problem (Vec d)) (X : Type*) [MeasurableSpace X] where
  act : X → Dual (Vec d)
  measurable_act : Measurable act
  feasible_act : ∀ x, act x ∈ P.feasible

instance (P : Problem (Vec d)) (X : Type*) [MeasurableSpace X] : Nonempty (Policy P X) :=
  ⟨⟨fun _ => 0, measurable_const, fun _ => P.zero_mem⟩⟩

/-- The randomized decision class in the compact statistical minimax theorem. -/
structure RandomizedPolicy (D : Set (Dual (Vec d))) (X : Type*) [MeasurableSpace X] where
  kernel : Kernel X (Dual (Vec d))
  markov : IsMarkovKernel kernel
  feasible_ae : ∀ x, ∀ᵐ w ∂kernel x, w ∈ D

instance {D : Set (Dual (Vec d))} {X : Type*} [MeasurableSpace X]
    (δ : RandomizedPolicy D X) : IsMarkovKernel δ.kernel := δ.markov

namespace Problem
variable (P : Problem (Vec d))

lemma support_abs_bound {R : ℝ} (hR : ∀ w ∈ P.feasible, ‖w‖ ≤ R) (x : Vec d) :
    |P.support x| ≤ R * ‖x‖ :=
  ((P.select x).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hR _ (P.select_mem x)) (norm_nonneg _))

lemma general_regret_bound {R : ℝ} (hR : ∀ w ∈ P.feasible, ‖w‖ ≤ R) (x : Vec d)
    {w : Dual (Vec d)} (hw : w ∈ P.feasible) :
    |P.regret x w| ≤ 2 * R * ‖x‖ := by
  have h := w.le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hR w hw) (norm_nonneg x))
  rw [Real.norm_eq_abs] at h
  calc
    |P.regret x w| ≤ |P.support x| + |w x| := abs_sub _ _
    _ ≤ _ := by linarith [P.support_abs_bound hR x]

/-- The conditional barycenter purifies a randomized policy for affine regret. -/
def barycenter {X : Type*} [MeasurableSpace X] (δ : RandomizedPolicy P.feasible X) : Policy P X where
  act x := ∫ w, w ∂δ.kernel x
  measurable_act := (stronglyMeasurable_id.integral_kernel (κ := δ.kernel)).measurable
  feasible_act x := by
    obtain ⟨R,hR,hb⟩ := P.exists_bound
    exact P.convex.integral_mem P.compact.isClosed (δ.feasible_ae x)
      (integrable_bounded (by fun_prop) ((δ.feasible_ae x).mono fun w hw => hb w hw))

lemma barycenter_risk {X : Type*} [MeasurableSpace X] (δ : RandomizedPolicy P.feasible X)
    (x : Vec d) (y : X) :
    (∫ w, P.regret x w ∂δ.kernel y) = P.regret x ((P.barycenter δ).act y) := by
  obtain ⟨R,hR,hb⟩ := P.exists_bound
  have hi : Integrable id (δ.kernel y) :=
    integrable_bounded (by fun_prop) ((δ.feasible_ae y).mono fun w hw => hb w hw)
  let L : Dual (Vec d) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
  have hl : Integrable (fun w => L w) (δ.kernel y) := L.integrable_comp hi
  change (∫ w, P.support x - L w ∂δ.kernel y) = P.support x - L (∫ w, w ∂δ.kernel y)
  rw [integral_sub (integrable_const _) hl, integral_const, probReal_univ, one_smul]
  exact congrArg (fun r => P.support x - r) (L.integral_comp_comm hi)

/-- A deterministic policy is also a randomized policy with point-mass actions. -/
def deterministic {X : Type*} [MeasurableSpace X] (w : Policy P X) : RandomizedPolicy P.feasible X where
  kernel := Kernel.deterministic w.act w.measurable_act
  markov := inferInstance
  feasible_ae x := by
    rw [Kernel.deterministic_apply]
    simpa using w.feasible_act x

lemma deterministic_risk {X : Type*} [MeasurableSpace X] (w : Policy P X) (x : Vec d) (y : X) :
    (∫ a, P.regret x a ∂(P.deterministic w).kernel y) = P.regret x (w.act y) := by
  simp [deterministic, Kernel.deterministic_apply]
end Problem

def localMean {d : ℕ} (μ : Vec d) (a : ℝ) (t : Vec d) : Vec d := μ + a • t

lemma localMean_bound {d : ℕ} (μ : Vec d) (a : ℝ) {t : Vec d} {M : ℝ} (ht : ‖t‖ ≤ M) :
    ‖localMean μ a t‖ ≤ ‖μ‖ + |a| * M := by
  unfold localMean
  exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr)

def shiftRisk (P : Problem (Vec d)) (μ : Vec d) (a : ℝ) (ν : Measure (Vec d))
    (w : Policy P (Vec d)) (t : Vec d) : ℝ :=
  ∫ z, P.regret (localMean μ a t) (w.act (t+z)) ∂ν

def shiftMinimax (P : Problem (Vec d)) (μ : Vec d) (a M : ℝ) (ν : Measure (Vec d)) : ℝ :=
  ⨅ w : Policy P (Vec d), ⨆ t : BallPoint d M, shiftRisk P μ a ν w t

def randomRisk (ν : Measure (Vec d)) {D : Set (Dual (Vec d))}
    (ℓ : Vec d → Dual (Vec d) → ℝ) (δ : RandomizedPolicy D (Vec d)) (t : Vec d) : ℝ :=
  ∫ z, ∫ w, ℓ t w ∂δ.kernel (t+z) ∂ν

lemma iInf_eq_of_ranges {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hfg : ∀ a, ∃ b, f a = g b) (hgf : ∀ b, ∃ a, f a = g b) :
    (⨅ a, f a) = ⨅ b, g b := by
  change sInf (range f) = sInf (range g)
  congr 1
  ext r
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := hfg a
    exact ⟨b,hb.symm⟩
  · rintro ⟨b,rfl⟩
    exact hgf b

/-- The dominated compact statistical minimax theorem for the full class of Markov
kernels, expressed for a location experiment. Liese and Miescke (2008), Theorem 3.78.
The total-variation hypothesis verifies their continuity condition. -/
axiom liese_miescke_compact_minimax {S : Set (Vec d)} {D : Set (Dual (Vec d))}
    (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (ℓ : Vec d → Dual (Vec d) → ℝ)
    (hS : IsCompact S) (hSne : S.Nonempty) (hD : IsCompact D) (hDne : D.Nonempty)
    (hℓ : Continuous (fun p : Vec d × Dual (Vec d) => ℓ p.1 p.2))
    (hdom : ∀ t ∈ S, shiftLaw ν t ≪ volume)
    (hTV : ∀ t ∈ S, ∀ ε > 0, ∃ r > 0, ∀ s ∈ S, dist s t < r →
      ∀ B : Set (Vec d), MeasurableSet B → |(shiftLaw ν s).real B - (shiftLaw ν t).real B| < ε) :
    (⨅ δ : RandomizedPolicy D (Vec d), ⨆ t : S, randomRisk ν ℓ δ t) =
      ⨆ π : Prior S, ⨅ δ : RandomizedPolicy D (Vec d), ∫ t, randomRisk ν ℓ δ t ∂π.law

/-- Positive definite multivariate normal laws have Lebesgue densities.
Liese and Miescke (2008), Gaussian statistical models. -/
axiom gaussian_shift_dominated {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) (t : Vec d) :
    shiftLaw cov.law t ≪ volume

open scoped RealInnerProductSpace in
/-- Equal-covariance Gaussian KL formula, expressed through the solution of covv=s-t.
Liese and Miescke (2008), Gaussian statistical models. -/
axiom gaussian_shift_kl {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) (s t : Vec d) :
    ∃ v : Vec d, covarianceOperator cov.law v = s-t ∧
      InformationTheory.klDiv (shiftLaw cov.law s) (shiftLaw cov.law t) = ENNReal.ofReal (⟪v,s-t⟫ / 2)

/-- Pinsker's inequality for probability measures. Liese and Miescke (2008),
statistical distances, as invoked explicitly in the proof of B.1. -/
axiom pinsker_event {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : InformationTheory.klDiv P Q ≠ ∞) (B : Set α) (hB : MeasurableSet B) :
    |P.real B - Q.real B| ≤ Real.sqrt ((InformationTheory.klDiv P Q).toReal / 2)

open scoped RealInnerProductSpace in
lemma gaussian_shift_TV {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) (s t : Vec d)
    (B : Set (Vec d)) (hB : MeasurableSet B) :
    |(shiftLaw cov.law s).real B - (shiftLaw cov.law t).real B| ≤ ‖s-t‖ / (2 * Real.sqrt lo) := by
  obtain ⟨v,hv,hkl⟩ := gaussian_shift_kl cov hlo s t
  have h2 : MemLp id 2 cov.law := IsGaussian.memLp_two_id
  have hc : covarianceBilin cov.law v v = ⟪s-t,v⟫ := by
    rw [covarianceBilin_apply h2]
    simp only [id_eq, cov.centered, sub_zero]
    rw [← covarianceOperator_inner h2, hv]
  have hlow := cov.lower v
  rw [hc, real_inner_comm] at hlow
  have hb := real_inner_le_norm v (s-t)
  have hvb : ‖v‖ ≤ ‖s-t‖ / lo := by
    by_cases h : ‖v‖ = 0
    · rw [h]; positivity
    · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      apply (le_div_iff₀ hlo).2
      apply (le_of_mul_le_mul_left ?_ hpos)
      nlinarith
  have hc0 : 0 ≤ ⟪v,s-t⟫ := le_trans (by positivity : 0 ≤ lo * ‖v‖^2) hlow
  have hpin := pinsker_event (shiftLaw cov.law s) (shiftLaw cov.law t) (by rw [hkl]; simp) B hB
  rw [hkl, ENNReal.toReal_ofReal (by positivity : 0 ≤ ⟪v,s-t⟫ / 2)] at hpin
  refine hpin.trans ?_
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hvb (norm_nonneg (s-t))
  have hsqrt : (‖s-t‖ / (2 * Real.sqrt lo))^2 = ‖s-t‖^2 / (4 * lo) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hlo.le]; norm_num
  rw [hsqrt]
  apply (le_div_iff₀ (by positivity : 0 < 4 * lo)).2
  have hmul' := (le_div_iff₀ hlo).1 hvb
  have hmul'' := mul_le_mul_of_nonneg_right hmul' (norm_nonneg (s-t))
  nlinarith [mul_le_mul_of_nonneg_right hb hlo.le]

/-- Lemma B.1 specialized to the compact local ball, with deterministic policies.
The purification equalities are proved above from barycenters and Dirac kernels. -/
lemma compact_minimax (P : Problem (Vec d)) (μ : Vec d) (a M : ℝ) (hM : 0 ≤ M)
    {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) :
    shiftMinimax P μ a M cov.law =
      ⨆ π : Prior (LocalBall d M), ⨅ w : Policy P (Vec d), ∫ t, shiftRisk P μ a cov.law w t ∂π.law := by
  let ℓ := fun t w => P.regret (localMean μ a t) w
  have hcont : Continuous (fun p : Vec d × Dual (Vec d) => ℓ p.1 p.2) := by
    unfold ℓ Problem.regret localMean
    exact (P.support_continuous.comp (continuous_const.add (continuous_const.smul continuous_fst))).sub
      (continuous_snd.clm_apply (continuous_const.add (continuous_const.smul continuous_fst)))
  have hTV (t : Vec d) (ht : t ∈ LocalBall d M) (ε : ℝ) (hε : 0 < ε) :
      ∃ r > 0, ∀ s ∈ LocalBall d M, dist s t < r → ∀ B : Set (Vec d), MeasurableSet B →
        |(shiftLaw cov.law s).real B - (shiftLaw cov.law t).real B| < ε := by
    refine ⟨ε * (2 * Real.sqrt lo), by positivity, ?_⟩
    intro s hs hdist B hB
    refine (gaussian_shift_TV cov hlo s t B hB).trans_lt ?_
    exact (div_lt_iff₀ (by positivity)).2 (by simpa [dist_eq_norm] using hdist)
  have hm := liese_miescke_compact_minimax cov.law ℓ (isCompact_closedBall _ _)
    ⟨0, by simpa [LocalBall] using hM⟩ P.compact ⟨0,P.zero_mem⟩ hcont
    (fun t _ => gaussian_shift_dominated cov hlo t) hTV
  have h₁ (δ : RandomizedPolicy P.feasible (Vec d)) (t : Vec d) :
      randomRisk cov.law ℓ δ t = shiftRisk P μ a cov.law (P.barycenter δ) t := by
    unfold randomRisk shiftRisk ℓ
    simp_rw [P.barycenter_risk]
  have h₂ (w : Policy P (Vec d)) (t : Vec d) :
      randomRisk cov.law ℓ (P.deterministic w) t = shiftRisk P μ a cov.law w t := by
    unfold randomRisk shiftRisk ℓ
    simp_rw [P.deterministic_risk]
  calc
    _ = ⨅ δ : RandomizedPolicy P.feasible (Vec d), ⨆ t : BallPoint d M, randomRisk cov.law ℓ δ t := by
      apply iInf_eq_of_ranges
      · intro w; exact ⟨P.deterministic w, iSup_congr (fun t => (h₂ w t).symm)⟩
      · intro δ; exact ⟨P.barycenter δ, iSup_congr (fun t => (h₁ δ t).symm)⟩
    _ = _ := hm.trans (iSup_congr fun π => by
      apply iInf_eq_of_ranges
      · intro δ; exact ⟨P.barycenter δ, integral_congr_ae (ae_of_all _ (h₁ δ))⟩
      · intro w; exact ⟨P.deterministic w, integral_congr_ae (ae_of_all _ (h₂ w))⟩)

end Decision

section Bayes
variable {d : ℕ} {M : ℝ}
variable (π : Prior (LocalBall d M)) (ν : Measure (Vec d)) [IsProbabilityMeasure ν]

/-- Borel version of the posterior mean, in the local parameter ball. -/
def post (y : Vec d) : Vec d := boundedPosterior (joint π.law ν) Prod.fst observation M y

lemma post_measurable : Measurable (post π ν) := measurable_boundedPosterior _ _ _

lemma post_bound (hM : 0 ≤ M) (y : Vec d) : ‖post π ν y‖ ≤ M :=
  boundedPosterior_bound _ _ hM _

lemma post_ae : (fun p => post π ν (observation p)) =ᵐ[joint π.law ν]
    fun p => posteriorMean (joint π.law ν) Prod.fst observation (observation p) :=
  boundedPosterior_ae measurable_fst measurable_observation (joint_fst_ae (prior_norm_ae π))

lemma post_tower : (∫ p, post π ν (observation p) ∂joint π.law ν) =
    ∫ p, p.1 ∂joint π.law ν := by
  rw [integral_congr_ae (post_ae π ν), posterior_tower ((joint_prior_L2 π ν).integrable (by norm_num)) measurable_observation]

lemma post_L2 : MemLp (fun p => post π ν (observation p)) 2 (joint π.law ν) :=
  MemLp.ae_eq (post_ae π ν).symm (posterior_L2 (joint_prior_L2 π ν) measurable_observation)

/-- Bayesian quadratic risk in (3.8). -/
def quadraticBayes (H : Hess (Vec d)) : ℝ :=
  ∫ p, quad H (p.1 - post π ν (observation p)) ∂joint π.law ν

def quadraticConstant {d : ℕ} (M : ℝ) (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (H : Hess (Vec d)) : ℝ :=
  ⨆ π : Prior (LocalBall d M), quadraticBayes π ν H

lemma quadraticBayes_gap (H : Hess (Vec d)) : quadraticBayes π ν H =
    (∫ p, quad H p.1 ∂joint π.law ν) - (∫ p, quad H (post π ν (observation p)) ∂joint π.law ν) := by
  unfold quadraticBayes
  calc
    _ = ∫ p, quad H (p.1 - posteriorMean (joint π.law ν) Prod.fst observation (observation p)) ∂joint π.law ν := by
      apply integral_congr_ae
      filter_upwards [post_ae π ν] with p hp
      rw [hp]
    _ = (∫ p, quad H p.1 ∂joint π.law ν) -
        (∫ p, quad H (posteriorMean (joint π.law ν) Prod.fst observation (observation p)) ∂joint π.law ν) :=
      (posterior_quad_gap H (joint_prior_L2 π ν) measurable_observation).symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [post_ae π ν] with p hp
      rw [hp]

lemma quadraticBayes_nonneg (H : Hess (Vec d)) (hH : ∀ v, 0 ≤ quad H v) :
    0 ≤ quadraticBayes π ν H := integral_nonneg fun p => hH _

lemma quadraticBayes_upper (H : Hess (Vec d)) (hH : ∀ v, 0 ≤ quad H v) [IsGaussian ν] :
    quadraticBayes π ν H ≤ ∫ z, quad H z ∂ν := by
  have hh := posterior_minimal H hH (joint_prior_L2 π ν) measurable_observation
    (g := id) measurable_id (joint_observation_L2 π ν)
  unfold quadraticBayes
  calc
    _ = ∫ p, quad H (p.1 - posteriorMean (joint π.law ν) Prod.fst observation (observation p)) ∂joint π.law ν := by
      apply integral_congr_ae
      filter_upwards [post_ae π ν] with p hp
      simp only [hp]
    _ ≤ ∫ p, quad H (p.1 - observation p) ∂joint π.law ν := hh
    _ = ∫ z, quad H z ∂ν := by
      simp only [observation, sub_add_cancel_left]
      have hf (p : Vec d × Vec d) : quad H (-p.2) = quad H p.2 := by simp [quad, map_neg]
      simp_rw [hf]
      unfold joint
      rw [integral_fun_snd]
      simp

lemma quadraticBayes_bounded (H : Hess (Vec d)) (hM : 0 ≤ M) :
    |quadraticBayes π ν H| ≤ ‖H‖ * (2*M)^2 := by
  unfold quadraticBayes
  have hb : ∀ᵐ p ∂joint π.law ν, |quad H (p.1 - post π ν (observation p))| ≤ ‖H‖ * (2*M)^2 := by
    filter_upwards [joint_fst_ae (ν := ν) (prior_norm_ae π)] with p hp
    have hh := norm_sub_le p.1 (post π ν (observation p))
    have hnorm : ‖p.1 - post π ν (observation p)‖ ≤ 2*M := by linarith [post_bound π ν hM (observation p)]
    exact (quad_bound _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (norm_nonneg H))
  have hh := norm_integral_le_of_norm_le_const (f := fun p => quad H (p.1 - post π ν (observation p))) (by simpa [Real.norm_eq_abs] using hb)
  simpa [Real.norm_eq_abs] using hh

variable (P : Problem (Vec d)) (μ : Vec d) (a : ℝ)

/-- The support-function Jensen gap, and its affine-invariant remainder version. -/
def supportGap : ℝ := ∫ p,
  P.support (localMean μ a p.1) - P.support (localMean μ a (post π ν (observation p))) ∂joint π.law ν

def remainderGap : ℝ := ∫ p,
  P.remainder μ (a • p.1) - P.remainder μ (a • post π ν (observation p)) ∂joint π.law ν

lemma integrable_support_bounded {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {U : α → Vec d} (hU : Measurable U) {K : ℝ} (hb : ∀ᵐ p ∂ρ, ‖U p‖ ≤ K) :
    Integrable (fun p => P.support (U p)) ρ := by
  obtain ⟨R,hR,hbR⟩ := P.exists_bound
  apply integrable_bounded (K := R*K) (P.support_continuous.measurable.comp hU).aestronglyMeasurable
  filter_upwards [hb] with p hp
  exact (P.support_abs_bound hbR _).trans (mul_le_mul_of_nonneg_left hp hR)

lemma integrable_eval_bounded {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {U : α → Vec d} {w : α → Dual (Vec d)} (hU : Measurable U) (hw : Measurable w)
    (hW : ∀ p, w p ∈ P.feasible) {K : ℝ} (hb : ∀ᵐ p ∂ρ, ‖U p‖ ≤ K) :
    Integrable (fun p => w p (U p)) ρ := by
  obtain ⟨R,hR,hbR⟩ := P.exists_bound
  have hm : Measurable (fun p => w p (U p)) := by
    have hc : Continuous (fun q : Dual (Vec d) × Vec d => q.1 q.2) := continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp (hw.prodMk hU)
  apply integrable_bounded (K := R*K) hm.aestronglyMeasurable
  filter_upwards [hb] with p hp
  exact ((w p).le_opNorm _).trans (mul_le_mul (hbR _ (hW p)) hp (norm_nonneg _) hR)

lemma integrable_regret_bounded {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {U : α → Vec d} {w : α → Dual (Vec d)} (hU : Measurable U) (hw : Measurable w)
    (hW : ∀ p, w p ∈ P.feasible) {K : ℝ} (hb : ∀ᵐ p ∂ρ, ‖U p‖ ≤ K) :
    Integrable (fun p => P.regret (U p) (w p)) ρ :=
  (integrable_support_bounded P hU hb).sub (integrable_eval_bounded P hU hw hW hb)

lemma true_mean_measurable : Measurable (fun p : Vec d × Vec d => localMean μ a p.1) := by unfold localMean; fun_prop

lemma post_mean_measurable : Measurable (fun p : Vec d × Vec d => localMean μ a (post π ν (observation p))) := by
  unfold localMean
  exact measurable_const.add (measurable_const.smul ((post_measurable π ν).comp measurable_observation))

lemma true_mean_bound : ∀ᵐ p ∂joint π.law ν, ‖localMean μ a p.1‖ ≤ ‖μ‖ + |a| * M := by
  filter_upwards [joint_fst_ae (ν := ν) (prior_norm_ae π)] with p hp
  exact localMean_bound μ a hp

lemma post_mean_bound (hM : 0 ≤ M) : ∀ᵐ p ∂joint π.law ν,
    ‖localMean μ a (post π ν (observation p))‖ ≤ ‖μ‖ + |a| * M :=
  ae_of_all _ fun p => localMean_bound μ a (post_bound π ν hM _)

lemma shiftRisk_integrable_joint (w : Policy P (Vec d)) :
    Integrable (fun p : Vec d × Vec d => P.regret (localMean μ a p.1) (w.act (observation p))) (joint π.law ν) :=
  integrable_regret_bounded P (true_mean_measurable μ a) (w.measurable_act.comp measurable_observation)
    (fun p => w.feasible_act _) (true_mean_bound π ν μ a)

lemma integrated_shiftRisk_eq (w : Policy P (Vec d)) :
    (∫ t, shiftRisk P μ a ν w t ∂π.law) =
      ∫ p, P.regret (localMean μ a p.1) (w.act (observation p)) ∂joint π.law ν := by
  exact (integral_prod _ (shiftRisk_integrable_joint π ν P μ a w)).symm

/-- The conditional posterior linear objective equals the averaged true linear
objective, for every feasible measurable policy. -/
lemma bayes_linear (w : Policy P (Vec d)) (hM : 0 ≤ M) :
    (∫ p, w.act (observation p) (localMean μ a p.1) ∂joint π.law ν) =
      ∫ p, w.act (observation p) (localMean μ a (post π ν (observation p))) ∂joint π.law ν := by
  have hW := w.measurable_act.comp measurable_observation
  have hfeas := fun p : Vec d × Vec d => w.feasible_act (observation p)
  have h₁ := integrable_eval_bounded P measurable_fst hW hfeas (joint_fst_ae (ν := ν) (prior_norm_ae π))
  have h₂ := integrable_eval_bounded P ((post_measurable π ν).comp measurable_observation) hW hfeas
    (ae_of_all (joint π.law ν) fun p => post_bound π ν hM (observation p))
  have h₀ := integrable_eval_bounded P (measurable_const (a := μ)) hW hfeas (ae_of_all (joint π.law ν) fun _ => le_rfl)
  simp only [Function.comp_apply] at h₁ h₂ h₀
  have he := posterior_linear ((joint_prior_L2 π ν).integrable (by norm_num)) measurable_observation w.measurable_act h₁
  have he' : (∫ p, w.act (observation p) p.1 ∂joint π.law ν) =
      ∫ p, w.act (observation p) (post π ν (observation p)) ∂joint π.law ν := by
    rw [he]
    apply integral_congr_ae
    filter_upwards [post_ae π ν] with p hp
    rw [hp]
  simp_rw [localMean, map_add, map_smul, smul_eq_mul]
  rw [integral_add h₀ (h₁.const_mul a), integral_add h₀ (h₂.const_mul a), integral_const_mul, integral_const_mul, he']

lemma supportGap_le_policy (hM : 0 ≤ M) (w : Policy P (Vec d)) :
    supportGap π ν P μ a ≤ ∫ t, shiftRisk P μ a ν w t ∂π.law := by
  rw [integrated_shiftRisk_eq]
  have hT := integrable_support_bounded P (true_mean_measurable μ a) (true_mean_bound π ν μ a)
  have hB := integrable_support_bounded P (post_mean_measurable π ν μ a) (post_mean_bound π ν μ a hM)
  have hw : Integrable (fun p => w.act (observation p) (localMean μ a p.1)) (joint π.law ν) :=
    integrable_eval_bounded P (true_mean_measurable μ a) (w.measurable_act.comp measurable_observation)
      (fun p => w.feasible_act _) (true_mean_bound π ν μ a)
  have hw' := integrable_eval_bounded P (post_mean_measurable π ν μ a) (w.measurable_act.comp measurable_observation)
    (fun p => w.feasible_act _) (post_mean_bound π ν μ a hM)
  simp only [Function.comp_apply] at hw hw'
  unfold supportGap Problem.regret
  rw [integral_sub hT hB, integral_sub hT hw, bayes_linear π ν P μ a w hM]
  exact sub_le_sub_left (integral_mono_ae hw' hB (ae_of_all _ fun p => P.select_max _ _ (w.feasible_act _))) _

/-- The decision rule (3.7), applied to the sufficient statistic Y. -/
def bayesPolicy : Policy P (Vec d) where
  act y := P.select (localMean μ a (post π ν y))
  measurable_act := P.select_measurable.comp (measurable_const.add (measurable_const.smul (post_measurable π ν)))
  feasible_act y := P.select_mem _

lemma bayesPolicy_attains (hM : 0 ≤ M) :
    (∫ t, shiftRisk P μ a ν (bayesPolicy π ν P μ a) t ∂π.law) = supportGap π ν P μ a := by
  rw [integrated_shiftRisk_eq]
  let w := bayesPolicy π ν P μ a
  have hT := integrable_support_bounded P (true_mean_measurable μ a) (true_mean_bound π ν μ a)
  have hB := integrable_support_bounded P (post_mean_measurable π ν μ a) (post_mean_bound π ν μ a hM)
  have hw := integrable_eval_bounded P (true_mean_measurable μ a) (w.measurable_act.comp measurable_observation)
    (fun p => w.feasible_act _) (true_mean_bound π ν μ a)
  simp only [Function.comp_apply] at hw
  change (∫ p, P.regret (localMean μ a p.1) (w.act (observation p)) ∂joint π.law ν) = _
  unfold supportGap Problem.regret
  rw [integral_sub hT hw, bayes_linear π ν P μ a w hM, integral_sub hT hB]
  rfl

lemma supportGap_eq_remainderGap (hM : 0 ≤ M) : supportGap π ν P μ a = remainderGap π ν P μ a := by
  have hT := integrable_support_bounded P (true_mean_measurable μ a) (true_mean_bound π ν μ a)
  have hB := integrable_support_bounded P (post_mean_measurable π ν μ a) (post_mean_bound π ν μ a hM)
  have h₁ : Integrable (fun p : Vec d × Vec d => P.select μ (a • p.1)) (joint π.law ν) :=
    (P.select μ).integrable_comp (((joint_prior_L2 π ν).const_smul a).integrable (by norm_num))
  have h₂ : Integrable (fun p : Vec d × Vec d => P.select μ (a • post π ν (observation p))) (joint π.law ν) :=
    (P.select μ).integrable_comp (((post_L2 π ν).const_smul a).integrable (by norm_num))
  have he : (∫ p, P.select μ (a • p.1) ∂joint π.law ν) =
      ∫ p, P.select μ (a • post π ν (observation p)) ∂joint π.law ν := by
    simp_rw [map_smul, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, (P.select μ).integral_comp_comm ((joint_prior_L2 π ν).integrable (by norm_num)),
      (P.select μ).integral_comp_comm ((post_L2 π ν).integrable (by norm_num)), post_tower π ν]
  have hp (p : Vec d × Vec d) :
      P.remainder μ (a • p.1) - P.remainder μ (a • post π ν (observation p)) =
      (P.support (localMean μ a p.1) - P.support (localMean μ a (post π ν (observation p)))) -
      (P.select μ (a • p.1) - P.select μ (a • post π ν (observation p))) := by
    simp [Problem.remainder, localMean]; ring
  unfold supportGap remainderGap
  simp_rw [hp]
  have hg₁ : Integrable (fun p : Vec d × Vec d => P.support (localMean μ a p.1) - P.support (localMean μ a (post π ν (observation p)))) (joint π.law ν) := hT.sub hB
  have hg₂ : Integrable (fun p : Vec d × Vec d => P.select μ (a • p.1) - P.select μ (a • post π ν (observation p))) (joint π.law ν) := h₁.sub h₂
  rw [integral_sub hg₁ hg₂, integral_sub h₁ h₂, he, sub_self, sub_zero]

/-- Lemma 3.1, exact Bayes–minimax identity (3.6). -/
lemma local_Bayes_minimax (P : Problem (Vec d)) (μ : Vec d) (a M : ℝ) (hM : 0 ≤ M)
    {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) :
    shiftMinimax P μ a M cov.law = ⨆ π : Prior (LocalBall d M), remainderGap π cov.law P μ a := by
  rw [compact_minimax P μ a M hM cov hlo]
  apply iSup_congr
  intro π
  rw [← supportGap_eq_remainderGap π cov.law P μ a hM]
  apply le_antisymm
  · have hb : BddBelow (range (fun w : Policy P (Vec d) => ∫ t, shiftRisk P μ a cov.law w t ∂π.law)) :=
      ⟨supportGap π cov.law P μ a, by rintro _ ⟨w,rfl⟩; exact supportGap_le_policy π cov.law P μ a hM w⟩
    exact (ciInf_le hb (bayesPolicy π cov.law P μ a)).trans_eq (bayesPolicy_attains π cov.law P μ a hM)
  · exact le_ciInf (supportGap_le_policy π cov.law P μ a hM)

end Bayes

section FixedRadius

def sampleScale (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹

lemma sampleScale_nonneg (n : ℕ) : 0 ≤ sampleScale n := by unfold sampleScale; positivity

lemma sampleScale_pos {n : ℕ} (hn : 0 < n) : 0 < sampleScale n := by
  unfold sampleScale
  positivity

lemma sampleScale_sq {n : ℕ} (hn : 0 < n) : (n : ℝ) * sampleScale n ^ 2 = 1 := by
  rw [sampleScale, inv_pow, Real.sq_sqrt (by positivity)]
  exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')

lemma sampleScale_tendsto : Tendsto sampleScale atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma local_remainder_uniform {d : ℕ} (P : Problem (Vec d)) {μ : Vec d} (hs : P.SmoothAt μ)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ t : Vec d, ‖t‖ ≤ M →
      |(n : ℝ) * P.remainder μ (sampleScale n • t) - quad (P.hessian μ) t / 2| ≤ η * M^2 := by
  obtain ⟨r,hr,hh⟩ := P.local_regret_taylor hs hη
  have he : Tendsto (fun n => sampleScale n * M) atTop (𝓝 0) := by
    simpa using sampleScale_tendsto.mul_const M
  filter_upwards [he.eventually (gt_mem_nhds hr), eventually_gt_atTop 0] with n hn hn0
  refine ⟨hn0, ?_⟩
  intro t ht
  have hsc := sampleScale_nonneg n
  have hloc : μ + sampleScale n • t ∈ Metric.ball μ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc]
    exact (mul_le_mul_of_nonneg_left ht hsc).trans_lt hn
  have h := hh _ hloc μ (Metric.mem_ball_self hr)
  rw [← P.remainder_eq_regret, add_sub_cancel_left, quad_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc] at h
  have hnR : 0 ≤ (n : ℝ) := by positivity
  have heq := sampleScale_sq hn0
  have hmul := mul_le_mul_of_nonneg_left h hnR
  have hleft : (n : ℝ) * |P.remainder μ (sampleScale n • t) - sampleScale n^2 * quad (P.hessian μ) t / 2| =
      |(n : ℝ) * P.remainder μ (sampleScale n • t) - quad (P.hessian μ) t / 2| := by
    calc
      _ = |(n : ℝ) * (P.remainder μ (sampleScale n • t) - sampleScale n^2 * quad (P.hessian μ) t / 2)| := by rw [abs_mul, abs_of_nonneg hnR]
      _ = _ := by congr 1; rw [mul_sub, mul_div_assoc, ← mul_assoc, heq, one_mul]
  rw [hleft] at hmul
  have hright : (n : ℝ) * (η * (sampleScale n * ‖t‖)^2) = η * ‖t‖^2 := by
    calc
      _ = ((n : ℝ) * sampleScale n^2) * (η * ‖t‖^2) := by ring
      _ = _ := by rw [heq, one_mul]
  rw [hright] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hη.le)

lemma iSup_scaled_error {ι : Type*} [Nonempty ι] (f g : ι → ℝ) {c K : ℝ}
    (hc : 0 < c) (hg : BddAbove (range g)) (herr : ∀ i, |c * f i - g i/2| ≤ K) :
    |c * (⨆ i, f i) - (⨆ i, g i)/2| ≤ K := by
  have hf : BddAbove (range f) := by
    refine ⟨((⨆ i, g i)/2+K)/c, ?_⟩
    rintro _ ⟨i,rfl⟩
    apply (le_div_iff₀ hc).2
    have hi := (abs_le.mp (herr i)).2
    have hj := le_ciSup hg i
    linarith
  apply abs_le.mpr
  constructor
  · have h : (⨆ i, g i) ≤ 2 * (c * (⨆ i, f i) + K) := by
      apply ciSup_le
      intro i
      have hi := (abs_le.mp (herr i)).1
      have hj := mul_le_mul_of_nonneg_left (le_ciSup hf i) hc.le
      linarith
    linarith
  · have h : (⨆ i, f i) ≤ ((⨆ i, g i)/2+K)/c := by
      apply ciSup_le
      intro i
      apply (le_div_iff₀ hc).2
      have hi := (abs_le.mp (herr i)).2
      have hj := le_ciSup hg i
      linarith
    have hh := (le_div_iff₀ hc).1 h
    linarith

lemma prior_uniform_Taylor {d : ℕ} {M : ℝ} (P : Problem (Vec d)) {μ : Vec d} (hs : P.SmoothAt μ)
    (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (π : Prior (LocalBall d M)),
      |(n : ℝ) * remainderGap π ν P μ (sampleScale n) - quadraticBayes π ν (P.hessian μ)/2| ≤ 2*η*M^2 := by
  filter_upwards [local_remainder_uniform P hs hM hη] with n hn
  refine ⟨hn.1, ?_⟩
  intro ν hν π
  let a := sampleScale n
  let H := P.hessian μ
  let F : Vec d × Vec d → ℝ := fun p => P.remainder μ (a • p.1) - P.remainder μ (a • post π ν (observation p))
  let G : Vec d × Vec d → ℝ := fun p => quad H p.1 - quad H (post π ν (observation p))
  have hF : Integrable F (joint π.law ν) := by
    unfold F
    simp_rw [P.remainder_eq_regret]
    exact (integrable_regret_bounded P (true_mean_measurable μ a) measurable_const
      (fun _ => P.select_mem μ) (true_mean_bound π ν μ a)).sub
      (integrable_regret_bounded P (post_mean_measurable π ν μ a) measurable_const
        (fun _ => P.select_mem μ) (post_mean_bound π ν μ a hM))
  have hG : Integrable G (joint π.law ν) := (integrable_quad H (joint_prior_L2 π ν)).sub (integrable_quad H (post_L2 π ν))
  have hg : quadraticBayes π ν H = ∫ p, G p ∂joint π.law ν := by
    rw [quadraticBayes_gap, ← integral_sub (integrable_quad H (joint_prior_L2 π ν)) (integrable_quad H (post_L2 π ν))]
  change |(n : ℝ) * (∫ p, F p ∂joint π.law ν) - quadraticBayes π ν H / 2| ≤ _
  rw [hg, ← integral_const_mul, ← integral_div]
  have hbound : ∀ᵐ p ∂joint π.law ν, |(n : ℝ) * F p - G p / 2| ≤ 2*η*M^2 := by
    filter_upwards [joint_fst_ae (ν := ν) (prior_norm_ae π)] with p hp
    have h₁ := hn.2 p.1 hp
    have h₂ := hn.2 (post π ν (observation p)) (post_bound π ν hM _)
    have he : (n : ℝ) * F p - G p / 2 =
        ((n : ℝ) * P.remainder μ (a • p.1) - quad H p.1 / 2) -
        ((n : ℝ) * P.remainder μ (a • post π ν (observation p)) - quad H (post π ν (observation p)) / 2) := by simp [F,G]; ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith)
  have hh := abs_integral_sub_le (hF.const_mul (n : ℝ)) (hG.div_const 2) (integrable_const (2*η*M^2)) hbound
  simpa using hh

/-- Equation (3.8): fixed-radius exact asymptotic minimax constant. -/
lemma fixed_radius_limit {d : ℕ} (P : Problem (Vec d)) {μ : Vec d} (hs : P.SmoothAt μ)
    {M : ℝ} (hM : 0 < M) {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) :
    Tendsto (fun n : ℕ => (n : ℝ) * shiftMinimax P μ (sampleScale n) M cov.law) atTop
      (𝓝 (quadraticConstant M cov.law (P.hessian μ)/2)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η := ε / (4 * (M^2+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prior_uniform_Taylor P hs hM.le hη)
  refine ⟨N, ?_⟩
  intro n hn
  have ht := hN n hn
  letI : Nonempty (Prior (LocalBall d M)) := prior_nonempty (t := (0 : Vec d)) (by simpa [LocalBall] using hM.le)
  have hb : BddAbove (range (fun π : Prior (LocalBall d M) => quadraticBayes π cov.law (P.hessian μ))) := by
    refine ⟨‖P.hessian μ‖ * (2*M)^2, ?_⟩
    rintro _ ⟨π,rfl⟩
    exact (le_abs_self _).trans (quadraticBayes_bounded π cov.law _ hM.le)
  have he := iSup_scaled_error (fun π : Prior (LocalBall d M) => remainderGap π cov.law P μ (sampleScale n))
    (fun π => quadraticBayes π cov.law (P.hessian μ)) (show 0 < (n : ℝ) by exact_mod_cast ht.1) hb (ht.2 cov.law)
  rw [Real.dist_eq, local_Bayes_minimax P μ (sampleScale n) M hM.le cov hlo]
  refine he.trans_lt ?_
  dsimp [η]
  field_simp
  nlinarith [mul_pos hε (sq_pos_of_pos hM)]

end FixedRadius

section ExpandingRadius
variable {d : ℕ}

def scaledGaussian (ν : Measure (Vec d)) (τ : ℝ) : Measure (Vec d) := ν.map (fun z => τ • z)

instance (ν : Measure (Vec d)) [IsGaussian ν] (τ : ℝ) : IsGaussian (scaledGaussian ν τ) := by
  change IsGaussian (ν.map (τ • ContinuousLinearMap.id ℝ (Vec d)))
  infer_instance

def gaussianShrinkage (τ : ℝ) : ℝ := τ^2 / (1+τ^2)

lemma gaussianShrinkage_nonneg (τ : ℝ) : 0 ≤ gaussianShrinkage τ := by unfold gaussianShrinkage; positivity

/-- The centered residual T−cY and the observation Y are independent by Gaussian
rotation invariance. Their marginals are the corresponding scaled Gaussians. -/
lemma gaussian_Y_residual_law {d : ℕ} {lo Λ : ℝ} (cov : GaussianNoise d lo Λ)
    (τ : ℝ) (hτ : 0 < τ) :
    (joint (scaledGaussian cov.law τ) cov.law).map
      (fun p => (observation p, p.1 - gaussianShrinkage τ • observation p)) =
      (scaledGaussian cov.law (Real.sqrt (1+τ^2))).prod
        (scaledGaussian cov.law (Real.sqrt (gaussianShrinkage τ))) := by
  let ν := cov.law
  let ρ := ν.prod ν
  let s := Real.sqrt (1+τ^2)
  let b := τ/s
  let c := gaussianShrinkage τ
  let rot : Vec d × Vec d →L[ℝ] Vec d × Vec d := ContinuousLinearMap.rotation (-Real.arctan τ)
  let S : Vec d × Vec d → Vec d × Vec d := Prod.map (fun z => τ • z) id
  let F : Vec d × Vec d → Vec d × Vec d := fun p => (observation p,p.1-c • observation p)
  let Q : Vec d × Vec d → Vec d × Vec d := fun p => (s • p.2,b • p.1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = 1+τ^2 := Real.sq_sqrt (by positivity)
  have hb : 0 < b := div_pos hτ hs
  have hc : b^2 = c := by dsimp [b,c,gaussianShrinkage]; rw [div_pow, hs2]
  have hcroot : Real.sqrt c = b := by rw [← hc, Real.sqrt_sq hb.le]
  have hS : Measurable S := by unfold S; fun_prop
  have hF : Measurable F := measurable_observation.prodMk (measurable_fst.sub (measurable_const.smul measurable_observation))
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hrot : ρ.map rot = ρ := by
    exact IsGaussian.map_rotation_eq_self (μ := ν) (by simpa only [id_eq] using cov.centered) _
  have hscaled : joint (scaledGaussian ν τ) ν = ρ.map S := by
    unfold joint scaledGaussian ρ S
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  have h₁ : s*(τ/s) = τ := by field_simp
  have h₂ : s*(1/s) = 1 := by field_simp
  have h₃ : b*(1/s) = τ-c*τ := by
    dsimp [b,c,gaussianShrinkage]
    field_simp
    nlinarith
  have h₄ : b*(τ/s) = c := by rw [← hc]; dsimp [b]; ring
  have he : F ∘ S = Q ∘ rot := by
    funext p
    change F (S p) = Q (rot p)
    rw [show F (S p) = (τ • p.1+p.2,τ • p.1-c • (τ • p.1+p.2)) from rfl]
    have hQp : Q (rot p) = (s • ((τ/s) • p.1+(1/s) • p.2),b • ((1/s) • p.1+(-(τ/s)) • p.2)) := by
      simp only [Q,rot,ContinuousLinearMap.rotation_apply,Real.sin_neg,Real.cos_neg,neg_neg,Real.sin_arctan,Real.cos_arctan,s]
    rw [hQp]
    apply Prod.ext
    · change τ • p.1+p.2 = s • ((τ/s) • p.1+(1/s) • p.2)
      simp only [smul_add,smul_smul,h₁,h₂,one_smul]
    · change τ • p.1-c • (τ • p.1+p.2) = b • ((1/s) • p.1+(-(τ/s)) • p.2)
      have h₄neg : b * -(τ/s) = -c := by rw [mul_neg,h₄]
      simp only [smul_add,smul_smul,h₃,h₄neg]
      simp only [sub_smul,neg_smul]
      abel
  change (joint (scaledGaussian ν τ) ν).map F = _
  rw [hscaled, Measure.map_map hF hS, he, ← Measure.map_map hQ rot.continuous.measurable, hrot]
  have hQe : Q = (Prod.map (fun z : Vec d => s • z) (fun z => b • z)) ∘ Prod.swap := rfl
  rw [hQe, ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [← hcroot]
  rfl

lemma gaussian_conjugate_posterior {d : ℕ} {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (_hlo : 0 < lo)
    (τ : ℝ) (hτ : 0 < τ) :
    ∀ᵐ p ∂joint (scaledGaussian cov.law τ) cov.law,
      condDistrib Prod.fst observation (joint (scaledGaussian cov.law τ) cov.law) (observation p) =
        (scaledGaussian cov.law (Real.sqrt (gaussianShrinkage τ))).map (fun z => gaussianShrinkage τ • observation p + z) := by
  let ρ := joint (scaledGaussian cov.law τ) cov.law
  let c := gaussianShrinkage τ
  let νY := scaledGaussian cov.law (Real.sqrt (1+τ^2))
  let νR := scaledGaussian cov.law (Real.sqrt c)
  let F : Vec d × Vec d → Vec d × Vec d := fun p => (observation p,p.1-c • observation p)
  let U : Vec d × Vec d → Vec d × Vec d := fun p => (p.1,c • p.1+p.2)
  let J : Vec d × Vec d → Vec d := fun p => c • p.1+p.2
  have hF : Measurable F := measurable_observation.prodMk (measurable_fst.sub (measurable_const.smul measurable_observation))
  have hU : Measurable U := by unfold U; fun_prop
  have hJ : Measurable J := by unfold J; fun_prop
  have hFR : ρ.map F = νY.prod νR := gaussian_Y_residual_law cov τ hτ
  have hY : ρ.map observation = νY := by
    have hh := congrArg (Measure.map Prod.fst) hFR
    rw [Measure.map_map measurable_fst hF, Measure.map_fst_prod] at hh
    simpa [F] using hh
  let κ : Kernel (Vec d) (Vec d) := (Kernel.id ×ₖ Kernel.const (Vec d) νR).map J
  letI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hJ
  have hκ (y : Vec d) : κ y = νR.map (fun z => c • y+z) := by
    unfold κ
    rw [Kernel.map_apply _ hJ, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod, Measure.map_map hJ measurable_prodMk_left]
    rfl
  have hcomp : νY ⊗ₘ κ = (νY.prod νR).map U := by
    ext S hS
    rw [Measure.compProd_apply hS, Measure.map_apply hU hS, Measure.prod_apply (hU hS)]
    apply lintegral_congr
    intro y
    rw [hκ, Measure.map_apply (by fun_prop) (measurable_prodMk_left hS)]
    rfl
  have hmap : ρ.map (fun p => (observation p,p.1)) = (νY.prod νR).map U := by
    rw [← hFR, Measure.map_map hU hF]
    congr 1
    funext p
    simp [F,U]
  have hcond : condDistrib Prod.fst observation ρ =ᵐ[ρ.map observation] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_observation measurable_fst (by rw [hY,hcomp]; exact hmap)
  filter_upwards [ae_of_ae_map (p := fun y => condDistrib Prod.fst observation ρ y = κ y) measurable_observation.aemeasurable hcond] with p hp
  rw [show condDistrib Prod.fst observation ρ (observation p) = κ (observation p) from hp, hκ]

lemma scaledGaussian_mean {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (τ : ℝ) :
    (∫ z, z ∂scaledGaussian cov.law τ) = 0 := by
  unfold scaledGaussian
  rw [integral_map (by fun_prop) (by fun_prop), integral_smul, cov.centered, smul_zero]

lemma scaledGaussian_quad {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (τ : ℝ) (H : Hess (Vec d)) :
    (∫ z, quad H z ∂scaledGaussian cov.law τ) = τ^2 * covarianceTrace cov H := by
  unfold scaledGaussian
  rw [integral_map (by fun_prop) (continuous_quad H).aestronglyMeasurable]
  simp_rw [quad_smul]
  rw [integral_const_mul, covarianceTrace_eq_integral]

/-- Unrestricted-prior posterior risk. -/
def unrestrictedBayes (π ν : Measure (Vec d)) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (H : Hess (Vec d)) : ℝ :=
  ∫ p, quad H (p.1 - posteriorMean (joint π ν) Prod.fst observation (observation p)) ∂joint π ν

lemma conjugate_risk {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo)
    {τ : ℝ} (hτ : 0 < τ) (H : Hess (Vec d)) :
    unrestrictedBayes (scaledGaussian cov.law τ) cov.law H = gaussianShrinkage τ * covarianceTrace cov H := by
  let π := scaledGaussian cov.law τ
  let ρ := joint π cov.law
  let c := gaussianShrinkage τ
  let νc := scaledGaussian cov.law (Real.sqrt c)
  have hc : 0 ≤ c := gaussianShrinkage_nonneg τ
  have hcond := gaussian_conjugate_posterior cov hlo τ hτ
  have hmean : ∀ᵐ p ∂ρ, posteriorMean ρ Prod.fst observation (observation p) = c • observation p := by
    filter_upwards [hcond] with p hp
    unfold posteriorMean
    rw [show condDistrib Prod.fst observation ρ (observation p) = νc.map (fun z => c • observation p + z) from hp,
      integral_map (by fun_prop) (by fun_prop), integral_add (integrable_const _) IsGaussian.integrable_fun_id,
      integral_const, probReal_univ, one_smul, scaledGaussian_mean cov (Real.sqrt c), add_zero]
  have hT : MemLp Prod.fst 2 ρ := (IsGaussian.memLp_two_id (μ := π)).comp_measurePreserving measurePreserving_fst
  have hZ : MemLp Prod.snd 2 ρ := joint_noise_L2 π cov.law
  have hY : MemLp observation 2 ρ := hT.add hZ
  let F : Vec d × Vec d → ℝ := fun p => quad H (p.2 - c • p.1)
  have hFm : Measurable F := (continuous_quad H).measurable.comp (by fun_prop)
  have hFi : Integrable F (ρ.map fun p => (observation p,p.1)) :=
    (integrable_map_measure hFm.aestronglyMeasurable (measurable_observation.prodMk measurable_fst).aemeasurable).2
      (integrable_quad H (hT.sub (hY.const_smul c)))
  have hdis := condExp_prod_ae_eq_integral_condDistrib' measurable_observation measurable_fst.aemeasurable hFi
  unfold unrestrictedBayes
  change (∫ p, quad H (p.1 - posteriorMean ρ Prod.fst observation (observation p)) ∂ρ) = _
  calc
    _ = ∫ p, F (observation p,p.1) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hmean] with p hp
      simp [F,hp]
    _ = ∫ p, ∫ t, F (observation p,t) ∂condDistrib Prod.fst observation ρ (observation p) ∂ρ := by
      rw [← integral_congr_ae hdis, integral_condExp measurable_observation.comap_le]
    _ = ∫ _ : Vec d × Vec d, c * covarianceTrace cov H ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hcond] with p hp
      have hm : Measurable (fun t : Vec d => F (observation p,t)) :=
        hFm.comp (measurable_const.prodMk measurable_id)
      rw [show condDistrib Prod.fst observation ρ (observation p) = νc.map (fun z => c • observation p + z) from hp,
        integral_map (by fun_prop) hm.aestronglyMeasurable]
      simp only [F, add_sub_cancel_left]
      rw [scaledGaussian_quad cov (Real.sqrt c) H, Real.sq_sqrt hc]
    _ = _ := by simp [c]

lemma eventually_ball_mass {d : ℕ} (ν : Measure (Vec d)) [IsProbabilityMeasure ν] :
    ∀ᶠ M : ℝ in atTop, ν (LocalBall d M) ≠ 0 := by
  have hn : ∃ n : ℕ, ν (LocalBall d (n : ℝ)) ≠ 0 := by
    by_contra! hn
    have h := measure_iUnion_null hn
    rw [show (⋃ n : ℕ, LocalBall d (n : ℝ)) = univ from Metric.iUnion_closedBall_nat _, measure_univ] at h
    exact one_ne_zero h
  obtain ⟨n,hn⟩ := hn
  refine eventually_atTop.mpr ⟨(n:ℝ), ?_⟩
  intro M hM hzero
  exact hn (nonpos_iff_eq_zero.mp ((measure_mono (Metric.closedBall_subset_closedBall hM)).trans_eq hzero))

/-- The Gaussian prior conditioned to lie in the local ball. -/
def truncatePrior (η : Measure (Vec d)) [IsProbabilityMeasure η] (M : ℝ)
    (hp : η (LocalBall d M) ≠ 0) : Prior (LocalBall d M) where
  law := (η (LocalBall d M))⁻¹ • η.restrict (LocalBall d M)
  probability := ⟨by rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    smul_eq_mul, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]⟩
  supported := Measure.ae_smul_measure (ae_restrict_mem Metric.isClosed_closedBall.measurableSet) _

lemma trunc_joint_measure (η ν : Measure (Vec d)) [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    (M : ℝ) (hp : η (LocalBall d M) ≠ 0) :
    (η (LocalBall d M)) • joint (truncatePrior η M hp).law ν =
      (joint η ν).restrict (LocalBall d M ×ˢ univ) := by
  unfold joint truncatePrior
  rw [← Measure.prod_smul_left, smul_smul, ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_smul,
    ← Measure.prod_restrict, Measure.restrict_univ]

lemma quadraticConstant_upper {M : ℝ} (hM : 0 ≤ M) (ν : Measure (Vec d)) [IsGaussian ν]
    (H : Hess (Vec d)) (hH : ∀ v, 0 ≤ quad H v) :
    quadraticConstant M ν H ≤ ∫ z, quad H z ∂ν := by
  letI : Nonempty (Prior (LocalBall d M)) := prior_nonempty (t := (0 : Vec d)) (by simpa [LocalBall] using hM)
  exact ciSup_le fun π => quadraticBayes_upper π ν H hH

lemma truncation_lower_bound (η ν : Measure (Vec d)) [IsGaussian η] [IsGaussian ν]
    (H : Hess (Vec d)) (hH : ∀ v, 0 ≤ quad H v) {M : ℝ} (hM : 0 < M)
    (hp : η (LocalBall d M) ≠ 0) :
    unrestrictedBayes η ν H ≤ quadraticConstant M ν H +
      4 * ‖H‖ * (∫ t, ‖t‖^4 ∂η) / M^2 := by
  let π := truncatePrior η M hp
  let ρ := joint η ν
  let S := LocalBall d M ×ˢ (univ : Set (Vec d))
  let g := post π ν
  let F : Vec d × Vec d → ℝ := fun p => quad H (p.1 - g (observation p))
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ
  have hT : MemLp Prod.fst 2 ρ := (IsGaussian.memLp_two_id (μ := η)).comp_measurePreserving measurePreserving_fst
  have hg : Measurable g := post_measurable π ν
  have hg2 : MemLp (fun p => g (observation p)) 2 ρ :=
    MemLp.of_bound (hg.comp measurable_observation).aestronglyMeasurable M (ae_of_all _ fun p => post_bound π ν hM.le _)
  have hF : Integrable F ρ := integrable_quad H (hT.sub hg2)
  have hmin := posterior_minimal H hH hT measurable_observation hg hg2
  change unrestrictedBayes η ν H ≤ ∫ p, F p ∂ρ at hmin
  have hinside : (∫ p in S, F p ∂ρ) = (η.real (LocalBall d M)) * quadraticBayes π ν H := by
    rw [← trunc_joint_measure η ν M hp, integral_smul_measure, smul_eq_mul]
    rfl
  have hp1 : η.real (LocalBall d M) ≤ 1 := measureReal_le_one
  have hB : BddAbove (range (fun π : Prior (LocalBall d M) => quadraticBayes π ν H)) := by
    refine ⟨∫ z, quad H z ∂ν, ?_⟩
    rintro _ ⟨π',rfl⟩
    exact quadraticBayes_upper π' ν H hH
  have hins : (∫ p in S, F p ∂ρ) ≤ quadraticConstant M ν H := by
    rw [hinside]
    exact (mul_le_of_le_one_left (quadraticBayes_nonneg π ν H hH) hp1).trans (le_ciSup hB π)
  let G : Vec d × Vec d → ℝ := fun p => (4 * ‖H‖ / M^2) * ‖p.1‖^4
  have h4 : Integrable (fun t => ‖t‖^4) η := (IsGaussian.memLp_id η 4 (by norm_num)).integrable_norm_pow (p := 4) (by norm_num)
  have hG : Integrable G ρ := by
    have hh := h4.const_mul (4 * ‖H‖ / M^2)
    exact (measurePreserving_fst.integrable_comp hh.aestronglyMeasurable).2 hh
  have hFG : F ≤ᵐ[ρ.restrict Sᶜ] G := by
    filter_upwards [ae_restrict_mem hS.compl] with p hp'
    have hp'' : M < ‖p.1‖ := by simpa [S, LocalBall, Metric.mem_closedBall, dist_zero_right] using hp'
    have hnorm : ‖p.1-g (observation p)‖ ≤ 2 * ‖p.1‖ := by
      linarith [norm_sub_le p.1 (g (observation p)), post_bound π ν hM.le (observation p)]
    calc
      F p ≤ |F p| := le_abs_self _
      _ ≤ ‖H‖ * ‖p.1-g (observation p)‖^2 := quad_bound _ _
      _ ≤ ‖H‖ * (2*‖p.1‖)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (norm_nonneg H)
      _ ≤ G p := by
        unfold G
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (sq_pos_of_pos hM)).2
        have hh := pow_le_pow_left₀ hM.le hp''.le 2
        have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * ‖H‖ * ‖p.1‖^2 by positivity)
        nlinarith
  have hout : (∫ p in Sᶜ, F p ∂ρ) ≤ 4 * ‖H‖ * (∫ t, ‖t‖^4 ∂η) / M^2 := by
    calc
      _ ≤ ∫ p in Sᶜ, G p ∂ρ := integral_mono_ae hF.restrict hG.restrict hFG
      _ ≤ ∫ p, G p ∂ρ := setIntegral_le_integral hG (ae_of_all _ fun p => by dsimp [G]; positivity)
      _ = _ := by
        unfold G ρ joint
        rw [integral_const_mul, integral_fun_fst (fun t : Vec d => ‖t‖^4), probReal_univ, one_smul]
        ring
  rw [← integral_add_compl hS hF] at hmin
  linarith

/-- Equation (3.9), the expanding-radius Gaussian quadratic benchmark. -/
lemma expanding_radius_limit {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo)
    (H : Hess (Vec d)) (hH : ∀ v, 0 ≤ quad H v) :
    Tendsto (fun M : ℝ => quadraticConstant M cov.law H) atTop (𝓝 (covarianceTrace cov H)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C := covarianceTrace cov H
  have hC : 0 ≤ C := by rw [show C = covarianceTrace cov H from rfl, covarianceTrace_eq_integral]; exact integral_nonneg hH
  let τ := 1 + (2*C/ε)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hclose : C - gaussianShrinkage τ * C < ε/2 := by
    have he : C - gaussianShrinkage τ * C = C / (1+τ^2) := by unfold gaussianShrinkage; field_simp; ring
    rw [he]
    apply (div_lt_iff₀ (by positivity : 0 < 1+τ^2)).2
    have hτ1 : 1 ≤ τ := by dsimp [τ]; linarith [div_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hC) hε.le]
    have hτ2 : 2*C = ε * (τ-1) := by dsimp [τ]; field_simp; ring
    nlinarith [mul_pos hε (show 0 < 1+τ^2-(τ-1) by nlinarith)]
  let η := scaledGaussian cov.law τ
  let K := 4 * ‖H‖ * (∫ t, ‖t‖^4 ∂η)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (integral_nonneg fun t => by positivity)
  have ht : Tendsto (fun M : ℝ => K / M^2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun M : ℝ => M^2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa [div_eq_mul_inv] using hpow.inv_tendsto_atTop.const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ball_mass η).and ((ht.eventually (gt_mem_nhds (half_pos hε))).and (eventually_gt_atTop (1:ℝ))))
  refine ⟨N, ?_⟩
  intro M hM
  obtain ⟨hp,hKsmall,hM1⟩ := hN M hM
  have hMp : 0 < M := lt_trans zero_lt_one hM1
  have hlower := truncation_lower_bound η cov.law H hH hMp hp
  rw [show unrestrictedBayes η cov.law H = gaussianShrinkage τ * C from conjugate_risk cov hlo hτ H] at hlower
  have hupper := quadraticConstant_upper hMp.le cov.law H hH
  rw [← covarianceTrace_eq_integral] at hupper
  change dist (quadraticConstant M cov.law H) C < ε
  rw [Real.dist_eq, abs_lt]
  change gaussianShrinkage τ * C ≤ quadraticConstant M cov.law H + K / M^2 at hlower
  constructor <;> linarith

end ExpandingRadius

section SAA
variable {d : ℕ}

def saaRisk (P : Problem (Vec d)) (μ : Vec d) (a : ℝ) (ν : Measure (Vec d)) (t : Vec d) : ℝ :=
  ∫ z, P.regret (localMean μ a t) (P.select (localMean μ a (t+z))) ∂ν

lemma scaled_regret_taylor (P : Problem (Vec d)) {μ : Vec d} {r η : ℝ}
    (htaylor : ∀ x ∈ Metric.ball μ r, ∀ y ∈ Metric.ball μ r,
      |P.regret x (P.select y) - quad (P.hessian μ) (x-y)/2| ≤ η * ‖x-y‖^2)
    {n : ℕ} (hn : 0 < n) {t z : Vec d}
    (hx : localMean μ (sampleScale n) t ∈ Metric.ball μ r)
    (hy : localMean μ (sampleScale n) (t+z) ∈ Metric.ball μ r) :
    |(n : ℝ) * P.regret (localMean μ (sampleScale n) t) (P.select (localMean μ (sampleScale n) (t+z))) -
      quad (P.hessian μ) z / 2| ≤ η * ‖z‖^2 := by
  let a := sampleScale n
  let x := localMean μ a t
  let y := localMean μ a (t+z)
  have he : x-y = (-a) • z := by simp [x,y,localMean,smul_add]
  have hh := htaylor x hx y hy
  rw [he, quad_smul, neg_sq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sampleScale_nonneg n)] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n : ℝ) by positivity)
  have hscale : (n : ℝ) * a^2 = 1 := sampleScale_sq hn
  have hnR : 0 ≤ (n:ℝ) := by positivity
  calc
    _ = (n:ℝ) * |P.regret x (P.select y) - a^2 * quad (P.hessian μ) z / 2| := by
      rw [← abs_of_nonneg hnR, ← abs_mul]
      congr 1
      rw [mul_sub, mul_div_assoc, ← mul_assoc]
      rw [abs_of_nonneg hnR, hscale, one_mul]
    _ ≤ (n:ℝ) * (η * (a * ‖z‖)^2) := hmul
    _ = _ := by
      calc _ = ((n:ℝ) * a^2) * (η * ‖z‖^2) := by ring
           _ = _ := by rw [hscale, one_mul]

lemma localMean_mem_ball {μ t : Vec d} {a r K : ℝ} (ha : 0 ≤ a) (ht : ‖t‖ ≤ K) (h : a*K < r) :
    localMean μ a t ∈ Metric.ball μ r := by
  rw [Metric.mem_ball, dist_eq_norm, localMean, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left ht ha).trans_lt h

/-- The three regions in the proof of (3.10). The small-noise Taylor bound, the
smooth-ball tail bound, and the remote tail are controlled respectively by the
three terms of the right side. The fourth-moment Markov bound is used for the
remote tail (it suffices for the same o(1) estimate as the exponential bound). -/
lemma saa_three_region_bound (P : Problem (Vec d)) {μ : Vec d} {M L R r r' η : ℝ}
    (hM : 0 ≤ M) (hL : 0 < L) (hR : 0 ≤ R) (hr : 0 < r) (hr' : 0 < r') (hη : 0 < η)
    (hRbound : ∀ w ∈ P.feasible, ‖w‖ ≤ R)
    (htaylor : ∀ x ∈ Metric.ball μ r, ∀ y ∈ Metric.ball μ r,
      |P.regret x (P.select y) - quad (P.hessian μ) (x-y)/2| ≤ ‖x-y‖^2)
    (htaylor' : ∀ x ∈ Metric.ball μ r', ∀ y ∈ Metric.ball μ r',
      |P.regret x (P.select y) - quad (P.hessian μ) (x-y)/2| ≤ η * ‖x-y‖^2)
    {n : ℕ} (hn : 0 < n) (ha1 : sampleScale n ≤ 1)
    (hsmall : sampleScale n * M < r/2) (hsmall' : sampleScale n * (M+L) < r')
    {t z : Vec d} (ht : ‖t‖ ≤ M) :
    |(n : ℝ) * P.regret (localMean μ (sampleScale n) t) (P.select (localMean μ (sampleScale n) (t+z))) -
      quad (P.hessian μ) z/2| ≤
      η * L^2 + (1/L^2 + (16 * (2*R*(‖μ‖+M))/r^4 + 4*(‖P.hessian μ‖/2)/r^2) * sampleScale n^2) * ‖z‖^4 := by
  let a := sampleScale n
  let H := P.hessian μ
  let x := localMean μ a t
  let y := localMean μ a (t+z)
  let D := 2*R*(‖μ‖+M)
  let C := 16*D/r^4 + 4*(‖H‖/2)/r^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha : 0 ≤ a := sampleScale_nonneg n
  have hap : 0 < a := sampleScale_pos hn
  have hscale : (n:ℝ)*a^2 = 1 := sampleScale_sq hn
  have hx : x ∈ Metric.ball μ r := localMean_mem_ball ha ht (hsmall.trans (by linarith))
  have hsmall_nonneg : 0 ≤ η * L^2 := by positivity
  have htail_nonneg : 0 ≤ 1/L^2 := by positivity
  have hremote_nonneg : 0 ≤ C*a^2 := mul_nonneg hC (sq_nonneg a)
  change |(n:ℝ)*P.regret x (P.select y) - quad H z/2| ≤ η*L^2 + (1/L^2+C*a^2)*‖z‖^4
  by_cases hz : ‖z‖ ≤ L
  · have hx' : x ∈ Metric.ball μ r' := localMean_mem_ball ha ht ((mul_le_mul_of_nonneg_left (by linarith : M ≤ M+L) ha).trans_lt hsmall')
    have hy' : y ∈ Metric.ball μ r' := localMean_mem_ball ha ((norm_add_le t z).trans (add_le_add ht hz)) hsmall'
    have hh := scaled_regret_taylor P htaylor' hn hx' hy'
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hη.le)
    exact hh'.trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg htail_nonneg hremote_nonneg) (by positivity)))
  · by_cases hy : y ∈ Metric.ball μ r
    · have hh := scaled_regret_taylor P (η := 1) (fun x hx y hy => by simpa using htaylor x hx y hy) hn hx hy
      have hlarge : L ≤ ‖z‖ := le_of_not_ge hz
      have hpow : ‖z‖^2 ≤ (1/L^2)*‖z‖^4 := by
        rw [div_mul_eq_mul_div, one_mul]
        exact (le_div_iff₀ (sq_pos_of_pos hL)).2 (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hlarge 2) (sq_nonneg ‖z‖)])
      have hh' : |(n:ℝ)*P.regret x (P.select y) - quad H z/2| ≤ (1/L^2)*‖z‖^4 := by simpa [x,y,H] using hh.trans (by simpa using hpow)
      linarith [mul_nonneg hremote_nonneg (show 0 ≤ ‖z‖^4 by positivity)]
    · have hfar : r/2 ≤ a*‖z‖ := by
        have hy' : r ≤ a*‖t+z‖ := by
          change ¬ dist (μ + a • (t+z)) μ < r at hy
          rw [not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at hy
          exact hy
        have htz := mul_le_mul_of_nonneg_left (norm_add_le t z) ha
        have ht' := mul_le_mul_of_nonneg_left ht ha
        linarith
      have hnfar : (n:ℝ) ≤ 16*a^2*‖z‖^4/r^4 := by
        have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ r/2) hfar 4) (show 0 ≤ (n:ℝ) by positivity)
        have he : (n:ℝ)*(a*‖z‖)^4 = a^2*‖z‖^4 := by
          calc _ = ((n:ℝ)*a^2)*(a^2*‖z‖^4) := by ring
               _ = _ := by rw [hscale,one_mul]
        rw [he] at hh
        exact (le_div_iff₀ (by positivity : 0 < r^4)).2 (by nlinarith)
      have hzfar : ‖z‖^2 ≤ 4*a^2*‖z‖^4/r^2 := by
        have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ r/2) hfar 2) (sq_nonneg ‖z‖)
        exact (le_div_iff₀ (sq_pos_of_pos hr)).2 (by nlinarith)
      have hreg : |P.regret x (P.select y)| ≤ D := by
        have hb := P.general_regret_bound hRbound x (P.select_mem y)
        have hnorm : ‖x‖ ≤ ‖μ‖+M := by
          have h := localMean_bound μ a ht
          rw [abs_of_nonneg ha] at h
          exact h.trans (add_le_add le_rfl (mul_le_of_le_one_left hM ha1))
        exact hb.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
      have hq := quad_bound H z
      have hremote : |(n:ℝ)*P.regret x (P.select y) - quad H z/2| ≤ C*a^2*‖z‖^4 := by
        calc
          _ ≤ |(n:ℝ)*P.regret x (P.select y)| + |quad H z/2| := abs_sub _ _
          _ ≤ (n:ℝ)*D + (‖H‖/2)*‖z‖^2 := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)), abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
            have hh := mul_le_mul_of_nonneg_left hreg (show 0 ≤ (n:ℝ) by positivity)
            linarith
          _ ≤ C*a^2*‖z‖^4 := by
            have h₁ := mul_le_mul_of_nonneg_right hnfar hD
            have h₂ := mul_le_mul_of_nonneg_left hzfar (show 0 ≤ ‖H‖/2 by positivity)
            dsimp [C]
            calc
              _ ≤ (16*a^2*‖z‖^4/r^4)*D + (‖H‖/2)*(4*a^2*‖z‖^4/r^2) := add_le_add h₁ h₂
              _ = _ := by ring
      exact hremote.trans (by linarith [mul_nonneg htail_nonneg (show 0 ≤ ‖z‖^4 by positivity)])

/-- Uniform plug-in asymptotic expansion, over local perturbations and the full
covariance class. This is the uniform convergence assertion of (3.10). -/
lemma saa_uniform_limit (P : Problem (Vec d)) {μ : Vec d} (hs : P.SmoothAt μ)
    {M : ℝ} (hM : 0 < M) {lo Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (cov : GaussianNoise d lo Λ) (t : BallPoint d M),
      |(n : ℝ) * saaRisk P μ (sampleScale n) cov.law t - covarianceTrace cov (P.hessian μ)/2| < ε := by
  intro ε hε
  obtain ⟨K,hK,hKbound⟩ := gaussian_fourth_uniform (d := d) (lo := lo) hΛ
  obtain ⟨R,hR,hRb⟩ := P.exists_bound
  obtain ⟨r,hr,htaylor⟩ := P.local_regret_taylor hs (show 0 < (1:ℝ) by norm_num)
  have hLlim : Tendsto (fun L : ℝ => K / L^2) atTop (𝓝 0) := by
    have hp : Tendsto (fun L : ℝ => L^2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa [div_eq_mul_inv] using hp.inv_tendsto_atTop.const_mul K
  obtain ⟨L,hLall⟩ := eventually_atTop.mp ((hLlim.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).and (eventually_gt_atTop (0:ℝ)))
  obtain ⟨hLsmall,hL⟩ := hLall L le_rfl
  let η := ε/(3*(L^2+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : η*L^2 < ε/3 := by
    dsimp [η]
    field_simp
    nlinarith
  obtain ⟨r',hr',htaylor'⟩ := P.local_regret_taylor hs hη
  let H := P.hessian μ
  let C := 16*(2*R*(‖μ‖+M))/r^4 + 4*(‖H‖/2)/r^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hremote : Tendsto (fun n => C * sampleScale n^2 * K) atTop (𝓝 0) := by
    simpa using ((sampleScale_tendsto.pow 2).const_mul C).mul_const K
  have haM : Tendsto (fun n => sampleScale n*M) atTop (𝓝 0) := by simpa using sampleScale_tendsto.mul_const M
  have haML : Tendsto (fun n => sampleScale n*(M+L)) atTop (𝓝 0) := by simpa using sampleScale_tendsto.mul_const (M+L)
  filter_upwards [eventually_gt_atTop (0:ℕ), sampleScale_tendsto.eventually (gt_mem_nhds (show 0 < (1:ℝ) by norm_num)),
    haM.eventually (gt_mem_nhds (show 0 < r/2 by positivity)), haML.eventually (gt_mem_nhds hr'),
    hremote.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn ha1 hsmall hsmall' hrem
  intro cov t
  let a := sampleScale n
  let x := localMean μ a (t : Vec d)
  let F : Vec d → ℝ := fun z => P.regret x (P.select (localMean μ a ((t : Vec d)+z)))
  let G : Vec d → ℝ := fun z => quad H z / 2
  have hF : Integrable F cov.law := by
    have hm : Measurable (fun z : Vec d => P.select (localMean μ a ((t : Vec d)+z))) := by
      apply P.select_measurable.comp
      unfold localMean
      fun_prop
    exact integrable_regret_bounded P measurable_const hm (fun _ => P.select_mem _) (ae_of_all _ fun _ => le_rfl)
  have hG : Integrable G cov.law := (integrable_quad H (IsGaussian.memLp_two_id (μ := cov.law))).div_const 2
  have h4 : Integrable (fun z : Vec d => ‖z‖^4) cov.law :=
    (IsGaussian.memLp_id cov.law 4 (by norm_num)).integrable_norm_pow (p := 4) (by norm_num)
  let U : Vec d → ℝ := fun z => η*L^2 + (1/L^2+C*a^2)*‖z‖^4
  have hU : Integrable U cov.law := (integrable_const _).add (h4.const_mul _)
  have hpt : ∀ z, |(n:ℝ)*F z-G z| ≤ U z := fun z =>
    saa_three_region_bound P hM.le hL hR hr hr' hη hRb (fun x hx y hy => by simpa using htaylor x hx y hy)
      htaylor' hn ha1.le hsmall hsmall' (ballPoint_norm t)
  have hh := abs_integral_sub_le (hF.const_mul (n:ℝ)) hG hU (ae_of_all _ hpt)
  change |(n:ℝ)*(∫ z, F z ∂cov.law) - covarianceTrace cov H/2| < ε
  rw [covarianceTrace_eq_integral, ← integral_const_mul, ← integral_div]
  refine hh.trans_lt ?_
  have hcoeff : 0 ≤ 1/L^2+C*a^2 := by positivity
  calc
    _ = η*L^2 + (1/L^2+C*a^2)*(∫ z, ‖z‖^4 ∂cov.law) := by
      unfold U
      rw [integral_add (integrable_const _) (h4.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul]
    _ ≤ η*L^2 + (1/L^2+C*a^2)*K := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hKbound cov) hcoeff)
    _ < ε := by
      have he : (1/L^2+C*a^2)*K = K/L^2 + C*a^2*K := by ring
      rw [he]
      linarith

end SAA

section Samples
variable {d : ℕ}

abbrev Sample (d n : ℕ) := Fin n → Vec d

def sampleMean {n : ℕ} (xs : Sample d n) : Vec d := (n:ℝ)⁻¹ • ∑ i, xs i

def standardizedMean (μ : Vec d) (n : ℕ) (xs : Sample d n) : Vec d :=
  Real.sqrt (n:ℝ) • (sampleMean xs - μ)

lemma sampleMean_measurable (n : ℕ) : Measurable (@sampleMean d n) := by unfold sampleMean; fun_prop
lemma standardizedMean_measurable (μ : Vec d) (n : ℕ) : Measurable (standardizedMean μ n) :=
  measurable_const.smul ((sampleMean_measurable n).sub measurable_const)

lemma localMean_standardized (μ : Vec d) {n : ℕ} (hn : 0 < n) (xs : Sample d n) :
    localMean μ (sampleScale n) (standardizedMean μ n xs) = sampleMean xs := by
  unfold localMean standardizedMean sampleScale
  rw [smul_smul, inv_mul_cancel₀ (by positivity : Real.sqrt (n:ℝ) ≠ 0), one_smul]
  abel

/-- The actual iid sample law in (2.4) and (3.2). -/
def sampleLaw (ν : Measure (Vec d)) (μ t : Vec d) (n : ℕ) : Measure (Sample d n) :=
  Measure.pi (fun _ : Fin n => shiftLaw ν (localMean μ (sampleScale n) t))

instance (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (μ t : Vec d) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw ν μ t n) := by unfold sampleLaw; infer_instance

/-- The exact normal-location sufficient-statistic theorem, including the sampling
law of the normalized mean and the parameter-independent reconstruction kernel.
See van der Vaart (1998), Asymptotic Statistics, normal location experiments, and
Liese and Miescke (2008), sufficient statistics in the Gaussian model.
This is the classical sufficiency result used in Lemma 3.1. -/
axiom gaussian_sample_sufficiency {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo)
    (μ : Vec d) {n : ℕ} (hn : 0 < n) :
    (∀ t, (sampleLaw cov.law μ t n).map (standardizedMean μ n) = shiftLaw cov.law t) ∧
      ∃ κ : Kernel (Vec d) (Sample d n), IsMarkovKernel κ ∧
        ∀ t, κ ∘ₘ shiftLaw cov.law t = sampleLaw cov.law μ t n

/-- Regret of a decision rule on the original full sample, equation (3.2). -/
def sampleRisk (P : Problem (Vec d)) (μ : Vec d) (ν : Measure (Vec d)) (n : ℕ)
    (w : Policy P (Sample d n)) (t : Vec d) : ℝ :=
  ∫ xs, P.regret (localMean μ (sampleScale n) t) (w.act xs) ∂sampleLaw ν μ t n

def localMinimax (P : Problem (Vec d)) (μ : Vec d) (ν : Measure (Vec d)) (n : ℕ) (M : ℝ) : ℝ :=
  ⨅ w : Policy P (Sample d n), ⨆ t : BallPoint d M, sampleRisk P μ ν n w t

lemma policy_loss_measurable (P : Problem (Vec d)) {X : Type*} [MeasurableSpace X]
    (w : Policy P X) (x : Vec d) : Measurable (fun y => P.regret x (w.act y)) := by
  unfold Problem.regret
  exact measurable_const.sub ((ContinuousLinearMap.apply ℝ ℝ x).continuous.measurable.comp w.measurable_act)

lemma sampleRisk_integrable (P : Problem (Vec d)) (μ t : Vec d) (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] (n : ℕ) (w : Policy P (Sample d n)) :
    Integrable (fun xs => P.regret (localMean μ (sampleScale n) t) (w.act xs)) (sampleLaw ν μ t n) :=
  integrable_regret_bounded P measurable_const w.measurable_act w.feasible_act (ae_of_all _ fun _ => le_rfl)

lemma shiftRisk_map (P : Problem (Vec d)) (μ t : Vec d) (a : ℝ) (ν : Measure (Vec d))
    (w : Policy P (Vec d)) :
    (∫ y, P.regret (localMean μ a t) (w.act y) ∂shiftLaw ν t) = shiftRisk P μ a ν w t := by
  unfold shiftLaw shiftRisk
  exact integral_map (by fun_prop) (policy_loss_measurable P w _).aestronglyMeasurable

/-- Exact reduction of the full iid decision problem to the sufficient statistic.
The reverse direction uses purification, so it also covers every full-sample
measurable rule and possible ancillary randomization. -/
lemma sample_minimax_eq_shift (P : Problem (Vec d)) (μ : Vec d) {lo Λ : ℝ}
    (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) {n : ℕ} (hn : 0 < n) (M : ℝ) :
    localMinimax P μ cov.law n M = shiftMinimax P μ (sampleScale n) M cov.law := by
  obtain ⟨hmap,κ,hκ,hrecover⟩ := gaussian_sample_sufficiency cov hlo μ hn
  letI : IsMarkovKernel κ := hκ
  have hfromShift (w : Policy P (Vec d)) : ∃ v : Policy P (Sample d n), ∀ t,
      sampleRisk P μ cov.law n v t = shiftRisk P μ (sampleScale n) cov.law w t := by
    let v : Policy P (Sample d n) := ⟨w.act ∘ standardizedMean μ n,
      w.measurable_act.comp (standardizedMean_measurable μ n), fun xs => w.feasible_act _⟩
    refine ⟨v, ?_⟩
    intro t
    unfold sampleRisk
    rw [← shiftRisk_map P μ t (sampleScale n) cov.law w, ← hmap t,
      integral_map (standardizedMean_measurable μ n).aemeasurable (policy_loss_measurable P w _).aestronglyMeasurable]
    rfl
  have hfromSample (w : Policy P (Sample d n)) : ∃ v : Policy P (Vec d), ∀ t,
      sampleRisk P μ cov.law n w t = shiftRisk P μ (sampleScale n) cov.law v t := by
    let δ : RandomizedPolicy P.feasible (Vec d) := {
      kernel := κ.map w.act
      markov := Kernel.IsMarkovKernel.map κ w.measurable_act
      feasible_ae := fun y => by
        rw [Kernel.map_apply _ w.measurable_act]
        exact (ae_map_iff w.measurable_act.aemeasurable P.compact.isClosed.measurableSet).2 (ae_of_all _ w.feasible_act) }
    refine ⟨P.barycenter δ, ?_⟩
    intro t
    let x := localMean μ (sampleScale n) t
    let L : Sample d n → ℝ := fun xs => P.regret x (w.act xs)
    have hi : Integrable L (sampleLaw cov.law μ t n) := sampleRisk_integrable P μ t cov.law n w
    have hi' : Integrable L ((κ ∘ₖ Kernel.const Unit (shiftLaw cov.law t)) ()) := by
      rw [← Measure.comp_eq_comp_const_apply, hrecover t]
      exact hi
    have hrec : (∫ xs, L xs ∂sampleLaw cov.law μ t n) =
        ∫ y, ∫ xs, L xs ∂κ y ∂shiftLaw cov.law t := by
      rw [← hrecover t, Measure.comp_eq_comp_const_apply, Kernel.integral_comp hi', Kernel.const_apply]
    calc
      _ = ∫ y, ∫ xs, L xs ∂κ y ∂shiftLaw cov.law t := hrec
      _ = ∫ y, P.regret x ((P.barycenter δ).act y) ∂shiftLaw cov.law t := by
        apply integral_congr_ae
        filter_upwards with y
        rw [← P.barycenter_risk δ x y]
        change (∫ xs, L xs ∂κ y) = ∫ a, P.regret x a ∂(κ.map w.act) y
        have hm : Measurable (P.regret x) := measurable_const.sub (ContinuousLinearMap.apply ℝ ℝ x).continuous.measurable
        rw [Kernel.map_apply _ w.measurable_act, integral_map w.measurable_act.aemeasurable hm.aestronglyMeasurable]
      _ = _ := shiftRisk_map P μ t (sampleScale n) cov.law (P.barycenter δ)
  unfold localMinimax shiftMinimax
  apply iInf_eq_of_ranges
  · intro w
    obtain ⟨v,hv⟩ := hfromSample w
    exact ⟨v,iSup_congr (fun t => hv t)⟩
  · intro w
    obtain ⟨v,hv⟩ := hfromShift w
    exact ⟨v,iSup_congr (fun t => hv t)⟩

/-- Ordinary SAA is the sample-only support maximizer at the empirical mean. -/
def saaPolicy (P : Problem (Vec d)) (n : ℕ) : Policy P (Sample d n) :=
  ⟨P.select ∘ sampleMean, P.select_measurable.comp (sampleMean_measurable n), fun xs => P.select_mem _⟩

lemma sample_saa_eq_shift (P : Problem (Vec d)) (μ t : Vec d) {lo Λ : ℝ}
    (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) {n : ℕ} (hn : 0 < n) :
    sampleRisk P μ cov.law n (saaPolicy P n) t = saaRisk P μ (sampleScale n) cov.law t := by
  have hmap := (gaussian_sample_sufficiency cov hlo μ hn).1 t
  let w : Policy P (Vec d) := ⟨fun y => P.select (localMean μ (sampleScale n) y),
    P.select_measurable.comp (by unfold localMean; fun_prop), fun y => P.select_mem _⟩
  have h₁ : sampleRisk P μ cov.law n (saaPolicy P n) t =
      ∫ xs, P.regret (localMean μ (sampleScale n) t) (w.act (standardizedMean μ n xs)) ∂sampleLaw cov.law μ t n := by
    apply integral_congr_ae
    filter_upwards with xs
    dsimp [saaPolicy,w]
    rw [localMean_standardized μ hn]
  rw [h₁, ← integral_map (standardizedMean_measurable μ n).aemeasurable (policy_loss_measurable P w _).aestronglyMeasurable, hmap]
  exact shiftRisk_map P μ t (sampleScale n) cov.law w

lemma sample_fixed_radius_limit (P : Problem (Vec d)) {μ : Vec d} (hs : P.SmoothAt μ)
    {M : ℝ} (hM : 0 < M) {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) :
    Tendsto (fun n : ℕ => (n:ℝ) * localMinimax P μ cov.law n M) atTop
      (𝓝 (quadraticConstant M cov.law (P.hessian μ)/2)) := by
  apply (fixed_radius_limit P hs hM cov hlo).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [sample_minimax_eq_shift P μ cov hlo hn]

lemma sample_expanding_radius_limit (P : Problem (Vec d)) {μ : Vec d} (hs : P.SmoothAt μ)
    {lo Λ : ℝ} (cov : GaussianNoise d lo Λ) (hlo : 0 < lo) :
    Tendsto (fun M : ℝ => limUnder atTop (fun n : ℕ => (n:ℝ)*localMinimax P μ cov.law n M)) atTop
      (𝓝 (covarianceTrace cov (P.hessian μ)/2)) := by
  have hh := (expanding_radius_limit cov hlo (P.hessian μ) (P.hessian_nonneg hs)).div_const 2
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  exact (sample_fixed_radius_limit P hs hM cov hlo).limUnder_eq.symm

lemma sample_saa_uniform_limit (P : Problem (Vec d)) {μ : Vec d} (hs : P.SmoothAt μ)
    {M : ℝ} (hM : 0 < M) {lo Λ : ℝ} (hlo : 0 < lo) (hΛ : 0 ≤ Λ)
    (cov0 : GaussianNoise d lo Λ) :
    Tendsto (fun n : ℕ => ⨆ cov : GaussianNoise d lo Λ, ⨆ t : BallPoint d M,
      |(n:ℝ)*sampleRisk P μ cov.law n (saaPolicy P n) t - covarianceTrace cov (P.hessian μ)/2|) atTop (𝓝 0) := by
  letI : Nonempty (GaussianNoise d lo Λ) := ⟨cov0⟩
  let t0 : BallPoint d M := ⟨0, by simpa [LocalBall] using hM.le⟩
  letI : Nonempty (BallPoint d M) := ⟨t0⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((saa_uniform_limit P hs hM hΛ (ε/2) (half_pos hε)).and (eventually_gt_atTop (0:ℕ)))
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hb,hn0⟩ := hN n hn
  let f : GaussianNoise d lo Λ → BallPoint d M → ℝ := fun cov t =>
    |(n:ℝ)*sampleRisk P μ cov.law n (saaPolicy P n) t - covarianceTrace cov (P.hessian μ)/2|
  have hpt (cov : GaussianNoise d lo Λ) (t : BallPoint d M) : f cov t < ε/2 := by
    unfold f
    rw [sample_saa_eq_shift P μ t cov hlo hn0]
    exact hb cov t
  have hinner (cov : GaussianNoise d lo Λ) : (⨆ t, f cov t) ≤ ε/2 := ciSup_le fun t => (hpt cov t).le
  have houter : (⨆ cov, ⨆ t, f cov t) ≤ ε/2 := ciSup_le hinner
  have hbi : BddAbove (range (f cov0)) := ⟨ε/2, by rintro _ ⟨t,rfl⟩; exact (hpt cov0 t).le⟩
  have hbo : BddAbove (range (fun cov => ⨆ t, f cov t)) := ⟨ε/2, by rintro _ ⟨cov,rfl⟩; exact hinner cov⟩
  have hnonneg : 0 ≤ ⨆ cov, ⨆ t, f cov t :=
    (abs_nonneg _).trans ((le_ciSup hbi t0).trans (le_ciSup hbo cov0))
  change dist (⨆ cov, ⨆ t, f cov t) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact houter.trans_lt (half_lt_self hε)

end Samples

/-- arXiv:2611.25007v1, Theorem 3.2, equations (3.8), (3.9), and (3.10).
The feasible set and center are fixed; the covariance lies in the specified compact
positive-definite covariance class. All three conclusions use the original iid
sample problem, with its ordinary sample-average policy. -/
theorem Theorem_3_2 {d : ℕ} (P : Problem (Vec d)) (μ : Vec d) (_hμ : μ ≠ 0)
    (hs : P.SmoothAt μ) {lo Λ : ℝ} (hlo : 0 < lo) (hloΛ : lo ≤ Λ)
    (cov : GaussianNoise d lo Λ) :
    (∀ M > 0, Tendsto (fun n : ℕ => (n:ℝ)*localMinimax P μ cov.law n M) atTop
      (𝓝 (quadraticConstant M cov.law (P.hessian μ)/2))) ∧
    Tendsto (fun M : ℝ => limUnder atTop (fun n : ℕ => (n:ℝ)*localMinimax P μ cov.law n M)) atTop
      (𝓝 (covarianceTrace cov (P.hessian μ)/2)) ∧
    (∀ M > 0, Tendsto (fun n : ℕ => ⨆ cov' : GaussianNoise d lo Λ, ⨆ t : BallPoint d M,
      |(n:ℝ)*sampleRisk P μ cov'.law n (saaPolicy P n) t - covarianceTrace cov' (P.hessian μ)/2|) atTop (𝓝 0)) :=
  ⟨fun M hM => sample_fixed_radius_limit P hs hM cov hlo,
    sample_expanding_radius_limit P hs cov hlo,
    fun M hM => sample_saa_uniform_limit P hs hM hlo (hlo.le.trans hloΛ) cov⟩

#print axioms Theorem_3_2

end LocalMinimax
