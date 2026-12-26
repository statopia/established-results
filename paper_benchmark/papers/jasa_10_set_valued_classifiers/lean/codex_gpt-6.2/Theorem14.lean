import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal symmDiff Topology

noncomputable section

namespace SetValuedClassifiers

variable {X : Type*} [MeasurableSpace X]

/-- The distribution function of a score under a probability law. -/
def scoreCDF (P : Measure X) (p : X → ℝ) (t : ℝ) : ℝ :=
  P.real {x | p x ≤ t}

def lowerMass (P : Measure X) (p : X → ℝ) (t : ℝ) : ℝ :=
  P.real {x | p x < t}

def oracleCutoff (P : Measure X) (p : X → ℝ) (α : ℝ) : ℝ :=
  sInf {t | α ≤ scoreCDF P p t}

def region (p : X → ℝ) (t : ℝ) : Set X := {x | t ≤ p x}

lemma scoreCDF_mono (P : Measure X) [IsFiniteMeasure P] (p : X → ℝ) :
    Monotone (scoreCDF P p) :=
  fun _ _ h => measureReal_mono (fun _ hx => le_trans hx h)

lemma scoreCDF_zero_of_lt (P : Measure X) (p : X → ℝ) {a t : ℝ}
    (ha : ∀ x, a ≤ p x) (ht : t < a) :
    scoreCDF P p t = 0 := by
  have : {x | p x ≤ t} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    (ht.trans_le (ha x)).not_ge hx
  simp [scoreCDF, this]

lemma scoreCDF_one_of_le (P : Measure X) [IsProbabilityMeasure P] (p : X → ℝ)
    {b t : ℝ} (hb : ∀ x, p x ≤ b) (ht : b ≤ t) :
    scoreCDF P p t = 1 := by
  have : {x | p x ≤ t} = univ := eq_univ_of_forall fun x => (hb x).trans ht
  simp [scoreCDF, this]

lemma scoreCDF_eq_cdf (P : Measure X) [IsProbabilityMeasure P] {p : X → ℝ}
    (hp : Measurable p) (u : ℝ) :
    scoreCDF P p u = cdf (P.map p) u := by
  letI := Measure.isProbabilityMeasure_map hp.aemeasurable (μ := P)
  rw [cdf_eq_real, Measure.real_def, Measure.map_apply hp measurableSet_Iic]
  rfl

lemma lowerMass_eq_leftLim (P : Measure X) [IsProbabilityMeasure P] {p : X → ℝ}
    (hp : Measurable p) (u : ℝ) :
    lowerMass P p u = leftLim (cdf (P.map p)) u := by
  letI := Measure.isProbabilityMeasure_map hp.aemeasurable (μ := P)
  have hlim : 0 ≤ leftLim (cdf (P.map p)) u :=
    (cdf_nonneg _ (u - 1)).trans ((monotone_cdf _).le_leftLim (by linarith))
  have hmap : lowerMass P p u = (P.map p).real (Iio u) := by
    rw [Measure.real_def, Measure.map_apply hp measurableSet_Iio]
    rfl
  have h := StieltjesFunction.measure_Iio (cdf (P.map p)) (tendsto_cdf_atBot (P.map p)) u
  rw [ProbabilityTheory.measure_cdf, sub_zero] at h
  rw [hmap, Measure.real_def, h, ENNReal.toReal_ofReal hlim]

lemma quantile_brackets (P : Measure X) [IsProbabilityMeasure P] {p : X → ℝ}
    (hp : Measurable p) {a b α : ℝ} (ha : ∀ x, a ≤ p x) (hb : ∀ x, p x ≤ b)
    (hα : 0 < α) (hα' : α ≤ 1) :
    α ≤ scoreCDF P p (oracleCutoff P p α) ∧
      lowerMass P p (oracleCutoff P p α) ≤ α := by
  let t := oracleCutoff P p α
  have hB : BddBelow {u | α ≤ scoreCDF P p u} := by
    refine ⟨a, fun u hu => le_of_not_gt fun h => ?_⟩
    change α ≤ scoreCDF P p u at hu
    rw [scoreCDF_zero_of_lt P p ha h] at hu
    exact hα.not_ge hu
  have hN : {u | α ≤ scoreCDF P p u}.Nonempty :=
    ⟨b, by simpa [scoreCDF_one_of_le P p hb le_rfl] using hα'⟩
  have hlo : ∀ u < t, scoreCDF P p u ≤ α := by
    intro u hu
    exact le_of_lt (lt_of_not_ge (fun hu' => hu.not_ge (csInf_le hB hu')))
  have hhi : ∀ u > t, α ≤ scoreCDF P p u := by
    intro u hu
    obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hN hu
    exact (show α ≤ scoreCDF P p v from hv).trans (scoreCDF_mono P p hvu.le)
  rw [scoreCDF_eq_cdf P hp, lowerMass_eq_leftLim P hp]
  constructor
  · haveI : (𝓝[>] t).NeBot := nhdsWithin_Ioi_neBot le_rfl
    apply ge_of_tendsto (((cdf (P.map p)).right_continuous t).mono Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin (s := Ioi t) (a := t)] with u hu
    rw [← scoreCDF_eq_cdf P hp]
    exact hhi u hu
  · haveI : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot le_rfl
    apply le_of_tendsto ((monotone_cdf (P.map p)).tendsto_leftLim t)
    filter_upwards [self_mem_nhdsWithin (s := Iio t) (a := t)] with u hu
    rw [← scoreCDF_eq_cdf P hp]
    exact hlo u hu

/-- The two-sided local CDF growth in (5) and (6). -/
structure DensityConstants where
  exponent : ℝ
  lower : ℝ
  upper : ℝ
  radius : ℝ
  exponent_pos : 0 < exponent
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  radius_pos : 0 < radius

def DensityCondition (d : DensityConstants) (F : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ d.radius →
    d.lower * |s| ^ d.exponent ≤ |F (t + s) - F t| ∧
    |F (t + s) - F t| ≤ d.upper * |s| ^ d.exponent

lemma density_left (d : DensityConstants) {F : ℝ → ℝ} {t r : ℝ}
    (hm : Monotone F) (hd : DensityCondition d F t) (hr : 0 ≤ r) (hr' : r ≤ d.radius) :
    d.lower * r ^ d.exponent ≤ F t - F (t - r) ∧
    F t - F (t - r) ≤ d.upper * r ^ d.exponent := by
  have h := hd (-r) (by simpa [abs_of_nonneg hr] using hr')
  rwa [abs_neg, abs_of_nonneg hr, ← sub_eq_add_neg,
    abs_of_nonpos (sub_nonpos.mpr (hm (sub_le_self _ hr))), neg_sub] at h

lemma density_right (d : DensityConstants) {F : ℝ → ℝ} {t r : ℝ}
    (hm : Monotone F) (hd : DensityCondition d F t) (hr : 0 ≤ r) (hr' : r ≤ d.radius) :
    d.lower * r ^ d.exponent ≤ F (t + r) - F t ∧
    F (t + r) - F t ≤ d.upper * r ^ d.exponent := by
  have h := hd r (by simpa [abs_of_nonneg hr] using hr')
  rwa [abs_of_nonneg hr,
    abs_of_nonneg (sub_nonneg.mpr (hm (le_add_of_nonneg_right hr)))] at h

lemma lowerMass_eq_scoreCDF_at_cutoff (d : DensityConstants)
    (P : Measure X) [IsProbabilityMeasure P] {p : X → ℝ}
    (hp : Measurable p) {t : ℝ} (hd : DensityCondition d (scoreCDF P p) t) :
    lowerMass P p t = scoreCDF P p t := by
  rw [lowerMass_eq_leftLim P hp]
  haveI : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot le_rfl
  apply tendsto_nhds_unique ((monotone_cdf (P.map p)).tendsto_leftLim t)
  have hzero : Tendsto (fun u : ℝ => d.upper * |u - t| ^ d.exponent)
      (𝓝[<] t) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => d.upper * |u - t| ^ d.exponent) t :=
      continuousAt_const.mul
        ((Real.continuousAt_rpow_const _ _ (Or.inr d.exponent_pos.le)).comp
          (continuous_abs.continuousAt.comp (continuous_sub_right t).continuousAt))
    have hval : d.upper * |t - t| ^ d.exponent = 0 := by
      simp [Real.zero_rpow d.exponent_pos.ne']
    exact hval ▸ hc.continuousWithinAt (s := Iio t)
  have hnear : ∀ᶠ u in 𝓝[<] t, |u - t| ≤ d.radius := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h : ContinuousAt (fun u : ℝ => |u - t|) t :=
      continuous_abs.continuousAt.comp (continuous_sub_right t).continuousAt
    have he := h.eventually (gt_mem_nhds (show |t - t| < d.radius by
      simpa using d.radius_pos))
    exact he.mono fun _ hu => le_of_lt hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hzero
  filter_upwards [hnear] with u hu
  rw [Real.dist_eq, ← scoreCDF_eq_cdf P hp]
  simpa using (hd (u - t) hu).2

lemma oracle_calibrated (d : DensityConstants) (P : Measure X)
    [IsProbabilityMeasure P] {p : X → ℝ}
    (hp : Measurable p) {a b α : ℝ} (ha : ∀ x, a ≤ p x) (hb : ∀ x, p x ≤ b)
    (hα : 0 < α) (hα' : α ≤ 1)
    (hd : DensityCondition d (scoreCDF P p) (oracleCutoff P p α)) :
    scoreCDF P p (oracleCutoff P p α) = α := by
  have h := quantile_brackets P hp ha hb hα hα'
  rw [lowerMass_eq_scoreCDF_at_cutoff d P hp hd] at h
  exact le_antisymm h.2 h.1

section Empirical

variable {ι : Type*}

def empiricalMass (S : Finset ι) (z : ι → X) (A : Set X) : ℝ :=
  (∑ i ∈ S, A.indicator (fun _ => (1 : ℝ)) (z i)) / S.card

omit [MeasurableSpace X] in
lemma empiricalMass_nonneg (S : Finset ι) (z : ι → X) (A : Set X) :
    0 ≤ empiricalMass S z A := by
  classical
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

omit [MeasurableSpace X] in
lemma empiricalMass_mono (S : Finset ι) (z : ι → X) {A B : Set X} (h : A ⊆ B) :
    empiricalMass S z A ≤ empiricalMass S z B := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  classical
  by_cases hi : z i ∈ A
  · simp [Set.indicator_of_mem, hi, h hi]
  · simp [Set.indicator_of_notMem hi, Set.indicator_nonneg]

omit [MeasurableSpace X] in
lemma empiricalMass_univ (S : Finset ι) (z : ι → X) (hS : S.Nonempty) :
    empiricalMass S z univ = 1 := by
  simp [empiricalMass, hS.ne_empty]

omit [MeasurableSpace X] in
lemma empiricalMass_le_one (S : Finset ι) (z : ι → X) (A : Set X) :
    empiricalMass S z A ≤ 1 := by
  by_cases hS : S.Nonempty
  · rw [← empiricalMass_univ S z hS]
    exact empiricalMass_mono S z (subset_univ A)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, empiricalMass]

/-- The conditional empirical law is assigned a unit atom at zero if the class is absent. -/
def empiricalTailCDF (S : Finset ι) (z : ι → ℝ) (A : Set ℝ) : ℝ :=
  if S.Nonempty then empiricalMass S z A else A.indicator (fun _ => 1) 0

def empiricalCDF (S : Finset ι) (z : ι → ℝ) (t : ℝ) : ℝ :=
  empiricalTailCDF S z (Iic t)

/-- The paper's largest threshold subject to empirical inclusive coverage. -/
def empiricalCutoff (S : Finset ι) (z : ι → ℝ) (α : ℝ) : ℝ :=
  sSup {t | 1 - α ≤ empiricalTailCDF S z (Ici t)}

lemma empiricalTailCDF_compl (S : Finset ι) (z : ι → ℝ) (A : Set ℝ) :
    empiricalTailCDF S z Aᶜ + empiricalTailCDF S z A = 1 := by
  classical
  have hpoint (x : ℝ) :
      Aᶜ.indicator (fun _ => (1 : ℝ)) x + A.indicator (fun _ => (1 : ℝ)) x = 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  by_cases hS : S.Nonempty
  · simp only [empiricalTailCDF, if_pos hS, empiricalMass, ← add_div, ← Finset.sum_add_distrib,
      hpoint, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr hS.card_ne_zero)
  · simpa only [empiricalTailCDF, if_neg hS] using hpoint 0

lemma empiricalCutoff_eq_lower (S : Finset ι) (z : ι → ℝ) (α : ℝ) :
    empiricalCutoff S z α = sSup {t | empiricalTailCDF S z (Iio t) ≤ α} := by
  unfold empiricalCutoff
  congr 1
  ext t
  have h := empiricalTailCDF_compl S z (Iio t)
  rw [compl_Iio] at h
  change 1 - α ≤ empiricalTailCDF S z (Ici t) ↔ empiricalTailCDF S z (Iio t) ≤ α
  constructor <;> intro ht <;> linarith

lemma empiricalTailCDF_mono (S : Finset ι) (z : ι → ℝ) {A B : Set ℝ}
    (h : A ⊆ B) : empiricalTailCDF S z A ≤ empiricalTailCDF S z B := by
  classical
  by_cases hS : S.Nonempty
  · simpa [empiricalTailCDF, hS] using empiricalMass_mono S z h
  · by_cases h0 : 0 ∈ A
    · simp [empiricalTailCDF, hS, h0, h h0]
    · simp [empiricalTailCDF, hS, h0, Set.indicator_nonneg]

lemma empiricalCDF_nonneg (S : Finset ι) (z : ι → ℝ) (t : ℝ) :
    0 ≤ empiricalCDF S z t := by
  by_cases hS : S.Nonempty
  · simpa [empiricalCDF, empiricalTailCDF, hS] using empiricalMass_nonneg S z (Iic t)
  · simp [empiricalCDF, empiricalTailCDF, hS, Set.indicator_nonneg]

lemma empiricalCDF_le_one (S : Finset ι) (z : ι → ℝ) (t : ℝ) :
    empiricalCDF S z t ≤ 1 := by
  by_cases hS : S.Nonempty
  · simpa [empiricalCDF, empiricalTailCDF, hS] using empiricalMass_le_one S z (Iic t)
  · classical
    by_cases h : (0 : ℝ) ∈ Iic t <;> simp [empiricalCDF, empiricalTailCDF, hS, h]

lemma empiricalCutoff_brackets (S : Finset ι) (z : ι → ℝ) {α a b : ℝ}
    (ha : empiricalCDF S z a ≤ α) (hb : α < empiricalCDF S z b) :
    a ≤ empiricalCutoff S z α ∧ empiricalCutoff S z α ≤ b := by
  rw [empiricalCutoff_eq_lower]
  have ham : a ∈ {t | empiricalTailCDF S z (Iio t) ≤ α} :=
    (empiricalTailCDF_mono S z Iio_subset_Iic_self).trans ha
  have hbdd : b ∈ upperBounds {t | empiricalTailCDF S z (Iio t) ≤ α} := by
    intro u hu
    by_contra! h
    exact hb.not_ge ((empiricalTailCDF_mono S z (Iic_subset_Iio.mpr h)).trans hu)
  exact ⟨le_csSup ⟨b, hbdd⟩ ham, csSup_le ⟨a, ham⟩ hbdd⟩

lemma shifted_empiricalCDF (S : Finset ι) (p q : ι → ℝ) {ε t : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i ∈ S, |q i - p i| ≤ ε) :
    empiricalCDF S p (t - ε) ≤ empiricalCDF S q t ∧
      empiricalCDF S q t ≤ empiricalCDF S p (t + ε) := by
  classical
  by_cases hS : S.Nonempty
  · unfold empiricalCDF empiricalTailCDF
    simp only [if_pos hS]
    unfold empiricalMass
    constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
      apply Finset.sum_le_sum <;> intro i hi
    · by_cases hx : p i ≤ t - ε
      · have hy : q i ≤ t := by linarith [(abs_le.mp (h i hi)).2]
        simp [hx, hy]
      · simp [hx, Set.indicator_nonneg]
    · by_cases hx : q i ≤ t
      · have hy : p i ≤ t + ε := by linarith [(abs_le.mp (h i hi)).1]
        simp [hx, hy]
      · simp [hx, Set.indicator_nonneg]
  · simp only [empiricalCDF, empiricalTailCDF, if_neg hS]
    constructor
    · simpa only [empiricalTailCDF, if_neg hS] using
        empiricalTailCDF_mono S p (Iic_subset_Iic.mpr (sub_le_self t hε))
    · simpa only [empiricalTailCDF, if_neg hS] using
        empiricalTailCDF_mono S p (Iic_subset_Iic.mpr (le_add_of_nonneg_right (a := t) hε))

end Empirical

/-- Quantile displacement, with the inclusive empirical coverage convention of §4.1. -/
lemma cutoff_displacement (d : DensityConstants) {ι : Type*} (S : Finset ι)
    (p q : ι → ℝ) {F : ℝ → ℝ} {t α ε η r : ℝ}
    (hF : Monotone F) (hd : DensityCondition d F t) (hc : F t = α)
    (hε : 0 ≤ ε) (hη : 0 < η)
    (hfit : ∀ i ∈ S, |q i - p i| ≤ ε)
    (hemp : ∀ u, |empiricalCDF S p u - F u| ≤ η)
    (hr : 0 ≤ r) (hr' : r ≤ d.radius) (hrate : d.lower * r ^ d.exponent = 2 * η) :
    |empiricalCutoff S q α - t| ≤ ε + r := by
  have hl := (density_left d hF hd hr hr').1
  have hu := (density_right d hF hd hr hr').1
  have he₁ := (abs_le.mp (hemp (t - r))).2
  have he₂ := (abs_le.mp (hemp (t + r))).1
  have hshift₁ := (shifted_empiricalCDF S p q hε hfit (t := t - ε - r)).2
  have hshift₂ := (shifted_empiricalCDF S p q hε hfit (t := t + ε + r)).1
  rw [show t - ε - r + ε = t - r by ring] at hshift₁
  rw [show t + ε + r - ε = t + r by ring] at hshift₂
  have hb := empiricalCutoff_brackets S q
    (α := α) (a := t - ε - r) (b := t + ε + r) (by linarith) (by linarith)
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Two one-sided set differences in the supplement, bounded by score bands. -/
lemma score_band_errors (d : DensityConstants) (P : Measure X) [IsProbabilityMeasure P]
    {p q : X → ℝ} (hp : Measurable p) {t u ε r : ℝ}
    (hd : DensityCondition d (scoreCDF P p) t)
    (hε : 0 ≤ ε) (hr : 0 < r) (hsmall : 2 * (2 * ε + r) ≤ d.radius)
    (hscore : ∀ x, |q x - p x| ≤ ε) (hcut : |u - t| ≤ ε + r) :
    P.real (region q u ∆ region p t) ≤ 2 * d.upper * (2 * (2 * ε + r)) ^ d.exponent := by
  let w := 2 * ε + r
  have hw : 0 < w := by dsimp [w]; positivity
  have hb₁ : region q u \ region p t ⊆ {x | p x ≤ t} \ {x | p x ≤ t - 2 * w} := by
    intro x hx
    have h₁ : u ≤ q x := hx.1
    have h₂ : ¬ t ≤ p x := hx.2
    exact ⟨(lt_of_not_ge h₂).le, fun h₃ => by
      have h₃' : p x ≤ t - 2 * w := h₃
      dsimp [w] at hw h₃'
      linarith [(abs_le.mp (hscore x)).2, (abs_le.mp hcut).1]⟩
  have hb₂ : region p t \ region q u ⊆ {x | p x ≤ t + w} \ {x | p x < t} := by
    intro x hx
    have h₁ : t ≤ p x := hx.1
    have h₂ : q x < u := lt_of_not_ge hx.2
    refine ⟨?_, not_lt_of_ge h₁⟩
    change p x ≤ t + w
    dsimp [w]
    linarith [(abs_le.mp (hscore x)).1, (abs_le.mp hcut).2]
  have hm₁ := measureReal_diff (μ := P)
    (s₁ := {x | p x ≤ t}) (s₂ := {x | p x ≤ t - 2 * w})
    (fun x hx => (show p x ≤ t - 2 * w from hx).trans (by linarith)) (measurableSet_le hp measurable_const)
  have hm₂ := measureReal_diff (μ := P)
    (s₁ := {x | p x ≤ t + w}) (s₂ := {x | p x < t})
    (fun x hx => (le_of_lt (show p x < t from hx)).trans (by linarith)) (measurableSet_lt hp measurable_const)
  change P.real _ = scoreCDF P p t - scoreCDF P p (t - 2 * w) at hm₁
  change P.real _ = scoreCDF P p (t + w) - lowerMass P p t at hm₂
  rw [lowerMass_eq_scoreCDF_at_cutoff d P hp hd] at hm₂
  have hl := (density_left d (scoreCDF_mono P p) hd (r := 2 * w) (by positivity) hsmall).2
  have hu := (density_right d (scoreCDF_mono P p) hd hw.le (by linarith)).2
  have hpow := Real.rpow_le_rpow hw.le (show w ≤ 2 * w by linarith) d.exponent_pos.le
  have h1 := measureReal_mono (μ := P) hb₁
  have h2 := measureReal_mono (μ := P) hb₂
  rw [hm₁] at h1
  rw [hm₂] at h2
  have h3 := measureReal_union_le (μ := P) (region q u \ region p t) (region p t \ region q u)
  rw [← Set.symmDiff_def] at h3
  change _ ≤ 2 * d.upper * (2 * w) ^ d.exponent
  linarith [mul_le_mul_of_nonneg_left hpow d.upper_pos.le]

def rateConstant (d : DensityConstants) : ℝ :=
  max (2 * d.upper) (d.radius ^ d.exponent)⁻¹ *
    (6 : ℝ) ^ d.exponent * max 1 (2 / d.lower)

lemma rateConstant_pos (d : DensityConstants) : 0 < rateConstant d := by
  unfold rateConstant
  exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos two_pos d.upper_pos) (le_max_left _ _)) (by positivity))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- The deterministic rate, both inside the margin neighborhood and when the
    right-hand side already bounds the maximal possible loss. -/
lemma plugIn_error_bound (d : DensityConstants) {ι : Type*} (S : Finset ι)
    (p q : ι → ℝ) (P : Measure X) [IsProbabilityMeasure P] {f g : X → ℝ}
    (hf : Measurable f) {F : ℝ → ℝ} {t α ε η : ℝ}
    (hF : Monotone F) (hd : DensityCondition d F t) (hc : F t = α)
    (hlocal : DensityCondition d (scoreCDF P f) t)
    (hε : 0 ≤ ε) (hη : 0 < η)
    (hfit : ∀ i ∈ S, |q i - p i| ≤ ε)
    (hemp : ∀ u, |empiricalCDF S p u - F u| ≤ η)
    (hscore : ∀ x, |g x - f x| ≤ ε) :
    P.real (region g (empiricalCutoff S q α) ∆ region f t) ≤
      rateConstant d * (ε ^ d.exponent + η) := by
  let r := (2 * η / d.lower) ^ d.exponent⁻¹
  let w := 2 * (2 * ε + r)
  let A := max (2 * d.upper) (d.radius ^ d.exponent)⁻¹
  have hrbase : 0 < 2 * η / d.lower := div_pos (mul_pos two_pos hη) d.lower_pos
  have hr : 0 < r := Real.rpow_pos_of_pos hrbase _
  have hrpow : r ^ d.exponent = 2 * η / d.lower :=
    Real.rpow_inv_rpow hrbase.le d.exponent_pos.ne'
  have hrate : d.lower * r ^ d.exponent = 2 * η := by
    rw [hrpow]
    field_simp [d.lower_pos.ne']
  have hA : 0 ≤ A := le_trans (mul_nonneg two_pos.le d.upper_pos.le) (le_max_left _ _)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwmax : w ≤ 6 * max ε r := by
    dsimp [w]
    linarith [le_max_left ε r, le_max_right ε r]
  have hmax : (max ε r) ^ d.exponent ≤ ε ^ d.exponent + r ^ d.exponent := by
    rcases le_total ε r with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hε _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)
  have hwBound : w ^ d.exponent ≤
      (6 : ℝ) ^ d.exponent * (max 1 (2 / d.lower) * (ε ^ d.exponent + η)) := by
    apply (Real.rpow_le_rpow hw hwmax d.exponent_pos.le).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (hε.trans (le_max_left _ _))]
    apply mul_le_mul_of_nonneg_left (hmax.trans _) (by positivity)
    rw [hrpow, mul_add, show 2 * η / d.lower = (2 / d.lower) * η by ring]
    exact add_le_add
      (le_mul_of_one_le_left (Real.rpow_nonneg hε _) (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le)
  have hmain : P.real (region g (empiricalCutoff S q α) ∆ region f t) ≤
      A * w ^ d.exponent := by
    by_cases hsmall : w ≤ d.radius
    · have hr' : r ≤ d.radius := (by dsimp [w] at hsmall; linarith)
      have hcut := cutoff_displacement d S p q hF hd hc hε hη hfit hemp hr.le hr' hrate
      exact (score_band_errors d P hf hlocal hε hr hsmall hscore hcut).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hw _))
    · have hrad : 0 < d.radius ^ d.exponent := Real.rpow_pos_of_pos d.radius_pos _
      have hpow := Real.rpow_le_rpow d.radius_pos.le (le_of_not_ge hsmall) d.exponent_pos.le
      have hone : 1 ≤ A * w ^ d.exponent :=
        calc
          1 = (d.radius ^ d.exponent)⁻¹ * d.radius ^ d.exponent :=
            (inv_mul_cancel₀ hrad.ne').symm
          _ ≤ A * w ^ d.exponent :=
            mul_le_mul (le_max_right _ _) hpow hrad.le hA
      exact measureReal_le_one.trans hone
  refine hmain.trans ((mul_le_mul_of_nonneg_left hwBound hA).trans_eq ?_)
  unfold rateConstant A
  ring

section Concentration

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : Measure X} [IsProbabilityMeasure P] {n : ℕ} {sample : Fin n → Ω → X}

def samplingRate (n : ℕ) : ℝ := Real.sqrt (Real.log n / n)

lemma samplingRate_pos {n : ℕ} (hn : 2 ≤ n) : 0 < samplingRate n := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact Real.sqrt_pos.2 (div_pos (Real.log_pos h) (zero_lt_one.trans h))

lemma inv_sample_le_rate {n : ℕ} (hn : 2 ≤ n) : (n : ℝ)⁻¹ ≤ samplingRate n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log n :=
    (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) hn')
  apply (Real.le_sqrt (inv_nonneg.mpr hn0.le) (div_nonneg (by linarith) hn0.le)).2
  rw [inv_pow, ← one_div]
  have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
  calc
    (1 : ℝ) / (n : ℝ) ^ 2 = (1 / (n : ℝ)) / n := by field_simp
    _ ≤ Real.log n / n := div_le_div_of_nonneg_right (h1.trans hlog) hn0.le

omit [IsProbabilityMeasure P] in
/-- A single indicator mean, for the finite grid of CDF brackets. -/
lemma indicator_concentration (hn : 2 ≤ n) (hI : iIndepFun sample ν)
    (hm : ∀ i, Measurable (sample i)) (hlaw : ∀ i, ν.map (sample i) = P)
    {A : Set X} (hA : MeasurableSet A) :
    ν.real {ω | 2 * samplingRate n <
      |empiricalMass Finset.univ (fun i => sample i ω) A - P.real A|} ≤
      2 / (n : ℝ) ^ 8 := by
  let f : X → ℝ := A.indicator (fun _ => 1)
  let m := P.real A
  let g (i : Fin n) (ω : Ω) := f (sample i ω) - m
  have hf : Measurable f := measurable_const.indicator hA
  have hg (i : Fin n) : Measurable (g i) := (hf.comp (hm i)).sub_const _
  have hmean (i : Fin n) : ∫ ω, f (sample i ω) ∂ν = m := by
    change ∫ ω, ((sample i) ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂ν = m
    rw [integral_indicator_const 1 (hA.preimage (hm i)), smul_eq_mul, mul_one]
    change (ν ((sample i) ⁻¹' A)).toReal = (P A).toReal
    rw [← Measure.map_apply (hm i) hA, hlaw i]
  have hbound (x : X) : f x ∈ Icc (0 : ℝ) 1 := by
    classical
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hsub (i : Fin n) : HasSubgaussianMGF (g i) (1 / 4) ν := by
    have hc := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun ω => f (sample i ω))
      (a := 0) (b := 1) (hf.comp (hm i)).aemeasurable (ae_of_all _ fun ω => hbound _)
    rw [hmean i] at hc
    convert hc using 1
    norm_num
  have hi : iIndepFun g ν :=
    hI.comp (fun _ x => f x - m) (fun _ => hf.sub_const _)
  have hin : iIndepFun (fun i ω => -g i ω) ν :=
    hi.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let u := (n : ℝ) * (2 * samplingRate n)
  have hu : 0 ≤ u := mul_nonneg hn0.le (mul_nonneg two_pos.le (samplingRate_pos hn).le)
  have hsum (ω : Ω) :
      ∑ i, g i ω = (n : ℝ) *
        (empiricalMass Finset.univ (fun i => sample i ω) A - m) := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, empiricalMass]
    change (∑ i, f (sample i ω)) - n * m = n * ((∑ i, f (sample i ω)) / n - m)
    field_simp
  let varianceProxy : ℝ≥0 := ∑ _i : Fin n, (1 / 4 : ℝ≥0)
  have he : Real.exp (-u ^ 2 / (2 * (varianceProxy : ℝ))) = 1 / (n : ℝ) ^ 8 := by
    have hs : varianceProxy = (n : ℝ≥0) * (1 / 4) := by
      simp [varianceProxy, nsmul_eq_mul]
    rw [hs]
    have hlog : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hr := Real.sq_sqrt (div_nonneg hlog hn0.le)
    change Real.exp (-((n : ℝ) * (2 * Real.sqrt (Real.log n / n))) ^ 2 /
      (2 * ((n : ℝ) * (1 / 4)))) = _
    rw [mul_pow, mul_pow, hr]
    rw [show -((n : ℝ) ^ 2 * (2 ^ 2 * (Real.log n / n))) / (2 * (n * (1 / 4))) =
      -(8 * Real.log n) by field_simp; ring]
    rw [Real.exp_neg, show 8 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 8) by
      norm_num [Real.log_pow], Real.exp_log (pow_pos hn0 _), one_div]
  have hplus := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
    hi (fun i _ => hsub i) hu
  have hminus := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
    hin (fun i _ => (hsub i).neg) hu
  have hsubset : {ω | 2 * samplingRate n <
      |empiricalMass Finset.univ (fun i => sample i ω) A - P.real A|} ⊆
      {ω | u ≤ ∑ i, g i ω} ∪ {ω | u ≤ ∑ i, -g i ω} := by
    intro ω hω
    change 2 * samplingRate n < |empiricalMass Finset.univ (fun i => sample i ω) A - m| at hω
    rw [lt_abs] at hω
    rcases hω with h | h
    · left
      change u ≤ ∑ i, g i ω
      rw [hsum]
      exact mul_le_mul_of_nonneg_left h.le hn0.le
    · right
      change u ≤ ∑ i, -g i ω
      rw [Finset.sum_neg_distrib, hsum]
      dsimp [u]
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hn0.le
  refine (measureReal_mono hsubset).trans ((measureReal_union_le _ _).trans ?_)
  rw [he] at hplus hminus
  convert add_le_add hplus hminus using 1
  ring

omit [IsProbabilityMeasure ν] in
lemma failure_of_forall_le {κ : Type*} [Fintype κ] (A : κ → Ω → Prop) :
    ν.real {ω | ¬ ∀ j, A j ω} ≤ ∑ j, ν.real {ω | ¬ A j ω} := by
  have heq : {ω | ¬ ∀ j, A j ω} = ⋃ j, {ω | ¬ A j ω} := by
    ext ω
    simp
  rw [heq]
  exact measureReal_iUnion_fintype_le _

/-- Distribution-free uniform CDF control using lower and upper quantile
    brackets. Both strict and closed sublevel sets are used at grid points. -/
lemma uniformCDF_concentration (hn : 2 ≤ n) (hI : iIndepFun sample ν)
    (hm : ∀ i, Measurable (sample i)) (hlaw : ∀ i, ν.map (sample i) = P)
    {f : X → ℝ} (hf : Measurable f) {a b : ℝ}
    (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) :
    ν.real {ω | ¬ ∀ t, |empiricalMass Finset.univ (fun i => sample i ω)
        {x | f x ≤ t} - scoreCDF P f t| ≤ 3 * samplingRate n} ≤ 4 / (n : ℝ) ^ 7 := by
  let level (j : Fin n) : ℝ := ((j : ℕ) + 1 : ℕ) / (n : ℝ)
  let q (j : Fin n) := oracleCutoff P f (level j)
  let bracket (j : Fin n) (strict : Bool) : Set X :=
    if strict then {x | f x < q j} else {x | f x ≤ q j}
  let good (j : Fin n) (strict : Bool) (ω : Ω) :=
    |empiricalMass Finset.univ (fun i => sample i ω) (bracket j strict) -
      P.real (bracket j strict)| ≤ 2 * samplingRate n
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq (j : Fin n) : level j ≤ scoreCDF P f (q j) ∧ lowerMass P f (q j) ≤ level j := by
    apply quantile_brackets P hf ha hb
    · dsimp [level]
      positivity
    · rw [div_le_one hn0]
      exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hbelow (j : Fin n) (t : ℝ) (ht : level j ≤ scoreCDF P f t) : q j ≤ t := by
    have ht' : t ∈ {u | level j ≤ scoreCDF P f u} := ht
    refine csInf_le (s := {u | level j ≤ scoreCDF P f u}) ?_ ht'
    exact ⟨a, fun u hu => le_of_not_gt fun hau => by
      change level j ≤ scoreCDF P f u at hu
      rw [scoreCDF_zero_of_lt P f ha hau] at hu
      have : 0 < level j := by dsimp [level]; positivity
      exact this.not_ge hu⟩
  have hmain (ω : Ω) (hω : ∀ j s, good j s ω) (t : ℝ) :
      |empiricalMass Finset.univ (fun i => sample i ω)
        {x | f x ≤ t} - scoreCDF P f t| ≤ 3 * samplingRate n := by
    let F := scoreCDF P f t
    let E (s : Set X) := empiricalMass Finset.univ (fun i => sample i ω) s
    let j := ⌊(n : ℝ) * F⌋₊
    have hF : 0 ≤ F := measureReal_nonneg
    have hF' : F ≤ 1 := measureReal_le_one
    have hj₁ : (j : ℝ) ≤ n * F := Nat.floor_le (mul_nonneg hn0.le hF)
    have hj₂ : (n : ℝ) * F < j + 1 := Nat.lt_floor_add_one _
    have hjn : j ≤ n := by exact_mod_cast (show (j : ℝ) ≤ n by nlinarith)
    have hrate := inv_sample_le_rate hn
    have hpos := samplingRate_pos hn
    have hjlo : (j : ℝ) / n ≤ F := (div_le_iff₀ hn0).2 (by linarith)
    have hjhi : F < (j + 1 : ℝ) / n := (lt_div_iff₀ hn0).2 (by linarith)
    have hwidth : (j + 1 : ℝ) / n = (j : ℝ) / n + (n : ℝ)⁻¹ := by
      rw [add_div, one_div]
    change |E {x | f x ≤ t} - F| ≤ _
    apply abs_le.mpr
    constructor
    · by_cases hj : j = 0
      · have hjz : (j : ℝ) = 0 := by exact_mod_cast hj
        rw [hwidth, hjz, zero_div, zero_add] at hjhi
        have hE : 0 ≤ E {x | f x ≤ t} := empiricalMass_nonneg _ _ _
        linarith
      · let i : Fin n := ⟨j - 1, by omega⟩
        have hi : level i = (j : ℝ) / n := by
          have hval : (i : ℕ) + 1 = j := by change j - 1 + 1 = j; omega
          unfold level
          rw [hval]
        have hqt := hbelow i t (by rw [hi]; exact hjlo)
        have hmono : E {x | f x ≤ q i} ≤ E {x | f x ≤ t} :=
          empiricalMass_mono _ _ (fun _ hx => le_trans hx hqt)
        have hg := (abs_le.mp (hω i false)).1
        change -(2 * samplingRate n) ≤ E {x | f x ≤ q i} - scoreCDF P f (q i) at hg
        have hqlo := (hq i).1
        rw [hi] at hqlo
        linarith
    · by_cases hj : j < n
      · let i : Fin n := ⟨j, hj⟩
        have hi : level i = (j + 1 : ℝ) / n := by simp [level, i]
        have htq : t < q i := by
          by_contra! h
          have hqlo := (hq i).1
          rw [hi] at hqlo
          exact hjhi.not_ge (hqlo.trans (scoreCDF_mono P f h))
        have hmono : E {x | f x ≤ t} ≤ E {x | f x < q i} :=
          empiricalMass_mono _ _ (fun _ hx => lt_of_le_of_lt hx htq)
        have hg := (abs_le.mp (hω i true)).2
        change E {x | f x < q i} - lowerMass P f (q i) ≤ 2 * samplingRate n at hg
        have hqhi := (hq i).2
        rw [hi] at hqhi
        linarith
      · have hEq : j = n := by omega
        rw [hEq, div_self hn0.ne'] at hjlo
        have hE : E {x | f x ≤ t} ≤ 1 := empiricalMass_le_one _ _ _
        linarith
  have hsubset : {ω | ¬ ∀ t, |empiricalMass Finset.univ (fun i => sample i ω)
      {x | f x ≤ t} - scoreCDF P f t| ≤ 3 * samplingRate n} ⊆
      {ω | ¬ ∀ i : Fin n × Bool, good i.1 i.2 ω} := by
    intro ω hω h
    exact hω (hmain ω (fun j s => h (j, s)))
  refine (measureReal_mono hsubset).trans ((failure_of_forall_le _).trans ?_)
  calc
    _ ≤ ∑ _i : Fin n × Bool, 2 / (n : ℝ) ^ 8 := by
      apply Finset.sum_le_sum
      intro ⟨j, s⟩ _
      have hbr : MeasurableSet (bracket j s) := by
        cases s <;> simp [bracket, measurableSet_le hf measurable_const,
          measurableSet_lt hf measurable_const]
      simpa only [good, not_le] using indicator_concentration hn hI hm hlaw hbr
    _ = 4 / (n : ℝ) ^ 7 := by
      simp [nsmul_eq_mul]
      field_simp
      ring

end Concentration

section Population

variable {K : ℕ}

/-- The paper's positive class probabilities and conditional feature laws. -/
structure Population (X : Type*) [MeasurableSpace X] (K : ℕ) where
  prior : Fin K → ℝ
  conditional : Fin K → Measure X
  prior_pos : ∀ y, 0 < prior y
  prior_sum : ∑ y, prior y = 1
  probability : ∀ y, IsProbabilityMeasure (conditional y)

attribute [instance] Population.probability

def Population.joint (M : Population X K) : Measure (X × Fin K) :=
  ∑ y, ENNReal.ofReal (M.prior y) • (M.conditional y).map (fun x => (x, y))

lemma Population.joint_mass (M : Population X K) (A : Set (X × Fin K)) :
    M.joint.real A = ∑ y, M.prior y * (M.conditional y).real {x | (x, y) ∈ A} := by
  have hembed (y : Fin K) : MeasurableEmbedding (fun x : X => (x, y)) :=
    measurableEmbedding_prod_mk_right y
  unfold Population.joint Measure.real
  rw [Measure.finset_sum_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Measure.smul_apply, smul_eq_mul, (hembed y).map_apply,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.prior_pos y).le]
    rfl
  · intro y _
    rw [Measure.smul_apply, smul_eq_mul, (hembed y).map_apply]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

instance Population.joint_probability (M : Population X K) : IsProbabilityMeasure M.joint := by
  have h := M.joint_mass univ
  simp only [mem_univ, setOf_true, probReal_univ, mul_one, M.prior_sum] at h
  refine ⟨?_⟩
  have hf : M.joint univ ≠ ∞ := fun ht => by
    simp [Measure.real, ht] at h
  rw [← ENNReal.ofReal_toReal hf]
  simpa only [ENNReal.ofReal_one] using congrArg ENNReal.ofReal h

lemma Population.classes_pos (M : Population X K) : 0 < K := by
  by_contra! h
  have hz : K = 0 := by omega
  subst K
  simpa using M.prior_sum

/-- A version of the conditional probability p(y|x), specified by the
    defining integration identity against the feature marginal. -/
structure Posterior (M : Population X K) where
  score : Fin K → X → ℝ
  measurable : ∀ y, Measurable (score y)
  unit_interval : ∀ y x, score y x ∈ Icc (0 : ℝ) 1
  conditional_probability : ∀ y (A : Set X), MeasurableSet A →
    (∫ x in A, score y x ∂(M.joint.map Prod.fst)) =
      M.prior y * (M.conditional y).real A

def labelledScore (p : Fin K → X → ℝ) (z : X × Fin K) : ℝ := p z.2 z.1

lemma measurable_labelledScore {p : Fin K → X → ℝ} (hp : ∀ y, Measurable (p y)) :
    Measurable (labelledScore p) := by
  intro B hB
  have heq : labelledScore p ⁻¹' B = ⋃ y, (p y ⁻¹' B) ×ˢ ({y} : Set (Fin K)) := by
    ext z
    simp [labelledScore, eq_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun y => (hp y hB).prod (measurableSet_singleton y)

lemma mixture_scoreCDF (M : Population X K) {p : Fin K → X → ℝ}
    (t : ℝ) :
    scoreCDF M.joint (labelledScore p) t =
      ∑ y, M.prior y * scoreCDF (M.conditional y) (p y) t :=
  M.joint_mass _

lemma mixture_density (d : DensityConstants) (M : Population X K)
    {p : Fin K → X → ℝ} {t : ℝ}
    (hd : ∀ y, DensityCondition d (scoreCDF (M.conditional y) (p y)) t) :
    DensityCondition d (scoreCDF M.joint (labelledScore p)) t := by
  intro s hs
  let D (y : Fin K) :=
    scoreCDF (M.conditional y) (p y) (t + s) - scoreCDF (M.conditional y) (p y) t
  have hsum : scoreCDF M.joint (labelledScore p) (t + s) -
      scoreCDF M.joint (labelledScore p) t = ∑ y, M.prior y * D y := by
    simp only [D, mixture_scoreCDF M, mul_sub, Finset.sum_sub_distrib]
  have hnorm : |∑ y, M.prior y * D y| = ∑ y, M.prior y * |D y| := by
    rcases le_total 0 s with h | h
    · have hD (y) : 0 ≤ D y :=
        sub_nonneg.mpr (scoreCDF_mono (M.conditional y) (p y) (by linarith))
      simp only [abs_of_nonneg (Finset.sum_nonneg (fun y _ =>
        mul_nonneg (M.prior_pos y).le (hD y))), abs_of_nonneg (hD _)]
    · have hD (y) : D y ≤ 0 :=
        sub_nonpos.mpr (scoreCDF_mono (M.conditional y) (p y) (by linarith))
      rw [abs_of_nonpos (Finset.sum_nonpos (fun y _ =>
        mul_nonpos_of_nonneg_of_nonpos (M.prior_pos y).le (hD y))), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [abs_of_nonpos (hD y), mul_neg]
  rw [hsum, hnorm]
  constructor
  · calc
      _ = ∑ y, M.prior y * (d.lower * |s| ^ d.exponent) := by
        rw [← Finset.sum_mul, M.prior_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hd y s hs).1 (M.prior_pos y).le
  · calc
      _ ≤ ∑ y, M.prior y * (d.upper * |s| ^ d.exponent) := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hd y s hs).2 (M.prior_pos y).le
      _ = _ := by rw [← Finset.sum_mul, M.prior_sum, one_mul]

lemma labelled_region_symmDiff (M : Population X K) {p q : Fin K → X → ℝ}
    (t u : ℝ) :
    M.joint.real (region (labelledScore q) u ∆ region (labelledScore p) t) =
      ∑ y, M.prior y * (M.conditional y).real (region (q y) u ∆ region (p y) t) :=
  M.joint_mass _

end Population

section StratifiedSample

variable {K n : ℕ}

def classIndices (z : Fin n → X × Fin K) (y : Fin K) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (z i).2 = y)

def empiricalPrior (z : Fin n → X × Fin K) (y : Fin K) : ℝ :=
  ((classIndices z y).card : ℝ) / n

def classEmpiricalCDF (z : Fin n → X × Fin K) (p : Fin K → X → ℝ)
    (y : Fin K) (t : ℝ) : ℝ :=
  empiricalCDF (classIndices z y) (fun i => p y (z i).1) t

omit [MeasurableSpace X] in
lemma weighted_classEmpiricalCDF (z : Fin n → X × Fin K) (p : Fin K → X → ℝ)
    (y : Fin K) (t : ℝ) :
    empiricalPrior z y * classEmpiricalCDF z p y t =
      empiricalMass Finset.univ z {v | v.2 = y ∧ p y v.1 ≤ t} := by
  classical
  let S := classIndices z y
  let f (i : Fin n) := (Iic t).indicator (fun _ => (1 : ℝ)) (p y (z i).1)
  have hsum : (∑ i ∈ S, f i) =
      ∑ i, {v : X × Fin K | v.2 = y ∧ p y v.1 ≤ t}.indicator (fun _ => (1 : ℝ)) (z i) := by
    dsimp only [S, classIndices]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : (z i).2 = y <;> by_cases hp : p y (z i).1 ≤ t <;> simp [f, hy, hp]
  by_cases hS : S.Nonempty
  · have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
    change (S.card : ℝ) / n * empiricalTailCDF S (fun i => p y (z i).1) (Iic t) = _
    rw [empiricalTailCDF, if_pos hS]
    change (S.card : ℝ) / n * ((∑ i ∈ S, f i) / S.card) = _
    rw [hsum]
    simp only [empiricalMass, Finset.card_univ, Fintype.card_fin]
    by_cases hn : n = 0
    · simp [hn]
    · field_simp [Nat.cast_ne_zero.mpr hn]
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (S.card : ℝ) / n * empiricalTailCDF S (fun i => p y (z i).1) (Iic t) = _
    unfold empiricalMass
    rw [← hsum, he]
    simp

omit [MeasurableSpace X] in
lemma mixture_empiricalCDF (z : Fin n → X × Fin K) (p : Fin K → X → ℝ)
    (hn : 0 < n) (t : ℝ) :
    empiricalCDF Finset.univ (labelledScore p ∘ z) t =
      ∑ y, empiricalPrior z y * classEmpiricalCDF z p y t := by
  classical
  have hU : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp only [weighted_classEmpiricalCDF, empiricalCDF, empiricalTailCDF, if_pos hU,
    empiricalMass, Finset.card_univ, Fintype.card_fin, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y = (z i).2)]
  · simp only [Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton]
    have hzero : (∑ y ∈ Finset.univ with y ≠ (z i).2,
        {v : X × Fin K | v.2 = y ∧ p y v.1 ≤ t}.indicator (fun _ => (1 : ℝ)) (z i)) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hne : (z i).2 ≠ y := Ne.symm (Finset.mem_filter.mp hy).2
      simp [hne]
    rw [hzero, add_zero]
    by_cases ht : p (z i).2 (z i).1 ≤ t <;> simp [labelledScore, ht]

/-- Masking by a score above one realizes the class sub-CDF as a joint CDF
    at every threshold below the mask. -/
def maskedScore (p : Fin K → X → ℝ) (y : Fin K) (v : X × Fin K) : ℝ :=
  if v.2 = y then p y v.1 else 2

lemma measurable_maskedScore {p : Fin K → X → ℝ} (hp : ∀ y, Measurable (p y))
    (y : Fin K) : Measurable (maskedScore p y) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((hp y).comp measurable_fst) measurable_const

omit [MeasurableSpace X] in
lemma maskedScore_set {p : Fin K → X → ℝ} {y : Fin K} {t : ℝ} (ht : t < 2) :
    {v | maskedScore p y v ≤ t} = {v | v.2 = y ∧ p y v.1 ≤ t} := by
  ext v
  by_cases h : v.2 = y <;> simp [maskedScore, h, ht.not_ge]

lemma maskedScoreCDF (M : Population X K) {p : Fin K → X → ℝ}
    (y : Fin K) {t : ℝ} (ht : t < 2) :
    scoreCDF M.joint (maskedScore p y) t =
      M.prior y * scoreCDF (M.conditional y) (p y) t := by
  classical
  unfold scoreCDF
  rw [M.joint_mass _]
  have heq (j : Fin K) : {x | maskedScore p y (x, j) ≤ t} =
      if j = y then {x | p y x ≤ t} else ∅ := by
    by_cases hj : j = y <;> simp [maskedScore, hj, ht.not_ge]
  calc
    _ = ∑ j, if j = y then M.prior j * (M.conditional j).real {x | p y x ≤ t} else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = y <;> simp [heq, hj]
    _ = _ := by simp

omit [MeasurableSpace X] in
lemma empirical_prior_eq_weighted_at_one (z : Fin n → X × Fin K) (p : Fin K → X → ℝ)
    (hp : ∀ y x, p y x ≤ 1) (y : Fin K) :
    empiricalPrior z y * classEmpiricalCDF z p y 1 = empiricalPrior z y := by
  rw [weighted_classEmpiricalCDF]
  unfold empiricalMass empiricalPrior classIndices
  rw [← Finset.sum_boole]
  simp only [Finset.card_univ, Fintype.card_fin]
  have heq : {v : X × Fin K | v.2 = y ∧ p y v.1 ≤ 1} = {v | v.2 = y} := by
    ext v
    simp [hp]
  rw [heq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hy : (z i).2 = y <;> simp [hy]

omit [MeasurableSpace X] in
lemma classEmpiricalCDF_le_one_eq (z : Fin n → X × Fin K) (p : Fin K → X → ℝ)
    (hp : ∀ y x, p y x ≤ 1) (y : Fin K) {t : ℝ} (ht : 1 ≤ t) :
    classEmpiricalCDF z p y t = 1 := by
  unfold classEmpiricalCDF empiricalCDF empiricalTailCDF
  split
  · rename_i hS
    have heq : empiricalMass (classIndices z y) (fun i => p y (z i).1) (Iic t) =
        empiricalMass (classIndices z y) (fun i => p y (z i).1) univ := by
      unfold empiricalMass
      simp [(fun i => (hp y (z i).1).trans ht)]
    rw [heq, empiricalMass_univ _ _ hS]
  · exact indicator_of_mem (mem_Iic.mpr (zero_le_one.trans ht)) _

end StratifiedSample

section GoodEvent

variable {K n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- The i.i.d. sample of joint feature-label observations in §4. -/
structure TrainingSample (ν : Measure Ω) (M : Population X K) (n : ℕ) where
  draw : Fin n → Ω → X × Fin K
  measurable : ∀ i, Measurable (draw i)
  law : ∀ i, ν.map (draw i) = M.joint
  independent : iIndepFun draw ν

def EmpiricalEvent (M : Population X K) (p : Fin K → X → ℝ)
    (z : Fin n → X × Fin K) : Prop :=
  ∀ y t, |empiricalMass Finset.univ z {v | maskedScore p y v ≤ t} -
      scoreCDF M.joint (maskedScore p y) t| ≤ 3 * samplingRate n

lemma empirical_event_probability (M : Population X K) (p : Posterior M)
    (S : TrainingSample ν M n) (hn : 2 ≤ n) (hKn : K ≤ n) :
    ν.real {ω | ¬ EmpiricalEvent M p.score (fun i => S.draw i ω)} ≤ (n : ℝ)⁻¹ := by
  have hny : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hy (y : Fin K) := uniformCDF_concentration hn S.independent S.measurable S.law
    (measurable_maskedScore p.measurable y)
    (a := 0) (b := 2)
    (fun v => by
      unfold maskedScore
      split
      · exact (p.unit_interval y v.1).1
      · norm_num)
    (fun v => by
      unfold maskedScore
      split
      · exact (p.unit_interval y v.1).2.trans (by norm_num)
      · exact le_rfl)
  refine (failure_of_forall_le (ν := ν) _).trans ?_
  calc
    _ ≤ ∑ _y : Fin K, 4 / (n : ℝ) ^ 7 := Finset.sum_le_sum fun y _ => hy y
    _ = (K : ℝ) * (4 / (n : ℝ) ^ 7) := by simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) * (4 / (n : ℝ) ^ 7) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hKn) (by positivity)
    _ ≤ (n : ℝ)⁻¹ := by
      have hpow : 4 ≤ (n : ℝ) ^ 5 := (by norm_num : (4 : ℝ) ≤ 2 ^ 5).trans
        (pow_le_pow_left₀ (by norm_num) hny 5)
      rw [← one_div]
      apply (le_div_iff₀ hn0).2
      rw [show (n : ℝ) * (4 / (n : ℝ) ^ 7) * n =
        ((n : ℝ) ^ 2 * 4) / (n : ℝ) ^ 7 by ring]
      apply (div_le_iff₀ (pow_pos hn0 7)).2
      rw [one_mul]
      calc
        (n : ℝ) ^ 2 * 4 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 5 := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
        _ = _ := by ring

lemma weighted_cdf_deviation (M : Population X K) (p : Posterior M)
    {z : Fin n → X × Fin K} (h : EmpiricalEvent M p.score z)
    (y : Fin K) (t : ℝ) :
    |empiricalPrior z y * classEmpiricalCDF z p.score y t -
      M.prior y * scoreCDF (M.conditional y) (p.score y) t| ≤ 3 * samplingRate n := by
  have hsmall (u : ℝ) (hu : u ≤ 1) :
      |empiricalPrior z y * classEmpiricalCDF z p.score y u -
        M.prior y * scoreCDF (M.conditional y) (p.score y) u| ≤ 3 * samplingRate n := by
    have hu' : u < 2 := by linarith
    have h' := h y u
    rw [maskedScore_set hu', maskedScoreCDF M y hu',
      ← weighted_classEmpiricalCDF z p.score y u] at h'
    exact h'
  by_cases ht : t ≤ 1
  · exact hsmall t ht
  · have hp (x : X) := (p.unit_interval y x).2
    have hp' (j : Fin K) (x : X) := (p.unit_interval j x).2
    have h' := hsmall 1 le_rfl
    simpa only [classEmpiricalCDF_le_one_eq z p.score hp' y le_rfl,
      scoreCDF_one_of_le _ _ hp le_rfl,
      classEmpiricalCDF_le_one_eq z p.score hp' y (le_of_not_ge ht),
      scoreCDF_one_of_le _ _ hp (le_of_not_ge ht)] using h'

lemma prior_deviation (M : Population X K) (p : Posterior M)
    {z : Fin n → X × Fin K} (h : EmpiricalEvent M p.score z) (y : Fin K) :
    |empiricalPrior z y - M.prior y| ≤ 3 * samplingRate n := by
  have hd := weighted_cdf_deviation M p h y 1
  rwa [empirical_prior_eq_weighted_at_one z p.score (fun y x => (p.unit_interval y x).2),
    scoreCDF_one_of_le _ _ (fun x => (p.unit_interval y x).2) le_rfl, mul_one] at hd

lemma conditional_cdf_deviation (M : Population X K) (p : Posterior M)
    {z : Fin n → X × Fin K} (h : EmpiricalEvent M p.score z) (y : Fin K) (t : ℝ) :
    |classEmpiricalCDF z p.score y t - scoreCDF (M.conditional y) (p.score y) t| ≤
      (6 / M.prior y) * samplingRate n := by
  let E := classEmpiricalCDF z p.score y t
  let F := scoreCDF (M.conditional y) (p.score y) t
  let w := M.prior y
  let v := empiricalPrior z y
  have hw : 0 < w := M.prior_pos y
  have hE₁ : 0 ≤ E := empiricalCDF_nonneg _ _ _
  have hE₂ : E ≤ 1 := empiricalCDF_le_one _ _ _
  have h1 : |v * E - w * F| ≤ 3 * samplingRate n := weighted_cdf_deviation M p h y t
  have h2 : |w - v| ≤ 3 * samplingRate n := by
    rw [abs_sub_comm]
    exact prior_deviation M p h y
  have h3 : |(w - v) * E| ≤ 3 * samplingRate n := by
    rw [abs_mul, abs_of_nonneg hE₁]
    exact (mul_le_of_le_one_right (abs_nonneg _) hE₂).trans h2
  have heq : w * (E - F) = (v * E - w * F) + (w - v) * E := by ring
  have hbound : w * |E - F| ≤ 6 * samplingRate n := by
    calc
      w * |E - F| = |w * (E - F)| := by rw [abs_mul, abs_of_nonneg hw.le]
      _ ≤ _ := by
        rw [heq]
        linarith [abs_add_le (v * E - w * F) ((w - v) * E)]
  change |E - F| ≤ 6 / w * samplingRate n
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hw).2 (by simpa [mul_comm] using hbound)

lemma pooled_cdf_deviation (M : Population X K) (p : Posterior M)
    {z : Fin n → X × Fin K} (hn : 0 < n) (h : EmpiricalEvent M p.score z) (t : ℝ) :
    |empiricalCDF Finset.univ (labelledScore p.score ∘ z) t -
        scoreCDF M.joint (labelledScore p.score) t| ≤ 3 * (K : ℝ) * samplingRate n := by
  rw [mixture_empiricalCDF z p.score hn, mixture_scoreCDF M, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _y : Fin K, 3 * samplingRate n :=
      Finset.sum_le_sum fun y _ => weighted_cdf_deviation M p h y t
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Assumption (4), expressed via an extended-real supremum. -/
def SupNormCondition (ν : Measure Ω) (p : Fin K → X → ℝ)
    (q : Ω → Fin K → X → ℝ) (ε δ : ℝ) : Prop :=
  ∀ y, ν.real {ω | ENNReal.ofReal ε ≤ ⨆ x, ENNReal.ofReal |q ω y x - p y x|} ≤ δ

def FitEvent (p : Fin K → X → ℝ) (q : Fin K → X → ℝ) (ε : ℝ) : Prop :=
  ∀ y x, |q y x - p y x| ≤ ε

omit [MeasurableSpace X] in
lemma fit_event_probability {p : Fin K → X → ℝ} {q : Ω → Fin K → X → ℝ}
    {ε δ : ℝ} (h : SupNormCondition ν p q ε δ) :
    ν.real {ω | ¬ FitEvent p (q ω) ε} ≤ (K : ℝ) * δ := by
  refine (failure_of_forall_le (ν := ν) _).trans ?_
  calc
    _ ≤ ∑ _y : Fin K, δ := by
      apply Finset.sum_le_sum
      intro y _
      refine (measureReal_mono (s₂ := {ω | ENNReal.ofReal ε ≤
        ⨆ x, ENNReal.ofReal |q ω y x - p y x|}) ?_).trans (h y)
      intro ω hω
      obtain ⟨x, hx⟩ := not_forall.mp hω
      exact (ENNReal.ofReal_le_ofReal (le_of_not_ge hx)).trans
        (le_iSup (fun x => ENNReal.ofReal |q ω y x - p y x|) x)
    _ = _ := by simp [nsmul_eq_mul]

/-- A measurable event witnessing the quoted lower bound on probability. -/
def WithProbabilityAtLeast (ν : Measure Ω) (a : ℝ) (good : Ω → Prop) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ a ≤ ν.real E ∧ ∀ ω ∈ E, good ω

lemma probability_of_failure_bound {a : ℝ} {good : Ω → Prop}
    (h : ν.real {ω | ¬ good ω} ≤ a) : WithProbabilityAtLeast ν (1 - a) good := by
  let B := toMeasurable ν {ω | ¬ good ω}
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hBmass : ν.real B ≤ a := by
    simpa only [B, Measure.real_def, measure_toMeasurable] using h
  refine ⟨Bᶜ, hB.compl, ?_, ?_⟩
  · rw [measureReal_compl hB, probReal_univ]
    linarith
  · intro ω hω
    exact not_not.mp fun hbad => hω (subset_toMeasurable _ _ hbad)

lemma probability_on_good_event {A B good : Ω → Prop} {a b : ℝ}
    (hA : ν.real {ω | ¬ A ω} ≤ a) (hB : ν.real {ω | ¬ B ω} ≤ b)
    (h : ∀ ω, A ω → B ω → good ω) :
    WithProbabilityAtLeast ν (1 - a - b) good := by
  have hsub : {ω | ¬ good ω} ⊆ {ω | ¬ A ω} ∪ {ω | ¬ B ω} := by
    intro ω hw
    change ¬ good ω at hw
    change ¬ A ω ∨ ¬ B ω
    by_cases ha : A ω
    · exact Or.inr fun hb => hw (h ω ha hb)
    · exact Or.inl ha
  rw [sub_sub]
  apply probability_of_failure_bound
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hA hB))

end GoodEvent

section Result

variable {K n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

def classCutoff (M : Population X K) (p : Fin K → X → ℝ)
    (α : Fin K → ℝ) (y : Fin K) : ℝ :=
  oracleCutoff (M.conditional y) (p y) (α y)

def totalCutoff (M : Population X K) (p : Fin K → X → ℝ) (α : ℝ) : ℝ :=
  oracleCutoff M.joint (labelledScore p) α

def oracleClassRegion (M : Population X K) (p : Fin K → X → ℝ)
    (α : Fin K → ℝ) (y : Fin K) : Set X :=
  region (p y) (classCutoff M p α y)

def plugInClassRegion (z : Fin n → X × Fin K) (q : Fin K → X → ℝ)
    (α : Fin K → ℝ) (y : Fin K) : Set X :=
  region (q y) (empiricalCutoff (classIndices z y) (fun i => q y (z i).1) (α y))

def oracleTotalRegion (M : Population X K) (p : Fin K → X → ℝ) (α : ℝ) : Set (X × Fin K) :=
  region (labelledScore p) (totalCutoff M p α)

def plugInTotalRegion (z : Fin n → X × Fin K) (q : Fin K → X → ℝ)
    (α : ℝ) : Set (X × Fin K) :=
  region (labelledScore q) (empiricalCutoff Finset.univ (labelledScore q ∘ z) α)

def classScale (M : Population X K) : ℝ :=
  K + ∑ y, 6 / M.prior y

def classRateConstant (d : DensityConstants) (M : Population X K) : ℝ :=
  max (classScale M) (rateConstant d * max 1 (classScale M))

def totalRateConstant (d : DensityConstants) : ℝ :=
  max 1 (rateConstant d * 3)

lemma classes_le_classScale (M : Population X K) : (K : ℝ) ≤ classScale M :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun y _ =>
    div_nonneg (by norm_num) (M.prior_pos y).le

lemma inverse_prior_le_classScale (M : Population X K) (y : Fin K) :
    6 / M.prior y ≤ classScale M := by
  have hy : 6 / M.prior y ≤ ∑ j, 6 / M.prior j :=
    Finset.single_le_sum (fun j _ => div_nonneg (by norm_num) (M.prior_pos j).le)
      (Finset.mem_univ y)
  exact hy.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

lemma one_le_classes_mul_samplingRate (hn : 2 ≤ n) (hKn : n ≤ K) :
    1 ≤ (K : ℝ) * samplingRate n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc
    1 = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn0.ne').symm
    _ ≤ (n : ℝ) * samplingRate n :=
      mul_le_mul_of_nonneg_left (inv_sample_le_rate hn) hn0.le
    _ ≤ (K : ℝ) * samplingRate n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hKn) (samplingRate_pos hn).le

lemma trivial_probability {a : ℝ} {good : Ω → Prop} (ha : a ≤ 1) (h : ∀ ω, good ω) :
    WithProbabilityAtLeast ν a good :=
  ⟨univ, MeasurableSet.univ, by rwa [probReal_univ], fun ω _ => h ω⟩

omit [IsProbabilityMeasure ν] in
lemma vacuous_probability {a : ℝ} {good : Ω → Prop} (ha : a ≤ 0) :
    WithProbabilityAtLeast ν a good :=
  ⟨∅, MeasurableSet.empty, by simpa using ha, by simp⟩

/-- The class-specific assertion of Theorem 14, under (4) and (5). -/
theorem theorem14_class_specific (d : DensityConstants) (M : Population X K)
    (p : Posterior M) (S : TrainingSample ν M n) (hn : 0 < n)
    (q : Ω → Fin K → X → ℝ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h4 : SupNormCondition ν p.score q ε δ)
    (α : Fin K → ℝ) (hα : ∀ y, α y ∈ Ioo (0 : ℝ) 1)
    (h5 : ∀ y, DensityCondition d (scoreCDF (M.conditional y) (p.score y))
      (classCutoff M p.score α y)) :
    WithProbabilityAtLeast ν (1 - (K : ℝ) * δ - (n : ℝ)⁻¹)
      (fun ω => ∀ y, (M.conditional y).real
        (plugInClassRegion (fun i => S.draw i ω) (q ω) α y ∆
          oracleClassRegion M p.score α y) ≤
        classRateConstant d M * (ε ^ d.exponent + samplingRate n)) := by
  have hδK : 0 ≤ (K : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
  by_cases hn₂ : 2 ≤ n
  · by_cases hKn : K ≤ n
    · refine probability_on_good_event (fit_event_probability h4)
        (empirical_event_probability M p S hn₂ hKn) ?_
      intro ω hfit hevent y
      let z (i : Fin n) := S.draw i ω
      let η := (6 / M.prior y) * samplingRate n
      have hη : 0 < η :=
        mul_pos (div_pos (by norm_num) (M.prior_pos y)) (samplingRate_pos hn₂)
      have hcal := oracle_calibrated d (M.conditional y) (p.measurable y)
        (fun x => (p.unit_interval y x).1) (fun x => (p.unit_interval y x).2)
        (hα y).1 (hα y).2.le (h5 y)
      have hbound := plugIn_error_bound d (classIndices z y)
        (fun i => p.score y (z i).1) (fun i => q ω y (z i).1)
        (M.conditional y) (p.measurable y)
        (scoreCDF_mono (M.conditional y) (p.score y)) (h5 y) hcal (h5 y)
        hε hη (fun i _ => hfit y (z i).1)
        (conditional_cdf_deviation M p hevent y) (hfit y)
      refine hbound.trans ?_
      have hr := (samplingRate_pos hn₂).le
      have hc := (rateConstant_pos d).le
      have hεγ := Real.rpow_nonneg hε d.exponent
      have hnom : ε ^ d.exponent + η ≤ max 1 (classScale M) *
          (ε ^ d.exponent + samplingRate n) := by
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left hεγ (le_max_left _ _))
          (mul_le_mul_of_nonneg_right
            ((inverse_prior_le_classScale M y).trans (le_max_right _ _)) hr)
      exact (mul_le_mul_of_nonneg_left hnom hc).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hεγ hr))
    · have hninv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
      apply trivial_probability (by linarith)
      intro ω y
      apply measureReal_le_one.trans
      have hr := (samplingRate_pos hn₂).le
      have hC : (K : ℝ) ≤ classRateConstant d M :=
        (classes_le_classScale M).trans (le_max_left _ _)
      exact (one_le_classes_mul_samplingRate hn₂ (le_of_not_ge hKn)).trans
        (mul_le_mul hC (le_add_of_nonneg_left (Real.rpow_nonneg hε _)) hr
          ((Nat.cast_nonneg K).trans hC))
  · have he : n = 1 := by omega
    apply vacuous_probability
    simpa [he] using (show 1 - (K : ℝ) * δ - (1 : ℝ)⁻¹ ≤ 0 by norm_num; linarith)

/-- The total-coverage assertion of Theorem 14, under (4) and (6). The
    constant depends only on the density constants. -/
theorem theorem14_total (d : DensityConstants) (M : Population X K)
    (p : Posterior M) (S : TrainingSample ν M n) (hn : 0 < n)
    (q : Ω → Fin K → X → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h4 : SupNormCondition ν p.score q ε δ)
    (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (h6 : ∀ y, DensityCondition d (scoreCDF (M.conditional y) (p.score y))
      (totalCutoff M p.score α)) :
    WithProbabilityAtLeast ν (1 - (K : ℝ) * δ - (n : ℝ)⁻¹)
      (fun ω => M.joint.real
        (plugInTotalRegion (fun i => S.draw i ω) (q ω) α ∆ oracleTotalRegion M p.score α) ≤
        totalRateConstant d * (ε ^ d.exponent + (K : ℝ) * samplingRate n)) := by
  have hδK : 0 ≤ (K : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
  by_cases hn₂ : 2 ≤ n
  · by_cases hKn : K ≤ n
    · refine probability_on_good_event (fit_event_probability h4)
        (empirical_event_probability M p S hn₂ hKn) ?_
      intro ω hfit hevent
      let z (i : Fin n) := S.draw i ω
      let η := 3 * (K : ℝ) * samplingRate n
      let t := totalCutoff M p.score α
      let u := empiricalCutoff Finset.univ (labelledScore (q ω) ∘ z) α
      have hK : (0 : ℝ) < K := Nat.cast_pos.mpr M.classes_pos
      have hη : 0 < η := mul_pos (mul_pos (by norm_num) hK) (samplingRate_pos hn₂)
      have hm := mixture_density d M h6
      have hcal := oracle_calibrated d M.joint (measurable_labelledScore p.measurable)
        (fun v => (p.unit_interval v.2 v.1).1) (fun v => (p.unit_interval v.2 v.1).2)
        hα.1 hα.2.le hm
      have hbound (y : Fin K) := plugIn_error_bound d Finset.univ
        (labelledScore p.score ∘ z) (labelledScore (q ω) ∘ z)
        (M.conditional y) (p.measurable y)
        (scoreCDF_mono M.joint (labelledScore p.score)) hm hcal (h6 y)
        hε hη (fun i _ => hfit (z i).2 (z i).1) (pooled_cdf_deviation M p hn hevent)
        (hfit y)
      change M.joint.real (region (labelledScore (q ω)) u ∆ region (labelledScore p.score) t) ≤ _
      rw [labelled_region_symmDiff M]
      have hsum := calc
        _ ≤ ∑ y, M.prior y * (rateConstant d * (ε ^ d.exponent + η)) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbound y) (M.prior_pos y).le
        _ = _ := by rw [← Finset.sum_mul, M.prior_sum, one_mul]
      refine hsum.trans ?_
      have hεγ := Real.rpow_nonneg hε d.exponent
      have hr := mul_nonneg hK.le (samplingRate_pos hn₂).le
      have hnom : ε ^ d.exponent + η ≤ 3 * (ε ^ d.exponent + (K : ℝ) * samplingRate n) := by
        unfold η
        linarith
      exact (mul_le_mul_of_nonneg_left hnom (rateConstant_pos d).le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hεγ hr))
    · have hninv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
      apply trivial_probability (by linarith)
      intro ω
      apply measureReal_le_one.trans
      have hrate := one_le_classes_mul_samplingRate hn₂ (le_of_not_ge hKn)
      have hεγ := Real.rpow_nonneg hε d.exponent
      have hC : 1 ≤ totalRateConstant d := le_max_left _ _
      exact (hrate.trans (le_add_of_nonneg_left hεγ)).trans
        (le_mul_of_one_le_left (by linarith) hC)
  · have he : n = 1 := by omega
    apply vacuous_probability
    simpa [he] using (show 1 - (K : ℝ) * δ - (1 : ℝ)⁻¹ ≤ 0 by norm_num; linarith)

/-- Theorem 14, with both class-specific and total coverage and explicit
    constants uniform in the sample size. -/
theorem theorem14 (d : DensityConstants) (M : Population X K)
    (p : Posterior M) (S : TrainingSample ν M n) (hn : 0 < n)
    (q : Ω → Fin K → X → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h4 : SupNormCondition ν p.score q ε δ) :
    (∀ α : Fin K → ℝ, (∀ y, α y ∈ Ioo (0 : ℝ) 1) →
      (∀ y, DensityCondition d (scoreCDF (M.conditional y) (p.score y))
        (classCutoff M p.score α y)) →
      WithProbabilityAtLeast ν (1 - (K : ℝ) * δ - (n : ℝ)⁻¹)
        (fun ω => ∀ y, (M.conditional y).real
          (plugInClassRegion (fun i => S.draw i ω) (q ω) α y ∆ oracleClassRegion M p.score α y) ≤
          classRateConstant d M * (ε ^ d.exponent + samplingRate n))) ∧
    (∀ α : ℝ, α ∈ Ioo (0 : ℝ) 1 →
      (∀ y, DensityCondition d (scoreCDF (M.conditional y) (p.score y))
        (totalCutoff M p.score α)) →
      WithProbabilityAtLeast ν (1 - (K : ℝ) * δ - (n : ℝ)⁻¹)
        (fun ω => M.joint.real
          (plugInTotalRegion (fun i => S.draw i ω) (q ω) α ∆ oracleTotalRegion M p.score α) ≤
          totalRateConstant d * (ε ^ d.exponent + (K : ℝ) * samplingRate n))) :=
  ⟨theorem14_class_specific d M p S hn q hε hδ h4,
    theorem14_total d M p S hn q hε hδ h4⟩

end Result

end SetValuedClassifiers

#print axioms SetValuedClassifiers.theorem14
#print axioms SetValuedClassifiers.theorem14_class_specific
#print axioms SetValuedClassifiers.theorem14_total
