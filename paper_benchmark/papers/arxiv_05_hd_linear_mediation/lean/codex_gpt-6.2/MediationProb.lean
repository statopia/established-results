import MediationBase

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

lemma pconv_pullback {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ξ n)] {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ξ n)}
    {T : ∀ n, Ω n → Ξ n} (hm : ∀ n, Measurable (T n)) (hlaw : ∀ n, (μ n).map (T n) = ν n)
    {X : ∀ n, Ξ n → ℝ} (hx : ∀ n, Measurable (X n)) {a : ℝ}
    (h : PConv ν X a) : PConv μ (fun n ω => X n (T n ω)) a := by
  intro ε hε
  convert h ε hε using 1
  funext n
  rw [← hlaw n, Measure.map_apply (hm n) (measurableSet_le measurable_const ((hx n).sub_const a).abs)]
  rfl

lemma GaussianLimit.pullback {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ξ n)] {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ξ n)}
    {T : ∀ n, Ω n → Ξ n} (hm : ∀ n, Measurable (T n)) (hlaw : ∀ n, (μ n).map (T n) = ν n)
    {X : ∀ n, Ξ n → ℝ} (hx : ∀ n, Measurable (X n)) {a : ℝ}
    (h : GaussianLimit ν X a) : GaussianLimit μ (fun n ω => X n (T n ω)) a := by
  refine ⟨h.1, ?_⟩
  intro t t₀ ht
  convert h.2 t t₀ ht using 1
  funext n
  unfold cf
  rw [← hlaw n]
  exact (integral_map (hm n).aemeasurable (((measurable_cexpR (t n)).comp (hx n)).aestronglyMeasurable)).symm

lemma pconv_fst {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ξ n)] {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ξ n)}
    [∀ n, IsProbabilityMeasure (ν n)] {X : ∀ n, Ω n → ℝ} (hx : ∀ n, Measurable (X n))
    {a : ℝ} (h : PConv μ X a) :
    PConv (fun n => (μ n).prod (ν n)) (fun n z => X n z.1) a :=
  pconv_pullback (fun _ => measurable_fst) (fun _ => by simp) hx h

lemma pconv_snd {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ξ n)] {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ξ n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] {X : ∀ n, Ξ n → ℝ} (hx : ∀ n, Measurable (X n))
    {a : ℝ} (h : PConv ν X a) :
    PConv (fun n => (μ n).prod (ν n)) (fun n z => X n z.2) a :=
  pconv_pullback (fun _ => measurable_snd) (fun _ => by simp) hx h

lemma GaussianLimit.fst {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ξ n)] {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ξ n)}
    [∀ n, IsProbabilityMeasure (ν n)] {X : ∀ n, Ω n → ℝ} (hx : ∀ n, Measurable (X n))
    {a : ℝ} (h : GaussianLimit μ X a) :
    GaussianLimit (fun n => (μ n).prod (ν n)) (fun n z => X n z.1) a :=
  h.pullback (fun _ => measurable_fst) (fun _ => by simp) hx

lemma GaussianLimit.snd {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ξ n)] {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ξ n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] {X : ∀ n, Ξ n → ℝ} (hx : ∀ n, Measurable (X n))
    {a : ℝ} (h : GaussianLimit ν X a) :
    GaussianLimit (fun n => (μ n).prod (ν n)) (fun n z => X n z.2) a :=
  h.pullback (fun _ => measurable_snd) (fun _ => by simp) hx

lemma pconv_squeeze_approx {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {a : ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ (L U : ∀ n, Ω n → ℝ) (l u : ℝ),
      |l-a| < ε/2 ∧ |u-a| < ε/2 ∧ PConv μ L l ∧ PConv μ U u ∧
      (∀ n ω, L n ω ≤ X n ω ∧ X n ω ≤ U n ω)) :
    PConv μ X a := by
  intro ε hε
  obtain ⟨L,U,l,u,hl,hu,hL,hU,hLU⟩ := h ε hε
  have hs (n) : μ n {ω | ε ≤ |X n ω - a|} ≤
      μ n {ω | ε/2 ≤ |L n ω - l|} + μ n {ω | ε/2 ≤ |U n ω - u|} := by
    apply le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hw
    simp only [mem_setOf_eq, mem_union] at *
    by_contra! hh
    have hlow := (hLU n ω).1
    have hup := (hLU n ω).2
    rw [abs_lt] at hl hu
    rw [abs_lt] at hh
    have hL' := hh.1.1
    have hU' := (abs_lt.mp hh.2).2
    exact (not_lt_of_ge hw) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have ht := (hL (ε/2) (by positivity)).add (hU (ε/2) (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht) (fun _ => zero_le _) hs

/-- A conditional tail bound, with a negligible exceptional event in the conditioning data. -/
lemma pconv_conditional_bound {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ξ n)] {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Ξ n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    {X : ∀ n, Ω n × Ξ n → ℝ} (hm : ∀ n, Measurable (X n))
    (h : ∀ ε > (0 : ℝ), ∃ (bad : ∀ n, Set (Ω n)) (bound : ℕ → ℝ≥0∞),
      (∀ n, MeasurableSet (bad n)) ∧ Tendsto (fun n => μ n (bad n)) atTop (𝓝 0) ∧
      Tendsto bound atTop (𝓝 0) ∧
      (∀ n x, x ∉ bad n → ν n {y | ε ≤ |X n (x,y)|} ≤ bound n)) :
    PConv (fun n => (μ n).prod (ν n)) X 0 := by
  intro ε hε
  obtain ⟨bad,bound,hbm,hb,ht,hcond⟩ := h ε hε
  have hle (n) : (μ n).prod (ν n) {z | ε ≤ |X n z - 0|} ≤ μ n (bad n) + bound n := by
    simp only [sub_zero]
    rw [Measure.prod_apply (measurableSet_le measurable_const (hm n).abs)]
    calc
      _ ≤ ∫⁻ x, (bad n).indicator (fun _ => (1 : ℝ≥0∞)) x + bound n ∂μ n := by
        apply lintegral_mono
        intro x
        change ν n {y | ε ≤ |X n (x,y)|} ≤ (bad n).indicator (fun _ => 1) x + bound n
        by_cases hx : x ∈ bad n
        · rw [Set.indicator_of_mem hx]
          have hh : ν n {y | ε ≤ |X n (x,y)|} ≤ 1 := by
            rw [← (measure_univ : ν n univ = 1)]
            exact measure_mono (subset_univ _)
          exact hh.trans (le_self_add)
        · rw [Set.indicator_of_notMem hx, zero_add]
          exact hcond n x hx
      _ = _ := by
        rw [lintegral_add_left (measurable_const.indicator (hbm n)),
          lintegral_indicator (hbm n)]
        simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hb.add ht) (fun _ => zero_le _) hle

lemma measure_abs_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X)
    {ε : ℝ} (hε : 0 < ε) (hi : Integrable (fun x => X x ^ 2) μ) :
    μ {x | ε ≤ |X x|} ≤ ENNReal.ofReal ((∫ x, X x ^ 2 ∂μ) / ε^2) := by
  have h : μ.real {x | ε^2 ≤ X x ^ 2} * ε^2 ≤ ∫ x, X x ^ 2 ∂μ := by
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg (X x)) hi _
  have heq : {x | ε ≤ |X x|} = {x | ε^2 ≤ X x^2} := by
    ext x
    simp only [mem_setOf_eq]
    rw [← sq_abs (X x), sq_le_sq₀ hε.le (abs_nonneg _)]
  rw [heq, Measure.real] at *
  have hp : 0 < ε ^ 2 := by positivity
  have hle := (le_div_iff₀ hp).mpr h
  have hh := ENNReal.ofReal_le_ofReal hle
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh

lemma gaussian_linear_tail {ι : Type*} [Fintype ι] (u : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (stdGaussian ι) {x | ε ≤ |∑ i, u i * x i|} ≤
      ENNReal.ofReal ((∑ i, (u i)^2) / ε^2) := by
  let X := fun x : ι → ℝ => ∑ i, u i * x i
  have hm : Measurable X := by unfold X; fun_prop
  have hl := gaussian_linear_map u
  have hn : 0 ≤ ∑ i, (u i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  let v := Real.toNNReal (∑ i, (u i)^2)
  have hmap : (stdGaussian ι).map X = gaussianReal 0 v := hl
  have hset : MeasurableSet {x : ℝ | ε ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  change (stdGaussian ι) (X ⁻¹' {x : ℝ | ε ≤ |x|}) ≤ _
  rw [← Measure.map_apply hm hset, hmap]
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at hvar
  have hmean : (∫ x : ℝ, x ∂gaussianReal 0 v) = 0 := integral_id_gaussianReal
  rw [hmean] at hvar
  simp only [sub_zero] at hvar
  have hbound := measure_abs_tail_le (μ := gaussianReal 0 v) (X := id) measurable_id hε hi
  change (gaussianReal 0 v) {x | ε ≤ |x|} ≤ _ at hbound
  simp only [id_eq, hvar] at hbound
  simpa [v, Real.toNNReal_of_nonneg hn] using hbound

/-- Characteristic-function localization on an event of probability tending to one. -/
lemma gaussian_limit_localization {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} {v : ℝ} (hx : ∀ n, Measurable (X n))
    (hy : ∀ n, Measurable (Y n)) {bad : ∀ n, Set (Ω n)}
    (hbadm : ∀ n, MeasurableSet (bad n)) (hbad : Tendsto (fun n => μ n (bad n)) atTop (𝓝 0))
    (heq : ∀ n x, x ∉ bad n → X n x = Y n x)
    (hY : GaussianLimit μ Y v) : GaussianLimit μ X v := by
  refine ⟨hY.1, ?_⟩
  intro t t₀ ht
  have hdiff : Tendsto (fun n => cf (μ n) (X n) (t n) - cf (μ n) (Y n) (t n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbadR : Tendsto (fun n => (μ n (bad n)).toReal) atTop (𝓝 0) := by
      simpa using (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hbad
    filter_upwards [(Metric.tendsto_nhds.mp hbadR) (ε/2) (by positivity)] with n hn
    rw [dist_zero_right, cf, cf, ← integral_sub (integrable_cexpR (hx n) _) (integrable_cexpR (hy n) _)]
    have hb := integral_error_bound (μ := μ n) (hbadm n)
      (((measurable_cexpR (t n)).comp (hx n)).sub ((measurable_cexpR (t n)).comp (hy n)))
      (C := 2) (ε := 0) (by norm_num) (by norm_num)
      (fun x => (norm_sub_le _ _).trans (by norm_num [Function.comp_def, norm_cexpR]))
      (fun x h => by simp [Function.comp_def, heq n x h])
    have hh : (μ n (bad n)).toReal < ε/2 := by
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hn
    exact lt_of_le_of_lt hb (by linarith)
  have hh := hdiff.add (hY.2 t t₀ ht)
  simpa using hh

end Mediation
