import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

abbrev Vec (p : ℕ) := Fin p → ℝ
abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ

instance matrixMeasurable (n p : ℕ) : MeasurableSpace (Mat n p) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin p → ℝ))

instance matrixBorel (n p : ℕ) : BorelSpace (Mat n p) :=
  inferInstanceAs (BorelSpace (Fin n → Fin p → ℝ))

def sqnorm {p : ℕ} (x : Vec p) : ℝ := x ⬝ᵥ x

def bil {p : ℕ} (x : Vec p) (A : Mat p p) (y : Vec p) : ℝ := x ⬝ᵥ (A *ᵥ y)

lemma sqnorm_nonneg {p : ℕ} (x : Vec p) : 0 ≤ sqnorm x := by
  unfold sqnorm dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

def PConv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |X n ω - a|}) atTop (𝓝 0)

def cexpR (t x : ℝ) : ℂ := Complex.exp ((t * x : ℝ) * Complex.I)

def cf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℂ :=
  ∫ ω, cexpR t (X ω) ∂μ

def normalCF (v t : ℝ) : ℂ := Complex.exp ((-(t ^ 2) * v / 2 : ℝ) : ℂ)

/-- Gaussian convergence in distribution, expressed through characteristic functions
    (the characteristic-function form of the continuity theorem). -/
def GaussianLimit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (X : ∀ n, Ω n → ℝ) (v : ℝ) : Prop :=
  0 ≤ v ∧ ∀ (t : ℕ → ℝ) (t₀ : ℝ), Tendsto t atTop (𝓝 t₀) →
    Tendsto (fun n => cf (μ n) (X n) (t n)) atTop (𝓝 (normalCF v t₀))

lemma norm_cexpR (t x : ℝ) : ‖cexpR t x‖ = 1 := by
  simp [cexpR, Complex.norm_exp]

lemma cexpR_add (t x y : ℝ) : cexpR t (x + y) = cexpR t x * cexpR t y := by
  unfold cexpR
  push_cast
  rw [mul_add, add_mul, Complex.exp_add]

lemma normalCF_add (v w t : ℝ) : normalCF (v+w) t = normalCF v t * normalCF w t := by
  unfold normalCF
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma normalCF_nonneg_bound {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : ‖normalCF v t‖ ≤ 1 := by
  simp only [normalCF, Complex.norm_exp, Complex.ofReal_re]
  exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg t) hv])

lemma measurable_cexpR (t : ℝ) : Measurable (cexpR t) := by
  unfold cexpR
  fun_prop

lemma integrable_bounded {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} {C : ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f μ := by
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)

lemma integrable_cexpR {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω => cexpR t (X ω)) μ :=
  integrable_bounded ((measurable_cexpR t).comp hX) (fun _ => le_of_eq (norm_cexpR _ _))

lemma pconv_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {a : ℝ} : PConv μ (fun _ _ => a) a := by
  intro ε hε
  simpa [sub_self, abs_zero, not_le.mpr hε] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

lemma pconv_deterministic {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {a : ℝ} {x : ℕ → ℝ} (h : Tendsto x atTop (𝓝 a)) : PConv μ (fun n _ => x n) a := by
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [(Metric.tendsto_nhds.mp h) ε hε] with n hn
  rw [Real.dist_eq] at hn
  simp [not_le.mpr hn]

lemma pconv_continuous₂ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} {a b : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hX : PConv μ X a) (hY : PConv μ Y b) :
    PConv μ (fun n ω => f (X n ω, Y n ω)) (f (a,b)) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (a,b))) ε hε
  have hle (n : ℕ) : μ n {ω | ε ≤ |f (X n ω, Y n ω) - f (a,b)|} ≤
      μ n {ω | δ ≤ |X n ω - a|} + μ n {ω | δ ≤ |Y n ω - b|} := by
    apply le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hw
    simp only [mem_setOf_eq, mem_union] at *
    by_contra! hh
    have hd : dist (X n ω, Y n ω) (a,b) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hh
    exact (not_lt_of_ge hw) (by simpa [Real.dist_eq] using h hd)
  have ht := (hX δ hδ).add (hY δ hδ)
  simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht) (fun _ => zero_le _) hle

lemma pconv_add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Ω n → ℝ} {a b : ℝ} (hX : PConv μ X a) (hY : PConv μ Y b) :
    PConv μ (fun n ω => X n ω + Y n ω) (a+b) :=
  pconv_continuous₂ (f := fun z => z.1 + z.2) (by fun_prop) hX hY

lemma pconv_mul {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Ω n → ℝ} {a b : ℝ} (hX : PConv μ X a) (hY : PConv μ Y b) :
    PConv μ (fun n ω => X n ω * Y n ω) (a*b) :=
  pconv_continuous₂ (f := fun z => z.1 * z.2) (by fun_prop) hX hY

lemma pconv_sub {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X Y : ∀ n, Ω n → ℝ} {a b : ℝ} (hX : PConv μ X a) (hY : PConv μ Y b) :
    PConv μ (fun n ω => X n ω - Y n ω) (a-b) :=
  pconv_continuous₂ (f := fun z => z.1 - z.2) (by fun_prop) hX hY

lemma pconv_nonneg {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {a : ℝ} (h : PConv μ X a)
    (hX : ∀ n ω, 0 ≤ X n ω) : 0 ≤ a := by
  by_contra! ha
  have he := h (-a) (by linarith)
  have hs (n : ℕ) : {ω | -a ≤ |X n ω - a|} = univ := by
    ext ω
    simp only [mem_setOf_eq, mem_univ, iff_true]
    rw [abs_of_nonneg (by linarith [hX n ω])]
    linarith [hX n ω]
  simp only [hs, measure_univ] at he
  have := tendsto_nhds_unique he (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
  norm_num at this

lemma cf_scale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (a t : ℝ) : cf μ (fun ω => a * X ω) t = cf μ X (t*a) := by
  unfold cf cexpR
  simp only [mul_assoc]

lemma GaussianLimit.scale {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {a : ℕ → ℝ} {a₀ v : ℝ}
    (h : GaussianLimit μ X v) (ha : Tendsto a atTop (𝓝 a₀)) :
    GaussianLimit μ (fun n ω => a n * X n ω) (a₀^2 * v) := by
  refine ⟨mul_nonneg (sq_nonneg _) h.1, ?_⟩
  intro t t₀ ht
  simp_rw [cf_scale]
  convert h.2 (fun n => t n * a n) (t₀*a₀) (ht.mul ha) using 2
  unfold normalCF
  congr 1
  push_cast
  ring

/-- Estimate the integral of a bounded error using its exceptional event. -/
lemma integral_error_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {e : Ω → ℂ} {s : Set Ω} (hs : MeasurableSet s)
    (he : Measurable e) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hb : ∀ ω, ‖e ω‖ ≤ C) (hg : ∀ ω ∉ s, ‖e ω‖ ≤ ε) :
    ‖∫ ω, e ω ∂μ‖ ≤ ε + C * (μ s).toReal := by
  have hi : Integrable e μ := integrable_bounded he hb
  calc
    _ ≤ ∫ ω, ‖e ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ε + s.indicator (fun _ => C) ω ∂μ := by
      apply integral_mono hi.norm
      · exact (integrable_const ε).add ((integrable_const C).indicator hs)
      · intro ω
        change ‖e ω‖ ≤ ε + s.indicator (fun _ => C) ω
        by_cases hw : ω ∈ s
        · rw [Set.indicator_of_mem hw]
          linarith [hb ω]
        · rw [Set.indicator_of_notMem hw, add_zero]
          exact hg ω hw
    _ = _ := by
      rw [integral_add (integrable_const ε) ((integrable_const C).indicator hs),
        integral_indicator hs]
      simp [Measure.real, mul_comm]

/-- Bounded conditional characteristic functions can be replaced by the limit variance
    in expectation. This is the dominated-convergence step in Lemma D.6. -/
lemma pconv_normalCF_error {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {a : ℝ} (hX : PConv μ X a)
    (hxm : ∀ n, Measurable (X n)) (hx : ∀ n ω, 0 ≤ X n ω)
    {Y : ∀ n, Ω n → ℝ} (hym : ∀ n, Measurable (Y n))
    {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => ∫ ω, cexpR (t n) (Y n ω) *
      (normalCF (X n ω) (t n) - normalCF a t₀) ∂μ n) atTop (𝓝 0) := by
  have ha := pconv_nonneg hX hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous (fun z : ℝ × ℝ => normalCF z.1 z.2) := by
    unfold normalCF
    fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (hcont.continuousAt (x := (a,t₀))) (ε/2) (by positivity)
  have htail := hX δ hδ
  have htailR : Tendsto (fun n => (μ n {ω | δ ≤ |X n ω - a|}).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp htail
  filter_upwards [(Metric.tendsto_nhds.mp ht) δ hδ,
    (Metric.tendsto_nhds.mp htailR) (ε/4) (by positivity)] with n hn hprob
  let s := {ω | δ ≤ |X n ω - a|}
  have hs : MeasurableSet s := measurableSet_le measurable_const ((hxm n).sub_const a).abs
  let e := fun ω => cexpR (t n) (Y n ω) * (normalCF (X n ω) (t n) - normalCF a t₀)
  have hem : Measurable e := by
    unfold e cexpR normalCF
    fun_prop
  have hb (ω) : ‖e ω‖ ≤ 2 := by
    rw [norm_mul, norm_cexpR, one_mul]
    have h₁ := normalCF_nonneg_bound (hx n ω) (t n)
    have h₂ := normalCF_nonneg_bound ha t₀
    exact (norm_sub_le _ _).trans (by linarith)
  have hg (ω) (hw : ω ∉ s) : ‖e ω‖ ≤ ε/2 := by
    rw [norm_mul, norm_cexpR, one_mul]
    apply le_of_lt
    have hω : |X n ω - a| < δ := lt_of_not_ge hw
    have hh : dist (X n ω, t n) (a,t₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hω, hn⟩
    simpa [dist_eq_norm] using hd hh
  have hbound := integral_error_bound (μ := μ n) hs hem (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ ε/2) hb hg
  rw [dist_zero_right]
  change ‖∫ ω, e ω ∂μ n‖ < ε
  have hp : (μ n s).toReal < ε/4 := by
    simpa [s, Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hprob
  exact lt_of_le_of_lt hbound (by linarith)

def ConditionalNormalCF {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (X Y V : ∀ n, Ω n → ℝ) : Prop :=
  ∀ n t, cf (μ n) (fun ω => X n ω + Y n ω) t =
    ∫ ω, cexpR t (Y n ω) * normalCF (V n ω) t ∂μ n

/-- Lemma D.6, in its characteristic-function form. -/
lemma conditional_gaussian_add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X Y V : ∀ n, Ω n → ℝ} {v w : ℝ} (hcond : ConditionalNormalCF μ X Y V)
    (hV : PConv μ V v) (hVm : ∀ n, Measurable (V n))
    (hVpos : ∀ n ω, 0 ≤ V n ω) (hYm : ∀ n, Measurable (Y n))
    (hY : GaussianLimit μ Y w) :
    GaussianLimit μ (fun n ω => X n ω + Y n ω) (v+w) := by
  have hv := pconv_nonneg hV hVpos
  refine ⟨add_nonneg hv hY.1, ?_⟩
  intro t t₀ ht
  have he := pconv_normalCF_error hV hVm hVpos hYm ht
  have hEq (n) : cf (μ n) (fun ω => X n ω + Y n ω) (t n) =
      (∫ ω, cexpR (t n) (Y n ω) *
        (normalCF (V n ω) (t n) - normalCF v t₀) ∂μ n) +
      cf (μ n) (Y n) (t n) * normalCF v t₀ := by
    rw [hcond]
    have h1 : Integrable (fun ω => cexpR (t n) (Y n ω) * normalCF (V n ω) (t n)) (μ n) := by
      apply integrable_bounded
      · unfold cexpR normalCF
        fun_prop
      · intro ω
        rw [norm_mul, norm_cexpR, one_mul]
        exact normalCF_nonneg_bound (hVpos n ω) _
    have h2 := (integrable_cexpR (μ := μ n) (hYm n) (t n)).mul_const (normalCF v t₀)
    simp only [mul_sub, integral_sub h1 h2, integral_mul_const, cf]
    abel
  simp_rw [hEq]
  have hh := he.add ((hY.2 t t₀ ht).mul_const (normalCF v t₀))
  simpa [normalCF_add, mul_comm] using hh


/-- Independent standard Gaussian coordinates. -/
def stdGaussian (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

instance stdGaussian_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGaussian ι) := by
  unfold stdGaussian
  infer_instance

lemma cf_standard_real (t : ℝ) : cf (gaussianReal 0 1) id t = normalCF 1 t := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply] at h
  simpa [cf, cexpR, normalCF, mul_comm, neg_div] using h

lemma cf_linear_stdGaussian {ι : Type*} [Fintype ι] (u : ι → ℝ) (t : ℝ) :
    cf (stdGaussian ι) (fun x => ∑ i, u i * x i) t =
      normalCF (∑ i, (u i)^2) t := by
  unfold cf stdGaussian
  have he (x : ι → ℝ) :
      cexpR t (∑ i, u i * x i) = ∏ i, cexpR (t * u i) (x i) := by
    unfold cexpR
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
    congr 1
    funext i
    ring
  simp_rw [he, integral_fintype_prod_eq_prod]
  have hs (i : ι) : (∫ x, cexpR (t*u i) x ∂gaussianReal 0 1) = normalCF 1 (t*u i) :=
    cf_standard_real _
  simp_rw [hs, normalCF, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma gaussian_linear_map {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (stdGaussian ι).map (fun x => ∑ i, u i * x i) =
      gaussianReal 0 (Real.toNNReal (∑ i, (u i)^2)) := by
  have hm : Measurable (fun x : ι → ℝ => ∑ i, u i * x i) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have hcf := cf_linear_stdGaussian u t
  rw [charFun_gaussianReal]
  have hn : (0 : ℝ) ≤ ∑ i, (u i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  simpa [cf, cexpR, normalCF, mul_comm, neg_div, Real.toNNReal_of_nonneg hn] using hcf

lemma integral_conditional_normal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (u : Ω → ι → ℝ) (Y : Ω → ℝ)
    (hu : Measurable u) (hy : Measurable Y) (t : ℝ) :
    cf (μ.prod (stdGaussian ι))
        (fun z => (∑ i, u z.1 i * z.2 i) + Y z.1) t =
      ∫ x, cexpR t (Y x) * normalCF (∑ i, (u x i)^2) t ∂μ := by
  unfold cf
  rw [integral_prod]
  · apply integral_congr_ae
    filter_upwards with x
    simp_rw [cexpR_add]
    rw [integral_mul_const]
    change cf (stdGaussian ι) (fun z => ∑ i, u x i * z i) t * cexpR t (Y x) = _
    rw [cf_linear_stdGaussian, mul_comm]
  · apply integrable_cexpR
    fun_prop

/-- Gaussian matrix law, indexed by the Cartesian product of its two dimensions. -/
def stdMatrix (n p : ℕ) : Measure (Mat n p) :=
  (stdGaussian (Fin n × Fin p)).map (fun x i j => x (i,j))

instance stdMatrix_prob (n p : ℕ) : IsProbabilityMeasure (stdMatrix n p) := by
  unfold stdMatrix
  apply Measure.isProbabilityMeasure_map
  exact (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_pi_apply (i,j)).aemeasurable

def gram {n p : ℕ} (E : Mat n p) : Mat p p := Eᵀ * E
def sampleGram {n p : ℕ} (E : Mat n p) : Mat p p := (n : ℝ)⁻¹ • gram E
def resolvent {p : ℕ} (S : Mat p p) (κ : ℝ) : Mat p p := (S + κ • 1)⁻¹
def ridgeVar {p : ℕ} (S : Mat p p) (κ : ℝ) : Mat p p :=
  resolvent S κ * S * resolvent S κ

lemma gram_psd {n p : ℕ} (E : Mat n p) : (gram E).PosSemidef := by
  simpa [gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self E

lemma sampleGram_psd {n p : ℕ} (E : Mat n p) : (sampleGram E).PosSemidef :=
  (gram_psd E).smul (by positivity)

lemma resolvent_base_pd {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    (S + κ • 1).PosDef := by
  exact Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul hκ)

lemma resolvent_mul_base {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    resolvent S κ * (S + κ • 1) = 1 :=
  nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (resolvent_base_pd hS hκ).isUnit)

lemma base_mul_resolvent {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    (S + κ • 1) * resolvent S κ = 1 :=
  mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (resolvent_base_pd hS hκ).isUnit)

lemma resolvent_psd {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    (resolvent S κ).PosSemidef :=
  (resolvent_base_pd hS hκ).inv.posSemidef

lemma resolvent_symm {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    (resolvent S κ)ᵀ = resolvent S κ := by
  have hh := (resolvent_psd hS hκ).isHermitian.eq
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hh

lemma ridgeVar_eq {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hκ : 0 < κ) :
    ridgeVar S κ = resolvent S κ - κ • (resolvent S κ * resolvent S κ) := by
  have h := resolvent_mul_base hS hκ
  rw [mul_add, Matrix.mul_smul, mul_one] at h
  unfold ridgeVar
  have h' : resolvent S κ * S = 1 - κ • resolvent S κ := eq_sub_of_add_eq h
  rw [h', sub_mul, one_mul, Matrix.smul_mul]

end Mediation
