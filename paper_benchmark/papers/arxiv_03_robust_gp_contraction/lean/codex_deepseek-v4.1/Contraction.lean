import Mathlib

set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open scoped ENNReal NNReal Real

noncomputable section

namespace RobustGP

variable {X F : Type*} [MeasurableSpace X] [MeasurableSpace F]

/-- One observation consists of a covariate and a real response. -/
abbrev Obs (X : Type*) := X × ℝ

/-- The Gaussian variance corresponding to a positive scale parameter `σ`. -/
def gaussVar (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

/-- The Gaussian density at one observation. -/
def obsDensity (σ : ℝ) (f : X → ℝ) (z : Obs X) : ℝ≥0∞ :=
  gaussianPDF (f z.1) (gaussVar σ) z.2

/-- The observation law `P_f` in the Gaussian regression model. -/
def obsMeasure (PX : Measure X) (σ : ℝ) (f : X → ℝ) : Measure (Obs X) :=
  (PX.prod volume).withDensity (obsDensity σ f)

/-- The joint law of `n` independent observations from `P_f`. -/
def sampleMeasure (PX : Measure X) (σ : ℝ) (f : X → ℝ) (n : ℕ) :
    Measure (Fin n → Obs X) :=
  Measure.pi (fun _ : Fin n => obsMeasure PX σ f)

lemma measurable_gaussianPDF_param (v : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => gaussianPDF p.1 v p.2) := by
  have hpoly : Measurable
      (fun p : ℝ × ℝ => -(p.2 - p.1) ^ 2 / (2 * (v : ℝ))) :=
    (((measurable_snd.sub measurable_fst).pow_const 2).neg).div_const _
  have hconst : Measurable
      (fun _p : ℝ × ℝ => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) := measurable_const
  have hmul : Measurable
      (fun p : ℝ × ℝ => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(p.2 - p.1) ^ 2 / (2 * (v : ℝ)))) :=
    hconst.mul (Real.measurable_exp.comp hpoly)
  simpa [gaussianPDF, gaussianPDFReal] using hmul.ennreal_ofReal

lemma measurable_obsDensity (PX : Measure X) (σ : ℝ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (obsDensity σ f) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun q => gaussianPDF q.1 (gaussVar σ) q.2
  let p : Obs X → ℝ × ℝ := fun z => (f z.1, z.2)
  have hg : Measurable g := measurable_gaussianPDF_param (gaussVar σ)
  have h1 : Measurable (fun z : Obs X => f z.1) :=
    hf.comp (measurable_fst : Measurable (Prod.fst : Obs X → X))
  have h2 : Measurable (fun z : Obs X => z.2) :=
    (measurable_snd : Measurable (Prod.snd : Obs X → ℝ))
  have hp : Measurable p := h1.prodMk h2
  have hcomp : Measurable (g ∘ p) := hg.comp hp
  simpa only [obsDensity, Function.comp_def, g, p] using hcomp

lemma obsMeasure_univ (PX : Measure X) [IsProbabilityMeasure PX] {σ : ℝ} (hσ : σ ≠ 0)
    {f : X → ℝ} (hf : Measurable f) : obsMeasure PX σ f Set.univ = 1 := by
  have hdens : Measurable (obsDensity σ f) :=
    measurable_obsDensity PX σ hf
  unfold obsMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  rw [lintegral_prod _ hdens.aemeasurable]
  simp_rw [obsDensity, lintegral_gaussianPDF_eq_one _ hv]
  simp

lemma obsMeasure_isProbability (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : σ ≠ 0) {f : X → ℝ} (hf : Measurable f) :
    IsProbabilityMeasure (obsMeasure PX σ f) :=
  ⟨obsMeasure_univ PX hσ hf⟩

lemma sampleMeasure_isProbability (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : σ ≠ 0) {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure PX σ f n) := by
  haveI : ∀ _i : Fin n, IsProbabilityMeasure (obsMeasure PX σ f) :=
    fun _ => obsMeasure_isProbability PX hσ hf
  unfold sampleMeasure
  infer_instance

lemma pi_withDensity_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (ν : ∀ i, Measure (Ω i)) (hprob : ∀ i, IsProbabilityMeasure (ν i))
    (f : ∀ i, Ω i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hsigma : ∀ i, SigmaFinite ((ν i).withDensity (f i))) :
    Measure.pi (fun i => (ν i).withDensity (f i)) =
      (Measure.pi ν).withDensity (fun ω => ∏ i, f i (ω i)) := by
  haveI := hprob
  haveI := hsigma
  classical
  refine Measure.pi_eq ?_
  intro s hs
  let rect : Set (∀ i, Ω i) := Set.pi Set.univ s
  have hrect : MeasurableSet rect :=
    MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
  let X : ι → (∀ i, Ω i) → ℝ≥0∞ := fun i ω => Set.indicator (s i) (f i) (ω i)
  have hgi : ∀ i, Measurable (fun x : Ω i => Set.indicator (s i) (f i) x) :=
    fun i => (hf i).indicator (hs i)
  have hX : ∀ i, Measurable (X i) :=
    fun i => (hgi i).comp (measurable_pi_apply i)
  have hIndep : iIndepFun X (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := fun i x => Set.indicator (s i) (f i) x)
      (fun i => (hgi i).aemeasurable)
  have hprod : (fun ω : ∀ i, Ω i => Set.indicator rect
      (fun ω => ∏ i, f i (ω i)) ω) = fun ω => ∏ i, X i ω := by
    funext ω
    by_cases hω : ω ∈ rect
    · have hmem : ∀ i, ω i ∈ s i := fun i => hω i (Set.mem_univ i)
      simp [Set.indicator, rect, X, hω, hmem]
    · have hnot : ∃ i, ω i ∉ s i := by
        by_contra h
        apply hω
        simpa [rect, Set.mem_pi] using h
      rcases hnot with ⟨i, hi⟩
      have hzero : X i ω = 0 := by simp [X, Set.indicator, hi]
      have hprodzero : ∏ j, X j ω = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [Set.indicator, hω, hprodzero]
  rw [withDensity_apply _ hrect, ← lintegral_indicator hrect]
  simp_rw [hprod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hIndep hX]
  apply Finset.prod_congr rfl
  intro i _
  have hmap_eval : (Measure.pi ν).map (Function.eval i) = ν i := by
    rw [Measure.pi_map_eval]
    simp [measure_univ]
  calc
    ∫⁻ ω, X i ω ∂Measure.pi ν
        = ∫⁻ x : Ω i, Set.indicator (s i) (f i) x ∂((Measure.pi ν).map (Function.eval i)) := by
      rw [lintegral_map (hgi i) (measurable_pi_apply i)]
    _ = ∫⁻ x : Ω i, Set.indicator (s i) (f i) x ∂ν i := by rw [hmap_eval]
    _ = ∫⁻ x in s i, f i x ∂ν i := by rw [lintegral_indicator (hs i)]
    _ = ((ν i).withDensity (f i)) (s i) := (withDensity_apply _ (hs i)).symm

lemma gaussianReal_affine_residual {μ σ : ℝ} (hσ : σ ≠ 0) {B : Set ℝ}
    (hB : MeasurableSet B) :
    gaussianReal μ (gaussVar σ) ((fun y : ℝ => (y - μ) / σ) ⁻¹' B) =
      gaussianReal 0 1 B := by
  have hmeas : Measurable (fun y : ℝ => (y - μ) / σ) := by fun_prop
  let m : Measure ℝ := gaussianReal μ (gaussVar σ)
  have h1 : m.map (fun y : ℝ => y - μ) = gaussianReal 0 (gaussVar σ) := by
    simpa [m] using (gaussianReal_map_sub_const (μ := μ) (v := gaussVar σ) μ)
  have hvar : (⟨(σ ^ 2)⁻¹, inv_nonneg.mpr (sq_nonneg σ)⟩ * gaussVar σ) = (1 : ℝ≥0) := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, gaussVar]
    field_simp [hσ]
  have h2 : (gaussianReal 0 (gaussVar σ)).map (fun z : ℝ => σ⁻¹ * z) =
      gaussianReal 0 1 := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := gaussVar σ) (σ⁻¹)
    simpa [hvar] using h
  have hcomp : (fun y : ℝ => (y - μ) / σ) =
      (fun z : ℝ => σ⁻¹ * z) ∘ (fun y : ℝ => y - μ) := by
    ext y
    simp [div_eq_inv_mul]
  have hmap : m.map (fun y : ℝ => (y - μ) / σ) = gaussianReal 0 1 := by
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h1, h2]
  rw [← Measure.map_apply hmeas hB, hmap]

lemma lintegral_gaussianReal_affine_residual {μ σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ξ : ℝ, g ξ ∂gaussianReal 0 1 =
      ∫⁻ y : ℝ, gaussianPDF μ (gaussVar σ) y * g ((y - μ) / σ) ∂volume := by
  have hres : Measurable (fun y : ℝ => (y - μ) / σ) :=
    (measurable_id.sub_const μ).div_const σ
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ.ne') hσ2
  have hmap : (gaussianReal μ (gaussVar σ)).map (fun y : ℝ => (y - μ) / σ) =
      gaussianReal 0 1 := by
    ext B hB
    rw [Measure.map_apply hres hB]
    exact gaussianReal_affine_residual hσ.ne' hB
  rw [← hmap, lintegral_map hg hres]
  rw [gaussianReal_of_var_ne_zero μ hv]
  have hcomp : Measurable (fun y : ℝ => g ((y - μ) / σ)) := hg.comp hres
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF μ _) hcomp]
  apply lintegral_congr
  intro y
  rw [Pi.mul_apply, mul_comm]

lemma lintegral_obsMeasure_comp_residual (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f0 : X → ℝ} (hf0 : Measurable f0)
    {g : X → ℝ → ℝ≥0∞} (hg : Measurable (fun p : X × ℝ => g p.1 p.2)) :
    ∫⁻ z : Obs X, g z.1 ((z.2 - f0 z.1) / σ) ∂obsMeasure PX σ f0 =
      ∫⁻ x : X, ∫⁻ ξ : ℝ, g x ξ ∂gaussianReal 0 1 ∂PX := by
  have hD : Measurable (obsDensity σ f0) := measurable_obsDensity PX σ hf0
  have hF : Measurable (fun z : Obs X => g z.1 ((z.2 - f0 z.1) / σ)) := by
    have hres : Measurable (fun z : Obs X => (z.2 - f0 z.1) / σ) :=
      (measurable_snd.sub (hf0.comp measurable_fst)).div_const σ
    exact hg.comp (measurable_fst.prodMk hres)
  unfold obsMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF]
  have hprod : Measurable (fun z : Obs X =>
      obsDensity σ f0 z * g z.1 ((z.2 - f0 z.1) / σ)) := hD.mul hF
  change ∫⁻ z : Obs X,
      obsDensity σ f0 z * g z.1 ((z.2 - f0 z.1) / σ) ∂(PX.prod volume) =
    ∫⁻ x : X, ∫⁻ ξ : ℝ, g x ξ ∂gaussianReal 0 1 ∂PX
  rw [lintegral_prod _ hprod.aemeasurable]
  apply lintegral_congr
  intro x
  have hgx : Measurable (fun ξ : ℝ => g x ξ) := by
    simpa only [Function.comp_def] using hg.comp (measurable_const.prodMk measurable_id)
  have hinner := lintegral_gaussianReal_affine_residual (μ := f0 x) hσ hgx
  simp only [obsDensity]
  exact (lintegral_congr fun y => by rw [mul_comm]).trans hinner.symm

lemma obsMeasure_residual_map (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f : X → ℝ} (hf : Measurable f) :
    (obsMeasure PX σ f).map (fun z : Obs X => (z.2 - f z.1) / σ) = gaussianReal 0 1 := by
  classical
  ext B hB
  let R : Obs X → ℝ := fun z => (z.2 - f z.1) / σ
  have hR : Measurable R :=
    (measurable_snd.sub (hf.comp measurable_fst)).div_const σ
  rw [Measure.map_apply hR hB]
  unfold obsMeasure
  rw [withDensity_apply _ (hR hB), ← lintegral_indicator (hR hB)]
  have hD : Measurable (obsDensity σ f) := measurable_obsDensity PX σ hf
  have hind : Measurable (Set.indicator (R ⁻¹' B) (obsDensity σ f)) :=
    hD.indicator (hR hB)
  rw [lintegral_prod _ hind.aemeasurable]
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ.ne') hσ2
  have hEq : ∀ x : X,
      ∫⁻ y : ℝ, Set.indicator (R ⁻¹' B) (obsDensity σ f) (x, y) ∂volume =
        gaussianReal 0 1 B := by
    intro x
    have hpre : MeasurableSet ((fun y : ℝ => (y - f x) / σ) ⁻¹' B) :=
      ((measurable_id.sub_const (f x)).div_const σ) hB
    have hfun : (fun y : ℝ => Set.indicator (R ⁻¹' B) (obsDensity σ f) (x, y)) =
        Set.indicator ((fun y : ℝ => (y - f x) / σ) ⁻¹' B)
          (fun y : ℝ => gaussianPDF (f x) (gaussVar σ) y) := by
      ext y
      by_cases hy : (y - f x) / σ ∈ B <;> simp [R, obsDensity, hy]
    rw [hfun, lintegral_indicator hpre]
    rw [← gaussianReal_apply (f x) hv]
    exact gaussianReal_affine_residual hσ.ne' hB
  simp_rw [hEq]
  simp

lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hφ : gaussianPDFReal 0 1 =
      fun y : ℝ => c * Real.exp (-(y - 0) ^ 2 / (2 * (1 : ℝ))) := by
    funext y
    simp [gaussianPDFReal, c]
  have hsq : HasDerivAt (fun y : ℝ => (y - 0) ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).sub_const 0).pow 2
  have hq : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * (1 : ℝ))) (-x) x := by
    have h := hsq.neg.div_const (2 * (1 : ℝ))
    convert h using 1
    ring
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y - 0) ^ 2 / (2 * (1 : ℝ))))
      (Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ))) * -x) x :=
    (Real.hasDerivAt_exp _).comp x hq
  have h := hexp.const_mul c
  rw [hφ]
  convert h using 1
  ring

lemma gaussianPDFReal_zero_one_tendsto_zero :
    Tendsto (fun x : ℝ => gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
    tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by norm_num)
  have hpos : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
    hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hexp : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hpos
    simpa [Function.comp_def, neg_div] using h
  have hmul : Tendsto (fun x : ℝ => c * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    simpa using hexp.const_mul c
  refine hmul.congr' (Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal, c, NNReal.coe_one]
  ring_nf

lemma integrableOn_mul_gaussianPDFReal_zero_one (t : ℝ) :
    IntegrableOn (fun x : ℝ => x * gaussianPDFReal 0 1 x) (Set.Ioi t) volume := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hbase : Integrable (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hmul := hbase.const_mul c
  have heq : (fun x : ℝ => x * gaussianPDFReal 0 1 x) =
      fun x : ℝ => c * (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x
    simp only [gaussianPDFReal, c, NNReal.coe_one, one_mul, inv_one]
    ring_nf
  rw [heq]
  exact hmul.integrableOn

lemma integral_Ioi_mul_gaussianPDFReal_zero_one (t : ℝ) :
    ∫ x in Set.Ioi t, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 t := by
  have hderiv : ∀ x, HasDerivAt (fun y : ℝ => -gaussianPDFReal 0 1 y)
      (x * gaussianPDFReal 0 1 x) x := by
    intro x
    have h := (hasDerivAt_gaussianPDFReal_zero_one x).neg
    convert h using 1
    ring
  have hint := integrableOn_mul_gaussianPDFReal_zero_one t
  have htend : Tendsto (fun x : ℝ => -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    simpa using gaussianPDFReal_zero_one_tendsto_zero.neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := t) (f := fun y : ℝ => -gaussianPDFReal 0 1 y)
    (f' := fun y : ℝ => y * gaussianPDFReal 0 1 y)
    (fun x _ => hderiv x) hint htend
  simpa using h

lemma gaussianReal_Ioi_le (t : ℝ) (ht : 0 < t) :
    gaussianReal 0 1 (Set.Ioi t) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 t / t) := by
  rw [gaussianReal_apply_eq_integral 0 (by simp) (Set.Ioi t)]
  apply ENNReal.ofReal_le_ofReal
  have hφint : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi t) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hxint : IntegrableOn (fun x : ℝ => (1 / t) * (x * gaussianPDFReal 0 1 x))
      (Set.Ioi t) volume :=
    (integrableOn_mul_gaussianPDFReal_zero_one t).const_mul (1 / t)
  have hpoint : ∀ x ∈ Set.Ioi t,
      gaussianPDFReal 0 1 x ≤ (1 / t) * (x * gaussianPDFReal 0 1 x) := by
    intro x hx
    have hratio : 1 ≤ x / t := (one_le_div ht).2 (le_of_lt hx)
    have hnonneg := gaussianPDFReal_nonneg 0 1 x
    have hle := mul_le_mul_of_nonneg_right hratio hnonneg
    calc
      gaussianPDFReal 0 1 x = 1 * gaussianPDFReal 0 1 x := (one_mul _).symm
      _ ≤ (x / t) * gaussianPDFReal 0 1 x := hle
      _ = (1 / t) * (x * gaussianPDFReal 0 1 x) := by ring
  have hmono : ∫ x in Set.Ioi t, gaussianPDFReal 0 1 x ≤
      ∫ x in Set.Ioi t, (1 / t) * (x * gaussianPDFReal 0 1 x) := by
    apply integral_mono_ae hφint hxint
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpoint x hx
  calc
    ∫ x in Set.Ioi t, gaussianPDFReal 0 1 x
        ≤ ∫ x in Set.Ioi t, (1 / t) * (x * gaussianPDFReal 0 1 x) := hmono
    _ = (1 / t) * ∫ x in Set.Ioi t, x * gaussianPDFReal 0 1 x := by
      rw [integral_const_mul]
    _ = (1 / t) * gaussianPDFReal 0 1 t := by
      rw [integral_Ioi_mul_gaussianPDFReal_zero_one]
    _ = gaussianPDFReal 0 1 t / t := by ring

lemma gaussianReal_abs_gt_le (t : ℝ) (ht : 0 < t) :
    gaussianReal 0 1 {x : ℝ | t < |x|} ≤
      ENNReal.ofReal (2 * (gaussianPDFReal 0 1 t / t)) := by
  have hset : {x : ℝ | t < |x|} = Set.Ioi t ∪ Set.Iio (-t) := by
    ext x
    by_cases hx : 0 ≤ x
    · have hxabs : |x| = x := abs_of_nonneg hx
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, hxabs]
      constructor
      · intro h
        exact Or.inl h
      · intro h
        rcases h with h | h <;> linarith
    · have hx' : x ≤ 0 := le_of_not_ge hx
      have hxabs : |x| = -x := abs_of_nonpos hx'
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, hxabs]
      constructor
      · intro h
        exact Or.inr (by linarith)
      · intro h
        rcases h with h | h <;> linarith
  have hsymm : gaussianReal 0 1 (Set.Iio (-t)) = gaussianReal 0 1 (Set.Ioi t) := by
    have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
    rw [← hneg, Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp [Set.mem_Iio, Set.mem_Ioi]
  have hdisj : Disjoint (Set.Ioi t) (Set.Iio (-t)) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    change t < x at hx₁
    change x < -t at hx₂
    linarith
  have hnonneg : 0 ≤ gaussianPDFReal 0 1 t / t :=
    div_nonneg (gaussianPDFReal_nonneg 0 1 t) ht.le
  calc
    gaussianReal 0 1 {x : ℝ | t < |x|}
        = gaussianReal 0 1 (Set.Ioi t) + gaussianReal 0 1 (Set.Iio (-t)) := by
      rw [hset, measure_union hdisj measurableSet_Iio]
    _ = gaussianReal 0 1 (Set.Ioi t) + gaussianReal 0 1 (Set.Ioi t) := by rw [hsymm]
    _ ≤ ENNReal.ofReal (gaussianPDFReal 0 1 t / t) +
          ENNReal.ofReal (gaussianPDFReal 0 1 t / t) := by
      exact add_le_add (gaussianReal_Ioi_le t ht) (gaussianReal_Ioi_le t ht)
    _ = ENNReal.ofReal (2 * (gaussianPDFReal 0 1 t / t)) := by
      rw [← ENNReal.ofReal_add hnonneg hnonneg]
      congr 1
      ring

/-- The standardized residual of an observation. -/
def residual (f0 : X → ℝ) (σ : ℝ) (z : Obs X) : ℝ :=
  (z.2 - f0 z.1) / σ

/-- The event `B_n` in the proof of Theorem 1. -/
def residualGoodEvent (f0 : X → ℝ) (σ t : ℝ) (n : ℕ) : Set (Fin n → Obs X) :=
  {d | ∀ i, residual f0 σ (d i) ∈ Set.Icc (-t) t}

lemma sampleMeasure_residual_coord (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f0 : X → ℝ} (hf0 : Measurable f0) (n : ℕ) (i : Fin n)
    {B : Set ℝ} (hB : MeasurableSet B) :
    sampleMeasure PX σ f0 n ((fun d : Fin n → Obs X => residual f0 σ (d i)) ⁻¹' B) =
      gaussianReal 0 1 B := by
  haveI : IsProbabilityMeasure (obsMeasure PX σ f0) :=
    obsMeasure_isProbability PX hσ.ne' hf0
  haveI : ∀ _ : Fin n, SigmaFinite (obsMeasure PX σ f0) := fun _ => inferInstance
  have hR : Measurable (residual f0 σ) :=
    (measurable_snd.sub (hf0.comp measurable_fst)).div_const σ
  have hset : ((fun d : Fin n → Obs X => residual f0 σ (d i)) ⁻¹' B) =
      Set.pi Set.univ (fun j : Fin n =>
        if j = i then residual f0 σ ⁻¹' B else Set.univ) := by
    ext d
    simp [Set.mem_pi]
  unfold sampleMeasure
  rw [hset, Measure.pi_pi]
  rw [Finset.prod_eq_single i (fun j _ hji => by simp [hji, measure_univ]) (by simp)]
  simp only [if_true]
  rw [← Measure.map_apply hR hB]
  have hmap : (obsMeasure PX σ f0).map (residual f0 σ) = gaussianReal 0 1 := by
    change (obsMeasure PX σ f0).map (fun z : Obs X => (z.2 - f0 z.1) / σ) =
      gaussianReal 0 1
    exact obsMeasure_residual_map PX hσ hf0
  rw [hmap]

lemma sampleMeasure_residualGood_compl_le (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f0 : X → ℝ} (hf0 : Measurable f0) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    sampleMeasure PX σ f0 n (residualGoodEvent f0 σ t n)ᶜ ≤
      ENNReal.ofReal ((n : ℝ) * (2 * (gaussianPDFReal 0 1 t / t))) := by
  classical
  have hbad_meas : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_Ioi.preimage measurable_abs
  let coordBad : Fin n → Set (Fin n → Obs X) :=
    fun i => (fun d : Fin n → Obs X => residual f0 σ (d i)) ⁻¹' {x : ℝ | t < |x|}
  have hcompl : (residualGoodEvent f0 σ t n)ᶜ = ⋃ i, coordBad i := by
    ext d
    simp only [Set.mem_compl_iff, residualGoodEvent, Set.mem_setOf_eq, Set.mem_iUnion,
      coordBad, Set.mem_preimage]
    constructor
    · intro h
      push_neg at h
      rcases h with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hmem : ¬ |residual f0 σ (d i)| ≤ t := by
        intro hle
        exact hi (by rw [Set.mem_Icc]; exact abs_le.mp hle)
      exact not_le.mp hmem
    · rintro ⟨i, hi⟩ hgood
      have hle : |residual f0 σ (d i)| ≤ t := abs_le.mpr ((Set.mem_Icc).mp (hgood i))
      exact (not_le.mpr hi) hle
  have hcoord : ∀ i : Fin n,
      sampleMeasure PX σ f0 n (coordBad i) = gaussianReal 0 1 {x : ℝ | t < |x|} := by
    intro i
    exact sampleMeasure_residual_coord PX hσ hf0 n i hbad_meas
  calc
    sampleMeasure PX σ f0 n (residualGoodEvent f0 σ t n)ᶜ
        = sampleMeasure PX σ f0 n (⋃ i, coordBad i) := by rw [hcompl]
    _ ≤ ∑' i : Fin n, sampleMeasure PX σ f0 n (coordBad i) := measure_iUnion_le _
    _ = ∑ _i : Fin n, gaussianReal 0 1 {x : ℝ | t < |x|} := by
      simp_rw [hcoord, tsum_fintype]
    _ = (n : ℝ≥0∞) * gaussianReal 0 1 {x : ℝ | t < |x|} := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ≥0∞) *
          ENNReal.ofReal (2 * (gaussianPDFReal 0 1 t / t)) := by
      exact mul_le_mul_left' (gaussianReal_abs_gt_le t ht) _
    _ = ENNReal.ofReal ((n : ℝ) * (2 * (gaussianPDFReal 0 1 t / t))) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]

/-- The likelihood ratio density of a single observation `P_f / P_g`. -/
def obsRatio (σ : ℝ) (f g : X → ℝ) (z : Obs X) : ℝ≥0∞ :=
  (obsDensity σ g z)⁻¹ * obsDensity σ f z

lemma measurable_obsRatio {σ : ℝ} {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (obsRatio σ f g) :=
  (measurable_obsDensity (0 : Measure X) σ hg).inv.mul
    (measurable_obsDensity (0 : Measure X) σ hf)

lemma obsMeasure_eq_withDensity_obsRatio (PX : Measure X) {σ : ℝ} (hσ : σ ≠ 0)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    obsMeasure PX σ f =
      (obsMeasure PX σ g).withDensity (obsRatio σ f g) := by
  let base : Measure (Obs X) := PX.prod volume
  let df : Obs X → ℝ≥0∞ := obsDensity σ f
  let dg : Obs X → ℝ≥0∞ := obsDensity σ g
  have hdf : Measurable df := measurable_obsDensity PX σ hf
  have hdg : Measurable dg := measurable_obsDensity PX σ hg
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  have hratio : Measurable (obsRatio σ f g) := measurable_obsRatio hf hg
  have hmul : dg * obsRatio σ f g = df := by
    funext z
    simp only [df, dg, obsRatio, Pi.mul_apply]
    rw [← mul_assoc]
    have hgz : dg z ≠ 0 := (gaussianPDF_pos (g z.1) hv z.2).ne'
    rw [ENNReal.mul_inv_cancel hgz gaussianPDF_ne_top, one_mul]
  calc
    obsMeasure PX σ f = base.withDensity df := rfl
    _ = base.withDensity (dg * obsRatio σ f g) := by rw [hmul]
    _ = (base.withDensity dg).withDensity (obsRatio σ f g) :=
      withDensity_mul base hdg hratio
    _ = (obsMeasure PX σ g).withDensity (obsRatio σ f g) := rfl

lemma sampleMeasure_eq_withDensity_product_obsRatio (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    sampleMeasure PX σ f n =
      (sampleMeasure PX σ g n).withDensity
        (fun d : Fin n → Obs X => ∏ i, obsRatio σ f g (d i)) := by
  classical
  haveI : IsProbabilityMeasure (obsMeasure PX σ f) :=
    obsMeasure_isProbability PX hσ.ne' hf
  let ν : Fin n → Measure (Obs X) := fun _ => obsMeasure PX σ g
  have hfactor : ∀ _i : Fin n, obsMeasure PX σ f =
      (obsMeasure PX σ g).withDensity (obsRatio σ f g) :=
    fun _ => obsMeasure_eq_withDensity_obsRatio PX hσ.ne' hf hg
  unfold sampleMeasure
  have hpi : (fun _ : Fin n => obsMeasure PX σ f) =
      fun i : Fin n => (ν i).withDensity (obsRatio σ f g) := by
    funext i
    exact obsMeasure_eq_withDensity_obsRatio PX hσ.ne' hf hg
  rw [hpi]
  calc
    Measure.pi (fun i : Fin n => (ν i).withDensity (obsRatio σ f g))
        = (Measure.pi ν).withDensity
          (fun d : Fin n → Obs X => ∏ i, obsRatio σ f g (d i)) := by
      exact pi_withDensity_prob ν
        (fun _ => obsMeasure_isProbability PX hσ.ne' hg)
        (fun _ : Fin n => obsRatio σ f g)
        (fun _ => measurable_obsRatio hf hg)
        (by
          intro i
          have hpi : IsProbabilityMeasure ((ν i).withDensity (obsRatio σ f g)) := by
            dsimp only [ν]
            rw [← obsMeasure_eq_withDensity_obsRatio PX hσ.ne' hf hg]
            exact obsMeasure_isProbability PX hσ.ne' hf
          infer_instance)
    _ = (sampleMeasure PX σ g n).withDensity
          (fun d : Fin n → Obs X => ∏ i, obsRatio σ f g (d i)) := rfl

lemma sampleMeasure_rnDeriv_obsRatio (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    (sampleMeasure PX σ f n).rnDeriv (sampleMeasure PX σ g n) =ᵐ[sampleMeasure PX σ g n]
      fun d : Fin n → Obs X => ∏ i, obsRatio σ f g (d i) := by
  classical
  haveI : IsProbabilityMeasure (sampleMeasure PX σ g n) :=
    sampleMeasure_isProbability PX hσ.ne' hg n
  have hmeas : Measurable (fun d : Fin n → Obs X => ∏ i, obsRatio σ f g (d i)) := by
    apply Finset.measurable_prod
    intro i _
    exact (measurable_obsRatio hf hg).comp (measurable_pi_apply i)
  rw [sampleMeasure_eq_withDensity_product_obsRatio PX hσ hf hg n]
  exact Measure.rnDeriv_withDensity (sampleMeasure PX σ g n) hmeas

lemma iIndepFun_pi_of_prob {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (g : ∀ i, α i → β i)
    (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ω => g i (ω i)) (Measure.pi μ) := by
  haveI := hμ
  exact iIndepFun_pi (μ := μ) (X := g) (fun i => (hg i).aemeasurable)

lemma pi_map_eval_of_prob {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i : ι) :
    (Measure.pi μ).map (Function.eval i) = μ i := by
  haveI := hμ
  exact (measurePreserving_eval μ i).map_eq

lemma obsMeasure_rnDeriv_obsRatio (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (obsMeasure PX σ f).rnDeriv (obsMeasure PX σ g) =ᵐ[obsMeasure PX σ g]
      obsRatio σ f g := by
  haveI : IsProbabilityMeasure (obsMeasure PX σ g) :=
    obsMeasure_isProbability PX hσ.ne' hg
  rw [obsMeasure_eq_withDensity_obsRatio PX hσ.ne' hf hg]
  exact Measure.rnDeriv_withDensity (obsMeasure PX σ g) (measurable_obsRatio hf hg)

lemma lintegral_sample_rpow_rnDeriv_eq (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ d : Fin n → Obs X,
        ((sampleMeasure PX σ f n).rnDeriv (sampleMeasure PX σ g n) d) ^ α
        ∂sampleMeasure PX σ g n =
      (∫⁻ z : Obs X,
        ((obsMeasure PX σ f).rnDeriv (obsMeasure PX σ g) z) ^ α
        ∂obsMeasure PX σ g) ^ n := by
  classical
  haveI : IsProbabilityMeasure (sampleMeasure PX σ f n) :=
    sampleMeasure_isProbability PX hσ.ne' hf n
  haveI : IsProbabilityMeasure (sampleMeasure PX σ g n) :=
    sampleMeasure_isProbability PX hσ.ne' hg n
  haveI : ∀ i : Fin n,
      IsProbabilityMeasure ((fun _ : Fin n => obsMeasure PX σ g) i) :=
    fun _ => obsMeasure_isProbability PX hσ.ne' hg
  have hratio_meas : Measurable (obsRatio σ f g) := measurable_obsRatio hf hg
  have hrpow_meas : Measurable (fun z : Obs X => (obsRatio σ f g z) ^ α) :=
    ENNReal.continuous_rpow_const.measurable.comp hratio_meas
  let Xfun : Fin n → (Fin n → Obs X) → ℝ≥0∞ :=
    fun i d => (obsRatio σ f g (d i)) ^ α
  have hXmeas : ∀ i, Measurable (Xfun i) :=
    fun i => hrpow_meas.comp (measurable_pi_apply i)
  have hIndep : iIndepFun Xfun (sampleMeasure PX σ g n) := by
    unfold sampleMeasure
    exact iIndepFun_pi_of_prob (fun _ : Fin n => obsMeasure PX σ g)
      (fun _ => obsMeasure_isProbability PX hσ.ne' hg)
      (fun _ z => (obsRatio σ f g z) ^ α)
      (fun _ => hrpow_meas)
  have hcoord : ∀ i : Fin n,
      ∫⁻ d : Fin n → Obs X, Xfun i d ∂sampleMeasure PX σ g n =
        ∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g := by
    intro i
    have hmap : (sampleMeasure PX σ g n).map (Function.eval i) = obsMeasure PX σ g := by
      unfold sampleMeasure
      exact pi_map_eval_of_prob (fun _ : Fin n => obsMeasure PX σ g)
        (fun _ => obsMeasure_isProbability PX hσ.ne' hg) i
    rw [← lintegral_map (hrpow_meas) (measurable_pi_apply i)]
    rw [hmap]
  have hrn_sample := sampleMeasure_rnDeriv_obsRatio PX hσ hf hg n
  have hrn_obs := obsMeasure_rnDeriv_obsRatio PX hσ hf hg
  calc
    ∫⁻ d : Fin n → Obs X,
        ((sampleMeasure PX σ f n).rnDeriv (sampleMeasure PX σ g n) d) ^ α
        ∂sampleMeasure PX σ g n
        = ∫⁻ d : Fin n → Obs X,
            (∏ i, obsRatio σ f g (d i)) ^ α ∂sampleMeasure PX σ g n := by
      apply lintegral_congr_ae
      filter_upwards [hrn_sample] with d hd
      rw [hd]
    _ = ∫⁻ d : Fin n → Obs X, ∏ i, Xfun i d ∂sampleMeasure PX σ g n := by
      apply lintegral_congr
      intro d
      exact (ENNReal.prod_rpow_of_nonneg
        (s := Finset.univ) (f := fun i => obsRatio σ f g (d i)) hα).symm
    _ = (∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g) ^ n := by
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Xfun hIndep hXmeas]
      simp_rw [hcoord]
      simp [Finset.prod_const]
    _ = (∫⁻ z : Obs X,
          ((obsMeasure PX σ f).rnDeriv (obsMeasure PX σ g) z) ^ α
          ∂obsMeasure PX σ g) ^ n := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [hrn_obs] with z hz
      rw [hz]

lemma obsMeasure_absolutelyContinuous_base (PX : Measure X) (σ : ℝ) (f : X → ℝ) :
    obsMeasure PX σ f ≪ PX.prod volume :=
  withDensity_absolutelyContinuous _ _

lemma base_absolutelyContinuous_obsMeasure (PX : Measure X) {σ : ℝ} (hσ : σ ≠ 0)
    {f : X → ℝ} (hf : Measurable f) :
    PX.prod volume ≪ obsMeasure PX σ f := by
  have hdens : Measurable (obsDensity σ f) :=
    measurable_obsDensity PX σ hf
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  refine withDensity_absolutelyContinuous' hdens.aemeasurable ?_
  filter_upwards with z
  exact (gaussianPDF_pos (f z.1) hv z.2).ne'

lemma obsMeasure_absolutelyContinuous (PX : Measure X) {σ : ℝ} (hσ : σ ≠ 0)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    obsMeasure PX σ f ≪ obsMeasure PX σ g :=
  (obsMeasure_absolutelyContinuous_base PX σ f).trans
    (base_absolutelyContinuous_obsMeasure PX hσ hg)

lemma gaussianPDFReal_ratio {v : ℝ≥0} (hv : v ≠ 0) (μ₁ μ₂ y : ℝ) :
    (gaussianPDFReal μ₂ v y)⁻¹ * gaussianPDFReal μ₁ v y =
      Real.exp (-(y - μ₁) ^ 2 / (2 * (v : ℝ)) + (y - μ₂) ^ 2 / (2 * (v : ℝ))) := by
  have hv0 : (v : ℝ) ≠ 0 := by
    intro h
    apply hv
    exact_mod_cast h
  unfold gaussianPDFReal
  have hs : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := by positivity
  have he₁ : Real.exp (-(y - μ₁) ^ 2 / (2 * (v : ℝ))) ≠ 0 := Real.exp_ne_zero _
  have he₂ : Real.exp (-(y - μ₂) ^ 2 / (2 * (v : ℝ))) ≠ 0 := Real.exp_ne_zero _
  field_simp [hs, he₁, he₂]
  rw [← Real.exp_add]
  congr 1
  field_simp [hv0]
  ring

lemma gaussianPDF_inv_mul {v : ℝ≥0} (hv : v ≠ 0) (μ₁ μ₂ y : ℝ) :
    (gaussianPDF μ₂ v y)⁻¹ * gaussianPDF μ₁ v y =
      ENNReal.ofReal
        (Real.exp (-(y - μ₁) ^ 2 / (2 * (v : ℝ)) +
          (y - μ₂) ^ 2 / (2 * (v : ℝ)))) := by
  have hpos : 0 < gaussianPDFReal μ₂ v y := gaussianPDFReal_pos μ₂ v y hv
  unfold gaussianPDF
  rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    gaussianPDFReal_ratio hv]

lemma measurable_obsDensity_rnDeriv (PX : Measure X) [SigmaFinite PX] {σ : ℝ} (hσ : σ ≠ 0)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (obsMeasure PX σ f).rnDeriv (obsMeasure PX σ g) =ᵐ[obsMeasure PX σ g]
      fun z => (obsDensity σ g z)⁻¹ * obsDensity σ f z := by
  let base : Measure (Obs X) := PX.prod volume
  let df : Obs X → ℝ≥0∞ := obsDensity σ f
  let dg : Obs X → ℝ≥0∞ := obsDensity σ g
  have hdf : Measurable df := measurable_obsDensity PX σ hf
  have hdg : Measurable dg := measurable_obsDensity PX σ hg
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  have hdg_ne0 : ∀ᵐ z ∂base, dg z ≠ 0 := by
    filter_upwards with z
    exact (gaussianPDF_pos (g z.1) hv z.2).ne'
  have hdg_lt_top : ∀ᵐ z ∂base, dg z ≠ ∞ := by
    filter_upwards with z
    exact gaussianPDF_ne_top
  haveI : SigmaFinite (obsMeasure PX σ f) := by
    unfold obsMeasure
    exact SigmaFinite.withDensity_of_ne_top' (fun z => gaussianPDF_ne_top)
  haveI : SigmaFinite base := inferInstance
  haveI : SigmaFinite (base.withDensity df) :=
    SigmaFinite.withDensity_of_ne_top' (fun z => gaussianPDF_ne_top)
  have hstep : (base.withDensity df).rnDeriv (base.withDensity dg) =ᵐ[base]
      fun z => (dg z)⁻¹ * (((base.withDensity df).rnDeriv base) z) := by
    simpa [base, df, dg, obsMeasure] using
      Measure.rnDeriv_withDensity_right (base.withDensity df) base
        hdg.aemeasurable hdg_ne0 hdg_lt_top
  have hleft : (base.withDensity df).rnDeriv base =ᵐ[base] df :=
    Measure.rnDeriv_withDensity base hdf
  have hbase : (base.withDensity df).rnDeriv (base.withDensity dg) =ᵐ[base]
      fun z => (dg z)⁻¹ * df z := by
    filter_upwards [hstep, hleft] with z hz hfz
    rw [hz, hfz]
  exact (obsMeasure_absolutelyContinuous_base PX σ g).ae_eq hbase

lemma obsMeasure_rnDeriv_ae_exp (PX : Measure X) [SigmaFinite PX] {σ : ℝ} (hσ : σ ≠ 0)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (obsMeasure PX σ f).rnDeriv (obsMeasure PX σ g) =ᵐ[obsMeasure PX σ g]
      fun z => ENNReal.ofReal
        (Real.exp (-(z.2 - f z.1) ^ 2 / (2 * σ ^ 2) +
          (z.2 - g z.1) ^ 2 / (2 * σ ^ 2))) := by
  have hrn := measurable_obsDensity_rnDeriv PX hσ hf hg
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  filter_upwards [hrn] with z hz
  rw [hz]
  simpa only [obsDensity, gaussVar] using
    gaussianPDF_inv_mul (v := gaussVar σ) hv (f z.1) (g z.1) z.2

/-- The Rényi divergence of order `α`, as an extended nonnegative real. -/
def renyiDiv {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (μ ν : Measure Ω) : ℝ≥0∞ := by
  classical
  exact
    if hα : 0 < α ∧ α ≠ 1 then
      if hμν : μ ≪ ν then
        let J : ℝ≥0∞ := ∫⁻ ω, (μ.rnDeriv ν ω) ^ α ∂ν
        if J = ∞ then ∞ else ENNReal.ofReal (Real.log J.toReal / (α - 1))
      else ∞
    else 0

/-- The thresholding weight used in (9). -/
def thresholdWeight (lam tau y : ℝ) : ℝ :=
  lam / max 1 ((y / tau) ^ 2)

/-- `exp x` packaged as an `ℝ≥0∞` value. -/
def expENNReal (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

lemma expENNReal_ne_zero (x : ℝ) : expENNReal x ≠ 0 := by
  simp [expENNReal, Real.exp_pos]

lemma expENNReal_ne_top (x : ℝ) : expENNReal x ≠ ∞ := ENNReal.ofReal_ne_top

lemma expENNReal_add (x y : ℝ) : expENNReal (x + y) = expENNReal x * expENNReal y := by
  simp only [expENNReal, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos x).le]

lemma expENNReal_neg_mul (x : ℝ) : expENNReal x * expENNReal (-x) = 1 := by
  rw [← expENNReal_add, add_neg_cancel]
  simp [expENNReal]

lemma thresholdWeight_nonneg {lam tau y : ℝ} (hlam : 0 ≤ lam)
    (htau : 0 < tau) : 0 ≤ thresholdWeight lam tau y := by
  unfold thresholdWeight
  exact div_nonneg hlam (le_trans zero_le_one (le_max_left (1 : ℝ) _))

lemma thresholdWeight_le {lam tau y : ℝ} (hlam : 0 ≤ lam)
    (htau : 0 < tau) : thresholdWeight lam tau y ≤ lam := by
  unfold thresholdWeight
  exact div_le_self hlam (le_max_left (1 : ℝ) _)

lemma thresholdWeight_mul_sq_le {lam tau y : ℝ} (hlam : 0 ≤ lam)
    (htau : 0 < tau) : y ^ 2 * thresholdWeight lam tau y ≤ lam * tau ^ 2 := by
  unfold thresholdWeight
  by_cases h : (1 : ℝ) ≤ (y / tau) ^ 2
  · have hm : max 1 ((y / tau) ^ 2) = (y / tau) ^ 2 := max_eq_right h
    rw [hm]
    have hq : (y / tau) ^ 2 ≠ 0 := by positivity
    have hy : y ≠ 0 := by
      intro hy
      norm_num [hy] at h
    have hy2 : y ^ 2 = tau ^ 2 * (y / tau) ^ 2 := by
      field_simp [htau.ne']
    have heq : y ^ 2 * (lam / (y / tau) ^ 2) = lam * tau ^ 2 := by
      calc
        y ^ 2 * (lam / (y / tau) ^ 2) =
            (tau ^ 2 * (y / tau) ^ 2) * (lam / (y / tau) ^ 2) := by rw [hy2]
        _ = tau ^ 2 * lam := by field_simp [hq, hy]
        _ = lam * tau ^ 2 := by ring
    exact heq.le
  · have h' : (y / tau) ^ 2 ≤ 1 := le_of_not_ge h
    rw [max_eq_left h']
    simp only [div_one]
    have hqabs : |y / tau| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 h'
    rw [abs_div, abs_of_pos htau] at hqabs
    have hy_abs : |y| ≤ tau := (div_le_one htau).1 hqabs
    have hy : y ^ 2 ≤ tau ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    calc
      y ^ 2 * lam ≤ tau ^ 2 * lam := mul_le_mul_of_nonneg_right hy hlam
      _ = lam * tau ^ 2 := by ring

lemma thresholdWeight_eq_lam {lam tau y : ℝ} (htau : 0 < tau) (hy : |y| ≤ tau) :
    thresholdWeight lam tau y = lam := by
  unfold thresholdWeight
  have hy2 : y ^ 2 ≤ tau ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have hq : (y / tau) ^ 2 ≤ 1 := by
    rw [div_pow]
    exact (div_le_one (sq_pos_of_pos htau)).2 hy2
  rw [max_eq_left hq, div_one]

lemma weighted_square_le {w : ℝ → ℝ} {lam tau y a : ℝ} (hw0 : 0 ≤ w y) (hwle : w y ≤ lam)
    (hwy : y ^ 2 * w y ≤ lam * tau ^ 2) :
    w y * (a - y) ^ 2 ≤ 2 * lam * (tau ^ 2 + a ^ 2) := by
  have hsq : (a - y) ^ 2 ≤ 2 * y ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (a + y)]
  calc
    w y * (a - y) ^ 2 ≤ w y * (2 * y ^ 2 + 2 * a ^ 2) := by
      exact mul_le_mul_of_nonneg_left hsq hw0
    _ = 2 * (y ^ 2 * w y) + 2 * (w y * a ^ 2) := by ring
    _ ≤ 2 * (lam * tau ^ 2) + 2 * (lam * a ^ 2) := by
      gcongr
    _ = 2 * lam * (tau ^ 2 + a ^ 2) := by ring

/-- The unnormalized generalized-posterior integral, based directly on (3). -/
def posteriorIntegral {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (prior : Measure F) (d : ι → Obs X) (J : Finset ι) (w : ℝ → ℝ)
    (σ : ℝ) (S : Set F) : ℝ≥0∞ :=
  ∫⁻ f in S, ENNReal.ofReal
    (Real.exp (-(1 / (2 * σ ^ 2)) *
      ∑ i ∈ J, w (d i).2 * (ev f (d i).1 - (d i).2) ^ 2)) ∂prior

/-- The generalized posterior probability of a set `S`. -/
def posteriorProb {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (prior : Measure F) (d : ι → Obs X) (J : Finset ι) (w : ℝ → ℝ)
    (σ : ℝ) (S : Set F) : ℝ≥0∞ :=
  posteriorIntegral ev prior d J w σ S / posteriorIntegral ev prior d J w σ Set.univ

/-- The negative weighted log-likelihood `L_{J,w}` from (4). -/
def negLogLik {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (d : ι → Obs X) (J : Finset ι) (w : ℝ → ℝ) (σ : ℝ) (f : F) : ℝ :=
  (1 / (2 * σ ^ 2)) *
    ∑ i ∈ J, w (d i).2 * (ev f (d i).1 - (d i).2) ^ 2

/-- One summand of the weighted negative log-likelihood. -/
def lossTerm {ι : Type*} (ev : F → X → ℝ) (d : ι → Obs X)
    (w : ℝ → ℝ) (σ : ℝ) (f : F) (i : ι) : ℝ :=
  (1 / (2 * σ ^ 2)) * (w (d i).2 * (ev f (d i).1 - (d i).2) ^ 2)

lemma negLogLik_eq_sum {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (d : ι → Obs X) (J : Finset ι) (w : ℝ → ℝ) (σ : ℝ) (f : F) :
    negLogLik ev d J w σ f = ∑ i ∈ J, lossTerm ev d w σ f i := by
  unfold negLogLik lossTerm
  rw [Finset.mul_sum]

lemma lossTerm_nonneg {ι : Type*} (ev : F → X → ℝ) (d : ι → Obs X)
    (w : ℝ → ℝ) (σ : ℝ) (f : F) (i : ι) (hσ : 0 < σ) (hw : ∀ y, 0 ≤ w y) :
    0 ≤ lossTerm ev d w σ f i := by
  unfold lossTerm
  exact mul_nonneg (one_div_nonneg.mpr (by positivity)) (mul_nonneg (hw _) (sq_nonneg _))

lemma negLogLik_nonneg {ι : Type*} [Fintype ι] (ev : F → X → ℝ) (d : ι → Obs X)
    (J : Finset ι) (w : ℝ → ℝ) (σ : ℝ) (f : F) (hσ : 0 < σ)
    (hw : ∀ y, 0 ≤ w y) : 0 ≤ negLogLik ev d J w σ f := by
  rw [negLogLik_eq_sum]
  exact Finset.sum_nonneg fun i _ => lossTerm_nonneg ev d w σ f i hσ hw

lemma posteriorIntegral_eq_expLoss {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (prior : Measure F) (d : ι → Obs X) (J : Finset ι) (w : ℝ → ℝ)
    (σ : ℝ) (S : Set F) :
    posteriorIntegral ev prior d J w σ S =
      ∫⁻ f in S, expENNReal (-negLogLik ev d J w σ f) ∂prior := by
  simp [posteriorIntegral, expENNReal, negLogLik]

lemma posteriorIntegral_le_one {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (prior : Measure F) [IsProbabilityMeasure prior] (d : ι → Obs X) (J : Finset ι)
    (w : ℝ → ℝ) (σ : ℝ) (S : Set F) (hσ : 0 < σ) (hw : ∀ y, 0 ≤ w y) :
    posteriorIntegral ev prior d J w σ S ≤ 1 := by
  rw [posteriorIntegral_eq_expLoss]
  have hloss : ∀ f, 0 ≤ negLogLik ev d J w σ f := fun f =>
    negLogLik_nonneg ev d J w σ f hσ hw
  have hpoint : ∀ f, expENNReal (-negLogLik ev d J w σ f) ≤ 1 := by
    intro f
    unfold expENNReal
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.exp_le_one_iff.mpr (by linarith [hloss f]))
  calc
    ∫⁻ f in S, expENNReal (-negLogLik ev d J w σ f) ∂prior ≤
        ∫⁻ _f in S, (1 : ℝ≥0∞) ∂prior := by
      exact lintegral_mono (fun f => hpoint f)
    _ = prior S := by simp
    _ ≤ prior Set.univ := measure_mono (Set.subset_univ S)
    _ = 1 := measure_univ

lemma negLogLik_le_penalty {ι : Type*} [Fintype ι] (ev : F → X → ℝ) (d : ι → Obs X)
    (J : Finset ι) (w : ℝ → ℝ) (σ F0 tau lam m : ℝ) (f : F)
    (hσ : 0 < σ) (hlam : 0 ≤ lam) (htau : 0 < tau) (hF0 : 0 ≤ F0)
    (hcard : J.card ≤ m)
    (hw : ∀ y, 0 ≤ w y ∧ w y ≤ lam ∧ y ^ 2 * w y ≤ lam * tau ^ 2)
    (hF : ∀ x, (ev f x) ^ 2 ≤ 4 * F0 ^ 2) :
    negLogLik ev d J w σ f ≤ (lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2) := by
  let C : ℝ := lam * (tau ^ 2 + 4 * F0 ^ 2) / σ ^ 2
  have hC : 0 ≤ C := by
    unfold C
    positivity
  have hterm : ∀ i ∈ J, lossTerm ev d w σ f i ≤ C := by
    intro i _
    have hw' := hw (d i).2
    have hsq := weighted_square_le (w := w) (lam := lam) (tau := tau)
      (y := (d i).2) (a := ev f (d i).1) hw'.1 hw'.2.1 hw'.2.2
    have hFb : (ev f (d i).1) ^ 2 ≤ 4 * F0 ^ 2 := hF _
    have hraw : w (d i).2 * (ev f (d i).1 - (d i).2) ^ 2 ≤
        2 * lam * (tau ^ 2 + 4 * F0 ^ 2) := by
      calc
        w (d i).2 * (ev f (d i).1 - (d i).2) ^ 2 ≤
            2 * lam * (tau ^ 2 + (ev f (d i).1) ^ 2) := by
          exact hsq
        _ ≤ 2 * lam * (tau ^ 2 + 4 * F0 ^ 2) := by
          gcongr
    unfold lossTerm
    have hpre : 0 ≤ 1 / (2 * σ ^ 2) := by positivity
    calc
      (1 / (2 * σ ^ 2)) * (w (d i).2 * (ev f (d i).1 - (d i).2) ^ 2) ≤
          (1 / (2 * σ ^ 2)) * (2 * lam * (tau ^ 2 + 4 * F0 ^ 2)) := by
        exact mul_le_mul_of_nonneg_left hraw hpre
      _ = C := by
        unfold C
        field_simp [hσ.ne']
  rw [negLogLik_eq_sum]
  calc
    ∑ i ∈ J, lossTerm ev d w σ f i ≤ ∑ _i ∈ J, C := Finset.sum_le_sum hterm
    _ = (J.card : ℝ) * C := by simp
    _ ≤ (m : ℝ) * C := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
    _ = (lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2) := by
      unfold C
      ring

lemma negLogLik_univ_eq_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ev : F → X → ℝ) (d d' : ι → Obs X) (O : Finset ι) (w : ℝ → ℝ) (σ : ℝ) (f : F)
    (hagree : ∀ i, i ∉ O → d' i = d i) :
    negLogLik ev d' Finset.univ w σ f =
      negLogLik ev d' O w σ f + negLogLik ev d (Finset.univ \ O) w σ f := by
  rw [negLogLik_eq_sum, negLogLik_eq_sum, negLogLik_eq_sum]
  let g : ι → ℝ := lossTerm ev d' w σ f
  have hsum : ∑ i ∈ Finset.univ, g i =
      ∑ i ∈ O, g i + ∑ i ∈ Finset.univ \ O, g i := by
    have hunion : (Finset.univ : Finset ι) = O ∪ (Finset.univ \ O) := by
      ext i
      simp
    conv_lhs => rw [hunion]
    rw [Finset.sum_union Finset.disjoint_sdiff]
  calc
    ∑ i ∈ Finset.univ, lossTerm ev d' w σ f i = ∑ i ∈ Finset.univ, g i := rfl
    _ = ∑ i ∈ O, g i + ∑ i ∈ Finset.univ \ O, g i := hsum
    _ = ∑ i ∈ O, lossTerm ev d' w σ f i +
          ∑ i ∈ Finset.univ \ O, lossTerm ev d w σ f i := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp only [g, lossTerm]
      have hi' : i ∉ O := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
        exact hi
      rw [hagree i hi']

lemma posteriorProb_le_of_corruption {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ev : F → X → ℝ) (prior : Measure F) [IsProbabilityMeasure prior]
    (d d' : ι → Obs X) (O : Finset ι) (w : ℝ → ℝ)
    (σ F0 tau lam m : ℝ) (S Fn : Set F)
    (hσ : 0 < σ) (hlam : 0 ≤ lam) (htau : 0 < tau) (hF0 : 0 ≤ F0)
    (hOcard : O.card ≤ m) (hagree : ∀ i, i ∉ O → d' i = d i)
    (hw : ∀ y, 0 ≤ w y ∧ w y ≤ lam ∧ y ^ 2 * w y ≤ lam * tau ^ 2)
    (hF : ∀ f ∈ Fn, ∀ x, (ev f x) ^ 2 ≤ 4 * F0 ^ 2)
    (hFn_meas : MeasurableSet Fn)
    (hcleanpos : 0 < posteriorIntegral ev prior d (Finset.univ \ O) w σ Fn) :
    posteriorProb ev prior d' Finset.univ w σ S ≤
      expENNReal ((lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2)) *
        (posteriorIntegral ev prior d (Finset.univ \ O) w σ S /
          posteriorIntegral ev prior d (Finset.univ \ O) w σ Fn) := by
  classical
  let Jc : Finset ι := Finset.univ \ O
  let pen : ℝ := (lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2)
  let A : ℝ≥0∞ := posteriorIntegral ev prior d' Finset.univ w σ S
  let B : ℝ≥0∞ := posteriorIntegral ev prior d' Finset.univ w σ Set.univ
  let CS : ℝ≥0∞ := posteriorIntegral ev prior d Jc w σ S
  let CF : ℝ≥0∞ := posteriorIntegral ev prior d Jc w σ Fn
  have hw0 : ∀ y, 0 ≤ w y := fun y => (hw y).1
  have hnum : A ≤ CS := by
    dsimp only [A, CS]
    rw [posteriorIntegral_eq_expLoss, posteriorIntegral_eq_expLoss]
    apply lintegral_mono
    intro f
    unfold expENNReal
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hsp := negLogLik_univ_eq_split ev d d' O w σ f hagree
    have hnon := negLogLik_nonneg ev d' O w σ f hσ hw0
    rw [hsp]
    linarith
  have hden_lower : expENNReal (-pen) * CF ≤ B := by
    dsimp only [B, CF]
    rw [posteriorIntegral_eq_expLoss ev prior d Jc w σ Fn,
      posteriorIntegral_eq_expLoss ev prior d' Finset.univ w σ Set.univ]
    let g : F → ℝ≥0∞ := fun f =>
      if f ∈ Fn then expENNReal (-pen) * expENNReal (-negLogLik ev d Jc w σ f) else 0
    have hg_eq : ∫⁻ f, g f ∂prior =
        expENNReal (-pen) *
          ∫⁻ f in Fn, expENNReal (-negLogLik ev d Jc w σ f) ∂prior := by
      calc
        ∫⁻ f, g f ∂prior = ∫⁻ f, Fn.indicator
              (fun f => expENNReal (-pen) * expENNReal (-negLogLik ev d Jc w σ f)) f ∂prior := by
          apply lintegral_congr
          intro f
          by_cases hf : f ∈ Fn <;> simp [g, Set.indicator, hf]
        _ = ∫⁻ f in Fn, expENNReal (-pen) * expENNReal (-negLogLik ev d Jc w σ f) ∂prior := by
          rw [lintegral_indicator hFn_meas]
        _ = expENNReal (-pen) * ∫⁻ f in Fn, expENNReal (-negLogLik ev d Jc w σ f) ∂prior := by
          rw [lintegral_const_mul' _ _ (expENNReal_ne_top _)]
    have hle : ∫⁻ f, g f ∂prior ≤
        ∫⁻ f, expENNReal (-negLogLik ev d' Finset.univ w σ f) ∂prior := by
      apply lintegral_mono
      intro f
      by_cases hf : f ∈ Fn
      · simp only [g, if_pos hf]
        have hbound := negLogLik_le_penalty ev d' O w σ F0 tau lam m f hσ hlam htau hF0
          hOcard hw (hF f hf)
        have hsp := negLogLik_univ_eq_split ev d d' O w σ f hagree
        have htot : negLogLik ev d' Finset.univ w σ f ≤
            pen + negLogLik ev d Jc w σ f := by
          dsimp only [pen, Jc]
          rw [hsp]
          linarith
        have hprod : expENNReal (-pen) * expENNReal (-negLogLik ev d Jc w σ f) =
            expENNReal (-pen + -negLogLik ev d Jc w σ f) :=
          (expENNReal_add (-pen) (-negLogLik ev d Jc w σ f)).symm
        rw [hprod]
        unfold expENNReal
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        linarith
      · simp only [g, if_neg hf]
        exact zero_le _
    simpa only [Measure.restrict_univ] using (hg_eq.symm.trans_le hle)
  have hCF_fin : CF ≠ ∞ := by
    have hle := posteriorIntegral_le_one ev prior d Jc w σ Fn hσ hw0
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa only [CF, Jc] using hle)
  have hB_fin : B ≠ ∞ := by
    have hle := posteriorIntegral_le_one ev prior d' Finset.univ w σ Set.univ hσ hw0
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa only [B] using hle)
  have hCF_ne0 : CF ≠ 0 := ne_of_gt (by simpa only [CF, Jc] using hcleanpos)
  have hden_pos : 0 < B := by
    have hposmul : 0 < expENNReal (-pen) * CF :=
      ENNReal.mul_pos (expENNReal_ne_zero _) hCF_ne0
    exact lt_of_lt_of_le hposmul hden_lower
  have hB_ne0 : B ≠ 0 := ne_of_gt hden_pos
  have hCF_le : CF ≤ expENNReal pen * B := by
    have hcancel : expENNReal pen * (expENNReal (-pen) * CF) = CF := by
      rw [← mul_assoc, ← expENNReal_add, add_neg_cancel]
      simp [expENNReal]
    calc
      CF = expENNReal pen * (expENNReal (-pen) * CF) := hcancel.symm
      _ ≤ expENNReal pen * B := by gcongr
  have hR_eq : (CS / CF) * CF = CS := ENNReal.div_mul_cancel hCF_ne0 hCF_fin
  have hle : A ≤ (expENNReal pen * (CS / CF)) * B := by
    calc
      A ≤ CS := hnum
      _ = (CS / CF) * CF := hR_eq.symm
      _ ≤ (CS / CF) * (expENNReal pen * B) := by gcongr
      _ = (expENNReal pen * (CS / CF)) * B := by
        rw [← mul_assoc, mul_comm (CS / CF) (expENNReal pen)]
  have hdiv := ENNReal.div_le_of_le_mul hle
  simpa only [posteriorProb, A, B, CS, CF, Jc, pen] using hdiv

/-- The shifted posterior integral `I_J^w(S)` used in (46). -/
def shiftedIntegral {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (prior : Measure F) (f0 : F) (d : ι → Obs X) (J : Finset ι)
    (w : ℝ → ℝ) (σ : ℝ) (S : Set F) : ℝ≥0∞ :=
  ∫⁻ f in S, ENNReal.ofReal
    (Real.exp (negLogLik ev d J w σ f0 - negLogLik ev d J w σ f)) ∂prior

/-- The contamination radius used for posterior contraction. -/
def contractionRadius (n m : ℕ) (τ ε : ℝ) : ℝ :=
  (m : ℝ) / (n : ℝ) * τ ^ 2 + ε ^ 2

/-- The small-ball set `F_n = {f : ||f - f0||∞ ≤ ε}`. -/
def smallBall (ev : F → X → ℝ) (f0 : F) (ε : ℝ) : Set F :=
  {f | ∀ x, |ev f x - ev f0 x| ≤ ε}

/-! ### Gaussian exponential integrals and observation likelihood ratios -/

lemma lintegral_gaussianReal_exp_linear (a b : ℝ) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.exp (a * ξ + b)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.exp (b + a ^ 2 / 2)) := by
  have hint : Integrable (fun ξ : ℝ => Real.exp (a * ξ + b)) (gaussianReal 0 1) := by
    have h1 : Integrable (fun ξ : ℝ => Real.exp (a * ξ)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a
    have h2 := h1.const_mul (Real.exp b)
    refine h2.congr (Eventually.of_forall fun ξ => ?_)
    change Real.exp b * Real.exp (a * ξ) = Real.exp (a * ξ + b)
    rw [Real.exp_add]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ξ => (Real.exp_pos _).le)]
  congr 1
  calc
    ∫ ξ : ℝ, Real.exp (a * ξ + b) ∂gaussianReal 0 1
        = Real.exp b * ∫ ξ : ℝ, Real.exp (a * ξ) ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      change Real.exp (a * ξ + b) = Real.exp b * Real.exp (a * ξ)
      rw [Real.exp_add]
      ring
    _ = Real.exp b * mgf id (gaussianReal 0 1) a := rfl
    _ = Real.exp b * Real.exp (0 * a + (1 : ℝ) * a ^ 2 / 2) := by
      rw [mgf_id_gaussianReal]
      norm_num
    _ = Real.exp (b + a ^ 2 / 2) := by
      simp [Real.exp_add]

lemma ennreal_ofReal_exp_rpow (x α : ℝ) (hα : 0 ≤ α) :
    (ENNReal.ofReal (Real.exp x)) ^ α = ENNReal.ofReal (Real.exp (x * α)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos x).le hα]
  congr 1
  rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]

lemma obsRatio_comp_add_residual {σ : ℝ} (hσ : σ ≠ 0) {f g : X → ℝ} (x : X) (ξ : ℝ) :
    obsRatio σ f g (x, g x + σ * ξ) =
      ENNReal.ofReal
        (Real.exp (ξ * (f x - g x) / σ - (f x - g x) ^ 2 / (2 * σ ^ 2))) := by
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  unfold obsRatio
  rw [show obsDensity σ g (x, g x + σ * ξ) =
      gaussianPDF (g x) (gaussVar σ) (g x + σ * ξ) from rfl]
  rw [show obsDensity σ f (x, g x + σ * ξ) =
      gaussianPDF (f x) (gaussVar σ) (g x + σ * ξ) from rfl]
  rw [gaussianPDF_inv_mul hv (f x) (g x) (g x + σ * ξ)]
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  simp only [gaussVar, NNReal.coe_mk]
  field_simp [hσ]
  ring

lemma obsRatio_comp_self_add_residual {σ : ℝ} (hσ : σ ≠ 0) {f g : X → ℝ}
    (x : X) (ξ : ℝ) :
    obsRatio σ g f (x, f x + σ * ξ) =
      ENNReal.ofReal
        (Real.exp (-ξ * (f x - g x) / σ - (f x - g x) ^ 2 / (2 * σ ^ 2))) := by
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  unfold obsRatio
  rw [show obsDensity σ f (x, f x + σ * ξ) =
      gaussianPDF (f x) (gaussVar σ) (f x + σ * ξ) from rfl]
  rw [show obsDensity σ g (x, f x + σ * ξ) =
      gaussianPDF (g x) (gaussVar σ) (f x + σ * ξ) from rfl]
  rw [gaussianPDF_inv_mul hv (g x) (f x) (f x + σ * ξ)]
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  simp only [gaussVar, NNReal.coe_mk]
  field_simp [hσ]
  ring

lemma lintegral_obsRatio_rpow_inner {σ : ℝ} (hσ : σ ≠ 0) {f g : X → ℝ}
    (x : X) (α : ℝ) (hα0 : 0 ≤ α) :
    ∫⁻ ξ : ℝ, (obsRatio σ f g (x, g x + σ * ξ)) ^ α ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) := by
  let a : ℝ := α * ((f x - g x) / σ)
  let b : ℝ := -α * (f x - g x) ^ 2 / (2 * σ ^ 2)
  have hpoint : ∀ ξ : ℝ, (obsRatio σ f g (x, g x + σ * ξ)) ^ α =
      ENNReal.ofReal (Real.exp (a * ξ + b)) := by
    intro ξ
    rw [obsRatio_comp_add_residual hσ x ξ, ennreal_ofReal_exp_rpow _ _ hα0]
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    dsimp only [a, b]
    ring
  simp_rw [hpoint]
  rw [lintegral_gaussianReal_exp_linear]
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  dsimp only [a, b]
  field_simp [hσ]
  ring

lemma lintegral_obsRatio_rpow_eq_of_integrable (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {α : ℝ} (hα0 : 0 ≤ α)
    (hint : Integrable (fun x : X =>
      Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) PX) :
    ∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g =
      ENNReal.ofReal (∫ x : X,
        Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) ∂PX) := by
  let G : X → ℝ → ℝ≥0∞ := fun x ξ =>
    (obsRatio σ f g (x, g x + σ * ξ)) ^ α
  have hG : Measurable (fun p : X × ℝ => G p.1 p.2) := by
    have hcomp : Measurable (fun p : X × ℝ => (p.1, g p.1 + σ * p.2)) := by
      have hgx : Measurable (fun p : X × ℝ => g p.1) :=
        hg.comp measurable_fst
      exact measurable_fst.prodMk (hgx.add (measurable_snd.const_mul σ))
    exact (ENNReal.continuous_rpow_const.measurable.comp
      ((measurable_obsRatio hf hg).comp hcomp))
  have hpull : ∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g =
      ∫⁻ z : Obs X, G z.1 ((z.2 - g z.1) / σ) ∂obsMeasure PX σ g := by
    apply lintegral_congr
    intro z
    dsimp only [G]
    congr 2
    field_simp [hσ.ne']
    ring
  rw [hpull, lintegral_obsMeasure_comp_residual PX hσ hg hG]
  have hinner : ∀ x : X,
      ∫⁻ ξ : ℝ, G x ξ ∂gaussianReal 0 1 =
        ENNReal.ofReal (Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) := by
    intro x
    exact lintegral_obsRatio_rpow_inner hσ.ne' x α hα0
  simp_rw [hinner]
  have hint_nonneg : 0 ≤ᵐ[PX] (fun x : X =>
      Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) :=
    Eventually.of_forall fun x => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hint_nonneg]

lemma lintegral_obsRatio_rpow_under_base (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g =
      ENNReal.ofReal (∫ x : X,
        Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) ∂PX) := by
  have hmeas_arg : Measurable (fun x : X =>
      -α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) := by
    have hsq : Measurable (fun x : X => (f x - g x) ^ 2) :=
      (hf.sub hg).pow_const 2
    exact (measurable_const.mul hsq).div_const _
  have hmeas : Measurable (fun x : X =>
      Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) :=
    Real.measurable_exp.comp hmeas_arg
  have hbound : ∀ x : X,
      ‖Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp 0 := by
      apply Real.exp_le_exp.mpr
      have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      have hnonneg : 0 ≤ α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2) := by
        exact div_nonneg (mul_nonneg (mul_nonneg hα0 h1a) (sq_nonneg _)) (by positivity)
      rw [show -α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2) =
          -(α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) by ring]
      exact neg_nonpos.mpr hnonneg
    simpa using hle
  have hint : Integrable (fun x : X =>
      Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) PX :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall hbound)
  exact lintegral_obsRatio_rpow_eq_of_integrable PX hσ hf hg hα0 hint

lemma lintegral_obsRatio_rpow_under_base_of_bound (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {α C : ℝ} (hα0 : 0 ≤ α) (hC : 0 ≤ C)
    (hbound : ∀ x : X, (f x - g x) ^ 2 ≤ C ^ 2) :
    ∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g =
      ENNReal.ofReal (∫ x : X,
        Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) ∂PX) := by
  have hmeas_arg : Measurable (fun x : X =>
      -α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) := by
    have hsq : Measurable (fun x : X => (f x - g x) ^ 2) :=
      (hf.sub hg).pow_const 2
    exact (measurable_const.mul hsq).div_const _
  have hmeas : Measurable (fun x : X =>
      Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) :=
    Real.measurable_exp.comp hmeas_arg
  let K : ℝ := |α * (1 - α)| * C ^ 2 / (2 * σ ^ 2)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by positivity)
  have hbound_exp : ∀ x : X,
      ‖Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))‖ ≤ Real.exp K := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hsq := hbound x
    have : -α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2) ≤ K := by
      let q : ℝ := α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)
      have hgoal : -α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2) = -q := by
        dsimp only [q]
        ring
      rw [hgoal]
      have hdiv_pos : 0 < 2 * σ ^ 2 := by positivity
      have hq_abs : |q| = |α * (1 - α)| * (f x - g x) ^ 2 / (2 * σ ^ 2) := by
        dsimp only [q]
        rw [abs_div, abs_mul, abs_mul]
        rw [show |(f x - g x) ^ 2| = (f x - g x) ^ 2 from abs_of_nonneg (sq_nonneg _)]
        rw [abs_of_pos hdiv_pos]
      calc
        -q ≤ |q| := neg_le_abs q
        _ = |α * (1 - α)| * (f x - g x) ^ 2 / (2 * σ ^ 2) := hq_abs
        _ ≤ |α * (1 - α)| * C ^ 2 / (2 * σ ^ 2) := by
          have habsC : 0 ≤ |α * (1 - α)| := abs_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hsq habsC
          exact div_le_div_of_nonneg_right hmul hdiv_pos.le
        _ = K := rfl
    exact this
  have hint : Integrable (fun x : X =>
      Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) PX :=
    Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp K)
      (Eventually.of_forall hbound_exp)
  exact lintegral_obsRatio_rpow_eq_of_integrable PX hσ hf hg hα0 hint

lemma lintegral_obsRatio_inv_one_add_rpow_le (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε) (hclose : ∀ x, |f x - g x| ≤ ε) :
    ∫⁻ z : Obs X, (obsRatio σ g f z) ^ (1 + lam) ∂obsMeasure PX σ f ≤
      ENNReal.ofReal (Real.exp (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2))) := by
  have hbound : ∀ x : X, (g x - f x) ^ 2 ≤ ε ^ 2 := by
    intro x
    have h := hclose x
    have h' : |g x - f x| ≤ ε := by simpa [abs_sub_comm] using h
    nlinarith [sq_abs (g x - f x), abs_nonneg (g x - f x)]
  have hbase := lintegral_obsRatio_rpow_under_base_of_bound PX hσ hg hf
    (by positivity : 0 ≤ 1 + lam) hε hbound
  rw [hbase]
  apply ENNReal.ofReal_le_ofReal
  calc
    ∫ x : X, Real.exp (-(1 + lam) * (1 - (1 + lam)) * (g x - f x) ^ 2 / (2 * σ ^ 2)) ∂PX
        = ∫ x : X, Real.exp (lam * (1 + lam) * (g x - f x) ^ 2 / (2 * σ ^ 2)) ∂PX := by
      apply integral_congr_ae
      filter_upwards with x
      apply congrArg Real.exp
      ring
    _ ≤ ∫ _x : X, Real.exp (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2)) ∂PX := by
      apply integral_mono_ae
      · refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_)
          (Real.exp (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2))) ?_
        · have hmeas_arg : Measurable (fun x : X =>
              lam * (1 + lam) * (g x - f x) ^ 2 / (2 * σ ^ 2)) := by
            have hsq : Measurable (fun x : X => (g x - f x) ^ 2) :=
              (hg.sub hf).pow_const 2
            exact (measurable_const.mul hsq).div_const _
          exact Real.measurable_exp.comp hmeas_arg
        · filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          have hcoef : 0 ≤ lam * (1 + lam) / (2 * σ ^ 2) := by positivity
          have hmul := mul_le_mul_of_nonneg_left (hbound x) hcoef
          calc
            lam * (1 + lam) * (g x - f x) ^ 2 / (2 * σ ^ 2)
                = (lam * (1 + lam) / (2 * σ ^ 2)) * (g x - f x) ^ 2 := by ring
            _ ≤ (lam * (1 + lam) / (2 * σ ^ 2)) * ε ^ 2 := hmul
            _ = lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2) := by ring
      · exact integrable_const _
      · filter_upwards with x
        apply Real.exp_le_exp.mpr
        have hcoef : 0 ≤ lam * (1 + lam) / (2 * σ ^ 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_left (hbound x) hcoef
        calc
          lam * (1 + lam) * (g x - f x) ^ 2 / (2 * σ ^ 2)
              = (lam * (1 + lam) / (2 * σ ^ 2)) * (g x - f x) ^ 2 := by ring
          _ ≤ (lam * (1 + lam) / (2 * σ ^ 2)) * ε ^ 2 := hmul
          _ = lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2) := by ring
    _ = Real.exp (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2)) := by simp

lemma obsRatio_pos {σ : ℝ} (hσ : σ ≠ 0) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (z : Obs X) : 0 < obsRatio σ f g z := by
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  unfold obsRatio obsDensity
  refine ENNReal.mul_pos ?_ ?_
  · exact ne_of_gt (ENNReal.inv_pos.mpr gaussianPDF_ne_top)
  · exact ne_of_gt (gaussianPDF_pos (f z.1) hv z.2)

lemma lintegral_obsRatio_rpow_le_one (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g ≤ 1 := by
  rw [lintegral_obsRatio_rpow_under_base PX hσ hf hg hα0 hα1]
  apply ENNReal.ofReal_le_one.mpr
  have hmeas_arg : Measurable (fun x : X =>
      -α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) := by
    have hsq : Measurable (fun x : X => (f x - g x) ^ 2) :=
      (hf.sub hg).pow_const 2
    exact (measurable_const.mul hsq).div_const _
  have hmeas : Measurable (fun x : X =>
      Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) :=
    Real.measurable_exp.comp hmeas_arg
  have hbound : ∀ x : X,
      ‖Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp 0 := by
      apply Real.exp_le_exp.mpr
      have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      have hnonneg : 0 ≤ α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2) := by
        exact div_nonneg (mul_nonneg (mul_nonneg hα0 h1a) (sq_nonneg _)) (by positivity)
      rw [show -α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2) =
          -(α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) by ring]
      exact neg_nonpos.mpr hnonneg
    simpa using hle
  have hint : Integrable (fun x : X =>
      Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2))) PX :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall hbound)
  calc
    ∫ x : X, Real.exp (-α * (1 - α) * (f x - g x) ^ 2 / (2 * σ ^ 2)) ∂PX
        ≤ ∫ _x : X, (1 : ℝ) ∂PX := by
      exact integral_mono hint (integrable_const 1) (fun x => by
        simpa using hbound x)
    _ = 1 := by simp

lemma renyiDiv_eq_ofReal_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} (μ ν : Measure Ω) (hα0 : 0 < α) (hα1 : α ≠ 1) (hμν : μ ≪ ν)
    (hJtop : (∫⁻ ω, (μ.rnDeriv ν ω) ^ α ∂ν) ≠ ∞) :
    renyiDiv α μ ν = ENNReal.ofReal
      (Real.log (∫⁻ ω, (μ.rnDeriv ν ω) ^ α ∂ν).toReal / (α - 1)) := by
  classical
  unfold renyiDiv
  have hcond : 0 < α ∧ α ≠ 1 := ⟨hα0, hα1⟩
  simp [hcond, hμν, hJtop]

lemma exp_renyiDiv_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {lam : ℝ} (μ ν : Measure Ω) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hμν : μ ≪ ν) (hJ0 : (∫⁻ ω, (μ.rnDeriv ν ω) ^ lam ∂ν) ≠ 0)
    (hJtop : (∫⁻ ω, (μ.rnDeriv ν ω) ^ lam ∂ν) ≠ ∞)
    (hJ1 : (∫⁻ ω, (μ.rnDeriv ν ω) ^ lam ∂ν) ≤ 1) :
    ENNReal.ofReal (Real.exp (-(1 - lam) * (renyiDiv lam μ ν).toReal)) =
      ∫⁻ ω, (μ.rnDeriv ν ω) ^ lam ∂ν := by
  let J : ℝ≥0∞ := ∫⁻ ω, (μ.rnDeriv ν ω) ^ lam ∂ν
  have hdiv := renyiDiv_eq_ofReal_of_lintegral μ ν hlam0 (ne_of_lt hlam1) hμν hJtop
  have hJpos : 0 < J := pos_iff_ne_zero.mpr hJ0
  have hJto_pos : 0 < J.toReal := ENNReal.toReal_pos hJ0 hJtop
  have hJto_le : J.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hJ1
    simpa using this
  have hlog_le : Real.log J.toReal ≤ 0 := Real.log_nonpos hJto_pos.le hJto_le
  have hden_neg : lam - 1 < 0 := sub_neg.mpr hlam1
  have hquot_nonneg : 0 ≤ Real.log J.toReal / (lam - 1) := by
    exact div_nonneg_of_nonpos hlog_le hden_neg.le
  have hD : (renyiDiv lam μ ν).toReal = Real.log J.toReal / (lam - 1) := by
    rw [hdiv, ENNReal.toReal_ofReal hquot_nonneg]
  rw [hD]
  have hexp : -(1 - lam) * (Real.log J.toReal / (lam - 1)) = Real.log J.toReal := by
    have hne : lam - 1 ≠ 0 := ne_of_lt hden_neg
    field_simp [hne]
    ring
  rw [hexp, Real.exp_log hJto_pos]
  exact ENNReal.ofReal_toReal hJtop

lemma lintegral_obsRatio_rpow_eq_exp_renyi (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∫⁻ z : Obs X, (obsRatio σ f g z) ^ lam ∂obsMeasure PX σ g =
      ENNReal.ofReal (Real.exp (-(1 - lam) *
        (renyiDiv lam (obsMeasure PX σ f) (obsMeasure PX σ g)).toReal)) := by
  let μ := obsMeasure PX σ f
  let ν := obsMeasure PX σ g
  haveI hνprob : IsProbabilityMeasure ν := obsMeasure_isProbability PX hσ.ne' hg
  let J : ℝ≥0∞ := ∫⁻ z, (μ.rnDeriv ν z) ^ lam ∂ν
  have hratio := obsMeasure_rnDeriv_obsRatio PX hσ hf hg
  have hJ_eq : J = ∫⁻ z, (obsRatio σ f g z) ^ lam ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hratio] with z hz
    rw [hz]
  have hJpos0 : 0 < ∫⁻ z, (obsRatio σ f g z) ^ lam ∂ν := by
    have hmeas : Measurable (fun z : Obs X => (obsRatio σ f g z) ^ lam) :=
      ENNReal.continuous_rpow_const.measurable.comp (measurable_obsRatio hf hg)
    rw [lintegral_pos_iff_support hmeas]
    have hsupp : Function.support (fun z : Obs X => (obsRatio σ f g z) ^ lam) = Set.univ := by
      ext z
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ENNReal.rpow_pos_of_nonneg (obsRatio_pos hσ.ne' hf hg z) hlam0.le).ne'
    rw [hsupp]
    simp
  have hJ1 : ∫⁻ z, (obsRatio σ f g z) ^ lam ∂ν ≤ 1 :=
    lintegral_obsRatio_rpow_le_one PX hσ hf hg hlam0.le hlam1.le
  have hJ0 : J ≠ 0 := by
    rw [hJ_eq]
    exact ne_of_gt hJpos0
  have hJtop : J ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    simpa [J, hJ_eq] using hJ1)
  have hJ1' : J ≤ 1 := by
    simpa [J, hJ_eq] using hJ1
  have hμν : μ ≪ ν := obsMeasure_absolutelyContinuous PX hσ.ne' hf hg
  have heq := exp_renyiDiv_eq_lintegral μ ν hlam0 hlam1 hμν hJ0 hJtop hJ1'
  calc
    ∫⁻ z : Obs X, (obsRatio σ f g z) ^ lam ∂obsMeasure PX σ g
        = J := hJ_eq.symm
    _ = ∫⁻ z : Obs X, (μ.rnDeriv ν z) ^ lam ∂ν := rfl
    _ = ENNReal.ofReal (Real.exp (-(1 - lam) * (renyiDiv lam μ ν).toReal)) := heq.symm

lemma lintegral_sample_prod_obsRatio_rpow_subset (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (n : ℕ) (J : Finset (Fin n)) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ d : Fin n → Obs X,
        (∏ i ∈ J, obsRatio σ f g (d i)) ^ α ∂sampleMeasure PX σ g n =
      (∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g) ^ J.card := by
  classical
  haveI : ∀ i : Fin n, IsProbabilityMeasure (obsMeasure PX σ g) :=
    fun _ => obsMeasure_isProbability PX hσ.ne' hg
  haveI : IsProbabilityMeasure (sampleMeasure PX σ g n) :=
    sampleMeasure_isProbability PX hσ.ne' hg n
  have hratio_meas : Measurable (obsRatio σ f g) := measurable_obsRatio hf hg
  have hrpow_meas : Measurable (fun z : Obs X => (obsRatio σ f g z) ^ α) :=
    ENNReal.continuous_rpow_const.measurable.comp hratio_meas
  let gfun : Fin n → Obs X → ℝ≥0∞ := fun i z =>
    if i ∈ J then (obsRatio σ f g z) ^ α else 1
  have hgmeas : ∀ i, Measurable (gfun i) := by
    intro i
    by_cases hi : i ∈ J
    · simp [gfun, hi, hrpow_meas]
    · simp [gfun, hi]
  let Xfun : Fin n → (Fin n → Obs X) → ℝ≥0∞ := fun i d => gfun i (d i)
  have hXmeas : ∀ i, Measurable (Xfun i) :=
    fun i => (hgmeas i).comp (measurable_pi_apply i)
  have hIndep : iIndepFun Xfun (sampleMeasure PX σ g n) := by
    unfold sampleMeasure
    exact iIndepFun_pi_of_prob (fun _ : Fin n => obsMeasure PX σ g)
      (fun _ => obsMeasure_isProbability PX hσ.ne' hg) gfun hgmeas
  have hpoint : ∀ d : Fin n → Obs X,
      (∏ i ∈ J, obsRatio σ f g (d i)) ^ α = ∏ i, Xfun i d := by
    intro d
    rw [← ENNReal.prod_rpow_of_nonneg hα]
    symm
    change (∏ i ∈ Finset.univ, if i ∈ J then (obsRatio σ f g (d i)) ^ α else 1) =
      ∏ i ∈ J, (obsRatio σ f g (d i)) ^ α
    rw [← Finset.prod_subset (Finset.subset_univ J)]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [hi]
    · intro i _ hi
      simp [hi]
  let A : ℝ≥0∞ := ∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂obsMeasure PX σ g
  have hcoord : ∀ i : Fin n,
      ∫⁻ d : Fin n → Obs X, Xfun i d ∂sampleMeasure PX σ g n =
        if i ∈ J then A else 1 := by
    intro i
    have hmap : (sampleMeasure PX σ g n).map (Function.eval i) = obsMeasure PX σ g := by
      unfold sampleMeasure
      exact pi_map_eval_of_prob (fun _ : Fin n => obsMeasure PX σ g)
        (fun _ => obsMeasure_isProbability PX hσ.ne' hg) i
    by_cases hi : i ∈ J
    · simp only [hi, if_true]
      calc
        ∫⁻ d : Fin n → Obs X, Xfun i d ∂sampleMeasure PX σ g n
            = ∫⁻ z : Obs X, (obsRatio σ f g z) ^ α ∂((sampleMeasure PX σ g n).map (Function.eval i)) := by
          dsimp only [Xfun, gfun]
          simp only [hi, if_true]
          rw [← lintegral_map hrpow_meas (measurable_pi_apply i)]
        _ = A := by rw [hmap]
    · simp only [hi, if_false]
      dsimp only [Xfun, gfun]
      simp only [hi, if_false]
      simp
  calc
    ∫⁻ d : Fin n → Obs X,
        (∏ i ∈ J, obsRatio σ f g (d i)) ^ α ∂sampleMeasure PX σ g n
        = ∫⁻ d : Fin n → Obs X, ∏ i, Xfun i d ∂sampleMeasure PX σ g n :=
      lintegral_congr hpoint
    _ = ∏ i : Fin n, ∫⁻ d : Fin n → Obs X, Xfun i d ∂sampleMeasure PX σ g n := by
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Xfun hIndep hXmeas]
    _ = ∏ i : Fin n, (if i ∈ J then A else 1) := by simp_rw [hcoord]
    _ = A ^ J.card := by
      rw [Finset.prod_ite_mem]
      simp

lemma expENNReal_pow (x : ℝ) (k : ℕ) :
    (expENNReal x) ^ k = expENNReal (k * x) := by
  unfold expENNReal
  rw [← ENNReal.ofReal_pow (Real.exp_pos x).le]
  congr 1
  rw [← Real.exp_nat_mul]

lemma obsRatio_eq_exp {σ : ℝ} (hσ : σ ≠ 0) {f g : X → ℝ} (z : Obs X) :
    obsRatio σ f g z = ENNReal.ofReal
      (Real.exp (-(z.2 - f z.1) ^ 2 / (2 * σ ^ 2) + (z.2 - g z.1) ^ 2 / (2 * σ ^ 2))) := by
  have hv : gaussVar σ ≠ 0 := by
    intro h
    have hv' : (gaussVar σ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    have hσ2 : σ ^ 2 = 0 := by simpa [gaussVar] using hv'
    exact (pow_ne_zero 2 hσ) hσ2
  unfold obsRatio obsDensity
  rw [gaussianPDF_inv_mul hv (f z.1) (g z.1) z.2]
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  simp only [gaussVar, NNReal.coe_mk]

lemma expENNReal_negLogLik_diff_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ev : F → X → ℝ) {σ lam : ℝ} (hσ : σ ≠ 0) (hlam : 0 ≤ lam)
    (d : ι → Obs X) (J : Finset ι) (a b : F) :
    expENNReal (negLogLik ev d J (fun _ => lam) σ b -
        negLogLik ev d J (fun _ => lam) σ a) =
      (∏ i ∈ J, obsRatio σ (ev a) (ev b) (d i)) ^ lam := by
  let EE : ι → ℝ := fun i =>
    -((d i).2 - ev a (d i).1) ^ 2 / (2 * σ ^ 2) +
      ((d i).2 - ev b (d i).1) ^ 2 / (2 * σ ^ 2)
  have hdiff : negLogLik ev d J (fun _ => lam) σ b -
      negLogLik ev d J (fun _ => lam) σ a =
      ∑ i ∈ J, lam * EE i := by
    unfold negLogLik
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [EE]
    field_simp [hσ]
    ring
  have hprod : (∏ i ∈ J, obsRatio σ (ev a) (ev b) (d i)) =
      ENNReal.ofReal (Real.exp (∑ i ∈ J, EE i)) := by
    calc
      ∏ i ∈ J, obsRatio σ (ev a) (ev b) (d i)
          = ∏ i ∈ J, ENNReal.ofReal (Real.exp (EE i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        dsimp only [EE]
        exact obsRatio_eq_exp hσ (d i)
      _ = ENNReal.ofReal (∏ i ∈ J, Real.exp (EE i)) := by
        rw [ENNReal.ofReal_prod_of_nonneg]
        intro i hi
        exact (Real.exp_pos _).le
      _ = ENNReal.ofReal (Real.exp (∑ i ∈ J, EE i)) := by
        rw [Real.exp_sum]
  calc
    expENNReal (negLogLik ev d J (fun _ => lam) σ b -
        negLogLik ev d J (fun _ => lam) σ a)
        = ENNReal.ofReal (Real.exp (∑ i ∈ J, lam * EE i)) := by
      rw [hdiff]
      rfl
    _ = ENNReal.ofReal (Real.exp (lam * ∑ i ∈ J, EE i)) := by
      congr 2
      rw [Finset.mul_sum]
    _ = ENNReal.ofReal (Real.exp ((∑ i ∈ J, EE i) * lam)) := by
      rw [mul_comm]
    _ = (ENNReal.ofReal (Real.exp (∑ i ∈ J, EE i))) ^ lam := by
      exact (ennreal_ofReal_exp_rpow _ _ hlam).symm
    _ = (∏ i ∈ J, obsRatio σ (ev a) (ev b) (d i)) ^ lam := by
      rw [hprod]

lemma measurable_negLogLik_joint {ι : Type*} [Fintype ι]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    {w : ℝ → ℝ} (hw : Measurable w) (σ : ℝ) (J : Finset ι) :
    Measurable (fun p : (ι → Obs X) × F => negLogLik ev p.1 J w σ p.2) := by
  unfold negLogLik
  have hsum : Measurable (fun p : (ι → Obs X) × F =>
      ∑ i ∈ J, w (p.1 i).2 * (ev p.2 (p.1 i).1 - (p.1 i).2) ^ 2) := by
    apply Finset.measurable_sum
    intro i hi
    have hcoord : Measurable (fun p : (ι → Obs X) × F => p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hx : Measurable (fun p : (ι → Obs X) × F => (p.1 i).1) :=
      measurable_fst.comp hcoord
    have hy : Measurable (fun p : (ι → Obs X) × F => (p.1 i).2) :=
      measurable_snd.comp hcoord
    have hfx : Measurable (fun p : (ι → Obs X) × F => ev p.2 (p.1 i).1) :=
      hev.comp (measurable_snd.prodMk hx)
    exact (hw.comp hy).mul ((hfx.sub hy).pow_const 2)
  exact measurable_const.mul hsum

lemma measurable_negLogLik_f {ι : Type*} [Fintype ι]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    {w : ℝ → ℝ} (hw : Measurable w) (σ : ℝ) (J : Finset ι) (d : ι → Obs X) :
    Measurable (fun f : F => negLogLik ev d J w σ f) := by
  have hconst : Measurable (fun _ : F => d) := measurable_const
  have h := (measurable_negLogLik_joint (F := F) (X := X) (ι := ι) hev hw σ J).comp
    (hconst.prodMk measurable_id)
  simpa [Function.comp_def] using h

lemma measurable_negLogLik_d {ι : Type*} [Fintype ι]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    {w : ℝ → ℝ} (hw : Measurable w) (σ : ℝ) (J : Finset ι) (f : F) :
    Measurable (fun d : ι → Obs X => negLogLik ev d J w σ f) := by
  have hconst : Measurable (fun _ : ι → Obs X => f) := measurable_const
  have h := (measurable_negLogLik_joint (F := F) (X := X) (ι := ι) hev hw σ J).comp
    (measurable_id.prodMk hconst)
  simpa [Function.comp_def] using h

lemma obsMeasure_renyiDiv_ne_top (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    renyiDiv lam (obsMeasure PX σ f) (obsMeasure PX σ g) ≠ ∞ := by
  let μ := obsMeasure PX σ f
  let ν := obsMeasure PX σ g
  haveI : IsProbabilityMeasure ν := obsMeasure_isProbability PX hσ.ne' hg
  let J : ℝ≥0∞ := ∫⁻ z, (μ.rnDeriv ν z) ^ lam ∂ν
  have hratio := obsMeasure_rnDeriv_obsRatio PX hσ hf hg
  have hJ_eq : J = ∫⁻ z, (obsRatio σ f g z) ^ lam ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hratio] with z hz
    rw [hz]
  have hJle : J ≤ 1 := by
    rw [hJ_eq]
    exact lintegral_obsRatio_rpow_le_one PX hσ hf hg hlam0.le hlam1.le
  have hJtop : J ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hJle
  have hμν : μ ≪ ν := obsMeasure_absolutelyContinuous PX hσ.ne' hf hg
  rw [renyiDiv_eq_ofReal_of_lintegral μ ν hlam0 (ne_of_lt hlam1) hμν hJtop]
  exact ENNReal.ofReal_ne_top

lemma lintegral_sample_product_obsRatio_rpow_eq_renyi (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (n : ℕ) (J : Finset (Fin n)) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∫⁻ d : Fin n → Obs X,
        (∏ i ∈ J, obsRatio σ f g (d i)) ^ lam ∂sampleMeasure PX σ g n =
      ENNReal.ofReal (Real.exp (-(1 - lam) * (J.card : ℝ) *
        (renyiDiv lam (obsMeasure PX σ f) (obsMeasure PX σ g)).toReal)) := by
  rw [lintegral_sample_prod_obsRatio_rpow_subset PX hσ hf hg n J hlam0.le]
  rw [lintegral_obsRatio_rpow_eq_exp_renyi PX hσ hf hg hlam0 hlam1]
  let D := renyiDiv lam (obsMeasure PX σ f) (obsMeasure PX σ g)
  have hDtop : D ≠ ∞ := obsMeasure_renyiDiv_ne_top PX hσ hf hg hlam0 hlam1
  change (expENNReal (-(1 - lam) * D.toReal)) ^ J.card =
    ENNReal.ofReal (Real.exp (-(1 - lam) * (J.card : ℝ) * D.toReal))
  rw [expENNReal_pow]
  unfold expENNReal
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  ring

/-! ### Counting small index sets -/

/-- All subsets of `Fin n` having cardinality at most `m`. -/
def indexSetsLe (n m : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun J => J.card ≤ m)

lemma mem_indexSetsLe {n m : ℕ} {J : Finset (Fin n)} :
    J ∈ indexSetsLe n m ↔ J.card ≤ m := by
  simp [indexSetsLe]

lemma succ_le_pow_of_two_le {n m : ℕ} (hn : 2 ≤ n) : m + 1 ≤ n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        m + 1 + 1 ≤ 2 * (m + 1) := by omega
        _ ≤ n * n ^ m := Nat.mul_le_mul hn ih
        _ = n ^ (m + 1) := by rw [pow_succ, mul_comm]

lemma card_indexSetsLe_le {n m : ℕ} (hn : 2 ≤ n) :
    (indexSetsLe n m).card ≤ n ^ (2 * m) := by
  classical
  let univPow : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  have hunivPow : univPow = (Finset.univ : Finset (Finset (Fin n))) := by
    ext J
    simp [univPow]
  have hpartition := Finset.sum_card_fiberwise_eq_card_filter univPow (Finset.range (m + 1))
    (fun J : Finset (Fin n) => J.card)
  have hfilter : {J ∈ univPow | J.card ∈ Finset.range (m + 1)} = indexSetsLe n m := by
    ext J
    simp [univPow, indexSetsLe, Nat.lt_succ_iff]
  rw [hfilter] at hpartition
  have hfiber : ∀ k ∈ Finset.range (m + 1),
      ({J ∈ univPow | J.card = k}).card = Nat.choose n k := by
    intro k hk
    have hset : {J ∈ univPow | J.card = k} = Finset.univ.powersetCard k := by
      ext J
      simp [univPow, Finset.mem_powersetCard, and_comm]
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfiber] at hpartition
  calc
    (indexSetsLe n m).card = ∑ k ∈ Finset.range (m + 1), Nat.choose n k := hpartition.symm
    _ ≤ ∑ k ∈ Finset.range (m + 1), n ^ k := by
      exact Finset.sum_le_sum fun k _ => Nat.choose_le_pow n k
    _ ≤ ∑ _k ∈ Finset.range (m + 1), n ^ m := by
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = (m + 1) * n ^ m := by simp
    _ ≤ n ^ m * n ^ m := by
      exact Nat.mul_le_mul_right _ (succ_le_pow_of_two_le hn)
    _ = n ^ (2 * m) := by
      rw [← pow_add]
      congr 1
      omega

lemma card_indexSetsLe_le_exp {n m : ℕ} (hn : 2 ≤ n) :
    ((indexSetsLe n m).card : ℝ) ≤ Real.exp (2 * (m : ℝ) * Real.log n) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnat := card_indexSetsLe_le (n := n) (m := m) hn
  have hcast : (((indexSetsLe n m).card : ℕ) : ℝ) ≤ ((n : ℝ) ^ (2 * m)) := by
    exact_mod_cast hnat
  calc
    ((indexSetsLe n m).card : ℝ) ≤ (n : ℝ) ^ (2 * m) := hcast
    _ = (Real.exp (Real.log n)) ^ (2 * m) := by rw [Real.exp_log hnpos]
    _ = Real.exp ((2 * m : ℕ) * Real.log n) := by
      rw [Real.exp_nat_mul]
    _ = Real.exp (2 * (m : ℝ) * Real.log n) := by
      congr 1
      push_cast
      ring

/-! ### Changing the base measure on retained indices -/

lemma lintegral_obsRatio_one (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ z : Obs X, obsRatio σ f g z ∂obsMeasure PX σ g = 1 := by
  have h := lintegral_obsRatio_rpow_under_base PX hσ hf hg (α := 1) (by norm_num) le_rfl
  simpa using h

lemma lintegral_sample_subset_obsRatio_rpow_change_base
    (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (N : ℕ) (K : Finset (Fin N)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ d : Fin N → Obs X,
        (∏ i ∈ K, obsRatio σ f g (d i)) ^ lam ∂sampleMeasure PX σ f N =
      (∫⁻ z : Obs X, (obsRatio σ f g z) ^ (1 + lam) ∂obsMeasure PX σ g) ^ K.card := by
  classical
  haveI : ∀ i : Fin N, IsProbabilityMeasure (obsMeasure PX σ g) :=
    fun _ => obsMeasure_isProbability PX hσ.ne' hg
  haveI : IsProbabilityMeasure (sampleMeasure PX σ g N) :=
    sampleMeasure_isProbability PX hσ.ne' hg N
  let r : Obs X → ℝ≥0∞ := obsRatio σ f g
  let RK : (Fin N → Obs X) → ℝ≥0∞ := fun d => ∏ i ∈ K, r (d i)
  let Rall : (Fin N → Obs X) → ℝ≥0∞ := fun d => ∏ i : Fin N, r (d i)
  have hr_meas : Measurable r := measurable_obsRatio hf hg
  have hRK_meas : Measurable RK := by
    apply Finset.measurable_prod
    intro i hi
    exact hr_meas.comp (measurable_pi_apply i)
  have hRpow_meas : Measurable (fun d : Fin N → Obs X => RK d ^ lam) :=
    ENNReal.continuous_rpow_const.measurable.comp hRK_meas
  have hRall_meas : Measurable Rall := by
    apply Finset.measurable_prod
    intro i hi
    exact hr_meas.comp (measurable_pi_apply i)
  have hsample := sampleMeasure_eq_withDensity_product_obsRatio PX hσ hf hg N
  have hchange :
      ∫⁻ d : Fin N → Obs X, RK d ^ lam ∂sampleMeasure PX σ f N =
        ∫⁻ d : Fin N → Obs X, RK d ^ lam * Rall d ∂sampleMeasure PX σ g N := by
    rw [hsample]
    have h := lintegral_withDensity_eq_lintegral_mul (sampleMeasure PX σ g N)
      hRall_meas hRpow_meas
    simpa [Pi.mul_apply, mul_comm] using h
  let A : ℝ≥0∞ := ∫⁻ z : Obs X, (r z) ^ (1 + lam) ∂obsMeasure PX σ g
  let gfun : Fin N → Obs X → ℝ≥0∞ := fun i z =>
    if i ∈ K then (r z) ^ (1 + lam) else r z
  have hgmeas : ∀ i, Measurable (gfun i) := by
    intro i
    by_cases hi : i ∈ K
    · simp only [gfun, if_pos hi]
      exact ENNReal.continuous_rpow_const.measurable.comp hr_meas
    · simp only [gfun, if_neg hi]
      exact hr_meas
  let Xfun : Fin N → (Fin N → Obs X) → ℝ≥0∞ := fun i d => gfun i (d i)
  have hXmeas : ∀ i, Measurable (Xfun i) :=
    fun i => (hgmeas i).comp (measurable_pi_apply i)
  have hIndep : iIndepFun Xfun (sampleMeasure PX σ g N) := by
    unfold sampleMeasure
    exact iIndepFun_pi_of_prob (fun _ : Fin N => obsMeasure PX σ g)
      (fun _ => obsMeasure_isProbability PX hσ.ne' hg) gfun hgmeas
  have hpoint : ∀ d : Fin N → Obs X,
      RK d ^ lam * Rall d = ∏ i, Xfun i d := by
    intro d
    let x : Fin N → ℝ≥0∞ := fun i => r (d i)
    have hRK : RK d = ∏ i ∈ K, x i := rfl
    have hRall : Rall d = ∏ i, x i := rfl
    let O : Finset (Fin N) := Finset.univ \ K
    have hsplit : (∏ i : Fin N, x i) = (∏ i ∈ K, x i) * ∏ i ∈ O, x i := by
      rw [show (Finset.univ : Finset (Fin N)) = K ∪ O by
        ext i; simp [O]]
      rw [Finset.prod_union Finset.disjoint_sdiff]
    have hprodK : (∏ i ∈ K, x i) ^ lam = ∏ i ∈ K, (x i) ^ lam :=
      (ENNReal.prod_rpow_of_nonneg hlam).symm
    have hinner : ∀ i ∈ K, (x i) ^ lam * x i = (x i) ^ (1 + lam) := by
      intro i hi
      calc
        (x i) ^ lam * x i = x i * (x i) ^ lam := by rw [mul_comm]
        _ = (x i) ^ (1 : ℝ) * (x i) ^ lam := by rw [ENNReal.rpow_one]
        _ = (x i) ^ (1 + lam) :=
          (ENNReal.rpow_add_of_nonneg 1 lam zero_le_one hlam).symm
    calc
      RK d ^ lam * Rall d
          = (∏ i ∈ K, x i) ^ lam * ((∏ i ∈ K, x i) * ∏ i ∈ O, x i) := by
            rw [hRK, hRall, hsplit]
      _ = ((∏ i ∈ K, x i) ^ lam * ∏ i ∈ K, x i) * ∏ i ∈ O, x i := by
            rw [mul_assoc]
      _ = (∏ i ∈ K, (x i) ^ lam * x i) * ∏ i ∈ O, x i := by
            rw [hprodK, Finset.prod_mul_distrib]
      _ = (∏ i ∈ K, (x i) ^ (1 + lam)) * ∏ i ∈ O, x i := by
            rw [Finset.prod_congr rfl hinner]
      _ = ∏ i, Xfun i d := by
            rw [Finset.prod_ite]
            simp [Xfun, gfun, O, x, Finset.filter_mem_eq_inter, Finset.sdiff_eq_filter]
  have hrewrite : ∫⁻ d : Fin N → Obs X, RK d ^ lam * Rall d ∂sampleMeasure PX σ g N =
      ∫⁻ d : Fin N → Obs X, ∏ i, Xfun i d ∂sampleMeasure PX σ g N := by
    exact lintegral_congr hpoint
  have hcoord : ∀ i : Fin N,
      ∫⁻ d : Fin N → Obs X, Xfun i d ∂sampleMeasure PX σ g N =
        if i ∈ K then A else 1 := by
    intro i
    have hmap : (sampleMeasure PX σ g N).map (Function.eval i) = obsMeasure PX σ g := by
      unfold sampleMeasure
      exact pi_map_eval_of_prob (fun _ : Fin N => obsMeasure PX σ g)
        (fun _ => obsMeasure_isProbability PX hσ.ne' hg) i
    by_cases hi : i ∈ K
    · simp only [hi, if_true]
      have hrpow_meas : Measurable (fun z : Obs X => (r z) ^ (1 + lam)) :=
        ENNReal.continuous_rpow_const.measurable.comp hr_meas
      calc
        ∫⁻ d : Fin N → Obs X, Xfun i d ∂sampleMeasure PX σ g N
            = ∫⁻ z : Obs X, (r z) ^ (1 + lam) ∂((sampleMeasure PX σ g N).map (Function.eval i)) := by
          dsimp only [Xfun, gfun]
          simp only [hi, if_true]
          rw [← lintegral_map hrpow_meas (measurable_pi_apply i)]
        _ = A := by rw [hmap]
    · simp only [hi, if_false]
      calc
        ∫⁻ d : Fin N → Obs X, Xfun i d ∂sampleMeasure PX σ g N
            = ∫⁻ z : Obs X, r z ∂((sampleMeasure PX σ g N).map (Function.eval i)) := by
          dsimp only [Xfun, gfun]
          simp only [hi, if_false]
          rw [← lintegral_map hr_meas (measurable_pi_apply i)]
        _ = ∫⁻ z : Obs X, r z ∂obsMeasure PX σ g := by rw [hmap]
        _ = 1 := lintegral_obsRatio_one PX hσ hf hg
  rw [hchange, hrewrite]
  calc
    ∫⁻ d : Fin N → Obs X, ∏ i, Xfun i d ∂sampleMeasure PX σ g N
        = ∏ i : Fin N, ∫⁻ d : Fin N → Obs X, Xfun i d ∂sampleMeasure PX σ g N := by
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Xfun hIndep hXmeas]
    _ = ∏ i : Fin N, (if i ∈ K then A else 1) := by simp_rw [hcoord]
    _ = A ^ K.card := by
      rw [Finset.prod_ite_mem]
      simp

lemma measurable_ev_section {ev : F → X → ℝ}
    (hev : Measurable (fun p : F × X => ev p.1 p.2)) (f : F) :
    Measurable (ev f) := by
  have hconst : Measurable (fun _ : X => f) := measurable_const
  have h := hev.comp (hconst.prodMk measurable_id)
  simpa [Function.comp_def] using h

lemma measurable_obsDensity_eval {ev : F → X → ℝ}
    (hev : Measurable (fun p : F × X => ev p.1 p.2)) (σ : ℝ) :
    Measurable (fun p : F × Obs X => obsDensity σ (ev p.1) p.2) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun q => gaussianPDF q.1 (gaussVar σ) q.2
  let map : F × Obs X → ℝ × ℝ := fun p => (ev p.1 p.2.1, p.2.2)
  have hg : Measurable g := measurable_gaussianPDF_param (gaussVar σ)
  have hx : Measurable (fun p : F × Obs X => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun p : F × Obs X => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hfx : Measurable (fun p : F × Obs X => ev p.1 p.2.1) :=
    hev.comp (measurable_fst.prodMk hx)
  have hmap : Measurable map := hfx.prodMk hy
  simpa [obsDensity, g, map, Function.comp_def] using hg.comp hmap

lemma measurable_obsRatio_eval {ev : F → X → ℝ}
    (hev : Measurable (fun p : F × X => ev p.1 p.2)) {f0 : F}
    (hf0 : Measurable (ev f0)) (σ : ℝ) :
    Measurable (fun p : F × Obs X =>
      obsRatio σ (ev p.1) (ev f0) p.2) := by
  have hnum : Measurable (fun p : F × Obs X => obsDensity σ (ev p.1) p.2) :=
    measurable_obsDensity_eval (ev := ev) hev σ
  have hden0 : Measurable (fun z : Obs X => obsDensity σ (ev f0) z) :=
    measurable_obsDensity (0 : Measure X) σ hf0
  have hden : Measurable (fun p : F × Obs X => obsDensity σ (ev f0) p.2) :=
    hden0.comp measurable_snd
  simpa [obsRatio] using hden.inv.mul hnum

lemma renyiDiv_toReal_eq_log_lintegral_obsRatio
    (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (renyiDiv lam (obsMeasure PX σ f) (obsMeasure PX σ g)).toReal =
      Real.log (∫⁻ z : Obs X,
        (obsRatio σ f g z) ^ lam ∂obsMeasure PX σ g).toReal / (lam - 1) := by
  let μ := obsMeasure PX σ f
  let ν := obsMeasure PX σ g
  let J : ℝ≥0∞ := ∫⁻ z : Obs X, (μ.rnDeriv ν z) ^ lam ∂ν
  let J' : ℝ≥0∞ := ∫⁻ z : Obs X, (obsRatio σ f g z) ^ lam ∂ν
  have hratio := obsMeasure_rnDeriv_obsRatio PX hσ hf hg
  have hJ_eq : J = J' := by
    apply lintegral_congr_ae
    filter_upwards [hratio] with z hz
    rw [hz]
  have hJ_le : J' ≤ 1 :=
    lintegral_obsRatio_rpow_le_one PX hσ hf hg hlam0.le hlam1.le
  have hJtop : J ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rwa [hJ_eq]
  have hJ0 : J ≠ 0 := by
    have hJexp := lintegral_obsRatio_rpow_eq_exp_renyi PX hσ hf hg hlam0 hlam1
    have hJ'_ne : J' ≠ 0 := by
      change (∫⁻ z : Obs X,
        (obsRatio σ f g z) ^ lam ∂obsMeasure PX σ g) ≠ 0
      rw [hJexp]
      exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    intro h0
    apply hJ'_ne
    rwa [← hJ_eq]
  have hJto_pos : 0 < J.toReal := ENNReal.toReal_pos hJ0 hJtop
  have hJto_le : J.toReal ≤ 1 := by
    have hJle : J ≤ 1 := by
      simpa [hJ_eq] using hJ_le
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hJle
    simpa using h
  have hlog_le : Real.log J.toReal ≤ 0 := Real.log_nonpos hJto_pos.le hJto_le
  have hden_neg : lam - 1 < 0 := sub_neg.mpr hlam1
  have hquot_nonneg : 0 ≤ Real.log J.toReal / (lam - 1) :=
    div_nonneg_of_nonpos hlog_le hden_neg.le
  have hμν : μ ≪ ν := obsMeasure_absolutelyContinuous PX hσ.ne' hf hg
  have hdiv := renyiDiv_eq_ofReal_of_lintegral μ ν hlam0 (ne_of_lt hlam1) hμν hJtop
  rw [hdiv, ENNReal.toReal_ofReal hquot_nonneg]
  change Real.log J.toReal / (lam - 1) = Real.log J'.toReal / (lam - 1)
  rw [hJ_eq]

lemma measurable_renyiDiv_toReal
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    {σ : ℝ} (hσ : 0 < σ) (f0 : F)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Measurable (fun f : F =>
      (renyiDiv lam (obsMeasure PX σ (ev f))
        (obsMeasure PX σ (ev f0))).toReal) := by
  let ν := obsMeasure PX σ (ev f0)
  let hf0 : Measurable (ev f0) := measurable_ev_section hev f0
  haveI : IsProbabilityMeasure ν := obsMeasure_isProbability PX hσ.ne' hf0
  let R : F × Obs X → ℝ≥0∞ := fun p =>
    (obsRatio σ (ev p.1) (ev f0) p.2) ^ lam
  have hratio_meas : Measurable (fun p : F × Obs X =>
      obsRatio σ (ev p.1) (ev f0) p.2) :=
    measurable_obsRatio_eval (ev := ev) hev hf0 σ
  have hR : Measurable R :=
    ENNReal.continuous_rpow_const.measurable.comp hratio_meas
  have hJ_meas : Measurable (fun f : F =>
      ∫⁻ z : Obs X, (obsRatio σ (ev f) (ev f0) z) ^ lam ∂ν) := by
    simpa only [R, Function.comp_def, Prod.mk.eta] using
      hR.lintegral_prod_right' (ν := ν)
  have hlog_meas : Measurable (fun f : F =>
      Real.log (∫⁻ z : Obs X,
        (obsRatio σ (ev f) (ev f0) z) ^ lam ∂ν).toReal) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp hJ_meas)
  have hfun_meas : Measurable (fun f : F =>
      Real.log (∫⁻ z : Obs X,
        (obsRatio σ (ev f) (ev f0) z) ^ lam ∂ν).toReal / (lam - 1)) :=
    hlog_meas.div_const _
  have hEq : (fun f : F =>
      (renyiDiv lam (obsMeasure PX σ (ev f))
        (obsMeasure PX σ (ev f0))).toReal) =
      fun f : F => Real.log (∫⁻ z : Obs X,
        (obsRatio σ (ev f) (ev f0) z) ^ lam ∂ν).toReal / (lam - 1) := by
    funext f
    exact renyiDiv_toReal_eq_log_lintegral_obsRatio PX hσ
      (measurable_ev_section hev f) hf0 hlam0 hlam1
  rw [hEq]
  exact hfun_meas

lemma measurableSet_renyiDiv_superlevel
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    {σ : ℝ} (hσ : 0 < σ) (f0 : F)
    {lam threshold : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    MeasurableSet {f : F |
      threshold ≤ (renyiDiv lam (obsMeasure PX σ (ev f))
        (obsMeasure PX σ (ev f0))).toReal} :=
  measurableSet_le measurable_const
    (measurable_renyiDiv_toReal PX hev hσ f0 hlam0 hlam1)

lemma lintegral_exp_negLogLik_diff_retained_le
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    {σ lam ε : ℝ} (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 ≤ ε)
    (n : ℕ) (K : Finset (Fin n)) (f f0 : F) (hK : K.card ≤ n)
    (hclose : ∀ x, |ev f x - ev f0 x| ≤ ε) :
    ∫⁻ d : Fin n → Obs X,
        expENNReal (negLogLik ev d K (fun _ => lam) σ f -
          negLogLik ev d K (fun _ => lam) σ f0) ∂sampleMeasure PX σ (ev f0) n ≤
      expENNReal (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2) * (n : ℝ)) := by
  let C : ℝ := lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hf0 : Measurable (ev f0) := measurable_ev_section hev f0
  have hf : Measurable (ev f) := measurable_ev_section hev f
  have hpoint : ∀ d : Fin n → Obs X,
      expENNReal (negLogLik ev d K (fun _ => lam) σ f -
          negLogLik ev d K (fun _ => lam) σ f0) =
        (∏ i ∈ K, obsRatio σ (ev f0) (ev f) (d i)) ^ lam := by
    intro d
    exact expENNReal_negLogLik_diff_eq_prod ev hσ.ne' hlam0.le d K f0 f
  have hbase :
      (∫⁻ z : Obs X, (obsRatio σ (ev f0) (ev f) z) ^ (1 + lam)
          ∂obsMeasure PX σ (ev f)) ≤
        expENNReal C := by
    have hclose' : ∀ x, |ev f x - ev f0 x| ≤ ε := hclose
    simpa [expENNReal, C] using
      lintegral_obsRatio_inv_one_add_rpow_le (PX := PX) hσ hf hf0 hlam0 hε hclose'
  calc
    ∫⁻ d : Fin n → Obs X,
        expENNReal (negLogLik ev d K (fun _ => lam) σ f -
          negLogLik ev d K (fun _ => lam) σ f0) ∂sampleMeasure PX σ (ev f0) n
        = ∫⁻ d : Fin n → Obs X,
            (∏ i ∈ K, obsRatio σ (ev f0) (ev f) (d i)) ^ lam
              ∂sampleMeasure PX σ (ev f0) n := by
          exact lintegral_congr hpoint
    _ = (∫⁻ z : Obs X, (obsRatio σ (ev f0) (ev f) z) ^ (1 + lam)
            ∂obsMeasure PX σ (ev f)) ^ K.card := by
          exact lintegral_sample_subset_obsRatio_rpow_change_base PX hσ hf0 hf n K hlam0.le
    _ ≤ (expENNReal C) ^ K.card := by
          gcongr
    _ = expENNReal ((K.card : ℝ) * C) := expENNReal_pow C K.card
    _ ≤ expENNReal ((n : ℝ) * C) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hKC : (K.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hK
          exact mul_le_mul_of_nonneg_right hKC hC
    _ = expENNReal (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2) * (n : ℝ)) := by
          congr 1
          dsimp only [C]
          ring

lemma lintegral_shiftedIntegral_le_of_renyi
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ lam η M ζ2 : ℝ} (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hη : η < 1) (hM : 0 ≤ M) (hζ2 : 0 ≤ ζ2)
    (n : ℕ) (K : Finset (Fin n)) (f0 : F)
    (hK : (n : ℝ) * (1 - η) ≤ (K.card : ℝ))
    (S : Set F) (hSmeas : MeasurableSet S)
    (hS : ∀ f ∈ S,
      M * ζ2 ≤ (1 - η) * (1 - lam) *
        (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal) :
    ∫⁻ d : Fin n → Obs X,
        shiftedIntegral ev prior f0 d K (fun _ => lam) σ S
          ∂sampleMeasure PX σ (ev f0) n ≤
      expENNReal (-(M * (n : ℝ) * ζ2)) := by
  classical
  let P : Measure (Fin n → Obs X) := sampleMeasure PX σ (ev f0) n
  let w : ℝ → ℝ := fun _ => lam
  let H : (Fin n → Obs X) → F → ℝ≥0∞ := fun d f =>
    ENNReal.ofReal (Real.exp (negLogLik ev d K w σ f0 - negLogLik ev d K w σ f))
  have hw : Measurable w := measurable_const
  have hL : Measurable (fun p : (Fin n → Obs X) × F => negLogLik ev p.1 K w σ p.2) :=
    measurable_negLogLik_joint (F := F) (X := X) (ι := Fin n) hev hw σ K
  have hLf0 : Measurable (fun p : (Fin n → Obs X) × F => negLogLik ev p.1 K w σ f0) :=
    (measurable_negLogLik_d (F := F) (X := X) (ι := Fin n) hev hw σ K f0).comp
      measurable_fst
  have hH : Measurable (fun p : (Fin n → Obs X) × F =>
      H p.1 p.2) := by
    dsimp only [H]
    exact (Real.measurable_exp.comp (hLf0.sub hL)).ennreal_ofReal
  have hf0 : Measurable (ev f0) := measurable_ev_section hev f0
  haveI : IsProbabilityMeasure P := sampleMeasure_isProbability PX hσ.ne' hf0 n
  have hinner : ∀ f : F,
      ∫⁻ d : Fin n → Obs X, H d f ∂P =
        ENNReal.ofReal (Real.exp (-(1 - lam) * (K.card : ℝ) *
          (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal)) := by
    intro f
    have hf : Measurable (ev f) := measurable_ev_section hev f
    have hpoint : ∀ d : Fin n → Obs X,
        H d f = (∏ i ∈ K, obsRatio σ (ev f) (ev f0) (d i)) ^ lam := by
      intro d
      change expENNReal (negLogLik ev d K w σ f0 - negLogLik ev d K w σ f) = _
      simpa only [w] using expENNReal_negLogLik_diff_eq_prod ev hσ.ne' hlam0.le d K f f0
    calc
      ∫⁻ d : Fin n → Obs X, H d f ∂P
          = ∫⁻ d : Fin n → Obs X,
              (∏ i ∈ K, obsRatio σ (ev f) (ev f0) (d i)) ^ lam
                ∂sampleMeasure PX σ (ev f0) n := by
            exact lintegral_congr hpoint
      _ = ENNReal.ofReal (Real.exp (-(1 - lam) * (K.card : ℝ) *
            (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal)) := by
            exact lintegral_sample_product_obsRatio_rpow_eq_renyi PX hσ hf hf0 n K hlam0 hlam1
  have hterm_le : ∀ f ∈ S,
      ENNReal.ofReal (Real.exp (-(1 - lam) * (K.card : ℝ) *
        (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal)) ≤
        expENNReal (-(M * (n : ℝ) * ζ2)) := by
    intro f hf
    let D : ℝ := (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    have hη0 : 0 ≤ 1 - η := sub_nonneg.mpr hη.le
    have hlam0' : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hprod1 : (n : ℝ) * (M * ζ2) ≤
        (n : ℝ) * ((1 - η) * (1 - lam) * D) := by
      exact mul_le_mul_of_nonneg_left (hS f hf) hn0
    have hprod2 : (n : ℝ) * (1 - η) * ((1 - lam) * D) ≤
        (K.card : ℝ) * ((1 - lam) * D) := by
      exact mul_le_mul_of_nonneg_right hK (mul_nonneg hlam0' hD0)
    have hge : M * (n : ℝ) * ζ2 ≤ (K.card : ℝ) * (1 - lam) * D := by
      calc
        M * (n : ℝ) * ζ2 = (n : ℝ) * (M * ζ2) := by ring
        _ ≤ (n : ℝ) * ((1 - η) * (1 - lam) * D) := hprod1
        _ = (n : ℝ) * (1 - η) * ((1 - lam) * D) := by ring
        _ ≤ (K.card : ℝ) * ((1 - lam) * D) := hprod2
        _ = (K.card : ℝ) * (1 - lam) * D := by ring
    unfold expENNReal
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    ∫⁻ d : Fin n → Obs X, shiftedIntegral ev prior f0 d K (fun _ => lam) σ S ∂P
        = ∫⁻ d : Fin n → Obs X, ∫⁻ f : F, H d f ∂(prior.restrict S) ∂P := by
          rfl
    _ = ∫⁻ f : F, ∫⁻ d : Fin n → Obs X, H d f ∂P ∂(prior.restrict S) := by
          exact lintegral_lintegral_swap (μ := P) (ν := prior.restrict S)
            (f := fun d f => H d f) hH.aemeasurable
    _ = ∫⁻ f : F,
          ENNReal.ofReal (Real.exp (-(1 - lam) * (K.card : ℝ) *
            (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal))
          ∂(prior.restrict S) := by
          exact lintegral_congr hinner
    _ ≤ ∫⁻ _f : F, expENNReal (-(M * (n : ℝ) * ζ2)) ∂(prior.restrict S) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hSmeas] with f hf
          exact hterm_le f hf
    _ = expENNReal (-(M * (n : ℝ) * ζ2)) * prior S := by
          simp
    _ ≤ expENNReal (-(M * (n : ℝ) * ζ2)) := by
          have hprob : prior S ≤ 1 := by
            exact (measure_mono (Set.subset_univ S)).trans_eq measure_univ
          calc
            expENNReal (-(M * (n : ℝ) * ζ2)) * prior S
                ≤ expENNReal (-(M * (n : ℝ) * ζ2)) * 1 := by gcongr
            _ = expENNReal (-(M * (n : ℝ) * ζ2)) := by simp

lemma inv_lintegral_expENNReal_neg_le {μ : Measure F} [IsProbabilityMeasure μ]
    {x : F → ℝ} (hx : Measurable x) :
    (∫⁻ f : F, expENNReal (-x f) ∂μ)⁻¹ ≤ ∫⁻ f : F, expENNReal (x f) ∂μ := by
  let a : F → ℝ≥0∞ := fun f => expENNReal (x f)
  let b : F → ℝ≥0∞ := fun f => expENNReal (-x f)
  have ha : Measurable a := (Real.measurable_exp.comp hx).ennreal_ofReal
  have hb : Measurable b := (Real.measurable_exp.comp hx.neg).ennreal_ofReal
  have hsqrt : ∀ f : F, a f ^ (1 / 2 : ℝ) * b f ^ (1 / 2 : ℝ) = 1 := by
    intro f
    dsimp only [a, b, expENNReal]
    rw [ennreal_ofReal_exp_rpow _ _ (by norm_num),
      ennreal_ofReal_exp_rpow _ _ (by norm_num)]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_eq_one.mpr
    rw [← Real.exp_add]
    have harg : x f * (1 / 2 : ℝ) + (-x f) * (1 / 2 : ℝ) = 0 := by ring
    rw [harg, Real.exp_zero]
  have hleft : ∫⁻ f : F, a f ^ (1 / 2 : ℝ) * b f ^ (1 / 2 : ℝ) ∂μ = 1 := by
    simp_rw [hsqrt]
    simp
  have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := μ) ha.aemeasurable hb.aemeasurable
    (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hholder' : (1 : ℝ≥0∞) ≤
      (∫⁻ f : F, a f ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ f : F, b f ∂μ) ^ (1 / 2 : ℝ) := by
    simpa only [hleft] using hholder
  let Z : ℝ≥0∞ := ∫⁻ f : F, a f ∂μ
  let Y : ℝ≥0∞ := ∫⁻ f : F, b f ∂μ
  have hsquare : (1 : ℝ≥0∞) ≤ Z * Y := by
    have hs := ENNReal.pow_le_pow_left hholder' (n := 2)
    rw [one_pow, mul_pow] at hs
    change (1 : ℝ≥0∞) ≤ (∫⁻ f : F, a f ∂μ) * ∫⁻ f : F, b f ∂μ
    have hZ : ((∫⁻ f : F, a f ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) =
        ∫⁻ f : F, a f ∂μ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hY : ((∫⁻ f : F, b f ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) =
        ∫⁻ f : F, b f ∂μ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simpa only [hZ, hY] using hs
  have hY_ne0 : Y ≠ 0 := by
    intro hY0
    have hzero : Z * Y = 0 := by simp [hY0]
    rw [hzero] at hsquare
    simpa using hsquare
  have hZ_ne0 : Z ≠ 0 := by
    intro hZ0
    have hzero : Z * Y = 0 := by simp [hZ0]
    rw [hzero] at hsquare
    simpa using hsquare
  have hcomm : (1 : ℝ≥0∞) ≤ Y * Z := by simpa [mul_comm] using hsquare
  refine (ENNReal.inv_le_iff_le_mul (a := Y) (b := Z) ?_ ?_).2 hcomm
  · intro _
    exact hY_ne0
  · intro _
    exact hZ_ne0

lemma expENNReal_inv (x : ℝ) : (expENNReal x)⁻¹ = expENNReal (-x) := by
  have h := expENNReal_neg_mul (-x)
  simpa using (ENNReal.eq_inv_of_mul_eq_one_left h).symm

lemma expENNReal_le_of_expENNReal_mul_inv_le {A G : ℝ} {y : ℝ≥0∞}
    (h : expENNReal (-A) * y⁻¹ ≤ expENNReal (-G)) :
    expENNReal (G - A) ≤ y := by
  have hm : expENNReal A * (expENNReal (-A) * y⁻¹) ≤
      expENNReal A * expENNReal (-G) := mul_le_mul_left' h _
  rw [← mul_assoc, expENNReal_neg_mul A, one_mul] at hm
  have hm2 : y⁻¹ ≤ expENNReal (A - G) := by
    rw [← expENNReal_add] at hm
    convert hm using 2
  have hinv := ENNReal.inv_le_iff_inv_le.mp hm2
  rw [expENNReal_inv] at hinv
  have hsub : -(A - G) = G - A := by ring
  simpa only [hsub] using hinv

/-- The prior normalized by conditioning on a measurable event. -/
def conditionalPrior (prior : Measure F) (S : Set F) : Measure F :=
  (prior S)⁻¹ • prior.restrict S

lemma conditionalPrior_isProbability {prior : Measure F} [IsProbabilityMeasure prior]
    {S : Set F} (hpos : 0 < prior S) (htop : prior S ≠ ∞) :
    IsProbabilityMeasure (conditionalPrior prior S) := by
  refine ⟨?_⟩
  unfold conditionalPrior
  rw [Measure.smul_apply, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' htop

lemma lintegral_conditional_exp_negLogLik_le
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ lam ε : ℝ} (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 ≤ ε)
    (n : ℕ) (K : Finset (Fin n)) (f0 : F)
    (Fn : Set F) (hFn : MeasurableSet Fn)
    (hFn_sub : ∀ f ∈ Fn, ∀ x, |ev f x - ev f0 x| ≤ ε)
    (hpos : 0 < prior Fn) (htop : prior Fn ≠ ∞) (hK : K.card ≤ n) :
    ∫⁻ d : Fin n → Obs X,
        (∫⁻ f : F,
          expENNReal (negLogLik ev d K (fun _ => lam) σ f -
            negLogLik ev d K (fun _ => lam) σ f0)
          ∂conditionalPrior prior Fn)
        ∂sampleMeasure PX σ (ev f0) n ≤
      expENNReal (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2) * (n : ℝ)) := by
  classical
  let P : Measure (Fin n → Obs X) := sampleMeasure PX σ (ev f0) n
  let μ : Measure F := conditionalPrior prior Fn
  haveI : IsProbabilityMeasure P :=
    sampleMeasure_isProbability PX hσ.ne' (measurable_ev_section hev f0) n
  haveI hμ : IsProbabilityMeasure μ := conditionalPrior_isProbability hpos htop
  let w : ℝ → ℝ := fun _ => lam
  let H : (Fin n → Obs X) → F → ℝ≥0∞ := fun d f =>
    expENNReal (negLogLik ev d K w σ f - negLogLik ev d K w σ f0)
  have hw : Measurable w := measurable_const
  have hL : Measurable (fun p : (Fin n → Obs X) × F => negLogLik ev p.1 K w σ p.2) :=
    measurable_negLogLik_joint (F := F) (X := X) (ι := Fin n) hev hw σ K
  have hLf0 : Measurable (fun p : (Fin n → Obs X) × F => negLogLik ev p.1 K w σ f0) :=
    (measurable_negLogLik_d (F := F) (X := X) (ι := Fin n) hev hw σ K f0).comp
      measurable_fst
  have hH : Measurable (fun p : (Fin n → Obs X) × F => H p.1 p.2) := by
    dsimp only [H]
    exact (Real.measurable_exp.comp (hL.sub hLf0)).ennreal_ofReal
  have hae : ∀ᵐ f ∂μ, f ∈ Fn := by
    dsimp only [μ, conditionalPrior]
    exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr htop)).2
      (ae_restrict_mem hFn)
  calc
    ∫⁻ d : Fin n → Obs X, (∫⁻ f : F, H d f ∂μ) ∂P
        = ∫⁻ f : F, (∫⁻ d : Fin n → Obs X, H d f ∂P) ∂μ := by
          exact lintegral_lintegral_swap (μ := P) (ν := μ)
            (f := fun d f => H d f) hH.aemeasurable
    _ ≤ ∫⁻ _f : F, expENNReal (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2) * (n : ℝ)) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hae] with f hf
          simpa only [H, w] using
            lintegral_exp_negLogLik_diff_retained_le PX hev hσ hlam0 hlam1 hε n K f f0 hK
              (hFn_sub f hf)
    _ = expENNReal (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2) * (n : ℝ)) := by simp

lemma lemma3_fixed_retained_prob_le
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ lam ε : ℝ} (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 ≤ ε)
    (n m : ℕ) (K : Finset (Fin n)) (f0 : F)
    (hK : K.card ≤ n)
    (hFn_meas : MeasurableSet (smallBall ev f0 ε))
    (hprior : expENNReal (-((n : ℝ) * ε ^ 2)) ≤ prior (smallBall ev f0 ε)) :
    sampleMeasure PX σ (ev f0) n
        { d : Fin n → Obs X |
            shiftedIntegral ev prior f0 d K (fun _ => lam) σ (smallBall ev f0 ε) ≤
              expENNReal (-(2 * (m : ℝ) * Real.log n +
                (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) } ≤
      expENNReal (-(2 * (m : ℝ) * Real.log n +
        lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
  classical
  let Fn : Set F := smallBall ev f0 ε
  let A : ℝ := (n : ℝ) * ε ^ 2
  let c1 : ℝ := lam * (1 + lam) / σ ^ 2
  let c2 : ℝ := lam * (1 + lam) / (2 * σ ^ 2)
  let gamma : ℝ := 2 * (m : ℝ) * Real.log n + (1 + c1) * A
  let P : Measure (Fin n → Obs X) := sampleMeasure PX σ (ev f0) n
  let w : ℝ → ℝ := fun _ => lam
  let p : ℝ≥0∞ := prior Fn
  let μ : Measure F := conditionalPrior prior Fn
  have hw : Measurable w := measurable_const
  have hp_pos : 0 < p := by
    have hEpos : (0 : ℝ≥0∞) < expENNReal (-A) := by
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact lt_of_lt_of_le hEpos (by simpa only [p, Fn, A] using hprior)
  have hp_le_one : p ≤ 1 := by
    dsimp only [p, Fn]
    simpa using measure_mono (μ := prior) (Set.subset_univ (smallBall ev f0 ε))
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp_le_one
  haveI : IsProbabilityMeasure P :=
    sampleMeasure_isProbability PX hσ.ne' (measurable_ev_section hev f0) n
  haveI hμprob : IsProbabilityMeasure μ := conditionalPrior_isProbability hp_pos hp_top
  let x : (Fin n → Obs X) → F → ℝ := fun d f =>
    negLogLik ev d K w σ f - negLogLik ev d K w σ f0
  let Y : (Fin n → Obs X) → ℝ≥0∞ := fun d => ∫⁻ f : F, expENNReal (x d f) ∂μ
  let Zμ : (Fin n → Obs X) → ℝ≥0∞ := fun d => ∫⁻ f : F, expENNReal (-x d f) ∂μ
  have hx_meas : ∀ d, Measurable (fun f : F => x d f) := by
    intro d
    have hf : Measurable (fun f : F => negLogLik ev d K w σ f) :=
      measurable_negLogLik_f (F := F) (X := X) (ι := Fin n) hev hw σ K d
    have hf0 : Measurable (fun _ : F => negLogLik ev d K w σ f0) := measurable_const
    exact hf.sub hf0
  have hrecip : ∀ d : Fin n → Obs X, (Y d)⁻¹ ≤ Zμ d := by
    intro d
    have hx' : Measurable (fun f : F => -x d f) := (hx_meas d).neg
    have h := inv_lintegral_expENNReal_neg_le (μ := μ) hx'
    simpa only [Y, Zμ, neg_neg] using h
  have hshift_eq : ∀ d : Fin n → Obs X,
      shiftedIntegral ev prior f0 d K w σ Fn =
        ∫⁻ f in Fn, expENNReal (-x d f) ∂prior := by
    intro d
    unfold shiftedIntegral expENNReal x w
    apply lintegral_congr
    intro f
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    ring
  have hZ_eq : ∀ d : Fin n → Obs X, Zμ d = p⁻¹ * shiftedIntegral ev prior f0 d K w σ Fn := by
    intro d
    dsimp only [Zμ, μ, conditionalPrior, p]
    rw [lintegral_smul_measure]
    simp only [smul_eq_mul]
    rw [← hshift_eq d]
  have hI_eq : ∀ d : Fin n → Obs X,
      shiftedIntegral ev prior f0 d K w σ Fn = p * Zμ d := by
    intro d
    rw [hZ_eq d]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hp_pos.ne' hp_top, one_mul]
  have hI_ge : ∀ d : Fin n → Obs X,
      expENNReal (-A) * (Y d)⁻¹ ≤ shiftedIntegral ev prior f0 d K w σ Fn := by
    intro d
    rw [hI_eq d]
    calc
      expENNReal (-A) * (Y d)⁻¹ ≤ p * (Y d)⁻¹ := by gcongr
      _ ≤ p * Zμ d := by gcongr; exact hrecip d
  have hsubset :
      { d : Fin n → Obs X |
          shiftedIntegral ev prior f0 d K w σ Fn ≤ expENNReal (-gamma) } ⊆
        { d : Fin n → Obs X | expENNReal (gamma - A) ≤ Y d } := by
    intro d hd
    apply expENNReal_le_of_expENNReal_mul_inv_le (A := A) (G := gamma) (y := Y d)
    exact le_trans (hI_ge d) hd
  have hL : Measurable (fun p : (Fin n → Obs X) × F => negLogLik ev p.1 K w σ p.2) :=
    measurable_negLogLik_joint (F := F) (X := X) (ι := Fin n) hev hw σ K
  have hLf0 : Measurable (fun p : (Fin n → Obs X) × F => negLogLik ev p.1 K w σ f0) :=
    (measurable_negLogLik_d (F := F) (X := X) (ι := Fin n) hev hw σ K f0).comp
      measurable_fst
  have hYmeas : Measurable Y := by
    have hjoint : Measurable (fun p : (Fin n → Obs X) × F =>
        expENNReal (negLogLik ev p.1 K w σ p.2 - negLogLik ev p.1 K w σ f0)) := by
      exact (Real.measurable_exp.comp (hL.sub hLf0)).ennreal_ofReal
    simpa only [Y, x] using hjoint.lintegral_prod_right'
  have hY_bound : ∫⁻ d : Fin n → Obs X, Y d ∂P ≤ expENNReal (c2 * A) := by
    have hraw := lintegral_conditional_exp_negLogLik_le PX hev prior hσ hlam0 hlam1 hε
      n K f0 Fn hFn_meas (fun f hf x => hf x) hp_pos hp_top hK
    have hexp_eq : expENNReal (lam * (1 + lam) * ε ^ 2 / (2 * σ ^ 2) * (n : ℝ)) =
        expENNReal (c2 * A) := by
      congr 1
      dsimp only [c2, A]
      ring
    rw [hexp_eq] at hraw
    simpa only [Y, x, P, μ, w, Fn] using hraw
  have hmarkov := meas_ge_le_lintegral_div (μ := P) (f := Y) hYmeas.aemeasurable
    (expENNReal_ne_zero (gamma - A)) (expENNReal_ne_top (gamma - A))
  have hfinal : expENNReal (c2 * A) / expENNReal (gamma - A) =
      expENNReal (-(2 * (m : ℝ) * Real.log n + c2 * A)) := by
    rw [div_eq_mul_inv, expENNReal_inv, ← expENNReal_add]
    congr 1
    dsimp only [gamma, A, c1, c2]
    ring
  calc
    P { d : Fin n → Obs X |
        shiftedIntegral ev prior f0 d K w σ Fn ≤ expENNReal (-gamma) }
        ≤ P { d : Fin n → Obs X | expENNReal (gamma - A) ≤ Y d } := by
          exact measure_mono hsubset
    _ ≤ (∫⁻ d : Fin n → Obs X, Y d ∂P) / expENNReal (gamma - A) := hmarkov
    _ ≤ expENNReal (c2 * A) / expENNReal (gamma - A) := by gcongr
    _ = expENNReal (-(2 * (m : ℝ) * Real.log n +
          lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
          simpa only [c2, A] using hfinal

lemma measurable_shiftedIntegral
    {ι : Type*} [Fintype ι]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    {w : ℝ → ℝ} (hw : Measurable w) (σ : ℝ) (prior : Measure F)
    [IsFiniteMeasure prior] (f0 : F) (K : Finset ι) (S : Set F) :
    Measurable (fun d : ι → Obs X =>
      shiftedIntegral ev prior f0 d K w σ S) := by
  let H : (ι → Obs X) × F → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (negLogLik ev p.1 K w σ f0 -
      negLogLik ev p.1 K w σ p.2))
  have hL : Measurable (fun p : (ι → Obs X) × F => negLogLik ev p.1 K w σ p.2) :=
    measurable_negLogLik_joint (F := F) (X := X) (ι := ι) hev hw σ K
  have hLf0 : Measurable (fun p : (ι → Obs X) × F => negLogLik ev p.1 K w σ f0) :=
    (measurable_negLogLik_d (F := F) (X := X) (ι := ι) hev hw σ K f0).comp measurable_fst
  have hH : Measurable H := by
    dsimp only [H]
    exact (Real.measurable_exp.comp (hLf0.sub hL)).ennreal_ofReal
  haveI : IsFiniteMeasure (prior.restrict S) := inferInstance
  have hmeas : Measurable (fun d : ι → Obs X =>
      ∫⁻ f : F, H (d, f) ∂prior.restrict S) := by
    simpa only [Function.comp_def, Prod.mk.eta] using hH.lintegral_prod_right'
      (ν := prior.restrict S)
  simpa only [shiftedIntegral, H] using hmeas

lemma lemma3_union_event_prob_le
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ lam ε : ℝ} (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 ≤ ε)
    (n m : ℕ) (hn : 2 ≤ n) (f0 : F)
    (hFn_meas : MeasurableSet (smallBall ev f0 ε))
    (hprior : expENNReal (-((n : ℝ) * ε ^ 2)) ≤ prior (smallBall ev f0 ε)) :
    sampleMeasure PX σ (ev f0) n
        { d : Fin n → Obs X |
            ∃ J ∈ indexSetsLe n m,
              shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
                  (smallBall ev f0 ε) ≤
                expENNReal (-(2 * (m : ℝ) * Real.log n +
                  (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) } ≤
      expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
  classical
  let P := sampleMeasure PX σ (ev f0) n
  let bad : Finset (Fin n) → Set (Fin n → Obs X) := fun J =>
    { d : Fin n → Obs X |
        shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
            (smallBall ev f0 ε) ≤
          expENNReal (-(2 * (m : ℝ) * Real.log n +
            (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) }
  have hset :
      { d : Fin n → Obs X |
          ∃ J ∈ indexSetsLe n m,
            shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
                (smallBall ev f0 ε) ≤
              expENNReal (-(2 * (m : ℝ) * Real.log n +
                (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) } =
        ⋃ J ∈ indexSetsLe n m, bad J := by
    ext d
    simp [bad]
  rw [hset]
  have hunion : P (⋃ J ∈ indexSetsLe n m, bad J) ≤
      ∑ J ∈ indexSetsLe n m, P (bad J) := measure_biUnion_finset_le _ _
  have hterm : ∀ J ∈ indexSetsLe n m, P (bad J) ≤
      expENNReal (-(2 * (m : ℝ) * Real.log n +
        lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
    intro J _
    have hcard : (Finset.univ \ J).card ≤ n := by
      calc
        (Finset.univ \ J).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.sdiff_subset)
        _ = n := by simp
    exact lemma3_fixed_retained_prob_le PX hev prior hσ hlam0 hlam1 hε n m
      (Finset.univ \ J) f0
      hcard hFn_meas hprior
  have hsum : ∑ J ∈ indexSetsLe n m, P (bad J) ≤
      ((indexSetsLe n m).card : ℝ≥0∞) *
        expENNReal (-(2 * (m : ℝ) * Real.log n +
          lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
    calc
      ∑ J ∈ indexSetsLe n m, P (bad J)
          ≤ ∑ _J ∈ indexSetsLe n m,
              expENNReal (-(2 * (m : ℝ) * Real.log n +
                lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
            exact Finset.sum_le_sum hterm
      _ = ((indexSetsLe n m).card : ℝ≥0∞) *
            expENNReal (-(2 * (m : ℝ) * Real.log n +
              lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_le_nat : ((indexSetsLe n m).card : ℝ) ≤
      Real.exp (2 * (m : ℝ) * Real.log n) := card_indexSetsLe_le_exp hn
  have hcard_le : ((indexSetsLe n m).card : ℝ≥0∞) ≤
      expENNReal (2 * (m : ℝ) * Real.log n) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard_le_nat
  calc
    P (⋃ J ∈ indexSetsLe n m, bad J)
        ≤ ∑ J ∈ indexSetsLe n m, P (bad J) := hunion
    _ ≤ ((indexSetsLe n m).card : ℝ≥0∞) *
          expENNReal (-(2 * (m : ℝ) * Real.log n +
            lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := hsum
    _ ≤ expENNReal (2 * (m : ℝ) * Real.log n) *
          expENNReal (-(2 * (m : ℝ) * Real.log n +
            lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
          gcongr
    _ = expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
          rw [← expENNReal_add]
          congr 1
          ring

lemma lemma3_good_event_prob_ge
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ lam ε : ℝ} (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 ≤ ε)
    (n m : ℕ) (hn : 2 ≤ n) (f0 : F)
    (hFn_meas : MeasurableSet (smallBall ev f0 ε))
    (hprior : expENNReal (-((n : ℝ) * ε ^ 2)) ≤ prior (smallBall ev f0 ε)) :
    1 - expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) ≤
      sampleMeasure PX σ (ev f0) n
        { d : Fin n → Obs X |
            ∀ J ∈ indexSetsLe n m,
              expENNReal (-(2 * (m : ℝ) * Real.log n +
                (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) <
                shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
                  (smallBall ev f0 ε) } := by
  let P := sampleMeasure PX σ (ev f0) n
  let bad := { d : Fin n → Obs X |
      ∃ J ∈ indexSetsLe n m,
        shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
            (smallBall ev f0 ε) ≤
          expENNReal (-(2 * (m : ℝ) * Real.log n +
            (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) }
  let good := { d : Fin n → Obs X |
      ∀ J ∈ indexSetsLe n m,
        expENNReal (-(2 * (m : ℝ) * Real.log n +
          (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) <
          shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
            (smallBall ev f0 ε) }
  have hcompl : good = badᶜ := by
    ext d
    simp only [good, bad, Set.mem_setOf_eq, Set.mem_compl_iff, not_exists, not_and,
      not_le]
  haveI : IsProbabilityMeasure P :=
    sampleMeasure_isProbability PX hσ.ne' (measurable_ev_section hev f0) n
  have hbad := lemma3_union_event_prob_le (PX := PX) (ev := ev) hev prior
    hσ hlam0 hlam1 hε n m hn f0 hFn_meas hprior
  have hbad_meas : MeasurableSet bad := by
    let badJ : Finset (Fin n) → Set (Fin n → Obs X) := fun J =>
      { d : Fin n → Obs X |
          shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
              (smallBall ev f0 ε) ≤
            expENNReal (-(2 * (m : ℝ) * Real.log n +
              (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) }
    have hset : bad = ⋃ J ∈ indexSetsLe n m, badJ J := by
      ext d
      simp [bad, badJ]
    rw [hset]
    apply MeasurableSet.biUnion (indexSetsLe n m).countable_toSet
    intro J _
    dsimp only [badJ]
    exact measurableSet_le
      (measurable_shiftedIntegral (ev := ev) hev measurable_const σ prior f0
        (Finset.univ \ J)
        (smallBall ev f0 ε)) measurable_const
  have hcompl_meas : P good = 1 - P bad := by
    rw [hcompl]
    calc
      P badᶜ = P Set.univ - P bad := measure_compl hbad_meas (measure_ne_top P bad)
      _ = 1 - P bad := by rw [measure_univ]
  calc
    1 - expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2)))
        ≤ 1 - P bad := tsub_le_tsub_left hbad 1
    _ = P good := hcompl_meas.symm


lemma lintegral_sum_indexSets_shiftedIntegral_le_of_renyi
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ lam η M ζ2 : ℝ} (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hη : η < 1) (hM : 0 ≤ M) (hζ2 : 0 ≤ ζ2)
    (n m : ℕ) (hn : 2 ≤ n) (hmη : (m : ℝ) / (n : ℝ) ≤ η) (f0 : F)
    (S : Set F) (hSmeas : MeasurableSet S)
    (hS : ∀ f ∈ S,
      M * ζ2 ≤ (1 - η) * (1 - lam) *
        (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal) :
    ∫⁻ d : Fin n → Obs X,
        (∑ J ∈ indexSetsLe n m,
          shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S)
        ∂sampleMeasure PX σ (ev f0) n ≤
      expENNReal (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2) := by
  classical
  let P := sampleMeasure PX σ (ev f0) n
  haveI : IsProbabilityMeasure P :=
    sampleMeasure_isProbability PX hσ.ne' (measurable_ev_section hev f0) n
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : 0 < n)
  have hmle : (m : ℝ) ≤ (n : ℝ) * η := by
    have h := (div_le_iff₀ hnpos).mp hmη
    simpa [mul_comm] using h
  have hcard_meas : ∀ J ∈ indexSetsLe n m,
      Measurable (fun d : Fin n → Obs X =>
        shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S) := by
    intro J _
    exact measurable_shiftedIntegral (ev := ev) hev measurable_const σ prior f0
      (Finset.univ \ J) S
  have hterm : ∀ J ∈ indexSetsLe n m,
      ∫⁻ d : Fin n → Obs X,
          shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S ∂P ≤
        expENNReal (-(M * (n : ℝ) * ζ2)) := by
    intro J hJ
    have hJlen : J.card ≤ n := by
      calc
        J.card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ J)
        _ = n := by simp
    have hcard_eq : (((Finset.univ \ J).card : ℕ) : ℝ) =
        (n : ℝ) - (J.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
        Fintype.card_fin]
      exact Nat.cast_sub hJlen
    have hJm : (J.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (mem_indexSetsLe.mp hJ)
    have hK : (n : ℝ) * (1 - η) ≤ (((Finset.univ \ J).card : ℕ) : ℝ) := by
      rw [hcard_eq]
      calc
        (n : ℝ) * (1 - η) = (n : ℝ) - (n : ℝ) * η := by ring
        _ ≤ (n : ℝ) - (m : ℝ) := by linarith
        _ ≤ (n : ℝ) - (J.card : ℝ) := by linarith
    exact lintegral_shiftedIntegral_le_of_renyi PX hev prior hσ hlam0 hlam1 hη
      hM hζ2 n (Finset.univ \ J) f0 hK S hSmeas hS
  calc
    ∫⁻ d : Fin n → Obs X,
        (∑ J ∈ indexSetsLe n m,
          shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S) ∂P
        = ∑ J ∈ indexSetsLe n m,
            ∫⁻ d : Fin n → Obs X,
              shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S ∂P := by
          rw [lintegral_finset_sum _ hcard_meas]
    _ ≤ ∑ _J ∈ indexSetsLe n m, expENNReal (-(M * (n : ℝ) * ζ2)) := by
          exact Finset.sum_le_sum hterm
    _ = ((indexSetsLe n m).card : ℝ≥0∞) * expENNReal (-(M * (n : ℝ) * ζ2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ expENNReal (2 * (m : ℝ) * Real.log n) *
          expENNReal (-(M * (n : ℝ) * ζ2)) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (card_indexSetsLe_le_exp hn)
    _ = expENNReal (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2) := by
          rw [← expENNReal_add, sub_eq_add_neg]

lemma posteriorIntegral_eq_exp_negLogLik_mul_shifted
    {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (prior : Measure F) (d : ι → Obs X) (J : Finset ι) (w : ℝ → ℝ)
    (σ : ℝ) (f0 : F) (S : Set F) :
    posteriorIntegral ev prior d J w σ S =
      expENNReal (-negLogLik ev d J w σ f0) *
        shiftedIntegral ev prior f0 d J w σ S := by
  rw [posteriorIntegral_eq_expLoss]
  unfold shiftedIntegral
  calc
    ∫⁻ f in S, expENNReal (-negLogLik ev d J w σ f) ∂prior
        = ∫⁻ f in S,
            expENNReal (-negLogLik ev d J w σ f0) *
              ENNReal.ofReal (Real.exp (negLogLik ev d J w σ f0 -
                negLogLik ev d J w σ f)) ∂prior := by
          apply lintegral_congr
          intro f
          change expENNReal (-negLogLik ev d J w σ f) =
            expENNReal (-negLogLik ev d J w σ f0) *
              expENNReal (negLogLik ev d J w σ f0 - negLogLik ev d J w σ f)
          rw [← expENNReal_add]
          congr 1
          ring
    _ = expENNReal (-negLogLik ev d J w σ f0) *
          ∫⁻ f in S, ENNReal.ofReal (Real.exp (negLogLik ev d J w σ f0 -
            negLogLik ev d J w σ f)) ∂prior := by
          rw [lintegral_const_mul' _ _ (expENNReal_ne_top _)]

lemma posteriorIntegral_ratio_eq_shiftedIntegral_ratio
    {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (prior : Measure F) (d : ι → Obs X) (J : Finset ι) (w : ℝ → ℝ)
    (σ : ℝ) (f0 : F) (S T : Set F) :
    posteriorIntegral ev prior d J w σ S / posteriorIntegral ev prior d J w σ T =
      shiftedIntegral ev prior f0 d J w σ S /
        shiftedIntegral ev prior f0 d J w σ T := by
  rw [posteriorIntegral_eq_exp_negLogLik_mul_shifted,
    posteriorIntegral_eq_exp_negLogLik_mul_shifted]
  exact ENNReal.mul_div_mul_left _ _
    (expENNReal_ne_zero _) (expENNReal_ne_top _)

lemma negLogLik_congr_weight {ι : Type*} [Fintype ι]
    (ev : F → X → ℝ) (d : ι → Obs X) (J : Finset ι) (w w' : ℝ → ℝ)
    (σ : ℝ) (f : F) (h : ∀ i, w (d i).2 = w' (d i).2) :
    negLogLik ev d J w σ f = negLogLik ev d J w' σ f := by
  unfold negLogLik
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

lemma posteriorIntegral_congr_weight {ι : Type*} [Fintype ι]
    (ev : F → X → ℝ) (prior : Measure F) (d : ι → Obs X) (J : Finset ι)
    (w w' : ℝ → ℝ) (σ : ℝ) (S : Set F)
    (h : ∀ i, w (d i).2 = w' (d i).2) :
    posteriorIntegral ev prior d J w σ S = posteriorIntegral ev prior d J w' σ S := by
  rw [posteriorIntegral_eq_expLoss, posteriorIntegral_eq_expLoss]
  apply lintegral_congr
  intro f
  rw [negLogLik_congr_weight ev d J w w' σ f h]

lemma shiftedIntegral_congr_weight {ι : Type*} [Fintype ι]
    (ev : F → X → ℝ) (prior : Measure F) (f0 : F) (d : ι → Obs X) (J : Finset ι)
    (w w' : ℝ → ℝ) (σ : ℝ) (S : Set F)
    (h : ∀ i, w (d i).2 = w' (d i).2) :
    shiftedIntegral ev prior f0 d J w σ S =
      shiftedIntegral ev prior f0 d J w' σ S := by
  unfold shiftedIntegral
  apply lintegral_congr
  intro f
  rw [negLogLik_congr_weight ev d J w w' σ f0 h,
    negLogLik_congr_weight ev d J w w' σ f h]

lemma thresholdWeight_eq_lam_of_residualGood
    {f0 : X → ℝ} {F0 σ t τ lam : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hF0 : ∀ x, |f0 x| ≤ F0) (hbound : F0 + σ * t ≤ τ)
    {n : ℕ} {d : Fin n → Obs X} (hd : d ∈ residualGoodEvent f0 σ t n)
    (i : Fin n) :
    thresholdWeight lam τ (d i).2 = lam := by
  have hres : |residual f0 σ (d i)| ≤ t := by
    have hmem := hd i
    exact abs_le.mpr hmem
  have hres_eq : |residual f0 σ (d i)| =
      |(d i).2 - f0 (d i).1| / σ := by
    simp [residual, abs_div, abs_of_pos hσ]
  have hdiff : |(d i).2 - f0 (d i).1| ≤ σ * t := by
    have hdiv : |(d i).2 - f0 (d i).1| / σ ≤ t := by
      simpa [hres_eq] using hres
    have h := (div_le_iff₀ hσ).mp hdiv
    nlinarith
  have hy : |(d i).2| ≤ τ := by
    calc
      |(d i).2| = |((d i).2 - f0 (d i).1) + f0 (d i).1| := by congr 1; ring
      _ ≤ |(d i).2 - f0 (d i).1| + |f0 (d i).1| := abs_add_le _ _
      _ ≤ σ * t + F0 := by
        exact add_le_add hdiff (hF0 (d i).1)
      _ = F0 + σ * t := by ring
      _ ≤ τ := hbound
  exact thresholdWeight_eq_lam hτ hy

lemma posteriorProb_le_threshold_of_good_clean
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ F0 tau lam ε t γ : ℝ}
    (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hF0 : 0 ≤ F0) (hε0 : 0 ≤ ε) (hεF0 : ε ≤ F0) (htau : 0 < tau)
    (n m : ℕ) (f0 : F) {S : Set F}
    (hF0x : ∀ x, |ev f0 x| ≤ F0)
    (hFn_meas : MeasurableSet (smallBall ev f0 ε))
    {d d' : Fin n → Obs X} {O : Finset (Fin n)}
    (hOcard : O.card ≤ m) (hagree : ∀ i, i ∉ O → d' i = d i)
    (hdB : d ∈ residualGoodEvent (ev f0) σ t n)
    (hresbound : F0 + σ * t ≤ tau)
    (hC : ∀ J ∈ indexSetsLe n m,
      expENNReal (-γ) <
        shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
          (smallBall ev f0 ε)) :
    posteriorProb ev prior d' Finset.univ (thresholdWeight lam tau) σ S ≤
      expENNReal ((lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2) + γ) *
        (∑ J ∈ indexSetsLe n m,
          shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S) := by
  classical
  let Fn : Set F := smallBall ev f0 ε
  let w : ℝ → ℝ := thresholdWeight lam tau
  let K : Finset (Fin n) := Finset.univ \ O
  let pen : ℝ := (lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2)
  let num : ℝ≥0∞ := shiftedIntegral ev prior f0 d K (fun _ => lam) σ S
  let total : ℝ≥0∞ := ∑ J ∈ indexSetsLe n m,
    shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S
  have hW : ∀ i : Fin n, w (d i).2 = lam := by
    intro i
    exact thresholdWeight_eq_lam_of_residualGood hσ htau hF0x hresbound hdB i
  have hOindex : O ∈ indexSetsLe n m := mem_indexSetsLe.mpr hOcard
  have hden_lam_pos : 0 < shiftedIntegral ev prior f0 d K (fun _ => lam) σ Fn := by
    have hlt := hC O hOindex
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) (le_of_lt hlt)
  have hden_w_eq : shiftedIntegral ev prior f0 d K w σ Fn =
      shiftedIntegral ev prior f0 d K (fun _ => lam) σ Fn :=
    shiftedIntegral_congr_weight ev prior f0 d K w (fun _ => lam) σ Fn hW
  have hcleanpos : 0 < posteriorIntegral ev prior d K w σ Fn := by
    rw [posteriorIntegral_eq_exp_negLogLik_mul_shifted]
    exact ENNReal.mul_pos (expENNReal_ne_zero _) (by
      rw [hden_w_eq]
      exact hden_lam_pos.ne')
  have hFsmall : ∀ f ∈ Fn, ∀ x, (ev f x) ^ 2 ≤ 4 * F0 ^ 2 := by
    intro f hf x
    have hsub : |ev f x - ev f0 x| ≤ ε := hf x
    have hfabs : |ev f x| ≤ F0 + ε := by
      calc
        |ev f x| = |(ev f x - ev f0 x) + ev f0 x| := by congr 1; ring
        _ ≤ |ev f x - ev f0 x| + |ev f0 x| := abs_add_le _ _
        _ ≤ ε + F0 := add_le_add hsub (hF0x x)
        _ = F0 + ε := by ring
    have hle2 : |ev f x| ≤ 2 * F0 := by linarith
    have hsq : |ev f x| ^ 2 ≤ (2 * F0) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hle2 2
    have habs_sq : |ev f x| ^ 2 = (ev f x) ^ 2 := sq_abs (ev f x)
    nlinarith
  have hw : ∀ y, 0 ≤ w y ∧ w y ≤ lam ∧ y ^ 2 * w y ≤ lam * tau ^ 2 := by
    intro y
    exact ⟨thresholdWeight_nonneg hlam0.le htau, thresholdWeight_le hlam0.le htau,
      thresholdWeight_mul_sq_le hlam0.le htau⟩
  have hOcardR : (O.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hOcard
  have hbase := posteriorProb_le_of_corruption ev prior d d' O w σ F0 tau lam (m : ℝ) S Fn
    hσ hlam0.le htau hF0 hOcardR hagree hw hFsmall hFn_meas hcleanpos
  have hratio := posteriorIntegral_ratio_eq_shiftedIntegral_ratio ev prior d K w σ f0 S Fn
  rw [hratio] at hbase
  rw [shiftedIntegral_congr_weight ev prior f0 d K w (fun _ => lam) σ S hW,
    hden_w_eq] at hbase
  have hnum_le_total : num ≤ total := by
    dsimp only [num, total, K]
    exact Finset.single_le_sum (f := fun J : Finset (Fin n) =>
      shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S)
      (fun _ _ => zero_le _) hOindex
  have hden_ge : expENNReal (-γ) ≤
      shiftedIntegral ev prior f0 d K (fun _ => lam) σ Fn := le_of_lt (hC O hOindex)
  have hratio_le : num / shiftedIntegral ev prior f0 d K (fun _ => lam) σ Fn ≤
      expENNReal γ * total := by
    calc
      num / shiftedIntegral ev prior f0 d K (fun _ => lam) σ Fn
          ≤ total / expENNReal (-γ) := ENNReal.div_le_div hnum_le_total hden_ge
      _ = (expENNReal (-γ))⁻¹ * total := ENNReal.div_eq_inv_mul
      _ = expENNReal γ * total := by rw [expENNReal_inv, neg_neg]
  calc
    posteriorProb ev prior d' Finset.univ w σ S
        ≤ expENNReal pen *
            (shiftedIntegral ev prior f0 d K (fun _ => lam) σ S /
              shiftedIntegral ev prior f0 d K (fun _ => lam) σ Fn) := by
            simpa only [pen, w] using hbase
    _ ≤ expENNReal pen * (expENNReal γ * total) := by
            gcongr
    _ = expENNReal (pen + γ) * total := by
            rw [← mul_assoc, ← expENNReal_add]

lemma measurableSet_residualGoodEvent
    {f0 : X → ℝ} (hf0 : Measurable f0) (σ t : ℝ) (n : ℕ) :
    MeasurableSet (residualGoodEvent f0 σ t n) := by
  have hR : Measurable (residual f0 σ) :=
    (measurable_snd.sub (hf0.comp measurable_fst)).div_const σ
  have hset : residualGoodEvent f0 σ t n =
      ⋂ i : Fin n,
        (fun d : Fin n → Obs X => residual f0 σ (d i)) ⁻¹' Set.Icc (-t) t := by
    ext d
    simp [residualGoodEvent]
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_Icc.preimage (hR.comp (measurable_pi_apply i))

lemma posteriorProb_le_one
    {ι : Type*} [Fintype ι] (ev : F → X → ℝ)
    (prior : Measure F) (d : ι → Obs X) (J : Finset ι) (w : ℝ → ℝ)
    (σ : ℝ) (S : Set F) :
    posteriorProb ev prior d J w σ S ≤ 1 := by
  unfold posteriorProb
  apply ENNReal.div_le_of_le_mul
  simpa only [one_mul, posteriorIntegral, Measure.restrict_univ] using
    (lintegral_mono' (μ := prior.restrict S) (ν := prior)
      Measure.restrict_le_self (le_refl (fun f : F =>
        ENNReal.ofReal (Real.exp (-(1 / (2 * σ ^ 2)) *
          ∑ i ∈ J, w (d i).2 * (ev f (d i).1 - (d i).2) ^ 2))) ))

lemma corruptionSet_mem_iff {ι : Type*} [Fintype ι]
    (d d' : ι → Obs X) (i : ι) :
    i ∈ (by classical exact Finset.univ.filter (fun j : ι => d' j ≠ d j)) ↔
      d' i ≠ d i := by
  classical
  simp

noncomputable def corruptionSet {ι : Type*} [Fintype ι]
    (d d' : ι → Obs X) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => d' i ≠ d i)

lemma mem_corruptionSet {ι : Type*} [Fintype ι]
    {d d' : ι → Obs X} {i : ι} :
    i ∈ corruptionSet d d' ↔ d' i ≠ d i := by
  classical
  simp [corruptionSet]

lemma not_mem_corruptionSet_iff {ι : Type*} [Fintype ι]
    {d d' : ι → Obs X} {i : ι} :
    i ∉ corruptionSet d d' ↔ d' i = d i := by
  classical
  simp [corruptionSet]

lemma tendsto_residual_tail_zero :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (2 * gaussianPDFReal 0 1 (Real.sqrt (3 * Real.log n)) /
        Real.sqrt (3 * Real.log n))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_arg : Tendsto (fun n : ℕ => (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) atTop atBot :=
    hlog.const_mul_atTop_of_neg (by norm_num)
  have hexp : Tendsto (fun n : ℕ => Real.exp ((-(1 / 2 : ℝ)) * Real.log (n : ℝ)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hexp_arg
  have hupper : Tendsto (fun n : ℕ =>
      2 * Real.exp ((-(1 / 2 : ℝ)) * Real.log (n : ℝ))) atTop (𝓝 0) := by
    simpa using hexp.const_mul 2
  have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 / 3 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (1 / 3 : ℝ))
  have hn_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact_mod_cast hn
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (2 * gaussianPDFReal 0 1 (Real.sqrt (3 * Real.log n)) /
        Real.sqrt (3 * Real.log n)) ≤
        2 * Real.exp ((-(1 / 2 : ℝ)) * Real.log (n : ℝ)) := by
    filter_upwards [hlog_ge, hn_ge] with n hlog_n hn_n
    let t : ℝ := Real.sqrt (3 * Real.log n)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have ht_nonneg : 0 ≤ 3 * Real.log (n : ℝ) := by linarith
    have ht_sq : t ^ 2 = 3 * Real.log (n : ℝ) := by
      dsimp only [t]
      exact Real.sq_sqrt ht_nonneg
    have ht_one : 1 ≤ t := by
      dsimp only [t]
      rw [Real.one_le_sqrt]
      linarith
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
    have hsqrt_two_pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]
      nlinarith [Real.pi_gt_three]
    have hc_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hsqrt_two_pi
    have hdens : gaussianPDFReal 0 1 t =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
      simp [gaussianPDFReal, NNReal.coe_one, t]
    have hdens_le : gaussianPDFReal 0 1 t ≤ Real.exp (-(t ^ 2) / 2) := by
      rw [hdens]
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
            ≤ 1 * Real.exp (-(t ^ 2) / 2) := by
              exact mul_le_mul_of_nonneg_right hc_le (Real.exp_pos _).le
        _ = Real.exp (-(t ^ 2) / 2) := one_mul _
    have hinv_t : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht_one
    have hratio_le : 2 * gaussianPDFReal 0 1 t / t ≤
        2 * Real.exp (-(t ^ 2) / 2) := by
      have hdens_nonneg : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
      have hdiv_le : gaussianPDFReal 0 1 t / t ≤ gaussianPDFReal 0 1 t := by
        rw [div_eq_mul_inv]
        simpa using mul_le_mul_of_nonneg_left hinv_t hdens_nonneg
      calc
        2 * gaussianPDFReal 0 1 t / t
            = 2 * (gaussianPDFReal 0 1 t / t) := by ring
        _ ≤ 2 * gaussianPDFReal 0 1 t := by
          exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ ≤ 2 * Real.exp (-(t ^ 2) / 2) := by
          exact mul_le_mul_of_nonneg_left hdens_le (by norm_num)
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_n
    have hexp_simpl :
        (n : ℝ) * Real.exp (-(t ^ 2) / 2) =
          Real.exp ((-(1 / 2 : ℝ)) * Real.log (n : ℝ)) := by
      have hlog_eq : (n : ℝ) = Real.exp (Real.log (n : ℝ)) :=
        (Real.exp_log hn_pos).symm
      calc
        (n : ℝ) * Real.exp (-(t ^ 2) / 2)
            = Real.exp (Real.log (n : ℝ)) *
                Real.exp (-((3 : ℝ) * Real.log (n : ℝ)) / 2) := by
                rw [ht_sq]
                congr 1
        _ = Real.exp (Real.log (n : ℝ) +
              (-((3 : ℝ) * Real.log (n : ℝ)) / 2)) := by
                rw [Real.exp_add]
        _ = Real.exp ((-(1 / 2 : ℝ)) * Real.log (n : ℝ)) := by
                congr 1
                ring
    calc
      (n : ℝ) * (2 * gaussianPDFReal 0 1 t / t)
          ≤ (n : ℝ) * (2 * Real.exp (-(t ^ 2) / 2)) := by
            exact mul_le_mul_of_nonneg_left hratio_le (Nat.cast_nonneg n)
      _ = 2 * ((n : ℝ) * Real.exp (-(t ^ 2) / 2)) := by ring
      _ = 2 * Real.exp ((-(1 / 2 : ℝ)) * Real.log (n : ℝ)) := by rw [hexp_simpl]
  have hnonneg : ∀ n : ℕ,
      0 ≤ (n : ℝ) * (2 * gaussianPDFReal 0 1 (Real.sqrt (3 * Real.log n)) /
        Real.sqrt (3 * Real.log n)) := by
    intro n
    have ht_nonneg : 0 ≤ Real.sqrt (3 * Real.log n) := Real.sqrt_nonneg _
    have hnum : 0 ≤ 2 * gaussianPDFReal 0 1 (Real.sqrt (3 * Real.log n)) :=
      mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 _)
    exact mul_nonneg (Nat.cast_nonneg n) (div_nonneg hnum ht_nonneg)
  exact squeeze_zero' (Eventually.of_forall hnonneg) hbound hupper

lemma sampleMeasure_residualGood_compl_tendsto_zero
    (PX : Measure X) [IsProbabilityMeasure PX]
    {σ : ℝ} (hσ : 0 < σ) {f0 : X → ℝ} (hf0 : Measurable f0) :
    Tendsto (fun n : ℕ =>
      (sampleMeasure PX σ f0 n
        (residualGoodEvent f0 σ (Real.sqrt (3 * Real.log n)) n)ᶜ).toReal)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 / 3 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (1 / 3 : ℝ))
  have htail := tendsto_residual_tail_zero
  have hupper : ∀ᶠ n : ℕ in atTop,
      (sampleMeasure PX σ f0 n
        (residualGoodEvent f0 σ (Real.sqrt (3 * Real.log n)) n)ᶜ).toReal ≤
        (n : ℝ) * (2 * gaussianPDFReal 0 1 (Real.sqrt (3 * Real.log n)) /
          Real.sqrt (3 * Real.log n)) := by
    filter_upwards [hlog_ge] with n hlog_n
    let t : ℝ := Real.sqrt (3 * Real.log n)
    have ht_sq : t ^ 2 = 3 * Real.log (n : ℝ) := by
      dsimp only [t]
      exact Real.sq_sqrt (by linarith)
    have ht_pos : 0 < t := by
      dsimp only [t]
      apply Real.sqrt_pos.mpr
      linarith
    have hb := sampleMeasure_residualGood_compl_le PX hσ hf0 n t ht_pos
    have hb' : sampleMeasure PX σ f0 n
        (residualGoodEvent f0 σ (Real.sqrt (3 * Real.log n)) n)ᶜ ≤
        (n : ℝ≥0∞) * (2 * ENNReal.ofReal (gaussianPDFReal 0 1
          (Real.sqrt (3 * Real.log n)) / Real.sqrt (3 * Real.log n))) := by
      simpa [t] using hb
    have hb'' : sampleMeasure PX σ f0 n
        (residualGoodEvent f0 σ (Real.sqrt (3 * Real.log n)) n)ᶜ ≤
        ENNReal.ofReal ((n : ℝ) * (2 * gaussianPDFReal 0 1
          (Real.sqrt (3 * Real.log n)) / Real.sqrt (3 * Real.log n))) := by
      calc
        sampleMeasure PX σ f0 n
            (residualGoodEvent f0 σ (Real.sqrt (3 * Real.log n)) n)ᶜ
            ≤ (n : ℝ≥0∞) * (2 * ENNReal.ofReal (gaussianPDFReal 0 1
              (Real.sqrt (3 * Real.log n)) / Real.sqrt (3 * Real.log n))) := hb'
        _ = ENNReal.ofReal ((n : ℝ) * (2 * gaussianPDFReal 0 1
              (Real.sqrt (3 * Real.log n)) / Real.sqrt (3 * Real.log n))) := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
              rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
              rw [← ENNReal.ofReal_natCast n]
              rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
              congr 1
              ring
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb''
    have hx_nonneg : 0 ≤ 2 * gaussianPDFReal 0 1
        (Real.sqrt (3 * Real.log n)) / Real.sqrt (3 * Real.log n) := by
      have ht_nonneg : 0 ≤ Real.sqrt (3 * Real.log n) := Real.sqrt_nonneg _
      have hnum : 0 ≤ 2 * gaussianPDFReal 0 1 (Real.sqrt (3 * Real.log n)) :=
        mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 _)
      exact div_nonneg hnum ht_nonneg
    have hnonneg : 0 ≤ (n : ℝ) * (2 * gaussianPDFReal 0 1
        (Real.sqrt (3 * Real.log n)) / Real.sqrt (3 * Real.log n)) :=
      mul_nonneg (Nat.cast_nonneg n) hx_nonneg
    rw [ENNReal.toReal_ofReal hnonneg] at hto
    exact hto
  exact squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg)
    hupper htail

lemma cleanLowerEvent_compl_prob_le
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ lam ε : ℝ} (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hε : 0 ≤ ε)
    (n m : ℕ) (hn : 2 ≤ n) (f0 : F)
    (hFn_meas : MeasurableSet (smallBall ev f0 ε))
    (hprior : expENNReal (-((n : ℝ) * ε ^ 2)) ≤ prior (smallBall ev f0 ε)) :
    sampleMeasure PX σ (ev f0) n
        {d : Fin n → Obs X | ∀ J ∈ indexSetsLe n m,
          expENNReal (-(2 * (m : ℝ) * Real.log n +
            (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) <
            shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
              (smallBall ev f0 ε)}ᶜ ≤
      expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) := by
  classical
  let γ : ℝ := 2 * (m : ℝ) * Real.log n +
    (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2)
  let Cset : Set (Fin n → Obs X) :=
    {d | ∀ J ∈ indexSetsLe n m,
      expENNReal (-γ) <
        shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
          (smallBall ev f0 ε)}
  let bad : Set (Fin n → Obs X) :=
    {d | ∃ J ∈ indexSetsLe n m,
      shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
          (smallBall ev f0 ε) ≤ expENNReal (-γ)}
  have hcompl : Csetᶜ = bad := by
    ext d
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Cset, bad]
    push_neg
    rfl
  have hbound := lemma3_union_event_prob_le PX hev prior hσ hlam0 hlam1 hε n m hn f0
    hFn_meas hprior
  change sampleMeasure PX σ (ev f0) n Csetᶜ ≤
    expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2)))
  rw [hcompl]
  simpa [bad, γ] using hbound

lemma clean_joint_expectation_le
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ F0 tau lam ε t η M ζ2 : ℝ}
    (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hη : η < 1) (hM : 0 ≤ M) (hζ2 : 0 ≤ ζ2)
    (hF0 : 0 ≤ F0) (hε0 : 0 ≤ ε) (hεF0 : ε ≤ F0) (htau : 0 < tau)
    (n m : ℕ) (hn : 2 ≤ n) (hmη : (m : ℝ) / (n : ℝ) ≤ η) (f0 : F)
    (hF0x : ∀ x, |ev f0 x| ≤ F0)
    (hprior : expENNReal (-((n : ℝ) * ε ^ 2)) ≤ prior (smallBall ev f0 ε))
    (hFn_meas : MeasurableSet (smallBall ev f0 ε))
    (S : Set F) (hSmeas : MeasurableSet S)
    (hS : ∀ f ∈ S,
      M * ζ2 ≤ (1 - η) * (1 - lam) *
        (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal)
    (hresbound : F0 + σ * t ≤ tau)
    {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (T : (Fin n → Obs X) → U → (Fin n → Obs X))
    (hdist : ∀ d u, (corruptionSet d (T d u)).card ≤ m) :
    let γ : ℝ := 2 * (m : ℝ) * Real.log n +
      (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2)
    let pen : ℝ := (lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2)
    let A : Set (Fin n → Obs X) :=
      residualGoodEvent (ev f0) σ t n ∩
        {d | ∀ J ∈ indexSetsLe n m,
          expENNReal (-γ) <
            shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
              (smallBall ev f0 ε)}
    ∫⁻ d : Fin n → Obs X,
        (∫⁻ u : U,
          posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
        ∂sampleMeasure PX σ (ev f0) n ≤
      expENNReal (pen + γ + (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2)) +
        sampleMeasure PX σ (ev f0) n Aᶜ := by
  classical
  dsimp only
  let Fn : Set F := smallBall ev f0 ε
  let γ : ℝ := 2 * (m : ℝ) * Real.log n +
    (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2)
  let pen : ℝ := (lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2)
  let Cset : Set (Fin n → Obs X) :=
    {d | ∀ J ∈ indexSetsLe n m,
      expENNReal (-γ) <
        shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ Fn}
  let A : Set (Fin n → Obs X) := residualGoodEvent (ev f0) σ t n ∩ Cset
  let total : (Fin n → Obs X) → ℝ≥0∞ := fun d =>
    ∑ J ∈ indexSetsLe n m,
      shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ S
  have hP : IsProbabilityMeasure (sampleMeasure PX σ (ev f0) n) :=
    sampleMeasure_isProbability PX hσ.ne' (measurable_ev_section hev f0) n
  haveI := hP
  have hBmeas : MeasurableSet (residualGoodEvent (ev f0) σ t n) :=
    measurableSet_residualGoodEvent (measurable_ev_section hev f0) σ t n
  have hCmeas : MeasurableSet Cset := by
    have hset : Cset =
        ⋂ J : indexSetsLe n m,
          {d : Fin n → Obs X |
            expENNReal (-γ) <
              shiftedIntegral ev prior f0 d (Finset.univ \ J.1) (fun _ => lam) σ Fn} := by
      ext d
      simp [Cset]
    rw [hset]
    apply MeasurableSet.iInter
    intro J
    exact measurableSet_lt measurable_const
      (measurable_shiftedIntegral (ev := ev) hev measurable_const σ prior f0
        (Finset.univ \ J.1) Fn)
  have hAmeas : MeasurableSet A := hBmeas.inter hCmeas
  have htotal_meas : Measurable total := by
    apply Finset.measurable_sum
    intro J _
    exact measurable_shiftedIntegral (ev := ev) hev measurable_const σ prior f0
      (Finset.univ \ J) S
  have hsum_bound :
      ∫⁻ d : Fin n → Obs X, total d ∂sampleMeasure PX σ (ev f0) n ≤
        expENNReal (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2) := by
    simpa only [total] using
      lintegral_sum_indexSets_shiftedIntegral_le_of_renyi PX hev prior
        hσ hlam0 hlam1 hη hM hζ2 n m hn hmη f0 S hSmeas hS
  have hinnerA : ∀ d ∈ A,
      (∫⁻ u : U,
        posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν) ≤
        expENNReal (pen + γ) * total d := by
    intro d hd
    have hpoint : ∀ u : U,
        posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ≤
          expENNReal (pen + γ) * total d := by
      intro u
      let d' := T d u
      let O := corruptionSet d d'
      have hOcard : O.card ≤ m := hdist d u
      have hagree : ∀ i, i ∉ O → d' i = d i := by
        intro i hi
        exact (not_mem_corruptionSet_iff).mp hi
      have hpt := posteriorProb_le_threshold_of_good_clean hev prior hσ hlam0 hlam1
        hF0 hε0 hεF0 htau n m f0 hF0x hFn_meas hOcard hagree hd.1 hresbound hd.2
        (S := S)
      simpa only [pen, γ, total] using hpt
    calc
      (∫⁻ u : U,
          posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
          ≤ ∫⁻ _u : U, expENNReal (pen + γ) * total d ∂ν :=
            lintegral_mono hpoint
      _ = expENNReal (pen + γ) * total d := by simp
  have hinnerAc : ∀ d ∈ Aᶜ,
      (∫⁻ u : U,
        posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν) ≤ 1 := by
    intro d _
    calc
      (∫⁻ u : U,
          posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
          ≤ ∫⁻ _u : U, (1 : ℝ≥0∞) ∂ν := by
            apply lintegral_mono
            intro u
            exact posteriorProb_le_one ev prior (T d u) Finset.univ
              (thresholdWeight lam tau) σ S
      _ = 1 := by simp
  have hsplit := lintegral_add_compl
    (μ := sampleMeasure PX σ (ev f0) n)
    (f := fun d : Fin n → Obs X =>
      ∫⁻ u : U,
        posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
    hAmeas
  calc
    ∫⁻ d : Fin n → Obs X,
        (∫⁻ u : U,
          posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
        ∂sampleMeasure PX σ (ev f0) n
        = (∫⁻ d in A,
            (∫⁻ u : U,
              posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
              ∂sampleMeasure PX σ (ev f0) n) +
          (∫⁻ d in Aᶜ,
            (∫⁻ u : U,
              posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
              ∂sampleMeasure PX σ (ev f0) n) := hsplit.symm
    _ ≤ (∫⁻ d in A, expENNReal (pen + γ) * total d
              ∂sampleMeasure PX σ (ev f0) n) +
          (∫⁻ d in Aᶜ, (1 : ℝ≥0∞) ∂sampleMeasure PX σ (ev f0) n) := by
          apply add_le_add
          · exact setLIntegral_mono' hAmeas (fun d hd => hinnerA d hd)
          · exact setLIntegral_mono' hAmeas.compl (fun d hd => hinnerAc d hd)
    _ = expENNReal (pen + γ) *
          (∫⁻ d in A, total d ∂sampleMeasure PX σ (ev f0) n) +
          sampleMeasure PX σ (ev f0) n Aᶜ := by
          rw [lintegral_const_mul' _ _ (expENNReal_ne_top _)]
          simp
    _ ≤ expENNReal (pen + γ) *
          (∫⁻ d : Fin n → Obs X, total d ∂sampleMeasure PX σ (ev f0) n) +
          sampleMeasure PX σ (ev f0) n Aᶜ := by
          have hA_le :
              (∫⁻ d in A, total d ∂sampleMeasure PX σ (ev f0) n) ≤
                ∫⁻ d : Fin n → Obs X, total d ∂sampleMeasure PX σ (ev f0) n :=
            lintegral_mono' (μ := (sampleMeasure PX σ (ev f0) n).restrict A)
              (ν := sampleMeasure PX σ (ev f0) n) Measure.restrict_le_self le_rfl
          exact add_le_add (mul_le_mul_right hA_le (expENNReal (pen + γ))) le_rfl
    _ ≤ expENNReal (pen + γ) *
          expENNReal (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2) +
          sampleMeasure PX σ (ev f0) n Aᶜ := by
          gcongr
    _ = expENNReal (pen + γ + (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2)) +
          sampleMeasure PX σ (ev f0) n Aᶜ := by
          rw [← expENNReal_add]

lemma clean_joint_expectation_le_poly
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ F0 tau lam ε t η M ζ2 : ℝ}
    (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hη : η < 1) (hM : 0 ≤ M) (hζ2 : 0 ≤ ζ2)
    (hF0 : 0 ≤ F0) (hε0 : 0 ≤ ε) (hεF0 : ε ≤ F0) (htau : 0 < tau)
    (n m : ℕ) (hn : 2 ≤ n) (hmη : (m : ℝ) / (n : ℝ) ≤ η) (f0 : F)
    (hF0x : ∀ x, |ev f0 x| ≤ F0)
    (hprior : expENNReal (-((n : ℝ) * ε ^ 2)) ≤ prior (smallBall ev f0 ε))
    (hFn_meas : MeasurableSet (smallBall ev f0 ε))
    (S : Set F) (hSmeas : MeasurableSet S)
    (hS : ∀ f ∈ S,
      M * ζ2 ≤ (1 - η) * (1 - lam) *
        (renyiDiv lam (obsMeasure PX σ (ev f)) (obsMeasure PX σ (ev f0))).toReal)
    (hresbound : F0 + σ * t ≤ tau)
    {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (T : (Fin n → Obs X) → U → (Fin n → Obs X))
    (hdist : ∀ d u, (corruptionSet d (T d u)).card ≤ m) :
    let γ : ℝ := 2 * (m : ℝ) * Real.log n +
      (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2)
    let pen : ℝ := (lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2)
    ∫⁻ d : Fin n → Obs X,
        (∫⁻ u : U,
          posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
        ∂sampleMeasure PX σ (ev f0) n ≤
      expENNReal (pen + γ + (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2)) +
        expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) +
        sampleMeasure PX σ (ev f0) n
          (residualGoodEvent (ev f0) σ t n)ᶜ := by
  classical
  dsimp only
  let Fn : Set F := smallBall ev f0 ε
  let γ : ℝ := 2 * (m : ℝ) * Real.log n +
    (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2)
  let pen : ℝ := (lam / σ ^ 2) * m * (tau ^ 2 + 4 * F0 ^ 2)
  let B : Set (Fin n → Obs X) := residualGoodEvent (ev f0) σ t n
  let Cset : Set (Fin n → Obs X) :=
    {d | ∀ J ∈ indexSetsLe n m,
      expENNReal (-γ) <
        shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ Fn}
  let A : Set (Fin n → Obs X) := B ∩ Cset
  let Q : ℝ≥0∞ :=
    expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2)))
  have hclean := clean_joint_expectation_le PX hev prior hσ hlam0 hlam1
    hη hM hζ2 hF0 hε0 hεF0 htau n m hn hmη f0 hF0x hprior hFn_meas
    S hSmeas hS hresbound ν T hdist
  have hCcompl : sampleMeasure PX σ (ev f0) n Csetᶜ ≤ Q := by
    change sampleMeasure PX σ (ev f0) n
        {d : Fin n → Obs X | ∀ J ∈ indexSetsLe n m,
          expENNReal (-(2 * (m : ℝ) * Real.log n +
            (1 + lam * (1 + lam) / σ ^ 2) * ((n : ℝ) * ε ^ 2))) <
            shiftedIntegral ev prior f0 d (Finset.univ \ J) (fun _ => lam) σ
              (smallBall ev f0 ε)}ᶜ ≤ Q
    simpa [Q] using cleanLowerEvent_compl_prob_le PX hev prior hσ hlam0 hlam1 hε0
      n m hn f0 hFn_meas hprior
  have hAcompl : sampleMeasure PX σ (ev f0) n Aᶜ ≤
      Q + sampleMeasure PX σ (ev f0) n Bᶜ := by
    have hcompl : Aᶜ = Bᶜ ∪ Csetᶜ := by
      ext d
      simp [A]
      tauto
    calc
      sampleMeasure PX σ (ev f0) n Aᶜ
          = sampleMeasure PX σ (ev f0) n (Bᶜ ∪ Csetᶜ) := by rw [hcompl]
      _ ≤ sampleMeasure PX σ (ev f0) n Bᶜ +
            sampleMeasure PX σ (ev f0) n Csetᶜ := measure_union_le _ _
      _ ≤ sampleMeasure PX σ (ev f0) n Bᶜ + Q :=
            add_le_add_right hCcompl _
      _ = Q + sampleMeasure PX σ (ev f0) n Bᶜ := add_comm _ _
  calc
    ∫⁻ d : Fin n → Obs X,
        (∫⁻ u : U,
          posteriorProb ev prior (T d u) Finset.univ (thresholdWeight lam tau) σ S ∂ν)
        ∂sampleMeasure PX σ (ev f0) n
        ≤ expENNReal (pen + γ + (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2)) +
            sampleMeasure PX σ (ev f0) n Aᶜ := hclean
    _ ≤ expENNReal (pen + γ + (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2)) +
          (Q + sampleMeasure PX σ (ev f0) n Bᶜ) := by
          exact add_le_add_right hAcompl _
    _ = (expENNReal (pen + γ + (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2)) + Q) +
          sampleMeasure PX σ (ev f0) n Bᶜ := (add_assoc _ _ _).symm
    _ = expENNReal (pen + γ + (2 * (m : ℝ) * Real.log n - M * (n : ℝ) * ζ2)) +
          expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) * ((n : ℝ) * ε ^ 2))) +
          sampleMeasure PX σ (ev f0) n (residualGoodEvent (ev f0) σ t n)ᶜ := by
          rfl

/-- Theorem 1 of arXiv:2611.11582v1 (p. 7), for the hard-thresholding weight (9). -/
theorem theorem1
    (PX : Measure X) [IsProbabilityMeasure PX]
    {ev : F → X → ℝ} (hev : Measurable (fun p : F × X => ev p.1 p.2))
    (prior : Measure F) [IsProbabilityMeasure prior]
    {σ F0 eta lam : ℝ} (hσ : 0 < σ) (hF0 : 0 < F0)
    (heta : eta < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (f0 : F) (hF0x : ∀ x, |ev f0 x| ≤ F0)
    (tau eps : ℕ → ℝ) (m : ℕ → ℕ)
    (htau : ∀ n : ℕ, 2 * σ * Real.sqrt (Real.log (n : ℝ)) ≤ tau n)
    (heps_pos : ∀ n : ℕ, 0 < eps n)
    (heps_lim : Tendsto eps atTop (𝓝 0))
    (h_ne_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * (eps n) ^ 2) atTop atTop)
    (hprior : ∀ n : ℕ,
      expENNReal (-((n : ℝ) * (eps n) ^ 2)) ≤ prior (smallBall ev f0 (eps n)))
    (hFn : ∀ n : ℕ, MeasurableSet (smallBall ev f0 (eps n)))
    (hmη : ∀ n : ℕ, (m n : ℝ) / (n : ℝ) ≤ eta)
    {M : ℝ}
    (hM : max ((1 + 2 * lam) / σ ^ 2)
        (1 + lam * (1 + lam) / σ ^ 2) < (1 - eta) * M)
    {U : Type*} [MeasurableSpace U]
    (nu : Measure U) [IsProbabilityMeasure nu]
    (T : ∀ n : ℕ, (Fin n → Obs X) → U → (Fin n → Obs X))
    (hdist : ∀ n d u, (corruptionSet d (T n d u)).card ≤ m n) :
    let S : ℕ → Set F := fun n =>
      {f : F | M * contractionRadius n (m n) (tau n) (eps n) / (1 - lam) ≤
        (renyiDiv lam (obsMeasure PX σ (ev f))
          (obsMeasure PX σ (ev f0))).toReal}
    Tendsto (fun n : ℕ =>
      (∫⁻ d : Fin n → Obs X,
        (∫⁻ u : U,
          posteriorProb ev prior (T n d u) Finset.univ
            (thresholdWeight lam (tau n)) σ (S n) ∂nu)
        ∂sampleMeasure PX σ (ev f0) n).toReal)
      atTop (𝓝 0) := by
  classical
  dsimp only
  let S : ℕ → Set F := fun n =>
    {f : F | M * contractionRadius n (m n) (tau n) (eps n) / (1 - lam) ≤
      (renyiDiv lam (obsMeasure PX σ (ev f))
        (obsMeasure PX σ (ev f0))).toReal}
  have hSmeas : ∀ n : ℕ, MeasurableSet (S n) := by
    intro n
    exact measurableSet_renyiDiv_superlevel PX hev hσ f0 hlam0 hlam1
  have heta0 : 0 ≤ eta := by
    have h := hmη 1
    have h' : (m 1 : ℝ) ≤ eta := by simpa using h
    have hm0 : 0 ≤ (m 1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hone_sub_eta_pos : 0 < 1 - eta := sub_pos.mpr heta
  have hone_sub_eta_nonneg : 0 ≤ 1 - eta := le_of_lt hone_sub_eta_pos
  have hone_sub_eta_le_one : 1 - eta ≤ 1 := by linarith
  have hone_sub_lam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  let Acoef : ℝ := (1 + 2 * lam) / σ ^ 2
  let Bcoef : ℝ := 1 + lam * (1 + lam) / σ ^ 2
  let Mwork : ℝ := (1 - eta) * M
  let delta : ℝ := Mwork - max Acoef Bcoef
  have hMwork_pos : 0 < Mwork := by
    have hApos : 0 < Acoef := by
      dsimp only [Acoef]
      positivity
    have hA_le : Acoef ≤ max Acoef Bcoef := le_max_left _ _
    dsimp only [Mwork]
    linarith [hM]
  have hMwork_nonneg : 0 ≤ Mwork := le_of_lt hMwork_pos
  have hdelta_pos : 0 < delta := by
    dsimp only [delta, Mwork]
    linarith [hM]
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_log : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hsqrt3_lt_two : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hgap_coef_pos : 0 < (2 - Real.sqrt 3) * σ :=
    mul_pos (by linarith) hσ
  have hgap_top : Tendsto (fun n : ℕ =>
      ((2 - Real.sqrt 3) * σ) * Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop hgap_coef_pos hsqrt_log
  have hgap_large : ∀ᶠ n : ℕ in atTop,
      F0 ≤ ((2 - Real.sqrt 3) * σ) * Real.sqrt (Real.log (n : ℝ)) :=
    hgap_top.eventually (eventually_ge_atTop F0)
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hσ2log_top : Tendsto (fun n : ℕ => σ ^ 2 * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hσ2_pos hlog
  have hσ2log_large : ∀ᶠ n : ℕ in atTop,
      F0 ^ 2 ≤ σ ^ 2 * Real.log (n : ℝ) :=
    hσ2log_top.eventually (eventually_ge_atTop (F0 ^ 2))
  have heps_small : ∀ᶠ n : ℕ in atTop, eps n ≤ F0 := by
    have hlt : ∀ᶠ n : ℕ in atTop, eps n < F0 :=
      heps_lim.eventually (Iio_mem_nhds hF0)
    filter_upwards [hlt] with n hn
    exact le_of_lt hn
  have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 / 3 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (1 / 3 : ℝ))
  have hn_ge_two : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have heventual : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 1 ≤ (n : ℝ) ∧ 0 < Real.log (n : ℝ) ∧ eps n ≤ F0 ∧
      0 < tau n ∧ F0 + σ * Real.sqrt (3 * Real.log (n : ℝ)) ≤ tau n ∧
      4 * Real.log (n : ℝ) ≤ (tau n) ^ 2 / σ ^ 2 ∧
      4 * F0 ^ 2 ≤ (tau n) ^ 2 := by
    filter_upwards [hn_ge_two, hlog_ge, heps_small, hgap_large, hσ2log_large]
      with n hn2 hlog_n heps_n hgap_n hσ2log_n
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1_real
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr hlog_pos
    have htau_pos : 0 < tau n := by
      have hlower := htau n
      have hcoef_pos : 0 < 2 * σ := by positivity
      have hpos : 0 < 2 * σ * Real.sqrt (Real.log (n : ℝ)) :=
        mul_pos hcoef_pos hsqrt_log_pos
      linarith
    have hsqrt_mul :
        Real.sqrt (3 * Real.log (n : ℝ)) =
          Real.sqrt 3 * Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hresbound :
        F0 + σ * Real.sqrt (3 * Real.log (n : ℝ)) ≤ tau n := by
      calc
        F0 + σ * Real.sqrt (3 * Real.log (n : ℝ))
            = F0 + σ * (Real.sqrt 3 * Real.sqrt (Real.log (n : ℝ))) := by rw [hsqrt_mul]
        _ ≤ ((2 - Real.sqrt 3) * σ) * Real.sqrt (Real.log (n : ℝ)) +
              σ * (Real.sqrt 3 * Real.sqrt (Real.log (n : ℝ))) := by
              gcongr
        _ = 2 * σ * Real.sqrt (Real.log (n : ℝ)) := by ring
        _ ≤ tau n := htau n
    have hsqrt_sq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
      Real.sq_sqrt (le_of_lt hlog_pos)
    have htau_sq : 4 * σ ^ 2 * Real.log (n : ℝ) ≤ (tau n) ^ 2 := by
      calc
        4 * σ ^ 2 * Real.log (n : ℝ)
            = (2 * σ * Real.sqrt (Real.log (n : ℝ))) ^ 2 := by
              rw [mul_pow, hsqrt_sq]
              ring
        _ ≤ (tau n) ^ 2 := by
              exact pow_le_pow_left₀ (by positivity) (htau n) 2
    have h4log : 4 * Real.log (n : ℝ) ≤ (tau n) ^ 2 / σ ^ 2 := by
      rw [le_div_iff₀ hσ2_pos]
      nlinarith [htau_sq]
    have h4F : 4 * F0 ^ 2 ≤ (tau n) ^ 2 := by
      nlinarith
    exact ⟨hn2, hn1_real, hlog_pos, heps_n, htau_pos, hresbound, h4log, h4F⟩
  have hreal_bound : ∀ᶠ n : ℕ in atTop,
      (∫⁻ d : Fin n → Obs X,
        (∫⁻ u : U,
          posteriorProb ev prior (T n d u) Finset.univ
            (thresholdWeight lam (tau n)) σ (S n) ∂nu)
        ∂sampleMeasure PX σ (ev f0) n).toReal ≤
      Real.exp (-delta * ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n))) +
      Real.exp (-(lam * (1 + lam) / (2 * σ ^ 2)) *
          ((n : ℝ) * (eps n) ^ 2)) +
      (sampleMeasure PX σ (ev f0) n
        (residualGoodEvent (ev f0) σ
          (Real.sqrt (3 * Real.log (n : ℝ))) n)ᶜ).toReal := by
    filter_upwards [heventual] with n hn
    rcases hn with ⟨hn2, hn1_real, hlog_pos, heps_n, htau_pos, hresbound,
      h4log, h4F⟩
    have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1_real
    have heps_n0 : 0 ≤ eps n := le_of_lt (heps_pos n)
    have hζ2_nonneg : 0 ≤ contractionRadius n (m n) (tau n) (eps n) := by
      unfold contractionRadius
      positivity
    have hnζ_eq :
        (n : ℝ) * contractionRadius n (m n) (tau n) (eps n) =
          (m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2 := by
      unfold contractionRadius
      field_simp [hnpos.ne']
    have hF0_nonneg : 0 ≤ F0 := le_of_lt hF0
    have hScond : ∀ f ∈ S n,
        Mwork * contractionRadius n (m n) (tau n) (eps n) ≤
          (1 - eta) * (1 - lam) *
            (renyiDiv lam (obsMeasure PX σ (ev f))
              (obsMeasure PX σ (ev f0))).toReal := by
      intro f hf
      have hmul := mul_le_mul_of_nonneg_left hf
        (mul_nonneg hone_sub_eta_nonneg hone_sub_lam_pos.le)
      have heq : Mwork * contractionRadius n (m n) (tau n) (eps n) =
          (1 - eta) * (1 - lam) *
            (M * contractionRadius n (m n) (tau n) (eps n) / (1 - lam)) := by
        dsimp only [Mwork]
        field_simp [hone_sub_lam_pos.ne']
      rw [heq]
      exact hmul
    have hclean := clean_joint_expectation_le_poly PX hev prior hσ hlam0 hlam1
      heta hMwork_nonneg hζ2_nonneg hF0_nonneg heps_n0 heps_n htau_pos
      n (m n) hn2 (hmη n) f0 hF0x (hprior n) (hFn n) (S n) (hSmeas n) hScond
      hresbound nu (T n) (hdist n)
    let gamma : ℝ := 2 * (m n : ℝ) * Real.log (n : ℝ) +
      Bcoef * ((n : ℝ) * (eps n) ^ 2)
    let pen : ℝ := (lam / σ ^ 2) * (m n) * ((tau n) ^ 2 + 4 * F0 ^ 2)
    have hclean' :
        ∫⁻ d : Fin n → Obs X,
          (∫⁻ u : U,
            posteriorProb ev prior (T n d u) Finset.univ
              (thresholdWeight lam (tau n)) σ (S n) ∂nu)
          ∂sampleMeasure PX σ (ev f0) n ≤
        expENNReal (pen + gamma +
            (2 * (m n : ℝ) * Real.log (n : ℝ) -
              (1 - eta) * M * (n : ℝ) *
                contractionRadius n (m n) (tau n) (eps n))) +
        expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
            ((n : ℝ) * (eps n) ^ 2))) +
        sampleMeasure PX σ (ev f0) n
          (residualGoodEvent (ev f0) σ (Real.sqrt (3 * Real.log (n : ℝ))) n)ᶜ := by
      simpa [gamma, pen, Bcoef] using hclean
    let Xv : ℝ := (m n : ℝ) * (tau n) ^ 2
    let Yv : ℝ := (n : ℝ) * (eps n) ^ 2
    have hm_nonneg : 0 ≤ (m n : ℝ) := Nat.cast_nonneg _
    have hX_nonneg : 0 ≤ Xv := mul_nonneg hm_nonneg (sq_nonneg _)
    have hY_nonneg : 0 ≤ Yv := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    have hpen_le : pen ≤ (2 * lam / σ ^ 2) * Xv := by
      have hscalar : (tau n) ^ 2 + 4 * F0 ^ 2 ≤ 2 * (tau n) ^ 2 := by linarith
      have hcoef : 0 ≤ lam / σ ^ 2 := by positivity
      calc
        pen = (lam / σ ^ 2) * (m n : ℝ) * ((tau n) ^ 2 + 4 * F0 ^ 2) := rfl
        _ ≤ (lam / σ ^ 2) * (m n : ℝ) * (2 * (tau n) ^ 2) := by
              exact mul_le_mul_of_nonneg_left hscalar (mul_nonneg hcoef hm_nonneg)
        _ = (2 * lam / σ ^ 2) * Xv := by dsimp only [Xv]; ring
    have hfourlog_le : 4 * (m n : ℝ) * Real.log (n : ℝ) ≤ (1 / σ ^ 2) * Xv := by
      calc
        4 * (m n : ℝ) * Real.log (n : ℝ)
            = (m n : ℝ) * (4 * Real.log (n : ℝ)) := by ring
        _ ≤ (m n : ℝ) * ((tau n) ^ 2 / σ ^ 2) :=
              mul_le_mul_of_nonneg_left h4log hm_nonneg
        _ = (1 / σ ^ 2) * Xv := by
              dsimp only [Xv]
              field_simp [hσ.ne']
    have hdelta_A : Acoef - Mwork ≤ -delta := by
      dsimp only [delta]
      have := le_max_left Acoef Bcoef
      linarith
    have hdelta_B : Bcoef - Mwork ≤ -delta := by
      dsimp only [delta]
      have := le_max_right Acoef Bcoef
      linarith
    have hmain_le :
        pen + gamma +
            (2 * (m n : ℝ) * Real.log (n : ℝ) -
              (1 - eta) * M * (n : ℝ) *
                contractionRadius n (m n) (tau n) (eps n)) ≤
          -delta * ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n)) := by
      have hζrel :
          (1 - eta) * M * (n : ℝ) *
              contractionRadius n (m n) (tau n) (eps n) =
            Mwork * (Xv + Yv) := by
        have hζn :
            (n : ℝ) * contractionRadius n (m n) (tau n) (eps n) = Xv + Yv := by
          simpa only [Xv, Yv] using hnζ_eq
        calc
          (1 - eta) * M * (n : ℝ) *
                contractionRadius n (m n) (tau n) (eps n)
              = ((1 - eta) * M) *
                  ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n)) := by ring
          _ = Mwork * (Xv + Yv) := by
                rw [hζn]
      calc
        pen + gamma +
              (2 * (m n : ℝ) * Real.log (n : ℝ) -
                (1 - eta) * M * (n : ℝ) *
                  contractionRadius n (m n) (tau n) (eps n))
            = pen + 4 * (m n : ℝ) * Real.log (n : ℝ) + Bcoef * Yv -
                Mwork * (Xv + Yv) := by
              rw [hζrel]
              dsimp only [gamma, Xv, Yv]
              ring
        _ ≤ (2 * lam / σ ^ 2) * Xv + (1 / σ ^ 2) * Xv + Bcoef * Yv -
              Mwork * (Xv + Yv) := by
              linarith [hpen_le, hfourlog_le]
        _ = Acoef * Xv + Bcoef * Yv - Mwork * (Xv + Yv) := by
              dsimp only [Acoef]
              ring
        _ = (Acoef - Mwork) * Xv + (Bcoef - Mwork) * Yv := by ring
        _ ≤ (-delta) * Xv + (-delta) * Yv := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right hdelta_A hX_nonneg)
                (mul_le_mul_of_nonneg_right hdelta_B hY_nonneg)
        _ = -delta * (Xv + Yv) := by ring
        _ = -delta * ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n)) := by
              rw [hnζ_eq]
    have hmain_exp_le :
        expENNReal (pen + gamma +
            (2 * (m n : ℝ) * Real.log (n : ℝ) -
              (1 - eta) * M * (n : ℝ) *
                contractionRadius n (m n) (tau n) (eps n))) ≤
          expENNReal (-delta *
            ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n))) := by
      unfold expENNReal
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hmain_le)
    have hQfin : expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
        ((n : ℝ) * (eps n) ^ 2))) ≠ ∞ := expENNReal_ne_top _
    have hPfin : sampleMeasure PX σ (ev f0) n
        (residualGoodEvent (ev f0) σ (Real.sqrt (3 * Real.log (n : ℝ))) n)ᶜ ≠ ∞ := by
      haveI : IsProbabilityMeasure (sampleMeasure PX σ (ev f0) n) :=
        sampleMeasure_isProbability PX hσ.ne' (measurable_ev_section hev f0) n
      exact measure_ne_top _ _
    have hclean2 :
        ∫⁻ d : Fin n → Obs X,
          (∫⁻ u : U,
            posteriorProb ev prior (T n d u) Finset.univ
              (thresholdWeight lam (tau n)) σ (S n) ∂nu)
          ∂sampleMeasure PX σ (ev f0) n ≤
        expENNReal (-delta *
            ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n))) +
          expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
            ((n : ℝ) * (eps n) ^ 2))) +
          sampleMeasure PX σ (ev f0) n
            (residualGoodEvent (ev f0) σ
              (Real.sqrt (3 * Real.log (n : ℝ))) n)ᶜ := by
      calc
        ∫⁻ d : Fin n → Obs X,
            (∫⁻ u : U,
              posteriorProb ev prior (T n d u) Finset.univ
                (thresholdWeight lam (tau n)) σ (S n) ∂nu)
            ∂sampleMeasure PX σ (ev f0) n
            ≤ expENNReal (pen + gamma +
                  (2 * (m n : ℝ) * Real.log (n : ℝ) -
                    (1 - eta) * M * (n : ℝ) *
                      contractionRadius n (m n) (tau n) (eps n))) +
                expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
                  ((n : ℝ) * (eps n) ^ 2))) +
                sampleMeasure PX σ (ev f0) n
                  (residualGoodEvent (ev f0) σ
                    (Real.sqrt (3 * Real.log (n : ℝ))) n)ᶜ := hclean'
        _ ≤ expENNReal (-delta *
                ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n))) +
              expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
                ((n : ℝ) * (eps n) ^ 2))) +
              sampleMeasure PX σ (ev f0) n
                (residualGoodEvent (ev f0) σ
                  (Real.sqrt (3 * Real.log (n : ℝ))) n)ᶜ := by
              have h1 := add_le_add_left hmain_exp_le
                (expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
                  ((n : ℝ) * (eps n) ^ 2))))
              exact add_le_add_left h1 _
    have hfin_upper :
        (expENNReal (-delta *
            ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n))) +
          expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
            ((n : ℝ) * (eps n) ^ 2)))) +
          sampleMeasure PX σ (ev f0) n
            (residualGoodEvent (ev f0) σ
              (Real.sqrt (3 * Real.log (n : ℝ))) n)ᶜ ≠ ∞ :=
      ENNReal.add_ne_top.2
        ⟨ENNReal.add_ne_top.2 ⟨expENNReal_ne_top _, hQfin⟩, hPfin⟩
    have hto := ENNReal.toReal_mono hfin_upper hclean2
    have htoMain :
        (expENNReal (-delta *
          ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n)))).toReal =
          Real.exp (-delta * ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n))) := by
      unfold expENNReal
      exact ENNReal.toReal_ofReal (Real.exp_pos _).le
    have htoQ :
        (expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
          ((n : ℝ) * (eps n) ^ 2)))).toReal =
          Real.exp (-(lam * (1 + lam) / (2 * σ ^ 2)) * ((n : ℝ) * (eps n) ^ 2)) := by
      have htoQ0 :
          (expENNReal (-(lam * (1 + lam) / (2 * σ ^ 2) *
            ((n : ℝ) * (eps n) ^ 2)))).toReal =
            Real.exp (-(lam * (1 + lam) / (2 * σ ^ 2) *
              ((n : ℝ) * (eps n) ^ 2))) := by
        unfold expENNReal
        exact ENNReal.toReal_ofReal (Real.exp_pos _).le
      rw [htoQ0]
      congr 1
      ring
    rw [ENNReal.toReal_add
          (ENNReal.add_ne_top.2 ⟨expENNReal_ne_top _, hQfin⟩) hPfin,
        ENNReal.toReal_add (expENNReal_ne_top _) hQfin,
        htoMain, htoQ] at hto
    exact hto
  let f1 : ℕ → ℝ := fun n =>
    Real.exp (-delta * ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n)))
  let f2 : ℕ → ℝ := fun n =>
    Real.exp (-(lam * (1 + lam) / (2 * σ ^ 2)) * ((n : ℝ) * (eps n) ^ 2))
  let f3 : ℕ → ℝ := fun n =>
    (sampleMeasure PX σ (ev f0) n
      (residualGoodEvent (ev f0) σ
        (Real.sqrt (3 * Real.log (n : ℝ))) n)ᶜ).toReal
  have hζ_ge : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (eps n) ^ 2 ≤
        (n : ℝ) * contractionRadius n (m n) (tau n) (eps n) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have heq :
        (n : ℝ) * contractionRadius n (m n) (tau n) (eps n) =
          (m n : ℝ) * (tau n) ^ 2 + (n : ℝ) * (eps n) ^ 2 := by
      unfold contractionRadius
      field_simp [hnpos.ne']
    have hnonneg : 0 ≤ (m n : ℝ) * (tau n) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [heq]
    linarith
  have hζ_atTop : Tendsto (fun n : ℕ =>
      (n : ℝ) * contractionRadius n (m n) (tau n) (eps n)) atTop atTop :=
    tendsto_atTop_mono' atTop hζ_ge h_ne_tendsto
  have harg1 : Tendsto (fun n : ℕ =>
      (-delta) * ((n : ℝ) * contractionRadius n (m n) (tau n) (eps n)))
      atTop atBot :=
    hζ_atTop.const_mul_atTop_of_neg (by linarith : (-delta) < 0)
  have hf1 : Tendsto f1 atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg1
  have hc2_pos : 0 < lam * (1 + lam) / (2 * σ ^ 2) := by positivity
  have harg2 : Tendsto (fun n : ℕ =>
      (-(lam * (1 + lam) / (2 * σ ^ 2))) * ((n : ℝ) * (eps n) ^ 2))
      atTop atBot :=
    h_ne_tendsto.const_mul_atTop_of_neg (by linarith : (-(lam * (1 + lam) / (2 * σ ^ 2))) < 0)
  have hf2 : Tendsto f2 atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg2
  have hf3 : Tendsto f3 atTop (𝓝 0) :=
    sampleMeasure_residualGood_compl_tendsto_zero PX hσ (measurable_ev_section hev f0)
  have hsum : Tendsto (fun n : ℕ => f1 n + f2 n + f3 n) atTop (𝓝 0) := by
    simpa using (hf1.add hf2).add hf3
  exact squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg)
    (by simpa [f1, f2, f3] using hreal_bound) hsum

end RobustGP

#print axioms RobustGP.theorem1
