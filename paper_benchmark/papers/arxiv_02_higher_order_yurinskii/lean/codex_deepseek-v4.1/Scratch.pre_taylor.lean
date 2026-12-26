import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ

def basisVec {d : ℕ} (j : Fin d) : Vec d := Pi.single j 1

def stdGaussianDensity (d : ℕ) (z : Vec d) : ℝ :=
  ∏ j, gaussianPDFReal 0 1 (z j)

def stdGaussian (d : ℕ) : Measure (Vec d) :=
  volume.withDensity (fun z => ENNReal.ofReal (stdGaussianDensity d z))

lemma stdGaussianDensity_nonneg (d : ℕ) (z : Vec d) : 0 ≤ stdGaussianDensity d z := by
  unfold stdGaussianDensity
  exact Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma measurable_stdGaussianDensity (d : ℕ) : Measurable (stdGaussianDensity d) := by
  unfold stdGaussianDensity
  exact Finset.measurable_prod _ fun j _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)

lemma integrable_stdGaussianDensity (d : ℕ) : Integrable (stdGaussianDensity d) volume := by
  unfold stdGaussianDensity
  exact Integrable.fintype_prod (fun _ : Fin d => integrable_gaussianPDFReal 0 1)

lemma integral_stdGaussianDensity (d : ℕ) : ∫ z : Vec d, stdGaussianDensity d z = 1 := by
  unfold stdGaussianDensity
  rw [integral_fintype_prod_volume_eq_pow]
  simp [integral_gaussianPDFReal_eq_one]

lemma lintegral_stdGaussianDensity (d : ℕ) :
    ∫⁻ z : Vec d, ENNReal.ofReal (stdGaussianDensity d z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stdGaussianDensity d)
    (ae_of_all _ (stdGaussianDensity_nonneg d))]
  simp [integral_stdGaussianDensity]

instance stdGaussian_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (stdGaussian d) where
  measure_univ := by
    simp [stdGaussian, lintegral_stdGaussianDensity]

lemma volume_map_affine {d : ℕ} (x : Vec d) {σ : ℝ} (hσ : σ ≠ 0) :
    Measure.map (fun z : Vec d => x + σ • z) volume =
      (ENNReal.ofReal (|σ|⁻¹) ^ d) • volume := by
  let L : Vec d →ₗ[ℝ] Vec d := σ • LinearMap.id
  have hL : (L : Vec d → Vec d) = fun z => σ • z := by ext z; simp [L]
  have hdet : LinearMap.det L ≠ 0 := by
    rw [show LinearMap.det L = σ ^ d by
      simp [L, LinearMap.det_smul, LinearMap.det_id]]
    exact pow_ne_zero d hσ
  have hlin := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := L) hdet
  have hcomp : Measure.map (fun z : Vec d => x + L z) volume =
      Measure.map (fun u : Vec d => x + u) (Measure.map L volume) := by
    symm
    rw [Measure.map_map (continuous_add_left x).measurable L.continuous_of_finiteDimensional.measurable]
    rfl
  have hfun : (fun z : Vec d => x + σ • z) = (fun z => x + L z) := by
    funext z
    rw [hL]
  rw [hfun, hcomp, hlin, Measure.map_smul, (measurePreserving_add_left volume x).map_eq]
  congr 1
  rw [show LinearMap.det L = σ ^ d by
    simp [L, LinearMap.det_smul, LinearMap.det_id]]
  have hreal : |(σ ^ d)⁻¹| = (|σ|⁻¹) ^ d := by rw [abs_inv, abs_pow, inv_pow]
  rw [hreal, ← ENNReal.ofReal_pow]
  positivity

def gaussianConv {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) : Vec d → ℝ :=
  fun x => ∫ z, g (x + σ • z) ∂(stdGaussian d)

lemma gaussianConv_density {d : ℕ} {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g) (x : Vec d) :
    gaussianConv σ g x =
      (σ⁻¹) ^ d * ∫ u : Vec d, g u * stdGaussianDensity d ((σ⁻¹) • (u - x)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (|σ|⁻¹) ^ d
  have hc_top : c ≠ ⊤ := by
    simp [c]
  have hc_real : c.toReal = (σ⁻¹) ^ d := by
    simp only [c, ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by positivity)]
    rw [abs_of_pos hσ]
  have hdensity_lt : ∀ᵐ z : Vec d ∂volume, ENNReal.ofReal (stdGaussianDensity d z) < ∞ := by
    filter_upwards with z
    exact ENNReal.ofReal_lt_top
  let T : Vec d → Vec d := fun z => x + σ • z
  let k : Vec d → ℝ := fun u => g u * stdGaussianDensity d ((σ⁻¹) • (u - x))
  have hk : Measurable k := hg.mul ((measurable_stdGaussianDensity d).comp
    (by fun_prop : Measurable fun u : Vec d => (σ⁻¹) • (u - x)))
  have hT : Measurable T := by fun_prop
  have hstep1 : gaussianConv σ g x = ∫ z, k (T z) := by
    unfold gaussianConv stdGaussian
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := volume) (f := fun z => ENNReal.ofReal (stdGaussianDensity d z))
      (ENNReal.measurable_ofReal.comp (measurable_stdGaussianDensity d)) hdensity_lt]
    apply integral_congr_ae
    filter_upwards with z
    have harg : (σ⁻¹) • (σ • z) = z := by
      simp [smul_smul, inv_mul_cancel₀ hσ.ne']
    simp [k, T, ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d z), harg, mul_comm]
  have hmap := volume_map_affine x hσ.ne'
  have hstep2 : ∫ z, k (T z) = ∫ u, k u ∂Measure.map T volume := by
    symm
    exact integral_map hT.aemeasurable (hk.aestronglyMeasurable (μ := Measure.map T volume))
  calc
    gaussianConv σ g x = ∫ z, k (T z) := hstep1
    _ = ∫ u, k u ∂Measure.map T volume := hstep2
    _ = ∫ u, k u ∂(c • volume) := by rw [hmap]
    _ = c.toReal • ∫ u, k u := integral_smul_measure k c
    _ = (σ⁻¹) ^ d * ∫ u : Vec d, g u * stdGaussianDensity d ((σ⁻¹) • (u - x)) := by
      rw [hc_real, smul_eq_mul]

end

section Smoothing

open scoped Classical

noncomputable section

def pNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ℕ} (x : Vec d) : ℝ :=
  ‖(WithLp.toLp p x : PiLp p (fun _ : Fin d => ℝ))‖

theorem pNorm_nonneg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Vec d) : 0 ≤ pNorm p x :=
  norm_nonneg _

/-- The Euclidean norm, used in the moment assumptions. -/
def norm2 {d : ℕ} (x : Vec d) : ℝ := pNorm (2 : ℝ≥0∞) x

lemma norm2_nonneg {d : ℕ} (x : Vec d) : 0 ≤ norm2 x := norm_nonneg _

lemma norm2_eq_sqrt_sum_sq {d : ℕ} (x : Vec d) :
    norm2 x = Real.sqrt (∑ j : Fin d, x j ^ 2) := by
  rw [norm2, pNorm, PiLp.norm_eq_of_L2]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.norm_eq_abs, sq_abs]

theorem pNorm_triangle {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : Vec d) :
    pNorm p (x + y) ≤ pNorm p x + pNorm p y := by
  simpa [pNorm, PiLp.add_apply] using
    norm_add_le (WithLp.toLp p x : PiLp p (fun _ : Fin d => ℝ))
      (WithLp.toLp p y : PiLp p (fun _ : Fin d => ℝ))

theorem pNorm_smul {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) (x : Vec d) :
    pNorm p (c • x) = |c| * pNorm p x := by
  simpa [pNorm, PiLp.smul_apply] using
    norm_smul c (WithLp.toLp p x : PiLp p (fun _ : Fin d => ℝ))

theorem pNorm_neg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Vec d) :
    pNorm p (-x) = pNorm p x := by
  simpa [pNorm] using norm_neg (WithLp.toLp p x : PiLp p (fun _ : Fin d => ℝ))

theorem continuous_pNorm {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (pNorm (d := d) p) := by
  unfold pNorm
  fun_prop

def thickening {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) (A : Set (Vec d)) : Set (Vec d) :=
  {x | ∃ y ∈ A, pNorm p (x - y) < δ}

lemma isOpen_thickening {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) (A : Set (Vec d)) :
    IsOpen (thickening p δ A) := by
  have hset : thickening p δ A = ⋃ y ∈ A, {x : Vec d | pNorm p (x - y) < δ} := by
    ext x
    simp [thickening]
  rw [hset]
  exact isOpen_biUnion fun y _ =>
    isOpen_lt (continuous_pNorm p |>.comp (continuous_id.sub continuous_const)) continuous_const

def toLP (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Vec d) :
    PiLp p (fun _ : Fin d => ℝ) :=
  WithLp.toLp p x

def lpSet (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set (Vec d)) :
    Set (PiLp p (fun _ : Fin d => ℝ)) :=
  toLP d p '' A

def pInfDist (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set (Vec d)) (x : Vec d) : ℝ :=
  (Metric.infEDist (toLP d p x) (lpSet d p A)).toReal

lemma pNorm_eq_dist_toLP {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : Vec d) :
    pNorm p (x - y) = dist (toLP d p x) (toLP d p y) := by
  simp [pNorm, toLP, dist_eq_norm]

lemma pInfDist_nonneg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set (Vec d)) (x : Vec d) :
    0 ≤ pInfDist d p A x := by
  simp [pInfDist]

lemma measurable_pInfDist {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set (Vec d)) :
    Measurable (pInfDist d p A) := by
  unfold pInfDist
  have hto : Continuous (toLP d p) := by
    unfold toLP
    simpa using (PiLp.continuous_toLp p (fun _ : Fin d => ℝ))
  have hcont : Continuous fun x : Vec d =>
      Metric.infEDist (toLP d p x) (lpSet d p A) :=
    (Metric.continuous_infEDist (s := lpSet d p A)).comp hto
  exact ENNReal.measurable_toReal.comp hcont.measurable

lemma pInfDist_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Set (Vec d)} {x y : Vec d}
    (hy : y ∈ A) : pInfDist d p A x ≤ pNorm p (x - y) := by
  unfold pInfDist
  have hle : Metric.infEDist (toLP d p x) (lpSet d p A) ≤ edist (toLP d p x) (toLP d p y) := by
    exact Metric.infEDist_le_edist_of_mem (by exact ⟨y, hy, rfl⟩)
  have hfin : edist (toLP d p x) (toLP d p y) ≠ ∞ := (edist_lt_top _ _).ne
  have hreal := ENNReal.toReal_mono hfin hle
  simpa [edist_dist, pNorm_eq_dist_toLP] using hreal

lemma pInfDist_eq_zero_of_mem {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Set (Vec d)}
    {x : Vec d} (hx : x ∈ A) : pInfDist d p A x = 0 := by
  unfold pInfDist
  have h : Metric.infEDist (toLP d p x) (lpSet d p A) = 0 :=
    Metric.infEDist_zero_of_mem ⟨x, hx, rfl⟩
  simp [h]

lemma pInfDist_lipschitz {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set (Vec d)) (x y : Vec d) :
    |pInfDist d p A x - pInfDist d p A y| ≤ pNorm p (x - y) := by
  by_cases hA : A.Nonempty
  · rcases hA with ⟨z, hz⟩
    unfold pInfDist
    set ex := Metric.infEDist (toLP d p x) (lpSet d p A)
    set ey := Metric.infEDist (toLP d p y) (lpSet d p A)
    have hex : ex ≠ ∞ := by
      refine ne_top_of_le_ne_top (edist_lt_top (toLP d p x) (toLP d p z)).ne ?_
      exact Metric.infEDist_le_edist_of_mem ⟨z, hz, rfl⟩
    have hey : ey ≠ ∞ := by
      refine ne_top_of_le_ne_top (edist_lt_top (toLP d p y) (toLP d p z)).ne ?_
      exact Metric.infEDist_le_edist_of_mem ⟨z, hz, rfl⟩
    have hxy : Metric.infEDist (toLP d p x) (lpSet d p A) ≤
        Metric.infEDist (toLP d p y) (lpSet d p A) + edist (toLP d p x) (toLP d p y) :=
      Metric.infEDist_le_infEDist_add_edist
    have hyx : Metric.infEDist (toLP d p y) (lpSet d p A) ≤
        Metric.infEDist (toLP d p x) (lpSet d p A) + edist (toLP d p y) (toLP d p x) :=
      Metric.infEDist_le_infEDist_add_edist
    have hdist : edist (toLP d p x) (toLP d p y) = ENNReal.ofReal (pNorm p (x - y)) := by
      rw [pNorm_eq_dist_toLP, edist_dist]
    have hdist' : edist (toLP d p y) (toLP d p x) = ENNReal.ofReal (pNorm p (x - y)) := by
      rw [edist_comm, hdist]
    rw [hdist] at hxy
    rw [hdist'] at hyx
    have hxle : ex.toReal ≤ ey.toReal + pNorm p (x - y) := by
      have hfin : Metric.infEDist (toLP d p y) (lpSet d p A) +
          ENNReal.ofReal (pNorm p (x - y)) ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨hey, ENNReal.ofReal_ne_top⟩
      have := ENNReal.toReal_mono hfin hxy
      rw [ENNReal.toReal_add hey ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pNorm_nonneg p _)] at this
      simpa [ex, ey] using this
    have hyle : ey.toReal ≤ ex.toReal + pNorm p (x - y) := by
      have hfin : Metric.infEDist (toLP d p x) (lpSet d p A) +
          ENNReal.ofReal (pNorm p (x - y)) ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨hex, ENNReal.ofReal_ne_top⟩
      have := ENNReal.toReal_mono hfin hyx
      rw [ENNReal.toReal_add hex ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pNorm_nonneg p _)] at this
      simpa [ex, ey] using this
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    simp [pInfDist, lpSet, hAempty]
    exact pNorm_nonneg p (x - y)

lemma pInfDist_lt_of_mem_thickening {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Set (Vec d)}
    {δ : ℝ} {x : Vec d} (hx : ∃ y ∈ A, pNorm p (x - y) < δ) :
    pInfDist d p A x < δ := by
  rcases hx with ⟨y, hy, hxy⟩
  exact (pInfDist_le p hy).trans_lt hxy

lemma thickening_subset_of_pInfDist_lt {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Set (Vec d)}
    {δ : ℝ} (hA : A.Nonempty) (hδ : 0 < δ) {x : Vec d} (hx : pInfDist d p A x < δ) :
    ∃ y ∈ A, pNorm p (x - y) < δ := by
  unfold pInfDist at hx
  rcases hA with ⟨y₀, hy₀⟩
  have hfin : Metric.infEDist (toLP d p x) (lpSet d p A) ≠ ∞ := by
    refine ne_top_of_le_ne_top (edist_lt_top (toLP d p x) (toLP d p y₀)).ne ?_
    exact Metric.infEDist_le_edist_of_mem ⟨y₀, hy₀, rfl⟩
  have htop : Metric.infEDist (toLP d p x) (lpSet d p A) < ENNReal.ofReal δ := by
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hx
  rw [Metric.infEDist_lt_iff] at htop
  rcases htop with ⟨u, hu, hxu⟩
  rcases hu with ⟨y, hy, rfl⟩
  refine ⟨y, hy, ?_⟩
  have hreal : (edist (toLP d p x) (toLP d p y)).toReal < δ := by
    have hlt := (ENNReal.toReal_lt_toReal (edist_lt_top (toLP d p x) (toLP d p y)).ne
      ENNReal.ofReal_ne_top).2 hxu
    simpa [ENNReal.toReal_ofReal hδ.le] using hlt
  have hdist : dist (toLP d p x) (toLP d p y) < δ := by
    have h' : (edist (toLP d p x) (toLP d p y)).toReal = dist (toLP d p x) (toLP d p y) := by
      rw [edist_dist]
      simp
    rwa [h'] at hreal
  simpa [pNorm_eq_dist_toLP] using hdist

def borelSmoothing {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (η : ℝ) (A : Set (Vec d))
    (x : Vec d) : ℝ :=
  if (thickening p η A).Nonempty then
    max (1 - pInfDist d p (thickening p η A) x / η) 0
  else 0

lemma borelSmoothing_nonneg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (η : ℝ)
    (A : Set (Vec d)) (x : Vec d) : 0 ≤ borelSmoothing p η A x := by
  by_cases hA : (thickening p η A).Nonempty <;> simp [borelSmoothing, hA]

lemma borelSmoothing_le_one {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (η : ℝ)
    (hη : 0 ≤ η) (A : Set (Vec d)) (x : Vec d) : borelSmoothing p η A x ≤ 1 := by
  by_cases hA : (thickening p η A).Nonempty
  · simp only [borelSmoothing, hA, if_true]
    apply max_le
    · have h := pInfDist_nonneg p (thickening p η A) x
      have hdiv : 0 ≤ pInfDist d p (thickening p η A) x / η := div_nonneg h hη
      linarith
    · norm_num
  · simp [borelSmoothing, hA]

lemma borelSmoothing_eq_one_of_mem {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {η : ℝ}
    (hη : 0 < η) {A : Set (Vec d)} {x : Vec d} (hx : x ∈ thickening p η A) :
    borelSmoothing p η A x = 1 := by
  have hne : (thickening p η A).Nonempty := ⟨x, hx⟩
  simp only [borelSmoothing, hne, if_true]
  have h0 : pInfDist d p (thickening p η A) x = 0 := pInfDist_eq_zero_of_mem p hx
  rw [h0]
  simp

lemma borelSmoothing_eq_zero_of_not_mem {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {η : ℝ}
    (hη : 0 < η) {A : Set (Vec d)} {x : Vec d} (hx : x ∉ thickening p (2 * η) A) :
    borelSmoothing p η A x = 0 := by
  by_cases hne : (thickening p η A).Nonempty
  · simp only [borelSmoothing, hne, if_true]
    have hge : η ≤ pInfDist d p (thickening p η A) x := by
      by_contra hlt
      push_neg at hlt
      have hB : (thickening p η A).Nonempty := hne
      rcases thickening_subset_of_pInfDist_lt p hB hη hlt with ⟨y, hy, hxy⟩
      rcases hy with ⟨z, hz, hyz⟩
      apply hx
      refine ⟨z, hz, ?_⟩
      calc
        pNorm p (x - z) = pNorm p ((x - y) + (y - z)) := by
          rw [sub_add_sub_cancel]
        _ ≤ pNorm p (x - y) + pNorm p (y - z) := pNorm_triangle p _ _
        _ < η + η := add_lt_add hxy hyz
        _ = 2 * η := by ring
    have hdiv : 1 ≤ pInfDist d p (thickening p η A) x / η := by
      rw [one_le_div hη]
      exact hge
    have hle : 1 - pInfDist d p (thickening p η A) x / η ≤ 0 := by linarith
    rw [max_eq_right hle]
  · simp only [borelSmoothing, hne, if_false]

lemma measurable_borelSmoothing {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (η : ℝ)
    (A : Set (Vec d)) : Measurable (borelSmoothing p η A) := by
  by_cases hne : (thickening p η A).Nonempty
  · have h : borelSmoothing p η A = fun x =>
        max (1 - pInfDist d p (thickening p η A) x / η) 0 := by
      funext x
      simp [borelSmoothing, hne]
    rw [h]
    exact (measurable_const.sub ((measurable_pInfDist p _).div_const η)).max measurable_const
  · have h : borelSmoothing p η A = fun _ => 0 := by
      funext x
      simp [borelSmoothing, hne]
    rw [h]
    exact measurable_const

lemma borelSmoothing_lipschitz {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {η : ℝ}
    (hη : 0 < η) (A : Set (Vec d)) (x y : Vec d) :
    |borelSmoothing p η A x - borelSmoothing p η A y| ≤ pNorm p (x - y) / η := by
  by_cases hne : (thickening p η A).Nonempty
  · simp only [borelSmoothing, hne, if_true]
    set ux := pInfDist d p (thickening p η A) x
    set uy := pInfDist d p (thickening p η A) y
    have hlip := pInfDist_lipschitz p (thickening p η A) x y
    refine (abs_max_sub_max_le_abs (1 - ux / η) (1 - uy / η) 0).trans ?_
    have heq : (1 - ux / η) - (1 - uy / η) = -(ux - uy) / η := by ring
    rw [heq, abs_div, abs_neg, abs_of_pos hη]
    exact div_le_div_of_nonneg_right hlip hη.le
  · simp only [borelSmoothing, hne, if_false]
    have h := pNorm_nonneg p (x - y)
    simpa using div_nonneg h hη.le

lemma indicator_inner_le_borelSmoothing {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {η : ℝ}
    (hη : 0 < η) (A : Set (Vec d)) (x : Vec d) :
    (thickening p η A).indicator (fun _ => (1 : ℝ)) x ≤ borelSmoothing p η A x := by
  by_cases hx : x ∈ thickening p η A
  · rw [Set.indicator_of_mem hx, borelSmoothing_eq_one_of_mem p hη hx]
  · rw [Set.indicator_of_notMem hx]
    exact borelSmoothing_nonneg p η A x

lemma borelSmoothing_le_indicator_outer {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {η : ℝ}
    (hη : 0 < η) (A : Set (Vec d)) (x : Vec d) :
    borelSmoothing p η A x ≤ (thickening p (2 * η) A).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ thickening p (2 * η) A
  · rw [Set.indicator_of_mem hx]
    exact borelSmoothing_le_one p η hη.le A x
  · rw [Set.indicator_of_notMem hx, borelSmoothing_eq_zero_of_not_mem p hη hx]

end

end Smoothing

section GaussianBounds

noncomputable section

def gaussianEps (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (η σ : ℝ) : ℝ :=
  (stdGaussian d).real {z : Vec d | η / σ ≤ pNorm p z}

lemma gaussianEps_nonneg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (η σ : ℝ) :
    0 ≤ gaussianEps d p η σ :=
  measureReal_nonneg

lemma gaussianEps_le_one {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (η σ : ℝ) :
    gaussianEps d p η σ ≤ 1 := by
  unfold gaussianEps
  exact measureReal_le_one

lemma integrable_indicator_one_stdGaussian {d : ℕ} {s : Set (Vec d)} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ => (1 : ℝ))) (stdGaussian d) := by
  refine Integrable.of_bound (measurable_const.indicator hs).aestronglyMeasurable 1 ?_
  filter_upwards with z
  by_cases hz : z ∈ s <;> simp [hz]

lemma integrable_borelSmoothing_comp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {η : ℝ}
    (hη : 0 ≤ η) (A : Set (Vec d)) (x : Vec d) (σ : ℝ) :
    Integrable (fun z : Vec d => borelSmoothing p η A (x + σ • z)) (stdGaussian d) := by
  have hT : Measurable (fun z : Vec d => x + σ • z) := by fun_prop
  have hmeas := (measurable_borelSmoothing p η A).comp hT
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (borelSmoothing_nonneg p η A _)]
  exact borelSmoothing_le_one p η hη A _

lemma gaussianConv_nonneg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ η : ℝ}
    (hη : 0 ≤ η) (A : Set (Vec d)) (x : Vec d) :
    0 ≤ gaussianConv σ (borelSmoothing p η A) x := by
  unfold gaussianConv
  exact integral_nonneg fun z => borelSmoothing_nonneg p η A _

lemma gaussianConv_le_one {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ η : ℝ}
    (hη : 0 ≤ η) (A : Set (Vec d)) (x : Vec d) :
    gaussianConv σ (borelSmoothing p η A) x ≤ 1 := by
  unfold gaussianConv
  calc
    ∫ z, borelSmoothing p η A (x + σ • z) ∂(stdGaussian d)
        ≤ ∫ _z, (1 : ℝ) ∂(stdGaussian d) := by
          apply integral_mono (integrable_borelSmoothing_comp p hη A x σ) (integrable_const _)
          intro z
          exact borelSmoothing_le_one p η hη A _
    _ = 1 := by simp

lemma measurableSet_pNorm_lt {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {c : ℝ} :
    MeasurableSet {z : Vec d | pNorm p z < c} :=
  (isOpen_lt (continuous_pNorm p) continuous_const).measurableSet

lemma measurableSet_pNorm_gt {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {c : ℝ} :
    MeasurableSet {z : Vec d | c < pNorm p z} :=
  (isOpen_lt continuous_const (continuous_pNorm p)).measurableSet

lemma measurableSet_pNorm_ge {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {c : ℝ} :
    MeasurableSet {z : Vec d | c ≤ pNorm p z} :=
  (isClosed_le continuous_const (continuous_pNorm p)).measurableSet

lemma measurableSet_pNorm_smul_lt {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ c : ℝ) :
    MeasurableSet {z : Vec d | pNorm p (σ • z) < c} := by
  have hcont : Continuous fun z : Vec d => pNorm p (σ • z) :=
    (continuous_pNorm p).comp (by fun_prop)
  exact (isOpen_lt hcont continuous_const).measurableSet

lemma measurableSet_pNorm_smul_gt {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ c : ℝ) :
    MeasurableSet {z : Vec d | c < pNorm p (σ • z)} := by
  have hcont : Continuous fun z : Vec d => pNorm p (σ • z) :=
    (continuous_pNorm p).comp (by fun_prop)
  exact (isOpen_lt continuous_const hcont).measurableSet

lemma gaussianConv_lower {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) {A : Set (Vec d)} {x : Vec d} (hx : x ∈ A) :
    (1 - gaussianEps d p η σ) * (A.indicator (fun _ => (1 : ℝ)) x) ≤
      gaussianConv σ (borelSmoothing p η A) x := by
  rw [Set.indicator_of_mem hx, mul_one]
  let E : Set (Vec d) := {z | pNorm p (σ • z) < η}
  have hE : MeasurableSet E := measurableSet_pNorm_smul_lt p σ η
  have hEint := integrable_indicator_one_stdGaussian hE
  have hgint := integrable_borelSmoothing_comp p hη.le A x σ
  have hmono : ∫ z, E.indicator (fun _ => (1 : ℝ)) z ∂(stdGaussian d) ≤
      ∫ z, borelSmoothing p η A (x + σ • z) ∂(stdGaussian d) := by
    apply integral_mono hEint hgint
    intro z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      have hmem : x + σ • z ∈ thickening p η A := by
        refine ⟨x, hx, ?_⟩
        simpa using hz
      change (1 : ℝ) ≤ borelSmoothing p η A (x + σ • z)
      rw [borelSmoothing_eq_one_of_mem p hη hmem]
    · rw [Set.indicator_of_notMem hz]
      change 0 ≤ borelSmoothing p η A (x + σ • z)
      exact borelSmoothing_nonneg p η A _
  refine hmono.trans' ?_
  rw [integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]
  have hcompl : Eᶜ = {z : Vec d | η / σ ≤ pNorm p z} := by
    ext z
    simp only [E, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
    rw [pNorm_smul, abs_of_pos hσ]
    constructor
    · intro h
      rw [div_le_iff₀ hσ]
      simpa [mul_comm] using h
    · intro h
      rw [div_le_iff₀ hσ] at h
      simpa [mul_comm] using h
  have hreal : (stdGaussian d).real E = 1 - gaussianEps d p η σ := by
    have hcomplreal : (stdGaussian d).real E = 1 - (stdGaussian d).real Eᶜ := by
      simpa using (measureReal_compl (μ := stdGaussian d) hE.compl)
    rw [hcomplreal, hcompl]
    rfl
  rw [hreal]

lemma gaussianConv_upper {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (A : Set (Vec d)) (x : Vec d) :
    gaussianConv σ (borelSmoothing p η A) x ≤
      gaussianEps d p η σ +
        (1 - gaussianEps d p η σ) * (thickening p (3 * η) A).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ thickening p (3 * η) A
  · rw [Set.indicator_of_mem hx, mul_one]
    have hle := gaussianConv_le_one (σ := σ) p hη.le A x
    have hsum : gaussianEps d p η σ + (1 - gaussianEps d p η σ) = 1 := by ring
    rwa [hsum]
  · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
    let U : Set (Vec d) := {z | η < pNorm p (σ • z)}
    have hU : MeasurableSet U := measurableSet_pNorm_smul_gt p σ η
    have hUint := integrable_indicator_one_stdGaussian hU
    have hgint := integrable_borelSmoothing_comp p hη.le A x σ
    have hmono : ∫ z, borelSmoothing p η A (x + σ • z) ∂(stdGaussian d) ≤
        ∫ z, U.indicator (fun _ => (1 : ℝ)) z ∂(stdGaussian d) := by
      apply integral_mono hgint hUint
      intro z
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
        change borelSmoothing p η A (x + σ • z) ≤ 1
        exact borelSmoothing_le_one p η hη.le A _
      · rw [Set.indicator_of_notMem hz]
        have hzle : pNorm p (σ • z) ≤ η := le_of_not_gt hz
        have hnot : x + σ • z ∉ thickening p (2 * η) A := by
          intro hmem
          apply hx
          rcases hmem with ⟨y, hy, hxy⟩
          refine ⟨y, hy, ?_⟩
          calc
            pNorm p (x - y) = pNorm p ((x + σ • z - y) - σ • z) := by
              congr 1
              abel
            _ = pNorm p ((x + σ • z - y) + (-(σ • z))) := by rw [sub_eq_add_neg]
            _ ≤ pNorm p (x + σ • z - y) + pNorm p (-(σ • z)) := pNorm_triangle p _ _
            _ = pNorm p (x + σ • z - y) + pNorm p (σ • z) := by rw [pNorm_neg]
            _ < 2 * η + η := add_lt_add_of_lt_of_le hxy hzle
            _ = 3 * η := by ring
        change borelSmoothing p η A (x + σ • z) ≤ 0
        rw [borelSmoothing_eq_zero_of_not_mem p hη hnot]
    refine hmono.trans ?_
    rw [integral_indicator_const (1 : ℝ) hU, smul_eq_mul, mul_one]
    unfold gaussianEps
    apply measureReal_mono (μ := stdGaussian d) (h₂ := measure_ne_top _ _)
    intro z hz
    simp only [U, Set.mem_setOf_eq] at hz
    simp only [Set.mem_setOf_eq]
    rw [pNorm_smul, abs_of_pos hσ] at hz
    rw [div_le_iff₀ hσ]
    simpa [mul_comm] using hz.le

lemma gaussianConv_bounds {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (A : Set (Vec d)) (x : Vec d) :
    (1 - gaussianEps d p η σ) * (A.indicator (fun _ => (1 : ℝ)) x) ≤
        gaussianConv σ (borelSmoothing p η A) x ∧
      gaussianConv σ (borelSmoothing p η A) x ≤
        gaussianEps d p η σ +
          (1 - gaussianEps d p η σ) * (thickening p (3 * η) A).indicator (fun _ => (1 : ℝ)) x := by
  constructor
  · by_cases hx : x ∈ A
    · exact gaussianConv_lower p hσ hη hx
    · rw [Set.indicator_of_notMem hx, mul_zero]
      exact gaussianConv_nonneg p hη.le A x
  · exact gaussianConv_upper p hσ hη A x

end

end GaussianBounds

section HermiteCalculus

noncomputable section

open Polynomial

def hermiteReal (r : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite r)

lemma hermiteReal_zero : hermiteReal 0 = fun _ : ℝ => 1 := by
  funext x
  simp [hermiteReal]

def multHermite {d : ℕ} (α : Fin d → ℕ) (z : Vec d) : ℝ :=
  ∏ j, hermiteReal (α j) (z j)

def degree {d : ℕ} (α : Fin d → ℕ) : ℕ := ∑ j, α j

def alphaFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ j, (α j).factorial

def monomial {d : ℕ} (α : Fin d → ℕ) (x : Vec d) : ℝ := ∏ j, x j ^ α j

lemma contDiff_hermiteReal (r : ℕ) : ContDiff ℝ ⊤ (hermiteReal r) := by
  unfold hermiteReal
  exact Polynomial.contDiff_aeval (Polynomial.hermite r) ⊤

lemma contDiff_multHermite {d : ℕ} (α : Fin d → ℕ) : ContDiff ℝ ⊤ (multHermite α) := by
  unfold multHermite
  exact contDiff_prod fun j _ => (contDiff_hermiteReal (α j)).comp (contDiff_apply ℝ ℝ j)

lemma measurable_multHermite {d : ℕ} (α : Fin d → ℕ) : Measurable (multHermite α) :=
  (contDiff_multHermite α).continuous.measurable

lemma hermiteReal_mul_exp_eq (r : ℕ) :
    (fun x : ℝ => hermiteReal r x * Real.exp (-(x ^ 2 / 2))) =
      fun x => (-1 : ℝ) ^ r * _root_.deriv^[r] (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) x := by
  funext x
  have hsquare : ((-1 : ℝ) ^ r) * ((-1 : ℝ) ^ r) = 1 := by
    rw [← pow_add]
    have : Even (r + r) := ⟨r, by omega⟩
    rw [this.neg_one_pow]
  have hderiv : _root_.deriv^[r] (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) x =
      (-1 : ℝ) ^ r * (Polynomial.aeval x (Polynomial.hermite r) *
        Real.exp (-(x ^ 2 / 2))) := by
    rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian r x]
    ring
  change hermiteReal r x * Real.exp (-(x ^ 2 / 2)) =
    (-1 : ℝ) ^ r * _root_.deriv^[r] (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) x
  unfold hermiteReal
  calc
    Polynomial.aeval x (Polynomial.hermite r) * Real.exp (-(x ^ 2 / 2))
        = 1 * (Polynomial.aeval x (Polynomial.hermite r) * Real.exp (-(x ^ 2 / 2))) := by rw [one_mul]
    _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
            (Polynomial.aeval x (Polynomial.hermite r) * Real.exp (-(x ^ 2 / 2))) := by
          rw [hsquare]
    _ = (-1 : ℝ) ^ r *
          ((-1 : ℝ) ^ r * (Polynomial.aeval x (Polynomial.hermite r) *
            Real.exp (-(x ^ 2 / 2)))) := by ring
    _ = (-1 : ℝ) ^ r *
          _root_.deriv^[r] (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) x := by
          rw [hderiv]

lemma deriv_hermiteReal_mul_exp (r : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => hermiteReal r y * Real.exp (-(y ^ 2 / 2))) x =
      - hermiteReal (r + 1) x * Real.exp (-(x ^ 2 / 2)) := by
  have hfun := hermiteReal_mul_exp_eq r
  rw [hfun]
  have hdiff : DifferentiableAt ℝ
      (_root_.deriv^[r] (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))) x := by
    have he : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) := by
      fun_prop
    exact (ContDiff.iterate_deriv r he).differentiable (by simp) x
  rw [deriv_const_mul _ hdiff]
  have hsucc : _root_.deriv^[r + 1] (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) x =
      deriv (_root_.deriv^[r] (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))) x := by
    rw [Function.iterate_succ_apply']
  rw [← hsucc, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  unfold hermiteReal
  have hp : ((-1 : ℝ) ^ r) * ((-1 : ℝ) ^ (r + 1)) = -1 := by
    rw [← pow_add]
    have hodd : Odd (r + (r + 1)) := ⟨r, by omega⟩
    rw [hodd.neg_one_pow]
  calc
    (-1 : ℝ) ^ r * (((-1 : ℝ) ^ (r + 1) * Polynomial.aeval x (Polynomial.hermite (r + 1))) *
      Real.exp (-(x ^ 2 / 2)))
        = (((-1 : ℝ) ^ r) * (-1 : ℝ) ^ (r + 1)) *
            (Polynomial.aeval x (Polynomial.hermite (r + 1)) * Real.exp (-(x ^ 2 / 2))) := by ring
    _ = - (Polynomial.aeval x (Polynomial.hermite (r + 1)) * Real.exp (-(x ^ 2 / 2))) := by
      rw [hp]
      ring
    _ = - Polynomial.aeval x (Polynomial.hermite (r + 1)) * Real.exp (-(x ^ 2 / 2)) := by ring

lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal_def]
  norm_num [neg_div]

lemma deriv_hermiteReal_mul_gaussianPDF (r : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => hermiteReal r y * gaussianPDFReal 0 1 y) x =
      - hermiteReal (r + 1) x * gaussianPDFReal 0 1 x := by
  have hfun : (fun y : ℝ => hermiteReal r y * gaussianPDFReal 0 1 y) =
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ * (hermiteReal r y * Real.exp (-(y ^ 2 / 2))) := by
    funext y
    rw [gaussianPDFReal_zero_one_eq]
    ring
  have hder := deriv_hermiteReal_mul_exp r x
  rw [hfun, deriv_const_mul_field, hder, gaussianPDFReal_zero_one_eq]
  ring

lemma derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [Polynomial.hermite_one]
    | succ n =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, Polynomial.hermite_succ]
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X]
      have ih1 := ih n (by omega)
      rw [ih1, Polynomial.derivative_C_mul]
      cases n with
      | zero =>
        simp [Polynomial.hermite_succ]
        ring
      | succ m =>
        have ih2 := ih m (by omega)
        rw [ih2]
        change 1 * Polynomial.hermite (m + 2) +
            Polynomial.X * (Polynomial.C ((m + 2 : ℕ) : ℤ) * Polynomial.hermite (m + 1)) -
            Polynomial.C ((m + 2 : ℕ) : ℤ) *
              (Polynomial.C ((m + 1 : ℕ) : ℤ) * Polynomial.hermite m) =
            Polynomial.C ((m + 3 : ℕ) : ℤ) * Polynomial.hermite (m + 2)
        rw [one_mul]
        have hC : (1 : Polynomial ℤ) + Polynomial.C ((m + 2 : ℕ) : ℤ) =
            Polynomial.C ((m + 3 : ℕ) : ℤ) := by
          have hnum : ((m + 3 : ℕ) : ℤ) = 1 + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [hnum, map_add, map_one]
        have hsub : Polynomial.X * Polynomial.hermite (m + 1) -
            Polynomial.C ((m + 1 : ℕ) : ℤ) * Polynomial.hermite m =
              Polynomial.hermite (m + 2) := by
          rw [Polynomial.hermite_succ (m + 1), ih2]
        calc
          Polynomial.hermite (m + 2) +
              Polynomial.X * (Polynomial.C ((m + 2 : ℕ) : ℤ) * Polynomial.hermite (m + 1)) -
              Polynomial.C ((m + 2 : ℕ) : ℤ) *
                (Polynomial.C ((m + 1 : ℕ) : ℤ) * Polynomial.hermite m)
              = Polynomial.hermite (m + 2) + Polynomial.C ((m + 2 : ℕ) : ℤ) *
                  (Polynomial.X * Polynomial.hermite (m + 1) -
                    Polynomial.C ((m + 1 : ℕ) : ℤ) * Polynomial.hermite m) := by
                ring
          _ = Polynomial.hermite (m + 2) + Polynomial.C ((m + 2 : ℕ) : ℤ) *
                  Polynomial.hermite (m + 2) := by rw [hsub]
          _ = Polynomial.C ((m + 3 : ℕ) : ℤ) * Polynomial.hermite (m + 2) := by
                rw [← hC]
                ring

lemma hermiteReal_succ (r : ℕ) (x : ℝ) :
    hermiteReal (r + 1) x = x * hermiteReal r x - deriv (hermiteReal r) x := by
  unfold hermiteReal
  rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X, Polynomial.deriv_aeval]

lemma deriv_hermiteReal (r : ℕ) (x : ℝ) :
    deriv (hermiteReal (r + 1)) x = (r + 1 : ℝ) * hermiteReal r x := by
  unfold hermiteReal
  rw [Polynomial.deriv_aeval]
  have h := derivative_hermite_succ r
  rw [h]
  simp

lemma deriv_hermiteReal_of_pos {r : ℕ} (hr : 0 < r) (x : ℝ) :
    deriv (hermiteReal r) x = (r : ℝ) * hermiteReal (r - 1) x := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  simpa using deriv_hermiteReal s x

lemma abs_le_one_add_abs_pow (x : ℝ) (n : ℕ) :
    |x| ≤ 1 + |x| ^ (n + 1) := by
  by_cases hx : |x| ≤ 1
  · linarith [pow_nonneg (abs_nonneg x) (n + 1)]
  · push_neg at hx
    have hpow : |x| ≤ |x| ^ (n + 1) := by
      have : 1 ≤ |x| ^ n := one_le_pow₀ hx.le
      calc
        |x| = |x| * 1 := by ring
        _ ≤ |x| * |x| ^ n := mul_le_mul_of_nonneg_left this (abs_nonneg x)
        _ = |x| ^ (n + 1) := by ring
    linarith [pow_nonneg (abs_nonneg x) (n + 1)]

lemma abs_le_one_add_abs_pow_of_le {x : ℝ} {n m : ℕ} (hnm : n ≤ m) :
    |x| ^ n ≤ 1 + |x| ^ m := by
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    linarith [pow_nonneg (abs_nonneg x) m]
  · push_neg at hx
    have hpow : |x| ^ n ≤ |x| ^ m := pow_le_pow_right₀ hx.le hnm
    linarith [pow_nonneg (abs_nonneg x) m]

def hermiteBound : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | (r + 2) => hermiteBound (r + 1) + (r + 1 : ℝ) * hermiteBound r

lemma hermiteBound_nonneg (r : ℕ) : 0 ≤ hermiteBound r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [hermiteBound]
    | 1 => simp [hermiteBound]
    | r + 2 =>
      simp only [hermiteBound]
      have h1 := ih (r + 1) (by omega)
      have h0 := ih r (by omega)
      positivity

lemma abs_hermiteReal_le (r : ℕ) (x : ℝ) :
    |hermiteReal r x| ≤ hermiteBound r * (1 + |x|) ^ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [hermiteReal, hermiteBound]
    | 1 =>
      simp [hermiteReal, hermiteBound]
    | r + 2 =>
      have hrec := hermiteReal_succ (r + 1) x
      have hder : deriv (hermiteReal (r + 1)) x = (r + 1 : ℝ) * hermiteReal r x := by
        simpa using deriv_hermiteReal r x
      rw [hrec, hder]
      have h1 := ih (r + 1) (by omega)
      have h0 := ih r (by omega)
      have hnonneg : 0 ≤ 1 + |x| := by linarith [abs_nonneg x]
      calc
        |x * hermiteReal (r + 1) x - (r + 1 : ℝ) * hermiteReal r x|
            ≤ |x * hermiteReal (r + 1) x| + |(r + 1 : ℝ) * hermiteReal r x| := abs_sub _ _
        _ = |x| * |hermiteReal (r + 1) x| + (r + 1 : ℝ) * |hermiteReal r x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r + 1 : ℝ))]
        _ ≤ |x| * (hermiteBound (r + 1) * (1 + |x|) ^ (r + 1)) +
              (r + 1 : ℝ) * (hermiteBound r * (1 + |x|) ^ r) := by
          gcongr
        _ ≤ (hermiteBound (r + 1) + (r + 1 : ℝ) * hermiteBound r) *
              (1 + |x|) ^ (r + 2) := by
          have hb1 := hermiteBound_nonneg (r + 1)
          have hb0 := hermiteBound_nonneg r
          have hxle : |x| ≤ 1 + |x| := by linarith [abs_nonneg x]
          have hmul : |x| * (1 + |x|) ^ (r + 1) ≤ (1 + |x|) ^ (r + 2) := by
            calc
              |x| * (1 + |x|) ^ (r + 1) ≤ (1 + |x|) * (1 + |x|) ^ (r + 1) :=
                mul_le_mul_of_nonneg_right hxle (pow_nonneg hnonneg _)
              _ = (1 + |x|) ^ (r + 2) := by ring
          have hpowle : (1 + |x|) ^ r ≤ (1 + |x|) ^ (r + 2) :=
            pow_le_pow_right₀ (by have hx0 := abs_nonneg x; linarith : (1 : ℝ) ≤ 1 + |x|)
              (by omega)
          have hcoef : 0 ≤ (hermiteBound (r + 1) + (r + 1 : ℝ) * hermiteBound r) := by positivity
          calc
            |x| * (hermiteBound (r + 1) * (1 + |x|) ^ (r + 1)) +
                (r + 1 : ℝ) * (hermiteBound r * (1 + |x|) ^ r)
                = hermiteBound (r + 1) * (|x| * (1 + |x|) ^ (r + 1)) +
                    ((r + 1 : ℝ) * hermiteBound r) * (1 + |x|) ^ r := by ring
            _ ≤ hermiteBound (r + 1) * (1 + |x|) ^ (r + 2) +
                    ((r + 1 : ℝ) * hermiteBound r) * (1 + |x|) ^ (r + 2) := by
              gcongr
            _ = (hermiteBound (r + 1) + (r + 1 : ℝ) * hermiteBound r) *
                    (1 + |x|) ^ (r + 2) := by ring
        _ = hermiteBound (r + 2) * (1 + |x|) ^ (r + 2) := by simp [hermiteBound]

lemma integrable_abs_pow_mul_exp_neg_sq (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-(x ^ 2 / 2))) volume := by
  have hbase := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    (s := (n : ℝ)) (by exact_mod_cast (by omega : (-1 : ℤ) < n))
  have hbase' : Integrable (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-(x ^ 2 / 2))) volume := by
    convert hbase using 1
    ext x
    ring_nf
  have habs := hbase'.abs
  refine habs.congr (ae_of_all _ fun x => ?_)
  change |x ^ (n : ℝ) * Real.exp (-(x ^ 2 / 2))| =
    |x| ^ n * Real.exp (-(x ^ 2 / 2))
  rw [abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]

lemma one_add_abs_pow_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|) ^ n ≤ C * (1 + |x| ^ n) := by
  cases n with
  | zero => exact ⟨1, by norm_num, by simp⟩
  | succ n =>
    refine ⟨2 ^ n, by positivity, fun x => ?_⟩
    have h := add_pow_le (a := (1 : ℝ)) (b := |x|) (by norm_num) (abs_nonneg x) (n + 1)
    simpa [Nat.add_sub_cancel, one_pow, Nat.cast_one] using h

lemma integrable_hermite_mul_gaussianPDF {a b : ℕ} :
    Integrable (fun x : ℝ => hermiteReal a x * hermiteReal b x * gaussianPDFReal 0 1 x) volume := by
  obtain ⟨Ca, hCa0, hCa⟩ := one_add_abs_pow_le a
  obtain ⟨Cb, hCb0, hCb⟩ := one_add_abs_pow_le b
  have hExp : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) volume := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1
    ext x
    ring_nf
  have hpow : Integrable (fun x : ℝ =>
      (1 + |x| ^ (a + b)) * Real.exp (-(x ^ 2 / 2))) volume := by
    simpa [add_mul, one_mul, add_comm] using
      (integrable_abs_pow_mul_exp_neg_sq (a + b)).add hExp
  let Cpdf : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hCpdf0 : 0 ≤ Cpdf := by positivity
  let D : ℝ := 3 * hermiteBound a * hermiteBound b * Ca * Cb * Cpdf
  have hD0 : 0 ≤ D := by
    have ha0 := hermiteBound_nonneg a
    have hb0 := hermiteBound_nonneg b
    positivity
  have hdom : Integrable (fun x : ℝ =>
      D * ((1 + |x| ^ (a + b)) * Real.exp (-(x ^ 2 / 2)))) volume :=
    hpow.const_mul D
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => hermiteReal a x * hermiteReal b x * gaussianPDFReal 0 1 x) volume := by
    exact (((contDiff_hermiteReal a).continuous.mul (contDiff_hermiteReal b).continuous).aestronglyMeasurable).mul
      (measurable_gaussianPDFReal 0 1).aestronglyMeasurable
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards with x
  have hba0 : 0 ≤ hermiteBound a := hermiteBound_nonneg a
  have hbb0 : 0 ≤ hermiteBound b := hermiteBound_nonneg b
  have hpa : |hermiteReal a x| ≤ hermiteBound a * Ca * (1 + |x| ^ a) := by
    calc
      |hermiteReal a x| ≤ hermiteBound a * (1 + |x|) ^ a := abs_hermiteReal_le a x
      _ ≤ hermiteBound a * (Ca * (1 + |x| ^ a)) :=
        mul_le_mul_of_nonneg_left (hCa x) hba0
      _ = hermiteBound a * Ca * (1 + |x| ^ a) := by ring
  have hpb : |hermiteReal b x| ≤ hermiteBound b * Cb * (1 + |x| ^ b) := by
    calc
      |hermiteReal b x| ≤ hermiteBound b * (1 + |x|) ^ b := abs_hermiteReal_le b x
      _ ≤ hermiteBound b * (Cb * (1 + |x| ^ b)) :=
        mul_le_mul_of_nonneg_left (hCb x) hbb0
      _ = hermiteBound b * Cb * (1 + |x| ^ b) := by ring
  have hφ0 : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  have hφ : gaussianPDFReal 0 1 x = Cpdf * Real.exp (-(x ^ 2 / 2)) :=
    gaussianPDFReal_zero_one_eq x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hφ0, hφ]
  have hua : |x| ^ a ≤ 1 + |x| ^ (a + b) :=
    abs_le_one_add_abs_pow_of_le (x := x) (by omega)
  have hub : |x| ^ b ≤ 1 + |x| ^ (a + b) :=
    abs_le_one_add_abs_pow_of_le (x := x) (by omega)
  have hprod1 : (1 + |x| ^ a) * (1 + |x| ^ b) ≤ 3 * (1 + |x| ^ (a + b)) := by
    have hmulpow : |x| ^ a * |x| ^ b = |x| ^ (a + b) := by rw [← pow_add]
    calc
      (1 + |x| ^ a) * (1 + |x| ^ b)
          = 1 + |x| ^ a + |x| ^ b + |x| ^ a * |x| ^ b := by ring
      _ = 1 + |x| ^ a + |x| ^ b + |x| ^ (a + b) := by rw [hmulpow]
      _ ≤ 1 + (1 + |x| ^ (a + b)) + (1 + |x| ^ (a + b)) + |x| ^ (a + b) := by linarith
      _ = 3 * (1 + |x| ^ (a + b)) := by ring
  have hnonneg_exp : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
  have hCnonneg : 0 ≤ Cpdf * Real.exp (-(x ^ 2 / 2)) :=
    mul_nonneg hCpdf0 hnonneg_exp
  have hA0 : 0 ≤ hermiteBound a * Ca * (1 + |x| ^ a) := by positivity
  have hB0 : 0 ≤ hermiteBound b * Cb * (1 + |x| ^ b) := by positivity
  have hE0 : 0 ≤ Real.exp (-(x ^ 2 / 2)) := hnonneg_exp
  have hbase_nonneg : 0 ≤ hermiteBound a * hermiteBound b * Ca * Cb * Cpdf := by positivity
  calc
    |hermiteReal a x| * |hermiteReal b x| * (Cpdf * Real.exp (-(x ^ 2 / 2)))
        ≤ (hermiteBound a * Ca * (1 + |x| ^ a)) *
            (hermiteBound b * Cb * (1 + |x| ^ b)) *
            (Cpdf * Real.exp (-(x ^ 2 / 2))) := by
          exact mul_le_mul
            (mul_le_mul hpa hpb (abs_nonneg _) hA0)
            (le_refl _) hCnonneg (mul_nonneg hA0 hB0)
    _ = (hermiteBound a * hermiteBound b * Ca * Cb * Cpdf) *
          ((1 + |x| ^ a) * (1 + |x| ^ b) * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ (hermiteBound a * hermiteBound b * Ca * Cb * Cpdf) *
          ((3 * (1 + |x| ^ (a + b))) * Real.exp (-(x ^ 2 / 2))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprod1 hE0) hbase_nonneg
    _ = D * ((1 + |x| ^ (a + b)) * Real.exp (-(x ^ 2 / 2))) := by
          simp [D]
          ring

lemma differentiable_hermiteReal (r : ℕ) : Differentiable ℝ (hermiteReal r) :=
  (contDiff_hermiteReal r).differentiable (by simp)

lemma differentiable_gaussianPDFReal_zero_one : Differentiable ℝ (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 = fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    funext x
    rw [gaussianPDFReal_zero_one_eq]
  rw [h]
  fun_prop

lemma differentiable_hermite_mul_gaussianPDF (r : ℕ) :
    Differentiable ℝ (fun x : ℝ => hermiteReal r x * gaussianPDFReal 0 1 x) :=
  (differentiable_hermiteReal r).mul differentiable_gaussianPDFReal_zero_one

lemma integrable_deriv_hermite_mul_gaussianPDF (r : ℕ) :
    Integrable (fun x : ℝ => deriv (fun y : ℝ => hermiteReal r y * gaussianPDFReal 0 1 y) x) volume := by
  have hfun : (fun x : ℝ => deriv (fun y : ℝ => hermiteReal r y * gaussianPDFReal 0 1 y) x) =
      fun x => - (hermiteReal (r + 1) x * gaussianPDFReal 0 1 x) := by
    funext x
    rw [deriv_hermiteReal_mul_gaussianPDF]
    ring
  rw [hfun]
  have h : Integrable (fun x : ℝ => hermiteReal (r + 1) x * gaussianPDFReal 0 1 x) volume := by
    have hzero : hermiteReal 0 = fun _ : ℝ => 1 := by
      funext x
      simp [hermiteReal]
    simpa [hzero] using (integrable_hermite_mul_gaussianPDF (a := r + 1) (b := 0))
  exact h.neg.congr (ae_of_all _ fun x => by simp [Pi.neg_apply])

lemma integral_deriv_eq_zero_of_integrable {f : ℝ → ℝ}
    (hfd : Differentiable ℝ f) (hf : Integrable f volume)
    (hf' : Integrable (deriv f) volume) :
    ∫ x : ℝ, deriv f x = 0 := by
  have hf'g : Integrable (fun x : ℝ => fderiv ℝ f x 1 * (fun _ : ℝ => (1 : ℝ)) x) volume := by
    simpa [fderiv_eq_deriv_mul, one_mul] using hf'
  have hfg' : Integrable (fun x : ℝ => f x * fderiv ℝ (fun _ : ℝ => (1 : ℝ)) x 1) volume := by
    have hzero : (fun x : ℝ => f x * fderiv ℝ (fun _ : ℝ => (1 : ℝ)) x 1) = fun _ : ℝ => 0 := by
      funext x
      simp
    rw [hzero]
    exact integrable_zero _ _ _
  have hfg : Integrable (fun x : ℝ => f x * (fun _ : ℝ => (1 : ℝ)) x) volume := by
    simpa using hf
  have hIP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := (1 : ℝ)) (f := f) (g := fun _ : ℝ => (1 : ℝ))
    hf'g hfg' hfg hfd (differentiable_const (1 : ℝ))
  have hleft : (∫ x : ℝ, f x * fderiv ℝ (fun _ : ℝ => (1 : ℝ)) x 1) = 0 := by
    simp [fderiv_const]
  have hright : (∫ x : ℝ, fderiv ℝ f x 1 * (fun _ : ℝ => (1 : ℝ)) x) = ∫ x : ℝ, deriv f x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [fderiv_eq_deriv_mul]
    simp
  rw [hleft, hright] at hIP
  simpa using hIP

def hermiteInner (n m : ℕ) : ℝ :=
  ∫ x : ℝ, hermiteReal n x * hermiteReal m x * gaussianPDFReal 0 1 x

lemma hermiteInner_comm (n m : ℕ) : hermiteInner n m = hermiteInner m n := by
  unfold hermiteInner
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma hermiteInner_zero_zero : hermiteInner 0 0 = 1 := by
  unfold hermiteInner
  have hzero : hermiteReal 0 = fun _ : ℝ => 1 := by
    funext x
    simp [hermiteReal]
  simp [hzero, integral_gaussianPDFReal_eq_one]

lemma hermiteInner_zero_succ (m : ℕ) : hermiteInner 0 (m + 1) = 0 := by
  unfold hermiteInner
  have hzero : hermiteReal 0 = fun _ : ℝ => 1 := by
    funext x
    simp [hermiteReal]
  rw [hzero]
  simp only [Pi.one_apply, one_mul]
  have hzero : ∫ x : ℝ, deriv (fun y : ℝ => hermiteReal m y * gaussianPDFReal 0 1 y) x = 0 := by
    apply integral_deriv_eq_zero_of_integrable
    · exact differentiable_hermite_mul_gaussianPDF m
    · have h := integrable_hermite_mul_gaussianPDF (a := m) (b := 0)
      simpa [hermiteReal, Polynomial.hermite_zero, Polynomial.aeval_one] using h
    · exact integrable_deriv_hermite_mul_gaussianPDF m
  have hderiv : (fun x : ℝ => deriv (fun y : ℝ => hermiteReal m y * gaussianPDFReal 0 1 y) x) =
      fun x => - (hermiteReal (m + 1) x * gaussianPDFReal 0 1 x) := by
    funext x
    rw [deriv_hermiteReal_mul_gaussianPDF]
    ring
  rw [hderiv, integral_neg] at hzero
  exact neg_eq_zero.mp hzero

lemma hermiteInner_succ_succ (n m : ℕ) :
    hermiteInner (n + 1) (m + 1) = (m + 1 : ℝ) * hermiteInner n m := by
  let f : ℝ → ℝ := fun x => hermiteReal n x * gaussianPDFReal 0 1 x
  let g : ℝ → ℝ := fun x => hermiteReal (m + 1) x
  have hf : Differentiable ℝ f := differentiable_hermite_mul_gaussianPDF n
  have hg : Differentiable ℝ g := differentiable_hermiteReal (m + 1)
  have hfderiv : ∀ x, fderiv ℝ f x 1 = - hermiteReal (n + 1) x * gaussianPDFReal 0 1 x := by
    intro x
    rw [fderiv_eq_deriv_mul, mul_one]
    exact deriv_hermiteReal_mul_gaussianPDF n x
  have hgderiv : ∀ x, fderiv ℝ g x 1 = (m + 1 : ℝ) * hermiteReal m x := by
    intro x
    rw [fderiv_eq_deriv_mul, mul_one]
    simpa using deriv_hermiteReal_of_pos (r := m + 1) (by omega) x
  have hf_int : Integrable f volume := by
    simpa [f, hermiteReal, Polynomial.hermite_zero, Polynomial.aeval_one] using
      (integrable_hermite_mul_gaussianPDF (a := n) (b := 0))
  have hfg_int : Integrable (fun x => f x * g x) volume := by
    simpa [f, g, mul_assoc, mul_comm, mul_left_comm] using
      (integrable_hermite_mul_gaussianPDF (a := n) (b := m + 1))
  have hf'g_int : Integrable (fun x => fderiv ℝ f x 1 * g x) volume := by
    have h : (fun x => fderiv ℝ f x 1 * g x) = fun x =>
        - (hermiteReal (n + 1) x * hermiteReal (m + 1) x * gaussianPDFReal 0 1 x) := by
      funext x
      rw [hfderiv x]
      simp only [g]
      ring
    rw [h]
    exact (integrable_hermite_mul_gaussianPDF (a := n + 1) (b := m + 1)).neg
  have hfg'_int : Integrable (fun x => f x * fderiv ℝ g x 1) volume := by
    have h : (fun x => f x * fderiv ℝ g x 1) = fun x =>
        (m + 1 : ℝ) * (hermiteReal n x * hermiteReal m x * gaussianPDFReal 0 1 x) := by
      funext x
      rw [hgderiv x]
      simp only [f]
      ring
    rw [h]
    exact (integrable_hermite_mul_gaussianPDF (a := n) (b := m)).const_mul (m + 1 : ℝ)
  have hIP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := (1 : ℝ)) (f := f) (g := g)
    hf'g_int hfg'_int hfg_int hf hg
  have hleft : (∫ x : ℝ, f x * fderiv ℝ g x 1) = (m + 1 : ℝ) * hermiteInner n m := by
    unfold hermiteInner
    rw [show (fun x : ℝ => f x * fderiv ℝ g x 1) = fun x =>
        (m + 1 : ℝ) * (hermiteReal n x * hermiteReal m x * gaussianPDFReal 0 1 x) by
      funext x; rw [hgderiv x]; simp only [f]; ring]
    rw [integral_const_mul]
  have hright : (∫ x : ℝ, fderiv ℝ f x 1 * g x) = - hermiteInner (n + 1) (m + 1) := by
    unfold hermiteInner
    rw [show (fun x : ℝ => fderiv ℝ f x 1 * g x) = fun x =>
        - (hermiteReal (n + 1) x * hermiteReal (m + 1) x * gaussianPDFReal 0 1 x) by
      funext x; rw [hfderiv x]; simp only [g]; ring]
    rw [integral_neg]
  rw [hleft, hright] at hIP
  linarith

lemma hermiteInner_eq (n m : ℕ) :
    hermiteInner n m = if n = m then (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [hermiteInner_zero_zero]
    | succ m => simp [hermiteInner_zero_succ m]
  | succ n ih =>
    cases m with
    | zero =>
      rw [hermiteInner_comm (n + 1) 0]
      simp [hermiteInner_zero_succ n]
    | succ m =>
      rw [hermiteInner_succ_succ n m, ih m]
      by_cases hnm : n = m
      · subst hnm
        simp [Nat.factorial_succ, mul_comm, mul_left_comm, mul_assoc]
      · have hne : n + 1 ≠ m + 1 := by omega
        simp [hnm, hne]

lemma hermiteInner_eq_alpha (a b : ℕ) :
    (∫ x : ℝ, hermiteReal a x * hermiteReal b x * gaussianPDFReal 0 1 x) =
      if a = b then (a.factorial : ℝ) else 0 :=
  hermiteInner_eq a b

end

end HermiteCalculus

section MultivariateHermite

noncomputable section

lemma integral_stdGaussian_prod {d : ℕ} (f : Fin d → ℝ → ℝ)
    (hf : ∀ j, Integrable (fun x : ℝ => f j x * gaussianPDFReal 0 1 x) volume) :
    (∫ z : Vec d, (∏ j, f j (z j)) ∂(stdGaussian d)) =
      ∏ j, ∫ x : ℝ, f j x * gaussianPDFReal 0 1 x := by
  have hstep : (∫ z : Vec d, (∏ j, f j (z j)) ∂(stdGaussian d)) =
      ∫ z : Vec d, (∏ j, f j (z j)) * stdGaussianDensity d z := by
    unfold stdGaussian
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := volume) (f := fun z => ENNReal.ofReal (stdGaussianDensity d z))
      (ENNReal.measurable_ofReal.comp (measurable_stdGaussianDensity d))
      (by filter_upwards with z; exact ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    simp [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d z), mul_comm]
  rw [hstep]
  have hprod : (fun z : Vec d => (∏ j, f j (z j)) * stdGaussianDensity d z) =
      fun z => ∏ j, (f j (z j) * gaussianPDFReal 0 1 (z j)) := by
    funext z
    unfold stdGaussianDensity
    rw [Finset.prod_mul_distrib]
  rw [hprod]
  simpa using (integral_fintype_prod_volume_eq_prod
    (fun (j : Fin d) (x : ℝ) => f j x * gaussianPDFReal 0 1 x))

lemma multHermite_mul_density {d : ℕ} (α β : Fin d → ℕ) (z : Vec d) :
    multHermite α z * multHermite β z * stdGaussianDensity d z =
      ∏ j, (hermiteReal (α j) (z j) * hermiteReal (β j) (z j) *
        gaussianPDFReal 0 1 (z j)) := by
  unfold multHermite stdGaussianDensity
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma integrable_multHermite_mul_density {d : ℕ} (α β : Fin d → ℕ) :
    Integrable (fun z : Vec d => multHermite α z * multHermite β z * stdGaussianDensity d z) volume := by
  rw [show (fun z : Vec d => multHermite α z * multHermite β z * stdGaussianDensity d z) =
      fun z => ∏ j, (hermiteReal (α j) (z j) * hermiteReal (β j) (z j) *
        gaussianPDFReal 0 1 (z j)) by
    funext z
    exact multHermite_mul_density α β z]
  exact Integrable.fintype_prod (fun j => integrable_hermite_mul_gaussianPDF (a := α j) (b := β j))

lemma integral_multHermite_mul_stdGaussian {d : ℕ} (α β : Fin d → ℕ) :
    (∫ z : Vec d, multHermite α z * multHermite β z ∂(stdGaussian d)) =
      if α = β then (alphaFactorial α : ℝ) else 0 := by
  have hint_vol := integrable_multHermite_mul_density α β
  have hstep : (∫ z : Vec d, multHermite α z * multHermite β z ∂(stdGaussian d)) =
      ∫ z : Vec d, multHermite α z * multHermite β z * stdGaussianDensity d z := by
    unfold stdGaussian
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := volume) (f := fun z => ENNReal.ofReal (stdGaussianDensity d z))
      (ENNReal.measurable_ofReal.comp (measurable_stdGaussianDensity d))
      (by filter_upwards with z; exact ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d z), smul_eq_mul]
    ring
  rw [hstep]
  rw [show (fun z : Vec d => multHermite α z * multHermite β z * stdGaussianDensity d z) =
      fun z => ∏ j, (hermiteReal (α j) (z j) * hermiteReal (β j) (z j) *
        gaussianPDFReal 0 1 (z j)) by
    funext z
    exact multHermite_mul_density α β z]
  rw [integral_fintype_prod_volume_eq_prod (fun (j : Fin d) (x : ℝ) =>
    hermiteReal (α j) x * hermiteReal (β j) x * gaussianPDFReal 0 1 x)]
  simp_rw [hermiteInner_eq_alpha]
  by_cases hαβ : α = β
  · subst hαβ
    simp [alphaFactorial]
  · have hne : ∃ j, α j ≠ β j := by
      by_contra h
      push_neg at h
      exact hαβ (funext h)
    rcases hne with ⟨j, hj⟩
    have hprod : (∏ j : Fin d, if α j = β j then ((α j).factorial : ℝ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
    rw [hprod]
    simp [hαβ]

lemma multHermite_orthonormal {d : ℕ} (α β : Fin d → ℕ) :
    (∫ z : Vec d, multHermite α z * multHermite β z ∂(stdGaussian d)) =
      (if α = β then (alphaFactorial α : ℝ) else 0) :=
  integral_multHermite_mul_stdGaussian α β

lemma multHermite_zero {d : ℕ} :
    multHermite (0 : Fin d → ℕ) = fun _ => (1 : ℝ) := by
  funext z
  simp [multHermite, hermiteReal_zero]

lemma integrable_multHermite_mul_stdGaussianDensity {d : ℕ} (α : Fin d → ℕ) :
    Integrable (fun z : Vec d => multHermite α z * stdGaussianDensity d z) volume := by
  have h := integrable_multHermite_mul_density α (0 : Fin d → ℕ)
  simpa [multHermite_zero] using h

lemma integrable_abs_multHermite_mul_stdGaussianDensity {d : ℕ} (α : Fin d → ℕ) :
    Integrable (fun z : Vec d => |multHermite α z| * stdGaussianDensity d z) volume := by
  have h := (integrable_multHermite_mul_stdGaussianDensity α).abs
  refine h.congr (ae_of_all _ fun z => ?_)
  change |multHermite α z * stdGaussianDensity d z| =
    |multHermite α z| * stdGaussianDensity d z
  rw [abs_mul, abs_of_nonneg (stdGaussianDensity_nonneg d z)]

end

end MultivariateHermite

section GaussianKernelDeriv

noncomputable section

def increment {d : ℕ} (β : Fin d → ℕ) (j : Fin d) : Fin d → ℕ :=
  Function.update β j (β j + 1)

def stdGaussianKernel {d : ℕ} (σ : ℝ) (β : Fin d → ℕ) (x u : Vec d) : ℝ :=
  multHermite β ((σ⁻¹) • (u - x)) * stdGaussianDensity d ((σ⁻¹) • (u - x))

lemma stdGaussianKernel_eq_prod {d : ℕ} (σ : ℝ) (β : Fin d → ℕ) (x u : Vec d) :
    stdGaussianKernel σ β x u =
      ∏ j, (hermiteReal (β j) ((σ⁻¹) * (u j - x j)) *
        gaussianPDFReal 0 1 ((σ⁻¹) * (u j - x j))) := by
  unfold stdGaussianKernel multHermite stdGaussianDensity
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
  rw [← Finset.prod_mul_distrib]

lemma measurable_stdGaussianKernel {d : ℕ} (σ : ℝ) (β : Fin d → ℕ) (y : Vec d) :
    Measurable (fun u : Vec d => stdGaussianKernel σ β y u) := by
  rw [show (fun u : Vec d => stdGaussianKernel σ β y u) =
      fun u => ∏ j, (hermiteReal (β j) (σ⁻¹ * (u j - y j)) *
        gaussianPDFReal 0 1 (σ⁻¹ * (u j - y j))) by
    funext u
    exact stdGaussianKernel_eq_prod σ β y u]
  exact Finset.measurable_prod _ fun j _ =>
    (((contDiff_hermiteReal (β j)).continuous.measurable).comp (by fun_prop)).mul
      ((measurable_gaussianPDFReal 0 1).comp (by fun_prop))

lemma integrable_abs_affine_precomp {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (y : Vec d)
    {F : Vec d → ℝ} (hFm : Measurable F) (hF : Integrable F volume) :
    Integrable (fun u : Vec d => F ((σ⁻¹) • (u - y))) volume := by
  let g : Vec d → Vec d := fun z => y + σ • z
  have hg_meas : Measurable g := by fun_prop
  let h : Vec d → ℝ := fun u => F ((σ⁻¹) • (u - y))
  have hh_meas : Measurable h := hFm.comp (by fun_prop)
  have hmap : Measure.map g volume = ENNReal.ofReal ((σ⁻¹) ^ d) • volume := by
    have h := volume_map_affine y hσ.ne'
    rw [abs_of_pos hσ] at h
    simpa [g, ← ENNReal.ofReal_pow (by positivity : 0 ≤ σ⁻¹)] using h
  have hlin_eq : (∫⁻ u : Vec d, ‖h u‖ₑ ∂(Measure.map g volume)) =
      ∫⁻ z : Vec d, ‖F z‖ₑ ∂volume := by
    change (∫⁻ u : Vec d, (enorm ∘ h) u ∂(Measure.map g volume)) =
      ∫⁻ z : Vec d, ‖F z‖ₑ ∂volume
    rw [lintegral_map (measurable_enorm.comp hh_meas) hg_meas]
    apply lintegral_congr
    intro z
    have hz : (σ⁻¹) • (g z - y) = z := by
      simp [g, smul_smul, inv_mul_cancel₀ hσ.ne']
    simp [h, hz]
  have hfin : ∫⁻ u : Vec d, ‖h u‖ₑ ∂volume < ∞ := by
    rw [hmap, lintegral_smul_measure] at hlin_eq
    simp only [smul_eq_mul] at hlin_eq
    have hFfin : ∫⁻ z : Vec d, ‖F z‖ₑ ∂volume < ∞ := by
      simpa [hasFiniteIntegral_iff_enorm] using hF.2
    have hc0 : ENNReal.ofReal ((σ⁻¹) ^ d) ≠ 0 := by positivity
    by_cases htop : (∫⁻ u : Vec d, ‖h u‖ₑ ∂volume) = ⊤
    · rw [htop, ENNReal.mul_top hc0] at hlin_eq
      exact (hFfin.ne hlin_eq.symm).elim
    · exact lt_top_iff_ne_top.mpr htop
  refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
  simpa [hasFiniteIntegral_iff_enorm] using hfin

lemma integrable_abs_stdGaussianKernel {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (β : Fin d → ℕ) (y : Vec d) :
    Integrable (fun u : Vec d => |stdGaussianKernel σ β y u|) volume := by
  let F : Vec d → ℝ := fun z => |multHermite β z| * stdGaussianDensity d z
  have hF : Integrable F volume := integrable_abs_multHermite_mul_stdGaussianDensity β
  have hFm : Measurable F := by
    unfold F
    exact ((measurable_multHermite β).norm).mul (measurable_stdGaussianDensity d)
  have hcomp := integrable_abs_affine_precomp (d := d) hσ y hFm hF
  refine hcomp.congr (ae_of_all _ fun u => ?_)
  simp [F, stdGaussianKernel, abs_mul, abs_of_nonneg (stdGaussianDensity_nonneg d _)]

lemma abs_hermiteReal_mul_gaussianPDF_le_exp (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ,
      |hermiteReal b z * gaussianPDFReal 0 1 z| ≤ C * Real.exp (-(z ^ 2) / 4) := by
  let Cpdf : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let C : ℝ := hermiteBound b * Cpdf * (2 : ℝ) ^ b * Real.exp (((b : ℝ) ^ 2) / 4)
  refine ⟨C, ?_, fun z => ?_⟩
  · have hb := hermiteBound_nonneg b
    have hcpdf : 0 ≤ Cpdf := by positivity
    positivity
  · let bR : ℝ := b
    have hH := abs_hermiteReal_le b z
    have hφ0 : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg 0 1 z
    have hslope : 1 + |z| ≤ 2 * Real.exp (|z| / 2) := by
      have h := Real.add_one_le_exp (|z| / 2)
      linarith
    have hpow : (1 + |z|) ^ b ≤ (2 : ℝ) ^ b * Real.exp (bR * |z| / 2) := by
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |z|) hslope b
      rw [mul_pow, ← Real.exp_nat_mul] at hp
      have harg : (b : ℝ) * (|z| / 2) = bR * |z| / 2 := by simp [bR]; ring
      simpa [harg] using hp
    have hpoly_exp : (1 + |z|) ^ b * Real.exp (-(z ^ 2 / 2)) ≤
        (2 : ℝ) ^ b * Real.exp (((b : ℝ) ^ 2) / 4) * Real.exp (-(z ^ 2) / 4) := by
      calc
        (1 + |z|) ^ b * Real.exp (-(z ^ 2 / 2))
            ≤ ((2 : ℝ) ^ b * Real.exp (bR * |z| / 2)) * Real.exp (-(z ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = (2 : ℝ) ^ b * (Real.exp (bR * |z| / 2) * Real.exp (-(z ^ 2 / 2))) := by ring
        _ = (2 : ℝ) ^ b * Real.exp (bR * |z| / 2 + (-(z ^ 2 / 2))) := by rw [Real.exp_add]
        _ = (2 : ℝ) ^ b * Real.exp (bR * |z| / 2 - z ^ 2 / 2) := by ring_nf
        _ ≤ (2 : ℝ) ^ b * Real.exp (bR ^ 2 / 4 - z ^ 2 / 4) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              have hsq : 0 ≤ (|z| - bR) ^ 2 := sq_nonneg _
              nlinarith [hsq, sq_abs z]
        _ = (2 : ℝ) ^ b * Real.exp (((b : ℝ) ^ 2) / 4) * Real.exp (-(z ^ 2) / 4) := by
              rw [show bR ^ 2 / 4 - z ^ 2 / 4 = ((b : ℝ) ^ 2) / 4 + (-(z ^ 2) / 4) by
                simp [bR]; ring]
              rw [Real.exp_add]
              ring
    rw [abs_mul, abs_of_nonneg hφ0, gaussianPDFReal_zero_one_eq]
    calc
      |hermiteReal b z| * (Cpdf * Real.exp (-(z ^ 2 / 2)))
          ≤ (hermiteBound b * (1 + |z|) ^ b) * (Cpdf * Real.exp (-(z ^ 2 / 2))) := by
            exact mul_le_mul_of_nonneg_right hH (by positivity)
      _ = (hermiteBound b * Cpdf) * ((1 + |z|) ^ b * Real.exp (-(z ^ 2 / 2))) := by ring
      _ ≤ (hermiteBound b * Cpdf) *
            ((2 : ℝ) ^ b * Real.exp (((b : ℝ) ^ 2) / 4) * Real.exp (-(z ^ 2) / 4)) := by
            exact mul_le_mul_of_nonneg_left hpoly_exp
              (mul_nonneg (hermiteBound_nonneg b) (by positivity))
      _ = C * Real.exp (-(z ^ 2) / 4) := by simp [C]; ring

noncomputable def hermitePDFBound (b : ℕ) : ℝ :=
  Classical.choose (abs_hermiteReal_mul_gaussianPDF_le_exp b)

lemma hermitePDFBound_nonneg (b : ℕ) : 0 ≤ hermitePDFBound b :=
  (Classical.choose_spec (abs_hermiteReal_mul_gaussianPDF_le_exp b)).1

lemma abs_hermiteReal_mul_gaussianPDF_le_bound (b : ℕ) (z : ℝ) :
    |hermiteReal b z * gaussianPDFReal 0 1 z| ≤
      hermitePDFBound b * Real.exp (-(z ^ 2) / 4) :=
  (Classical.choose_spec (abs_hermiteReal_mul_gaussianPDF_le_exp b)).2 z

lemma abs_stdGaussianKernel_bound_coord {d : ℕ} {σ R : ℝ} (hσ : 0 < σ)
    (β : Fin d → ℕ) (y u : Vec d) (hy : ∀ k, |y k| ≤ R) (k : Fin d) :
    |hermiteReal (β k) (σ⁻¹ * (u k - y k)) *
        gaussianPDFReal 0 1 (σ⁻¹ * (u k - y k))| ≤
      hermitePDFBound (β k) * Real.exp (R ^ 2 / (4 * σ ^ 2)) *
        Real.exp (-(u k ^ 2) / (8 * σ ^ 2)) := by
  let z : ℝ := σ⁻¹ * (u k - y k)
  have hbase := abs_hermiteReal_mul_gaussianPDF_le_bound (β k) z
  have hzexp : Real.exp (-(z ^ 2) / 4) ≤
      Real.exp (R ^ 2 / (4 * σ ^ 2)) * Real.exp (-(u k ^ 2) / (8 * σ ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsquare : (u k ^ 2) / 2 - (y k) ^ 2 ≤ (u k - y k) ^ 2 := by
      nlinarith [sq_nonneg (u k - 2 * y k)]
    have hy2 : (y k) ^ 2 ≤ R ^ 2 := by
      have := hy k
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ.ne'
    have hden : 0 < 4 * σ ^ 2 := by positivity
    have hden2 : 0 < 8 * σ ^ 2 := by positivity
    have hdiv : -((u k - y k) ^ 2 / (4 * σ ^ 2)) ≤
        R ^ 2 / (4 * σ ^ 2) - u k ^ 2 / (8 * σ ^ 2) := by
      have h1 : (u k ^ 2 / 2 - (y k) ^ 2) / (4 * σ ^ 2) ≤
          (u k - y k) ^ 2 / (4 * σ ^ 2) := by
        exact div_le_div_of_nonneg_right hsquare hden.le
      have h2 : (u k ^ 2 / 2 - (y k) ^ 2) / (4 * σ ^ 2) =
          u k ^ 2 / (8 * σ ^ 2) - (y k) ^ 2 / (4 * σ ^ 2) := by
        field_simp
        ring
      have h3 : (y k) ^ 2 / (4 * σ ^ 2) ≤ R ^ 2 / (4 * σ ^ 2) := by
        exact div_le_div_of_nonneg_right hy2 hden.le
      calc
        -((u k - y k) ^ 2 / (4 * σ ^ 2))
            ≤ -((u k ^ 2 / 2 - (y k) ^ 2) / (4 * σ ^ 2)) := neg_le_neg h1
        _ = (y k) ^ 2 / (4 * σ ^ 2) - u k ^ 2 / (8 * σ ^ 2) := by
            rw [h2]; ring
        _ ≤ R ^ 2 / (4 * σ ^ 2) - u k ^ 2 / (8 * σ ^ 2) := by linarith
    have hzsq : z ^ 2 = (u k - y k) ^ 2 / (σ ^ 2) := by
      simp [z, div_eq_mul_inv]
      ring
    calc
      -(z ^ 2) / 4 = -((u k - y k) ^ 2 / (σ ^ 2)) / 4 := by rw [hzsq]
      _ = -((u k - y k) ^ 2 / (4 * σ ^ 2)) := by ring
      _ ≤ R ^ 2 / (4 * σ ^ 2) - u k ^ 2 / (8 * σ ^ 2) := hdiv
      _ = R ^ 2 / (4 * σ ^ 2) + -(u k ^ 2) / (8 * σ ^ 2) := by ring
  calc
    |hermiteReal (β k) z * gaussianPDFReal 0 1 z|
        ≤ hermitePDFBound (β k) * Real.exp (-(z ^ 2) / 4) := hbase
    _ ≤ hermitePDFBound (β k) *
          (Real.exp (R ^ 2 / (4 * σ ^ 2)) * Real.exp (-(u k ^ 2) / (8 * σ ^ 2))) := by
          exact mul_le_mul_of_nonneg_left hzexp (hermitePDFBound_nonneg (β k))
    _ = hermitePDFBound (β k) * Real.exp (R ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(u k ^ 2) / (8 * σ ^ 2)) := by ring

def stdGaussianKernelBound {d : ℕ} (σ R : ℝ) (β : Fin d → ℕ) (u : Vec d) : ℝ :=
  ∏ k, (hermitePDFBound (β k) * Real.exp (R ^ 2 / (4 * σ ^ 2)) *
    Real.exp (-(u k ^ 2) / (8 * σ ^ 2)))

lemma stdGaussianKernelBound_nonneg {d : ℕ} (σ R : ℝ) (β : Fin d → ℕ) (u : Vec d) :
    0 ≤ stdGaussianKernelBound σ R β u := by
  unfold stdGaussianKernelBound
  exact Finset.prod_nonneg fun k _ => by
    have := hermitePDFBound_nonneg (β k)
    positivity

lemma abs_stdGaussianKernel_le_bound {d : ℕ} {σ R : ℝ} (hσ : 0 < σ)
    (β : Fin d → ℕ) (y u : Vec d) (hy : ∀ k, |y k| ≤ R) :
    |stdGaussianKernel σ β y u| ≤ stdGaussianKernelBound σ R β u := by
  rw [show stdGaussianKernel σ β y u =
      ∏ k, (hermiteReal (β k) (σ⁻¹ * (u k - y k)) *
        gaussianPDFReal 0 1 (σ⁻¹ * (u k - y k))) by
    exact stdGaussianKernel_eq_prod σ β y u]
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun k _ => abs_nonneg _)
    (fun k _ => abs_stdGaussianKernel_bound_coord hσ β y u hy k)

lemma integrable_stdGaussianKernelBound {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (R : ℝ) (β : Fin d → ℕ) :
    Integrable (stdGaussianKernelBound σ R β) volume := by
  unfold stdGaussianKernelBound
  change Integrable (fun u : Vec d => ∏ k,
    (hermitePDFBound (β k) * Real.exp (R ^ 2 / (4 * σ ^ 2)) *
      Real.exp (-(u k ^ 2) / (8 * σ ^ 2)))) volume
  refine Integrable.fintype_prod
    (μ := fun _ : Fin d => (volume : Measure ℝ))
    (f := fun (k : Fin d) (x : ℝ) => hermitePDFBound (β k) * Real.exp (R ^ 2 / (4 * σ ^ 2)) *
      Real.exp (-(x ^ 2) / (8 * σ ^ 2))) (fun k => ?_)
  let c : ℝ := hermitePDFBound (β k) * Real.exp (R ^ 2 / (4 * σ ^ 2))
  let a : ℝ := 1 / (8 * σ ^ 2)
  have hbase := integrable_exp_neg_mul_sq (b := a) (by positivity : 0 < a)
  have hbase' : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / (8 * σ ^ 2))) volume := by
    convert hbase using 1
    ext x
    simp [a]
    ring_nf
  refine (hbase'.const_mul c).congr (ae_of_all _ fun x => ?_)
  simp [c]

lemma hasDerivAt_stdGaussianKernel_coord {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (β : Fin d → ℕ) (j : Fin d) (x u : Vec d) :
    HasDerivAt (fun t : ℝ => stdGaussianKernel σ β (x + t • basisVec j) u)
      ((σ⁻¹) * stdGaussianKernel σ (increment β j) x u) 0 := by
  let z : ℝ → Vec d := fun t =>
    (σ⁻¹) • (u - (x + t • basisVec j))
  let f : (Fin d → ℕ) → Fin d → ℝ → ℝ := fun γ k y =>
    hermiteReal (γ k) y * gaussianPDFReal 0 1 y
  have hz_j : HasDerivAt (fun t : ℝ => z t j) (-(σ⁻¹)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (u j - (x j + t))) (-1) 0 := by
      have h : HasDerivAt (fun t : ℝ => u j - (x j + t)) (-1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x j)).const_sub (u j)
      simpa using h
    have := hlin.const_mul (σ⁻¹)
    simpa [z, basisVec, mul_neg, neg_mul] using this
  have hfj_base : HasDerivAt (f β j) (deriv (f β j) (z 0 j)) (z 0 j) :=
    (differentiable_hermite_mul_gaussianPDF (β j)).differentiableAt.hasDerivAt
  have hfj : HasDerivAt (fun t : ℝ => f β j (z t j))
      ((σ⁻¹) * f (increment β j) j (z 0 j)) 0 := by
    have hcomp := hfj_base.comp (x := 0) hz_j
    have hder := deriv_hermiteReal_mul_gaussianPDF (β j) (z 0 j)
    have hval : deriv (f β j) (z 0 j) = - hermiteReal (β j + 1) (z 0 j) *
        gaussianPDFReal 0 1 (z 0 j) := by
      simpa [f] using hder
    have hincrement : increment β j j = β j + 1 := by
      simp [increment]
    rw [hval] at hcomp
    simpa [hincrement, f, mul_neg, neg_mul, mul_assoc, mul_comm, mul_left_comm] using hcomp
  have hconst : HasDerivAt (fun t : ℝ => ∏ k ∈ (Finset.univ.erase j), f β k (z t k)) (0 : ℝ) 0 := by
    have hprod : (fun t : ℝ => ∏ k ∈ (Finset.univ.erase j), f β k (z t k)) =
        fun _ => ∏ k ∈ (Finset.univ.erase j), f β k (z 0 k) := by
      funext t
      apply Finset.prod_congr rfl
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [z, basisVec, hkj]
    rw [hprod]
    exact hasDerivAt_const (0 : ℝ) _
  have hsplit : (fun t : ℝ => stdGaussianKernel σ β (x + t • basisVec j) u) =
      fun t => f β j (z t j) * ∏ k ∈ (Finset.univ.erase j), f β k (z t k) := by
    funext t
    rw [stdGaussianKernel_eq_prod]
    change (∏ k, f β k (z t k)) = _
    exact (Finset.mul_prod_erase Finset.univ (fun k => f β k (z t k)) (Finset.mem_univ j)).symm
  have hmain := hfj.mul hconst
  rw [hsplit]
  convert hmain using 1
  simp only [mul_zero, add_zero]
  rw [stdGaussianKernel_eq_prod]
  have hprod_f : (∏ k, (hermiteReal (increment β j k) (σ⁻¹ * (u k - x k)) *
      gaussianPDFReal 0 1 (σ⁻¹ * (u k - x k)))) =
      ∏ k, f (increment β j) k (z 0 k) := by
    apply Finset.prod_congr rfl
    intro k _
    simp [f, z]
  rw [hprod_f]
  have hincprod : f (increment β j) j (z 0 j) *
      (∏ k ∈ (Finset.univ.erase j), f β k (z 0 k)) =
      ∏ k, f (increment β j) k (z 0 k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => f (increment β j) k (z 0 k))
      (Finset.mem_univ j)]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [f, increment, hkj]
  change (σ⁻¹) * (∏ k, f (increment β j) k (z 0 k)) =
      ((σ⁻¹) * f (increment β j) j (z 0 j)) *
        (∏ k ∈ (Finset.univ.erase j), f β k (z 0 k))
  rw [← hincprod]
  ring

end

end GaussianKernelDeriv

section GaussianDerivatives

noncomputable section

open Filter
open scoped Topology

/-- Coordinate derivative along the `j`-th basis direction. -/
def coordDeriv {d : ℕ} (j : Fin d) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  deriv (fun t : ℝ => f (x + t • basisVec j)) 0

/-- Ordered coordinate derivatives along a list of directions. -/
def seqDeriv {d : ℕ} : List (Fin d) → (Vec d → ℝ) → Vec d → ℝ
  | [], f => f
  | j :: js, f => seqDeriv js (coordDeriv j f)

/-- Add the coordinate counts of a list to a multi-index. -/
def incrementBy {d : ℕ} : (Fin d → ℕ) → List (Fin d) → (Fin d → ℕ)
  | β, [] => β
  | β, j :: js => incrementBy (increment β j) js

/-- Coordinate counts of a list, starting from zero. -/
def seqCount {d : ℕ} (l : List (Fin d)) : Fin d → ℕ :=
  incrementBy 0 l

lemma incrementBy_append {d : ℕ} (β : Fin d → ℕ) (l₁ l₂ : List (Fin d)) :
    incrementBy β (l₁ ++ l₂) = incrementBy (incrementBy β l₁) l₂ := by
  induction l₁ generalizing β with
  | nil => rfl
  | cons j js ih =>
    simp [incrementBy, ih]

lemma incrementBy_comm {d : ℕ} (β : Fin d → ℕ) (j k : Fin d) :
    incrementBy (increment β j) [k] = incrementBy (increment β k) [j] := by
  ext q
  by_cases hqj : q = j
  · subst q
    by_cases hjk : j = k
    · subst k
      simp [incrementBy, increment, Function.update]
    · simp [incrementBy, increment, Function.update, hjk]
  · by_cases hqk : q = k
    · subst q
      simp [incrementBy, increment, Function.update, hqj]
    · simp [incrementBy, increment, Function.update, hqj, hqk]

lemma seqDeriv_const_mul {d : ℕ} (l : List (Fin d)) (c : ℝ) (f : Vec d → ℝ) :
    seqDeriv l (fun x => c * f x) = fun x => c * seqDeriv l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons j js ih =>
    funext x
    simp only [seqDeriv]
    have hcoord : coordDeriv j (fun x => c * f x) = fun x => c * coordDeriv j f x := by
      funext y
      unfold coordDeriv
      simpa [mul_comm] using (deriv_const_mul_field (u := c) (v := fun t : ℝ => f (y + t • basisVec j)) (x := 0))
    rw [hcoord]
    exact congrFun (ih (coordDeriv j f)) x

def kernelConv {d : ℕ} (σ : ℝ) (β : Fin d → ℕ) (g : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ u : Vec d, g u * stdGaussianKernel σ β x u

def gaussianHermiteE {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (β : Fin d → ℕ) (x : Vec d) : ℝ :=
  ∫ z : Vec d, g (x + σ • z) * multHermite β z ∂(stdGaussian d)

lemma integrable_g_mul_stdGaussianKernel {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (β : Fin d → ℕ) {g : Vec d → ℝ} (hg_meas : Measurable g)
    (hg_bound : ∀ u, |g u| ≤ 1) (y : Vec d) :
    Integrable (fun u : Vec d => g u * stdGaussianKernel σ β y u) volume := by
  refine (integrable_abs_stdGaussianKernel hσ β y).mono' ?_ (ae_of_all _ fun u => ?_)
  · exact (hg_meas.mul (measurable_stdGaussianKernel σ β y)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg_bound u)

lemma kernelConv_eq_gaussianHermiteE {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (β : Fin d → ℕ) (x : Vec d) :
    kernelConv σ β g x = σ ^ d * gaussianHermiteE σ g β x := by
  let c : ℝ≥0∞ := ENNReal.ofReal (|σ|⁻¹) ^ d
  have hc_real : c.toReal = (σ⁻¹) ^ d := by
    simp only [c, ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by positivity)]
    rw [abs_of_pos hσ]
  have hdensity_lt : ∀ᵐ z : Vec d ∂volume, ENNReal.ofReal (stdGaussianDensity d z) < ∞ := by
    filter_upwards with z
    exact ENNReal.ofReal_lt_top
  let T : Vec d → Vec d := fun z => x + σ • z
  let k : Vec d → ℝ := fun u => g u * stdGaussianKernel σ β x u
  have hk_meas : Measurable k := hg_meas.mul (measurable_stdGaussianKernel σ β x)
  have hT : Measurable T := by fun_prop
  have hstep1 : gaussianHermiteE σ g β x = ∫ z, k (T z) := by
    unfold gaussianHermiteE stdGaussian
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := volume) (f := fun z => ENNReal.ofReal (stdGaussianDensity d z))
      (ENNReal.measurable_ofReal.comp (measurable_stdGaussianDensity d)) hdensity_lt]
    apply integral_congr_ae
    filter_upwards with z
    have harg : (σ⁻¹) • (σ • z) = z := by
      simp [smul_smul, inv_mul_cancel₀ hσ.ne']
    simp [k, stdGaussianKernel, T, ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d z), harg]
    ring
  have hmap := volume_map_affine x hσ.ne'
  have hstep2 : ∫ z, k (T z) = ∫ u, k u ∂Measure.map T volume := by
    symm
    exact integral_map hT.aemeasurable (hk_meas.aestronglyMeasurable (μ := Measure.map T volume))
  have hcalc : gaussianHermiteE σ g β x = (σ⁻¹) ^ d * kernelConv σ β g x := by
    calc
      gaussianHermiteE σ g β x = ∫ z, k (T z) := hstep1
      _ = ∫ u, k u ∂Measure.map T volume := hstep2
      _ = ∫ u, k u ∂(c • volume) := by rw [hmap]
      _ = c.toReal • ∫ u, k u := integral_smul_measure k c
      _ = (σ⁻¹) ^ d * kernelConv σ β g x := by rw [hc_real, smul_eq_mul]; rfl
  have hσpow : σ ^ d ≠ 0 := pow_ne_zero d hσ.ne'
  rw [hcalc]
  rw [← mul_assoc]
  have hpowinv : σ ^ d * (σ⁻¹) ^ d = 1 := by
    rw [← mul_pow]
    simp [hσ.ne']
  rw [hpowinv, one_mul]

lemma hasDerivAt_kernelConv_coord {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (β : Fin d → ℕ) (j : Fin d) (x : Vec d) :
    HasDerivAt (fun t : ℝ => kernelConv σ β g (x + t • basisVec j))
      ((σ⁻¹) * kernelConv σ (increment β j) g x) 0 := by
  let R : ℝ := (∑ q : Fin d, |x q|) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  let Ft : ℝ → Vec d → ℝ := fun t u => g u * stdGaussianKernel σ β (x + t • basisVec j) u
  let Ft' : ℝ → Vec d → ℝ := fun t u =>
    g u * ((σ⁻¹) * stdGaussianKernel σ (increment β j) (x + t • basisVec j) u)
  let bound : Vec d → ℝ := fun u =>
    |σ⁻¹| * stdGaussianKernelBound σ R (increment β j) u
  have hmeas_kernel : ∀ (γ : Fin d → ℕ) (y : Vec d),
      AEStronglyMeasurable (fun u : Vec d => g u * stdGaussianKernel σ γ y u) volume :=
    fun γ y => (hg_meas.mul (measurable_stdGaussianKernel σ γ y)).aestronglyMeasurable
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (Ft t) volume :=
    Eventually.of_forall fun t => hmeas_kernel β (x + t • basisVec j)
  have hF_int : Integrable (Ft 0) volume := by
    simpa [Ft] using integrable_g_mul_stdGaussianKernel hσ β hg_meas hg_bound x
  have hF'_meas : AEStronglyMeasurable (Ft' 0) volume := by
    have h := hmeas_kernel (increment β j) x
    simpa [Ft', mul_assoc, mul_comm, mul_left_comm] using h.const_mul (σ⁻¹)
  have hbound_int : Integrable bound volume :=
    (integrable_stdGaussianKernelBound hσ R (increment β j)).const_mul |σ⁻¹|
  have h_bound : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖Ft' t u‖ ≤ bound u := by
    filter_upwards with u
    intro t ht
    have ht_abs : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hy : ∀ q : Fin d, |(x + t • basisVec j) q| ≤ R := by
      intro q
      have hsum : |x q| ≤ ∑ p : Fin d, |x p| := by
        simpa using Finset.single_le_sum (fun p _ => abs_nonneg (x p)) (Finset.mem_univ q)
      have hbq : ∀ q, |(basisVec j) q| ≤ 1 := by
        intro q
        by_cases hqj : q = j
        · subst hqj
          simp [basisVec]
        · simp [basisVec, Pi.single_eq_of_ne hqj]
      have htri := abs_add_le ((x q)) ((t • basisVec j) q)
      calc
        |(x + t • basisVec j) q| = |x q + (t • basisVec j) q| := rfl
        _ ≤ |x q| + |(t • basisVec j) q| := htri
        _ = |x q| + |t| * |(basisVec j) q| := by simp [abs_mul]
        _ ≤ |x q| + 1 * 1 := by
          have hmul : |t| * |(basisVec j) q| ≤ 1 * 1 := by
            calc
              |t| * |(basisVec j) q| ≤ 1 * |(basisVec j) q| :=
                mul_le_mul_of_nonneg_right ht_abs.le (abs_nonneg _)
              _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hbq q) zero_le_one
          linarith
        _ = |x q| + 1 := by ring
        _ ≤ (∑ p : Fin d, |x p|) + 1 := by linarith
        _ = R := rfl
    have hker := abs_stdGaussianKernel_le_bound hσ (increment β j)
      (x + t • basisVec j) u hy
    have hgabs : |g u| ≤ 1 := hg_bound u
    calc
      ‖Ft' t u‖ = |g u| * (|σ⁻¹| * |stdGaussianKernel σ (increment β j) (x + t • basisVec j) u|) := by
        simp [Ft', Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * (|σ⁻¹| * stdGaussianKernelBound σ R (increment β j) u) := by
        gcongr
      _ = bound u := by simp [bound]
  have h_diff : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => Ft y u) (Ft' t u) t := by
    filter_upwards with u
    intro t ht
    have hkernel_t : HasDerivAt
        (fun y : ℝ => stdGaussianKernel σ β (x + y • basisVec j) u)
        ((σ⁻¹) * stdGaussianKernel σ (increment β j) (x + t • basisVec j) u) t := by
      let xt : Vec d := x + t • basisVec j
      have hbase := hasDerivAt_stdGaussianKernel_coord hσ.ne' β j xt u
      have hsub : HasDerivAt (fun y : ℝ => y - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have hcomp := HasDerivAt.comp_of_eq t hbase hsub (by ring : (0 : ℝ) = t - t)
      have hcomp' : HasDerivAt
          (fun y : ℝ => stdGaussianKernel σ β (xt + (y - t) • basisVec j) u)
          ((σ⁻¹) * stdGaussianKernel σ (increment β j) xt u) t := by
        simpa [Function.comp_def, mul_one] using hcomp
      have hfun : (fun y : ℝ => stdGaussianKernel σ β (xt + (y - t) • basisVec j) u) =
          fun y : ℝ => stdGaussianKernel σ β (x + y • basisVec j) u := by
        funext y
        have hv : xt + (y - t) • basisVec j = x + y • basisVec j := by
          simp only [xt, sub_smul]
          abel
        rw [hv]
      rw [hfun] at hcomp'
      simpa [xt] using hcomp'
    have hconst := hkernel_t.const_mul (g u)
    simpa [Ft, Ft', mul_assoc, mul_comm, mul_left_comm] using hconst
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Ft) (F' := Ft') (bound := bound)
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hint : ∫ u : Vec d, Ft' 0 u = (σ⁻¹) * kernelConv σ (increment β j) g x := by
    unfold kernelConv
    simp only [Ft', zero_smul, add_zero]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    ring
  have hmain' := hmain.2
  rw [hint] at hmain'
  simpa [kernelConv] using hmain'

lemma coordDeriv_kernelConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (β : Fin d → ℕ) (j : Fin d) (x : Vec d) :
    coordDeriv j (kernelConv σ β g) x =
      (σ⁻¹) * kernelConv σ (increment β j) g x :=
  (hasDerivAt_kernelConv_coord hσ hg_meas hg_bound β j x).deriv

lemma seqDeriv_kernelConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) (β : Fin d → ℕ) (x : Vec d) :
    seqDeriv l (kernelConv σ β g) x =
      (σ⁻¹) ^ l.length * kernelConv σ (incrementBy β l) g x := by
  induction l generalizing β x with
  | nil => simp [seqDeriv, incrementBy]
  | cons j js ih =>
    have hstep : coordDeriv j (kernelConv σ β g) =
        fun y => (σ⁻¹) * kernelConv σ (increment β j) g y := by
      funext y
      exact coordDeriv_kernelConv hσ hg_meas hg_bound β j y
    calc
      seqDeriv (j :: js) (kernelConv σ β g) x
          = seqDeriv js (coordDeriv j (kernelConv σ β g)) x := rfl
      _ = seqDeriv js (fun y => (σ⁻¹) * kernelConv σ (increment β j) g y) x := by rw [hstep]
      _ = (σ⁻¹) * seqDeriv js (kernelConv σ (increment β j) g) x := by rw [seqDeriv_const_mul]
      _ = (σ⁻¹) * ((σ⁻¹) ^ js.length * kernelConv σ (incrementBy (increment β j) js) g x) := by
        rw [ih]
      _ = (σ⁻¹) ^ (js.length + 1) * kernelConv σ (incrementBy (increment β j) js) g x := by
        rw [pow_succ']
        ring
      _ = (σ⁻¹) ^ (j :: js).length * kernelConv σ (incrementBy β (j :: js)) g x := rfl

lemma gaussianConv_eq_sigma_pow_mul_kernelConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (x : Vec d) :
    gaussianConv σ g x = (σ⁻¹) ^ d * kernelConv σ 0 g x := by
  have hconv := gaussianConv_density hσ hg_meas x
  have hker : kernelConv σ 0 g x =
      ∫ u : Vec d, g u * stdGaussianDensity d ((σ⁻¹) • (u - x)) := by
    unfold kernelConv
    apply integral_congr_ae
    filter_upwards with u
    have hzero : multHermite (0 : Fin d → ℕ) ((σ⁻¹) • (u - x)) = 1 := by
      simp [multHermite_zero]
    simp [stdGaussianKernel, hzero]
  rw [hconv, hker]

lemma seqDeriv_gaussianConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) (x : Vec d) :
    seqDeriv l (gaussianConv σ g) x =
      (σ⁻¹) ^ l.length * gaussianHermiteE σ g (seqCount l) x := by
  have hfun : gaussianConv σ g = fun y => (σ⁻¹) ^ d * kernelConv σ 0 g y := by
    funext y
    exact gaussianConv_eq_sigma_pow_mul_kernelConv hσ hg_meas y
  rw [hfun, seqDeriv_const_mul]
  dsimp only
  rw [seqDeriv_kernelConv hσ hg_meas hg_bound l 0 x]
  rw [kernelConv_eq_gaussianHermiteE hσ hg_meas hg_bound (incrementBy 0 l) x]
  have hcount : incrementBy 0 l = seqCount l := rfl
  rw [hcount]
  have hσpow : σ ^ d * (σ⁻¹) ^ d = 1 := by
    rw [← mul_pow]
    simp [hσ.ne']
  calc
    (σ⁻¹) ^ d * ((σ⁻¹) ^ l.length * (σ ^ d * gaussianHermiteE σ g (seqCount l) x))
        = ((σ ^ d * (σ⁻¹) ^ d) * (σ⁻¹) ^ l.length) *
            gaussianHermiteE σ g (seqCount l) x := by ring
    _ = (σ⁻¹) ^ l.length * gaussianHermiteE σ g (seqCount l) x := by rw [hσpow, one_mul]

lemma integral_mul_sq_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ} (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hh2 : Integrable (fun x => h x ^ 2) μ)
    (hfh : Integrable (fun x => f x * h x) μ) :
    |∫ x, f x * h x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, f x ^ 2 ∂μ
  let C : ℝ := ∫ x, h x ^ 2 ∂μ
  let B : ℝ := ∫ x, f x * h x ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun x => sq_nonneg _
  have hB_sq : B ^ 2 ≤ A * C := by
    by_cases hC : C = 0
    · have hh20 : (fun x => h x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hh2).mp hC
      have hfh0 : (fun x => f x * h x) =ᵐ[μ] 0 := by
        filter_upwards [hh20] with x hx
        have hx' : h x ^ 2 = 0 := hx
        have hh0 : h x = 0 := sq_eq_zero_iff.mp hx'
        simp [hh0]
      have hB0 : B = 0 := by
        unfold B
        exact integral_eq_zero_of_ae hfh0
      rw [hB0, hC]
      simp
    · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC)
      let t : ℝ := B / C
      have hint_sq : Integrable (fun x => (f x - t * h x) ^ 2) μ := by
        have hlin : (fun x => (f x - t * h x) ^ 2) =
            fun x => f x ^ 2 + (-(2 * t)) * (f x * h x) + t ^ 2 * (h x ^ 2) := by
          funext x
          ring
        rw [hlin]
        exact (hf2.add (hfh.const_mul (-(2 * t)))).add (hh2.const_mul (t ^ 2))
      have hnonneg : 0 ≤ ∫ x, (f x - t * h x) ^ 2 ∂μ :=
        integral_nonneg fun x => sq_nonneg _
      have hexpand : ∫ x, (f x - t * h x) ^ 2 ∂μ = A - 2 * t * B + t ^ 2 * C := by
        have hlin : (fun x => (f x - t * h x) ^ 2) =
            fun x => f x ^ 2 + (-(2 * t)) * (f x * h x) + t ^ 2 * (h x ^ 2) := by
          funext x
          ring
        rw [hlin]
        have hinner : Integrable (fun x => f x ^ 2 + (-(2 * t)) * (f x * h x)) μ :=
          hf2.add (hfh.const_mul (-(2 * t)))
        have houter : Integrable (fun x => t ^ 2 * (h x ^ 2)) μ :=
          hh2.const_mul (t ^ 2)
        have hsplit_outer : ∫ x, f x ^ 2 + (-(2 * t)) * (f x * h x) + t ^ 2 * (h x ^ 2) ∂μ =
            ∫ x, (f x ^ 2 + (-(2 * t)) * (f x * h x)) ∂μ +
              ∫ x, t ^ 2 * (h x ^ 2) ∂μ := by
          simpa only [Pi.add_apply] using integral_add hinner houter
        have hsplit_inner : ∫ x, (f x ^ 2 + (-(2 * t)) * (f x * h x)) ∂μ =
            ∫ x, f x ^ 2 ∂μ + ∫ x, (-(2 * t)) * (f x * h x) ∂μ := by
          simpa only [Pi.add_apply] using integral_add hf2 (hfh.const_mul (-(2 * t)))
        rw [hsplit_outer, hsplit_inner, integral_const_mul, integral_const_mul]
        unfold A B C
        ring
      have hineq : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
        rwa [← hexpand]
      have hsub : 0 ≤ A - B ^ 2 / C := by
        have ht : t = B / C := rfl
        have hval : A - 2 * t * B + t ^ 2 * C = A - B ^ 2 / C := by
          rw [ht]
          field_simp [hC]
          ring
        rwa [hval] at hineq
      have hdiv : B ^ 2 / C ≤ A := by linarith
      have hmul := (div_le_iff₀ hCpos).mp hdiv
      simpa [mul_comm] using hmul
  have hprod_nonneg : 0 ≤ A * C := mul_nonneg hA0 hC0
  have habs : |B| ≤ Real.sqrt (A * C) := Real.abs_le_sqrt hB_sq
  have hsqrt : Real.sqrt (A * C) = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA0 C
  rw [hsqrt] at habs
  simpa [A, C, B] using habs

lemma integrable_multHermite_sq_stdGaussian {d : ℕ} (α : Fin d → ℕ) :
    Integrable (fun z : Vec d => multHermite α z ^ 2) (stdGaussian d) := by
  unfold stdGaussian
  rw [integrable_withDensity_iff (f := fun z => ENNReal.ofReal (stdGaussianDensity d z))
    (ENNReal.measurable_ofReal.comp (measurable_stdGaussianDensity d))
    (by filter_upwards with z; exact ENNReal.ofReal_lt_top)]
  have hvol := integrable_multHermite_mul_density α α
  refine hvol.congr (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d z)]
  ring

lemma integrable_multHermite_stdGaussian {d : ℕ} (α : Fin d → ℕ) :
    Integrable (fun z : Vec d => multHermite α z) (stdGaussian d) := by
  unfold stdGaussian
  rw [integrable_withDensity_iff (f := fun z => ENNReal.ofReal (stdGaussianDensity d z))
    (ENNReal.measurable_ofReal.comp (measurable_stdGaussianDensity d))
    (by filter_upwards with z; exact ENNReal.ofReal_lt_top)]
  refine (integrable_multHermite_mul_stdGaussianDensity α).congr (ae_of_all _ fun z => ?_)
  simp [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d z)]

lemma abs_gaussianHermiteE_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_le_one : ∀ x, g x ≤ 1) (α : Fin d → ℕ) (x : Vec d) :
    |gaussianHermiteE σ g α x| ≤ Real.sqrt (alphaFactorial α : ℝ) := by
  let f : Vec d → ℝ := fun z => g (x + σ • z)
  let h : Vec d → ℝ := multHermite α
  have hf_meas : Measurable f := hg_meas.comp (by fun_prop)
  have hf_bound : ∀ z, f z ^ 2 ≤ 1 := by
    intro z
    have h0 : 0 ≤ f z := hg_nonneg _
    have h1 : f z ≤ 1 := hg_le_one _
    nlinarith [sq_nonneg (f z - 1), h0, h1]
  have hf2 : Integrable (fun z => f z ^ 2) (stdGaussian d) := by
    refine Integrable.of_bound (μ := stdGaussian d) (C := 1) ?_ ?_
    · exact (hf_meas.pow_const 2).aestronglyMeasurable
    · exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hf_bound z
  have hh2 := integrable_multHermite_sq_stdGaussian α
  have hh_abs : Integrable (fun z => |h z|) (stdGaussian d) :=
    (integrable_multHermite_stdGaussian α).abs
  have hfh : Integrable (fun z => f z * h z) (stdGaussian d) := by
    refine hh_abs.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (hf_meas.mul (measurable_multHermite α)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hfabs : |f z| ≤ 1 := by
        rw [abs_le]
        constructor
        · linarith [hg_nonneg (x + σ • z)]
        · exact hg_le_one (x + σ • z)
      exact mul_le_of_le_one_left (abs_nonneg _) hfabs
  have hcs := integral_mul_sq_le_sqrt_mul_sqrt hf2 hh2 hfh
  have h_int_f : ∫ z, f z ^ 2 ∂(stdGaussian d) ≤ 1 := by
    have hone : Integrable (fun _ : Vec d => (1 : ℝ)) (stdGaussian d) := integrable_const _
    calc
      ∫ z, f z ^ 2 ∂(stdGaussian d) ≤ ∫ _z : Vec d, (1 : ℝ) ∂(stdGaussian d) := by
        apply integral_mono hf2 hone
        intro z
        exact hf_bound z
      _ = 1 := by simp
  have hsqrt_f : Real.sqrt (∫ z, f z ^ 2 ∂(stdGaussian d)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact h_int_f
  have h_int_h : ∫ z, h z * h z ∂(stdGaussian d) = (alphaFactorial α : ℝ) := by
    have := multHermite_orthonormal α α
    simpa [h] using this
  have hnorm_h : Real.sqrt (∫ z, h z ^ 2 ∂(stdGaussian d)) =
      Real.sqrt (alphaFactorial α : ℝ) := by
    congr 1
    have hsquares : ∫ z, h z ^ 2 ∂(stdGaussian d) =
        ∫ z, h z * h z ∂(stdGaussian d) := by
      apply integral_congr_ae
      filter_upwards with z
      ring
    rw [hsquares, h_int_h]
  have hcs' : |gaussianHermiteE σ g α x| ≤
      Real.sqrt (∫ z, f z ^ 2 ∂(stdGaussian d)) *
        Real.sqrt (∫ z, h z ^ 2 ∂(stdGaussian d)) := by
    simpa [gaussianHermiteE, f, h] using hcs
  rw [hnorm_h] at hcs'
  exact hcs'.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsqrt_f)

end

end GaussianDerivatives

section MomentsAndF5

noncomputable section

/-- Moment of order `α` of a random vector with respect to `μ`. -/
def moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Vec d)
    (α : Fin d → ℕ) : ℝ :=
  ∫ ω, monomial α (X ω) ∂μ

/-- Moment discrepancy `δ_{α,i}`. -/
def delta {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → Vec d)
    (α : Fin d → ℕ) : ℝ :=
  moment μ X α - moment μ Y α

/-- Averaged moment discrepancy. -/
def deltaBar {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Fin n → Ω → Vec d) (α : Fin d → ℕ) : ℝ :=
  (∑ i, delta μ (X i) (Y i) α) / n

/-- The moment quantity `β_{a,b,i}`. -/
def beta {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X Y : Ω → Vec d) (a : ℕ) (b : ℝ) : ℝ :=
  (Real.sqrt (a.factorial : ℝ))⁻¹ *
    (∫ ω, norm2 (X ω) ^ a * pNorm p (X ω) ^ b ∂μ +
      ∫ ω, norm2 (Y ω) ^ a * pNorm p (Y ω) ^ b ∂μ)

/-- The averaged quantity `β̄_{a,b}`. -/
def betaBar {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X Y : Fin n → Ω → Vec d) (a : ℕ) (b : ℝ) : ℝ :=
  (∑ i, beta μ p (X i) (Y i) a b) / n

/-- Assumption 2.1 of the paper. -/
structure Assumption21 (n d k m : ℕ) (γ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Ω : Type*) [MeasurableSpace Ω] where
  hn : 0 < n
  hd : 0 < d
  hgamma0 : 0 < γ
  hgamma1 : γ ≤ 1
  hm : m ≤ k
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  X : Fin n → Ω → Vec d
  Y : Fin n → Ω → Vec d
  measX : ∀ i, Measurable (X i)
  measY : ∀ i, Measurable (Y i)
  indepX : iIndepFun X μ
  indepY : iIndepFun Y μ
  finiteMoments : ∀ i,
    Integrable (fun ω => norm2 (X i ω) ^ (k + γ)) μ ∧
    Integrable (fun ω => norm2 (Y i ω) ^ (k + γ)) μ
  matchX : ∃ mX : (Fin d → ℕ) → ℝ, ∀ i α,
    1 ≤ degree α → degree α ≤ m → moment μ (X i) α = mX α
  matchY : ∃ mY : (Fin d → ℕ) → ℝ, ∀ i α,
    1 ≤ degree α → degree α ≤ m → moment μ (Y i) α = mY α

lemma abs_coord_le_norm2 {d : ℕ} (x : Vec d) (j : Fin d) :
    |x j| ≤ norm2 x := by
  have h := PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (WithLp.toLp 2 x) j
  simpa [norm2, pNorm, Real.norm_eq_abs] using h

lemma abs_monomial_le_norm2_pow {d : ℕ} (α : Fin d → ℕ) (x : Vec d) :
    |monomial α x| ≤ norm2 x ^ degree α := by
  rw [monomial, Finset.abs_prod]
  calc
    (∏ j : Fin d, |x j ^ α j|) = ∏ j : Fin d, |x j| ^ α j := by
      simp [abs_pow]
    _ ≤ ∏ j : Fin d, norm2 x ^ α j := by
      apply Finset.prod_le_prod
      · intro j _
        exact pow_nonneg (abs_nonneg _) _
      · intro j _
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm2 x j) _
    _ = norm2 x ^ ∑ j : Fin d, α j := by
      rw [Finset.prod_pow_eq_pow_sum]
    _ = norm2 x ^ degree α := rfl

lemma multinomial_univ_eq_degree_factorial_div {d : ℕ} (α : Fin d → ℕ) :
    (Nat.multinomial Finset.univ α : ℝ) =
      (degree α).factorial / (alphaFactorial α : ℝ) := by
  have hspec := Nat.multinomial_spec (s := Finset.univ) (f := α)
  have hsum : (∑ i : Fin d, α i) = degree α := rfl
  rw [hsum] at hspec
  have hfacpos : (0 : ℝ) < (alphaFactorial α : ℝ) := by
    exact_mod_cast Nat.prod_factorial_pos Finset.univ α
  have hmul : (alphaFactorial α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) =
      ((degree α).factorial : ℝ) := by
    exact_mod_cast hspec
  rw [eq_div_iff hfacpos.ne']
  simpa [mul_comm] using hmul

lemma monomial_mul_monomial {d : ℕ} (α : Fin d → ℕ) (u v : Vec d) :
    monomial α u * monomial α v = ∏ j : Fin d, (u j * v j) ^ α j := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_pow]

lemma multinomial_monomial_identity {d : ℕ} (ℓ : ℕ) (u v : Vec d) :
    (ℓ.factorial : ℝ) *
        (∑ α ∈ Finset.finAntidiagonal d ℓ,
          monomial α u * monomial α v / (alphaFactorial α : ℝ)) =
      (∑ j : Fin d, u j * v j) ^ ℓ := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin d)) ℓ = Finset.finAntidiagonal d ℓ := by
    ext α
    simp [Finset.mem_piAntidiag, Finset.mem_finAntidiagonal, degree]
  rw [hpi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  have hdeg : degree α = ℓ := by
    simpa [degree, Finset.mem_finAntidiagonal] using hα
  have hfacpos : (0 : ℝ) < (alphaFactorial α : ℝ) := by
    exact_mod_cast Nat.prod_factorial_pos Finset.univ α
  rw [monomial_mul_monomial]
  have hmult := multinomial_univ_eq_degree_factorial_div α
  rw [hdeg] at hmult
  rw [hmult]
  field_simp [hfacpos.ne']

lemma multinomial_monomial_sum_eq {d : ℕ} (ℓ : ℕ) (u v : Vec d) :
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
      monomial α u * monomial α v / (alphaFactorial α : ℝ)) =
      (∑ j : Fin d, u j * v j) ^ ℓ / (ℓ.factorial : ℝ) := by
  have hfac : (ℓ.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ℓ
  apply (mul_left_cancel₀ hfac)
  rw [multinomial_monomial_identity]
  field_simp [hfac]

lemma multinomial_monomial_sum_le {d : ℕ} (ℓ : ℕ) (u v : Vec d) :
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
      monomial α u * monomial α v / (alphaFactorial α : ℝ)) ≤
      norm2 u ^ ℓ * norm2 v ^ ℓ / (ℓ.factorial : ℝ) := by
  rw [multinomial_monomial_sum_eq]
  have hfacpos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  apply div_le_div_of_nonneg_right _ hfacpos.le
  let dot : ℝ := ∑ j : Fin d, u j * v j
  let B : ℝ := norm2 u * norm2 v
  have hdot_le : dot ≤ B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d)) u v
    have hu : Real.sqrt (∑ j : Fin d, u j ^ 2) = norm2 u := norm2_eq_sqrt_sum_sq u |>.symm
    have hv : Real.sqrt (∑ j : Fin d, v j ^ 2) = norm2 v := norm2_eq_sqrt_sum_sq v |>.symm
    simpa [hu, hv, dot, B] using h
  have hnegdot_le : -dot ≤ B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
      (fun j => -u j) v
    have hu : Real.sqrt (∑ j : Fin d, u j ^ 2) = norm2 u :=
      (norm2_eq_sqrt_sum_sq u).symm
    have hv : Real.sqrt (∑ j : Fin d, v j ^ 2) = norm2 v := norm2_eq_sqrt_sum_sq v |>.symm
    have hsum : (∑ j : Fin d, -u j * v j) = -dot := by
      simp [dot, Finset.sum_neg_distrib]
    simpa [hsum, hu, hv, B] using h
  have hdot_abs : |dot| ≤ B := abs_le.mpr ⟨by linarith, hdot_le⟩
  have hB_nonneg : 0 ≤ B := mul_nonneg (norm2_nonneg u) (norm2_nonneg v)
  calc
    dot ^ ℓ ≤ |dot ^ ℓ| := le_abs_self _
    _ = |dot| ^ ℓ := by rw [abs_pow]
    _ ≤ B ^ ℓ := pow_le_pow_left₀ (abs_nonneg _) hdot_abs ℓ
    _ = norm2 u ^ ℓ * norm2 v ^ ℓ := by
      simp [B, mul_pow]

end

end MomentsAndF5

lemma abs_finset_dot_le_norm2_mul {d : ℕ} (u v : Vec d) :
    |∑ j : Fin d, u j * v j| ≤ norm2 u * norm2 v := by
  have hdot_le : (∑ j : Fin d, u j * v j) ≤ norm2 u * norm2 v := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d)) u v
    have hu : Real.sqrt (∑ j : Fin d, u j ^ 2) = norm2 u :=
      (norm2_eq_sqrt_sum_sq u).symm
    have hv : Real.sqrt (∑ j : Fin d, v j ^ 2) = norm2 v :=
      (norm2_eq_sqrt_sum_sq v).symm
    simpa [hu, hv] using h
  have hnegdot_le : -(∑ j : Fin d, u j * v j) ≤ norm2 u * norm2 v := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
      (fun j => -u j) v
    have hu : Real.sqrt (∑ j : Fin d, u j ^ 2) = norm2 u :=
      (norm2_eq_sqrt_sum_sq u).symm
    have hv : Real.sqrt (∑ j : Fin d, v j ^ 2) = norm2 v :=
      (norm2_eq_sqrt_sum_sq v).symm
    have hsum : (∑ j : Fin d, -u j * v j) = -(∑ j : Fin d, u j * v j) := by
      simp [Finset.sum_neg_distrib]
    simpa [hsum, hu, hv] using h
  exact abs_le.mpr ⟨by linarith, hdot_le⟩

lemma neg_multinomial_monomial_sum_le {d : ℕ} (ℓ : ℕ) (u v : Vec d) :
    -(∑ α ∈ Finset.finAntidiagonal d ℓ,
      monomial α u * monomial α v / (alphaFactorial α : ℝ)) ≤
      norm2 u ^ ℓ * norm2 v ^ ℓ / (ℓ.factorial : ℝ) := by
  rw [multinomial_monomial_sum_eq]
  have hfacpos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hrewrite : -((∑ j : Fin d, u j * v j) ^ ℓ / (ℓ.factorial : ℝ)) =
      (-((∑ j : Fin d, u j * v j) ^ ℓ)) / (ℓ.factorial : ℝ) := by ring
  rw [hrewrite]
  apply div_le_div_of_nonneg_right _ hfacpos.le
  calc
    -((∑ j : Fin d, u j * v j) ^ ℓ) ≤ |(∑ j : Fin d, u j * v j) ^ ℓ| :=
      neg_le_abs _
    _ = |∑ j : Fin d, u j * v j| ^ ℓ := by rw [abs_pow]
    _ ≤ (norm2 u * norm2 v) ^ ℓ := by
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_finset_dot_le_norm2_mul u v) ℓ
    _ = norm2 u ^ ℓ * norm2 v ^ ℓ := by rw [mul_pow]

lemma integrable_norm2_nat_pow_of_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Vec d} (hf : Measurable f)
    {k ℓ : ℕ} {γ : ℝ} (hγ : 0 < γ) (hℓ : ℓ ≤ k)
    (hpow : Integrable (fun ω => norm2 (f ω) ^ (k + γ)) μ) :
    Integrable (fun ω => norm2 (f ω) ^ ℓ) μ := by
  have hmeas_n : Measurable (fun ω => norm2 (f ω)) := by
    unfold norm2
    exact (continuous_pNorm (d := d) (p := (2 : ℝ≥0∞))).measurable.comp hf
  have hdom : Integrable (fun ω => (1 : ℝ) + norm2 (f ω) ^ (k + γ)) μ :=
    (integrable_const (1 : ℝ)).add hpow
  refine hdom.mono' (hmeas_n.pow_const ℓ).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have ht : 0 ≤ norm2 (f ω) := norm2_nonneg _
  have hle : norm2 (f ω) ^ ℓ ≤ 1 + norm2 (f ω) ^ (k + γ) := by
    by_cases h1 : norm2 (f ω) ≤ 1
    · have hpow1 : norm2 (f ω) ^ ℓ ≤ 1 := pow_le_one₀ ht h1
      have hnonneg : 0 ≤ norm2 (f ω) ^ (k + γ) := Real.rpow_nonneg ht _
      linarith
    · push_neg at h1
      have hℓr : (ℓ : ℝ) ≤ (k : ℝ) + γ := by
        have hlk : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓ
        linarith
      have hr := Real.rpow_le_rpow_of_exponent_le h1.le hℓr
      have hr' : norm2 (f ω) ^ ℓ ≤ norm2 (f ω) ^ (k + γ) := by
        simpa [Real.rpow_natCast] using hr
      linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht ℓ)]
  exact hle

lemma integrable_monomial_nat_degree {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Vec d} (hf : Measurable f)
    {k : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hpow : Integrable (fun ω => norm2 (f ω) ^ (k + γ)) μ)
    {α : Fin d → ℕ} (hdeg : degree α ≤ k) :
    Integrable (fun ω => monomial α (f ω)) μ := by
  let ℓ := degree α
  have hp := integrable_norm2_nat_pow_of_le hf hγ (by simpa [ℓ] using hdeg) hpow
  have hmeas : Measurable (fun ω => monomial α (f ω)) := by
    unfold monomial
    exact Finset.measurable_prod _ fun j _ =>
      (((measurable_pi_apply j).comp hf).pow_const (α j))
  refine hp.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_monomial_le_norm2_pow α (f ω)

lemma F5_moment_discrepancy_bound {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (i : Fin n) {ℓ : ℕ} (hℓ : ℓ ≤ k) :
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
      (delta A.μ (A.X i) (A.Y i) α) ^ 2 / (alphaFactorial α : ℝ)) ≤
      (beta A.μ p (A.X i) (A.Y i) ℓ 0) ^ 2 := by
  let μ := A.μ
  let Xi := A.X i
  let Yi := A.Y i
  haveI : IsProbabilityMeasure μ := A.prob
  have hpowX : Integrable (fun ω => norm2 (Xi ω) ^ (k + γ)) μ :=
    (A.finiteMoments i).1
  have hpowY : Integrable (fun ω => norm2 (Yi ω) ^ (k + γ)) μ :=
    (A.finiteMoments i).2
  have hmeasX : Measurable Xi := A.measX i
  have hmeasY : Measurable Yi := A.measY i
  have hmonoX_int : ∀ α : Fin d → ℕ, degree α ≤ k →
      Integrable (fun ω => monomial α (Xi ω)) μ :=
    fun α hdeg => integrable_monomial_nat_degree hmeasX A.hgamma0 hpowX hdeg
  have hmonoY_int : ∀ α : Fin d → ℕ, degree α ≤ k →
      Integrable (fun ω => monomial α (Yi ω)) μ :=
    fun α hdeg => integrable_monomial_nat_degree hmeasY A.hgamma0 hpowY hdeg
  let ν : Measure (Ω × Ω) := μ.prod μ
  let pXX : (Fin d → ℕ) → Ω × Ω → ℝ := fun α z =>
    monomial α (Xi z.1) * monomial α (Xi z.2)
  let pXY : (Fin d → ℕ) → Ω × Ω → ℝ := fun α z =>
    monomial α (Xi z.1) * monomial α (Yi z.2)
  let pYY : (Fin d → ℕ) → Ω × Ω → ℝ := fun α z =>
    monomial α (Yi z.1) * monomial α (Yi z.2)
  have hpXX_int : ∀ α, degree α ≤ k → Integrable (pXX α) ν :=
    fun α hdeg => (hmonoX_int α hdeg).mul_prod (hmonoX_int α hdeg)
  have hpXY_int : ∀ α, degree α ≤ k → Integrable (pXY α) ν :=
    fun α hdeg => (hmonoX_int α hdeg).mul_prod (hmonoY_int α hdeg)
  have hpYY_int : ∀ α, degree α ≤ k → Integrable (pYY α) ν :=
    fun α hdeg => (hmonoY_int α hdeg).mul_prod (hmonoY_int α hdeg)
  have hdeg_of_mem : ∀ α ∈ Finset.finAntidiagonal d ℓ, degree α = ℓ := by
    intro α hα
    simpa [degree, Finset.mem_finAntidiagonal] using hα
  have hdegk_of_mem : ∀ α ∈ Finset.finAntidiagonal d ℓ, degree α ≤ k :=
    fun α hα => by rw [hdeg_of_mem α hα]; exact hℓ
  let term : (Fin d → ℕ) → Ω × Ω → ℝ := fun α z =>
    (pXX α z - 2 * pXY α z + pYY α z) / (alphaFactorial α : ℝ)
  have hterm_int : ∀ α ∈ Finset.finAntidiagonal d ℓ, Integrable (term α) ν := by
    intro α hα
    have hdeg := hdegk_of_mem α hα
    have hsub : Integrable (fun z => pXX α z - 2 * pXY α z) ν :=
      (hpXX_int α hdeg).sub ((hpXY_int α hdeg).const_mul (2 : ℝ))
    exact (hsub.add (hpYY_int α hdeg)).div_const (alphaFactorial α : ℝ)
  have hdelta_term : ∀ α ∈ Finset.finAntidiagonal d ℓ,
      (delta μ Xi Yi α) ^ 2 / (alphaFactorial α : ℝ) = ∫ z, term α z ∂ν := by
    intro α hα
    have hdeg := hdegk_of_mem α hα
    let mX : ℝ := ∫ ω, monomial α (Xi ω) ∂μ
    let mY : ℝ := ∫ ω, monomial α (Yi ω) ∂μ
    have hmX : Integrable (fun ω => monomial α (Xi ω)) μ := hmonoX_int α hdeg
    have hmY : Integrable (fun ω => monomial α (Yi ω)) μ := hmonoY_int α hdeg
    have hXX : Integrable (pXX α) ν := hpXX_int α hdeg
    have hXY : Integrable (pXY α) ν := hpXY_int α hdeg
    have hYY : Integrable (pYY α) ν := hpYY_int α hdeg
    have h2XY : Integrable (fun z => 2 * pXY α z) ν := hXY.const_mul (2 : ℝ)
    have hsub : Integrable (fun z => pXX α z - 2 * pXY α z) ν := hXX.sub h2XY
    have hsum : Integrable (fun z => pXX α z - 2 * pXY α z + pYY α z) ν := hsub.add hYY
    have hIntBase : ∫ z, pXX α z - 2 * pXY α z + pYY α z ∂ν =
        mX ^ 2 - 2 * mX * mY + mY ^ 2 := by
      have houter : ∫ z, pXX α z - 2 * pXY α z + pYY α z ∂ν =
          ∫ z, (pXX α z - 2 * pXY α z) ∂ν + ∫ z, pYY α z ∂ν := by
        simpa only [Pi.add_apply] using integral_add hsub hYY
      have hinner : ∫ z, (pXX α z - 2 * pXY α z) ∂ν =
          ∫ z, pXX α z ∂ν - ∫ z, 2 * pXY α z ∂ν := by
        simpa only [Pi.sub_apply] using integral_sub hXX h2XY
      have hXX_eval : ∫ z, pXX α z ∂ν = mX ^ 2 := by
        simpa [pXX, ν, mX, pow_two] using integral_prod_mul
          (fun ω => monomial α (Xi ω)) (fun ω => monomial α (Xi ω))
      have hXY_eval : ∫ z, pXY α z ∂ν = mX * mY := by
        simpa [pXY, ν, mX, mY] using integral_prod_mul
          (fun ω => monomial α (Xi ω)) (fun ω => monomial α (Yi ω))
      have hYY_eval : ∫ z, pYY α z ∂ν = mY ^ 2 := by
        simpa [pYY, ν, mY, pow_two] using integral_prod_mul
          (fun ω => monomial α (Yi ω)) (fun ω => monomial α (Yi ω))
      rw [houter, hinner, integral_const_mul, hXX_eval, hXY_eval, hYY_eval]
      ring
    have hIntDiv : ∫ z, (pXX α z - 2 * pXY α z + pYY α z) / (alphaFactorial α : ℝ) ∂ν =
        (∫ z, pXX α z - 2 * pXY α z + pYY α z ∂ν) / (alphaFactorial α : ℝ) := by
      rw [integral_div]
    change (delta μ Xi Yi α) ^ 2 / (alphaFactorial α : ℝ) = ∫ z, term α z ∂ν
    rw [hIntDiv, hIntBase]
    unfold delta _root_.moment
    simp [mX, mY]
    ring
  have hsum_to_integral :
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (delta μ Xi Yi α) ^ 2 / (alphaFactorial α : ℝ)) =
      ∫ z, (∑ α ∈ Finset.finAntidiagonal d ℓ, term α z) ∂ν := by
    calc
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
          (delta μ Xi Yi α) ^ 2 / (alphaFactorial α : ℝ))
          = ∑ α ∈ Finset.finAntidiagonal d ℓ, ∫ z, term α z ∂ν := by
            apply Finset.sum_congr rfl
            intro α hα
            exact hdelta_term α hα
      _ = ∫ z, (∑ α ∈ Finset.finAntidiagonal d ℓ, term α z) ∂ν := by
            rw [integral_finset_sum _ (fun α hα => hterm_int α hα)]
  let gXX : Ω × Ω → ℝ := fun z =>
    ∑ α ∈ Finset.finAntidiagonal d ℓ,
      monomial α (Xi z.1) * monomial α (Xi z.2) / (alphaFactorial α : ℝ)
  let gXY : Ω × Ω → ℝ := fun z =>
    ∑ α ∈ Finset.finAntidiagonal d ℓ,
      monomial α (Xi z.1) * monomial α (Yi z.2) / (alphaFactorial α : ℝ)
  let gYY : Ω × Ω → ℝ := fun z =>
    ∑ α ∈ Finset.finAntidiagonal d ℓ,
      monomial α (Yi z.1) * monomial α (Yi z.2) / (alphaFactorial α : ℝ)
  have hterm_split : ∀ z : Ω × Ω,
      (∑ α ∈ Finset.finAntidiagonal d ℓ, term α z) = gXX z - 2 * gXY z + gYY z := by
    intro z
    have hpoint : ∀ α : Fin d → ℕ,
        term α z = pXX α z / (alphaFactorial α : ℝ) -
          2 * (pXY α z / (alphaFactorial α : ℝ)) +
          pYY α z / (alphaFactorial α : ℝ) := by
      intro α
      simp [term]
      ring
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib]
    rw [show (∑ α ∈ Finset.finAntidiagonal d ℓ,
          (pXX α z / (alphaFactorial α : ℝ) -
            2 * (pXY α z / (alphaFactorial α : ℝ)))) =
        (∑ α ∈ Finset.finAntidiagonal d ℓ, pXX α z / (alphaFactorial α : ℝ)) -
          ∑ α ∈ Finset.finAntidiagonal d ℓ, 2 * (pXY α z / (alphaFactorial α : ℝ)) by
      rw [Finset.sum_sub_distrib]]
    rw [← Finset.mul_sum]
  let EX : ℝ := ∫ ω, norm2 (Xi ω) ^ ℓ ∂μ
  let EY : ℝ := ∫ ω, norm2 (Yi ω) ^ ℓ ∂μ
  have hEX_int : Integrable (fun ω => norm2 (Xi ω) ^ ℓ) μ :=
    integrable_norm2_nat_pow_of_le hmeasX A.hgamma0 hℓ hpowX
  have hEY_int : Integrable (fun ω => norm2 (Yi ω) ^ ℓ) μ :=
    integrable_norm2_nat_pow_of_le hmeasY A.hgamma0 hℓ hpowY
  let BXX : Ω × Ω → ℝ := fun z => norm2 (Xi z.1) ^ ℓ * norm2 (Xi z.2) ^ ℓ
  let BXY : Ω × Ω → ℝ := fun z => norm2 (Xi z.1) ^ ℓ * norm2 (Yi z.2) ^ ℓ
  let BYY : Ω × Ω → ℝ := fun z => norm2 (Yi z.1) ^ ℓ * norm2 (Yi z.2) ^ ℓ
  let RHS : Ω × Ω → ℝ := fun z =>
    (BXX z + 2 * BXY z + BYY z) / (ℓ.factorial : ℝ)
  have hBXX_int : Integrable BXX ν := hEX_int.mul_prod hEX_int
  have hBXY_int : Integrable BXY ν := hEX_int.mul_prod hEY_int
  have hBYY_int : Integrable BYY ν := hEY_int.mul_prod hEY_int
  have hRHS_int : Integrable RHS ν := by
    have h := (hBXX_int.add (hBXY_int.const_mul (2 : ℝ))).add hBYY_int
    exact h.div_const (ℓ.factorial : ℝ)
  have hsum_int : Integrable (fun z => ∑ α ∈ Finset.finAntidiagonal d ℓ, term α z) ν := by
    simpa only [Finset.sum_apply] using integrable_finset_sum (Finset.finAntidiagonal d ℓ) hterm_int
  have hpt_le : ∀ᵐ z ∂ν,
      (∑ α ∈ Finset.finAntidiagonal d ℓ, term α z) ≤ RHS z := by
    filter_upwards with z
    rw [hterm_split z]
    have hXXle := multinomial_monomial_sum_le ℓ (Xi z.1) (Xi z.2)
    have hXYneg := neg_multinomial_monomial_sum_le ℓ (Xi z.1) (Yi z.2)
    have hYYle := multinomial_monomial_sum_le ℓ (Yi z.1) (Yi z.2)
    have hfacpos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
    change (∑ α ∈ Finset.finAntidiagonal d ℓ,
        monomial α (Xi z.1) * monomial α (Xi z.2) / (alphaFactorial α : ℝ)) -
        2 * (∑ α ∈ Finset.finAntidiagonal d ℓ,
          monomial α (Xi z.1) * monomial α (Yi z.2) / (alphaFactorial α : ℝ)) +
        (∑ α ∈ Finset.finAntidiagonal d ℓ,
          monomial α (Yi z.1) * monomial α (Yi z.2) / (alphaFactorial α : ℝ)) ≤ RHS z
    have hcomb : BXX z + 2 * BXY z + BYY z = BXX z + 2 * BXY z + BYY z := rfl
    have hineq : (∑ α ∈ Finset.finAntidiagonal d ℓ,
        monomial α (Xi z.1) * monomial α (Xi z.2) / (alphaFactorial α : ℝ)) -
        2 * (∑ α ∈ Finset.finAntidiagonal d ℓ,
          monomial α (Xi z.1) * monomial α (Yi z.2) / (alphaFactorial α : ℝ)) +
        (∑ α ∈ Finset.finAntidiagonal d ℓ,
          monomial α (Yi z.1) * monomial α (Yi z.2) / (alphaFactorial α : ℝ)) ≤
        BXX z / (ℓ.factorial : ℝ) + 2 * (BXY z / (ℓ.factorial : ℝ)) + BYY z / (ℓ.factorial : ℝ) := by
      linarith
    refine hineq.trans ?_
    have hRHS_eq : RHS z =
        BXX z / (ℓ.factorial : ℝ) + 2 * (BXY z / (ℓ.factorial : ℝ)) +
          BYY z / (ℓ.factorial : ℝ) := by
      simp only [RHS]
      ring
    rw [hRHS_eq]
  have hS_le_int : ∫ z, (∑ α ∈ Finset.finAntidiagonal d ℓ, term α z) ∂ν ≤ ∫ z, RHS z ∂ν :=
    integral_mono_ae hsum_int hRHS_int hpt_le
  have hRHS_eval : ∫ z, RHS z ∂ν = (EX + EY) ^ 2 / (ℓ.factorial : ℝ) := by
    have houter : ∫ z, RHS z ∂ν =
        (∫ z, (BXX z + 2 * BXY z) ∂ν + ∫ z, BYY z ∂ν) / (ℓ.factorial : ℝ) := by
      simp only [RHS]
      rw [integral_div]
      congr 1
      have hsub : Integrable (fun z => BXX z + 2 * BXY z) ν :=
        hBXX_int.add (hBXY_int.const_mul (2 : ℝ))
      simpa only [Pi.add_apply] using integral_add hsub hBYY_int
    have hinner : ∫ z, (BXX z + 2 * BXY z) ∂ν =
        ∫ z, BXX z ∂ν + ∫ z, 2 * BXY z ∂ν := by
      simpa only [Pi.add_apply] using
        integral_add hBXX_int (hBXY_int.const_mul (2 : ℝ))
    have hBXX_eval : ∫ z, BXX z ∂ν = EX ^ 2 := by
      simpa [BXX, EX, ν, pow_two] using integral_prod_mul
        (fun ω => norm2 (Xi ω) ^ ℓ) (fun ω => norm2 (Xi ω) ^ ℓ)
    have hBXY_eval : ∫ z, BXY z ∂ν = EX * EY := by
      simpa [BXY, EX, EY, ν] using integral_prod_mul
        (fun ω => norm2 (Xi ω) ^ ℓ) (fun ω => norm2 (Yi ω) ^ ℓ)
    have hBYY_eval : ∫ z, BYY z ∂ν = EY ^ 2 := by
      simpa [BYY, EY, ν, pow_two] using integral_prod_mul
        (fun ω => norm2 (Yi ω) ^ ℓ) (fun ω => norm2 (Yi ω) ^ ℓ)
    rw [houter, hinner, integral_const_mul, hBXX_eval, hBXY_eval, hBYY_eval]
    ring
  have hS_eval : (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (delta μ Xi Yi α) ^ 2 / (alphaFactorial α : ℝ)) ≤
      (EX + EY) ^ 2 / (ℓ.factorial : ℝ) := by
    rw [hsum_to_integral]
    exact hS_le_int.trans_eq hRHS_eval
  have hbeta_eval : (_root_.beta μ p Xi Yi ℓ 0) ^ 2 = (EX + EY) ^ 2 / (ℓ.factorial : ℝ) := by
    unfold _root_.beta
    have hfacpos : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
    have hsqrt_sq : (Real.sqrt (ℓ.factorial : ℝ)) ^ 2 = (ℓ.factorial : ℝ) :=
      Real.sq_sqrt hfacpos.le
    have hp0 : ∀ x : Vec d, pNorm p x ^ (0 : ℝ) = 1 := by
      intro x
      simp
    simp only [hp0, mul_one, EX, EY]
    rw [mul_pow, inv_pow, hsqrt_sq]
    field_simp [hfacpos.ne']
  simpa [Xi, Yi, μ] using hS_eval.trans_eq hbeta_eval.symm
