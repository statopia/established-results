import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

set_option maxHeartbeats 1200000

namespace HigherOrderYurinskii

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

lemma hasDerivAt_stdGaussianKernel_vec {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (β : Fin d → ℕ) (y x u : Vec d) :
    HasDerivAt (fun t : ℝ => stdGaussianKernel σ β (x + t • y) u)
      (∑ j : Fin d, y j * ((σ⁻¹) * stdGaussianKernel σ (increment β j) x u)) 0 := by
  let z : ℝ → Vec d := fun t => (σ⁻¹) • (u - (x + t • y))
  let f : (Fin d → ℕ) → Fin d → ℝ → ℝ := fun γ k w =>
    hermiteReal (γ k) w * gaussianPDFReal 0 1 w
  have hz : ∀ k : Fin d, HasDerivAt (fun t : ℝ => z t k) (-(σ⁻¹) * y k) 0 := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ => x k + t * y k) (y k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y k)).const_add (x k)
    have hlin : HasDerivAt (fun t : ℝ => u k - (x k + t * y k)) (-y k) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (u k)).sub h1
    have hscaled := hlin.const_mul (σ⁻¹)
    simpa [z, mul_neg, neg_mul, mul_assoc] using hscaled
  have hfj : ∀ k : Fin d,
      HasDerivAt (fun t : ℝ => f β k (z t k))
        ((σ⁻¹ * y k) * f (increment β k) k (z 0 k)) 0 := by
    intro k
    have hbase : HasDerivAt (f β k) (deriv (f β k) (z 0 k)) (z 0 k) :=
      (differentiable_hermite_mul_gaussianPDF (β k)).differentiableAt.hasDerivAt
    have hcomp := hbase.comp (x := 0) (hz k)
    have hder := deriv_hermiteReal_mul_gaussianPDF (β k) (z 0 k)
    have hval : deriv (f β k) (z 0 k) =
        - hermiteReal (β k + 1) (z 0 k) * gaussianPDFReal 0 1 (z 0 k) := by
      simpa [f] using hder
    have hincrement : increment β k k = β k + 1 := by
      simp [increment]
    rw [hval] at hcomp
    convert hcomp using 1
    simp only [f, increment, Function.update_self]
    ring
  have hprod := HasDerivAt.finset_prod (u := (Finset.univ : Finset (Fin d)))
    (f := fun k t => f β k (z t k))
    (f' := fun k => (σ⁻¹ * y k) * f (increment β k) k (z 0 k))
    (fun k _ => hfj k)
  have hfun : (fun t : ℝ => stdGaussianKernel σ β (x + t • y) u) =
      fun t : ℝ => ∏ k : Fin d, f β k (z t k) := by
    funext t
    rw [stdGaussianKernel_eq_prod]
    apply Finset.prod_congr rfl
    intro k _
    simp [f, z]
  have hterm : ∀ k : Fin d,
      (∏ l ∈ (Finset.univ.erase k : Finset (Fin d)), f β l (z 0 l)) *
          ((σ⁻¹ * y k) * f (increment β k) k (z 0 k)) =
      y k * ((σ⁻¹) * stdGaussianKernel σ (increment β k) x u) := by
    intro k
    have hprod_inc : f (increment β k) k (z 0 k) *
        (∏ l ∈ (Finset.univ.erase k : Finset (Fin d)), f β l (z 0 l)) =
        ∏ l : Fin d, f (increment β k) l (z 0 l) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun l => f (increment β k) l (z 0 l)) (Finset.mem_univ k)]
      congr 1
      apply Finset.prod_congr rfl
      intro l hl
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      simp [f, increment, hlk]
    have hker : (∏ l : Fin d, f (increment β k) l (z 0 l)) =
        stdGaussianKernel σ (increment β k) x u := by
      rw [stdGaussianKernel_eq_prod]
      apply Finset.prod_congr rfl
      intro l _
      simp [f, z]
    calc
      (∏ l ∈ (Finset.univ.erase k : Finset (Fin d)), f β l (z 0 l)) *
          ((σ⁻¹ * y k) * f (increment β k) k (z 0 k))
          = (σ⁻¹ * y k) * (f (increment β k) k (z 0 k) *
              ∏ l ∈ (Finset.univ.erase k : Finset (Fin d)), f β l (z 0 l)) := by ring
      _ = (σ⁻¹ * y k) * (∏ l : Fin d, f (increment β k) l (z 0 l)) := by rw [hprod_inc]
      _ = y k * ((σ⁻¹) * stdGaussianKernel σ (increment β k) x u) := by
        rw [hker]
        ring
  have hprod_fun : (∏ x : Fin d, fun t : ℝ => f β x (z t x)) =
      fun t : ℝ => ∏ k : Fin d, f β k (z t k) := by
    funext t
    simp
  have hprod' : HasDerivAt (fun t : ℝ => ∏ k : Fin d, f β k (z t k))
      (∑ k : Fin d, (∏ l ∈ (Finset.univ.erase k : Finset (Fin d)), f β l (z 0 l)) *
        ((σ⁻¹ * y k) * f (increment β k) k (z 0 k))) 0 := by
    rw [hprod_fun] at hprod
    simpa only [smul_eq_mul] using hprod
  rw [hfun]
  convert hprod' using 1
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]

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

lemma continuousAt_kernelConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (β : Fin d → ℕ) (x : Vec d) :
    ContinuousAt (fun y : Vec d => kernelConv σ β g y) x := by
  let R : ℝ := (∑ q : Fin d, |x q|) + 1
  let F : Vec d → Vec d → ℝ := fun y u => g u * stdGaussianKernel σ β y u
  let bound : Vec d → ℝ := stdGaussianKernelBound σ R β
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume :=
    Eventually.of_forall fun y =>
      (hg_meas.mul (measurable_stdGaussianKernel σ β y)).aestronglyMeasurable
  have h_bound : ∀ᶠ y in 𝓝 x, ∀ᵐ u ∂volume, ‖F y u‖ ≤ bound u := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
    filter_upwards with u
    have hcoord : ∀ q : Fin d, |y q - x q| < 1 := by
      intro q
      have hdist := dist_le_pi_dist y x q
      have hy' : dist y x < 1 := by simpa [Metric.mem_ball] using hy
      have hdist' : dist (y q) (x q) < 1 := hdist.trans_lt hy'
      simpa [Real.dist_eq] using hdist'
    have hyR : ∀ q : Fin d, |y q| ≤ R := by
      intro q
      have hsum : |x q| ≤ ∑ p : Fin d, |x p| := by
        simpa using Finset.single_le_sum (fun p _ => abs_nonneg (x p)) (Finset.mem_univ q)
      have htri := abs_add_le (x q) (y q - x q)
      have hsub : x q + (y q - x q) = y q := by ring
      rw [hsub] at htri
      have h1 : |y q - x q| ≤ 1 := (hcoord q).le
      calc
        |y q| ≤ |x q| + |y q - x q| := htri
        _ ≤ (∑ p : Fin d, |x p|) + 1 := by linarith
        _ = R := rfl
    have hker := abs_stdGaussianKernel_le_bound hσ β y u hyR
    have hgabs : |g u| ≤ 1 := hg_bound u
    calc
      ‖F y u‖ = |g u| * |stdGaussianKernel σ β y u| := by
        simp [F, Real.norm_eq_abs]
      _ ≤ 1 * stdGaussianKernelBound σ R β u := by gcongr
      _ = bound u := by simp [bound]
  have hbound_int : Integrable bound volume := integrable_stdGaussianKernelBound hσ R β
  have h_cont : ∀ᵐ u ∂volume, ContinuousAt (fun y : Vec d => F y u) x := by
    filter_upwards with u
    have hker_cont : Continuous (fun y : Vec d => stdGaussianKernel σ β y u) := by
      have hpdf : Continuous (fun w : ℝ => gaussianPDFReal 0 1 w) := by
        rw [gaussianPDFReal_def]
        fun_prop
      rw [show (fun y : Vec d => stdGaussianKernel σ β y u) =
          fun y => ∏ k : Fin d, (hermiteReal (β k) (σ⁻¹ * (u k - y k)) *
            gaussianPDFReal 0 1 (σ⁻¹ * (u k - y k))) by
        funext y
        exact stdGaussianKernel_eq_prod σ β y u]
      exact continuous_finset_prod Finset.univ fun k _ =>
        (((contDiff_hermiteReal (β k)).continuous.comp (by fun_prop : Continuous (fun y : Vec d =>
          σ⁻¹ * (u k - y k)))).mul (hpdf.comp (by fun_prop : Continuous (fun y : Vec d =>
            σ⁻¹ * (u k - y k)))))
    have hcont : Continuous (fun y : Vec d => F y u) := continuous_const.mul hker_cont
    exact hcont.continuousAt
  have hmain := continuousAt_of_dominated hF_meas h_bound hbound_int h_cont
  simpa [kernelConv, F] using hmain

lemma continuous_kernelConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (β : Fin d → ℕ) :
    Continuous (fun x : Vec d => kernelConv σ β g x) :=
  continuous_iff_continuousAt.mpr (fun x =>
    continuousAt_kernelConv hσ hg_meas hg_bound β x)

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

lemma hasDerivAt_kernelConv_vec {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (β : Fin d → ℕ) (y x : Vec d) :
    HasDerivAt (fun t : ℝ => kernelConv σ β g (x + t • y))
      (∑ j : Fin d, y j * ((σ⁻¹) * kernelConv σ (increment β j) g x)) 0 := by
  let R : ℝ := (∑ q : Fin d, |x q|) + (∑ q : Fin d, |y q|) + 1
  let Ft : ℝ → Vec d → ℝ := fun t u => g u * stdGaussianKernel σ β (x + t • y) u
  let Ft' : ℝ → Vec d → ℝ := fun t u =>
    g u * (∑ j : Fin d, y j * ((σ⁻¹) * stdGaussianKernel σ (increment β j) (x + t • y) u))
  let bound : Vec d → ℝ := fun u =>
    ∑ j : Fin d, |y j| * (|σ⁻¹| * stdGaussianKernelBound σ R (increment β j) u)
  have hmeas_kernel : ∀ (γ : Fin d → ℕ) (z : Vec d),
      AEStronglyMeasurable (fun u : Vec d => g u * stdGaussianKernel σ γ z u) volume :=
    fun γ z => (hg_meas.mul (measurable_stdGaussianKernel σ γ z)).aestronglyMeasurable
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (Ft t) volume :=
    Eventually.of_forall fun t => hmeas_kernel β (x + t • y)
  have hF_int : Integrable (Ft 0) volume := by
    simpa [Ft] using integrable_g_mul_stdGaussianKernel hσ β hg_meas hg_bound x
  have hF'_meas : AEStronglyMeasurable (Ft' 0) volume := by
    have hsum : AEStronglyMeasurable
        (fun u : Vec d => ∑ j : Fin d,
          y j * ((σ⁻¹) * (g u * stdGaussianKernel σ (increment β j) x u))) volume := by
      exact (Finset.univ : Finset (Fin d)).aestronglyMeasurable_fun_sum (fun j _ => by
        exact ((hmeas_kernel (increment β j) x).const_mul (σ⁻¹)).const_mul (y j))
    refine hsum.congr ?_
    filter_upwards with u
    simp only [Ft', zero_smul, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hbound_int : Integrable bound volume := by
    unfold bound
    exact integrable_finset_sum Finset.univ (fun j _ => by
      simpa only [mul_assoc] using
        (integrable_stdGaussianKernelBound hσ R (increment β j)).const_mul
          (|y j| * |σ⁻¹|))
  have h_bound : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖Ft' t u‖ ≤ bound u := by
    filter_upwards with u
    intro t ht
    have ht_abs : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hzR : ∀ q : Fin d, |(x + t • y) q| ≤ R := by
      intro q
      have hxq : |x q| ≤ ∑ p : Fin d, |x p| := by
        simpa using Finset.single_le_sum (fun p _ => abs_nonneg (x p)) (Finset.mem_univ q)
      have hyq : |y q| ≤ ∑ p : Fin d, |y p| := by
        simpa using Finset.single_le_sum (fun p _ => abs_nonneg (y p)) (Finset.mem_univ q)
      calc
        |(x + t • y) q| = |x q + t * y q| := by simp
        _ ≤ |x q| + |t * y q| := abs_add_le _ _
        _ = |x q| + |t| * |y q| := by rw [abs_mul]
        _ ≤ (∑ p : Fin d, |x p|) + 1 * (∑ p : Fin d, |y p|) := by
          gcongr
        _ ≤ R := by simp [R]
    have hgabs : |g u| ≤ 1 := hg_bound u
    calc
      ‖Ft' t u‖ = |g u| * ‖∑ j : Fin d,
          y j * ((σ⁻¹) * stdGaussianKernel σ (increment β j) (x + t • y) u)‖ := by
        simp [Ft', Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * ∑ j : Fin d, ‖y j * ((σ⁻¹) *
            stdGaussianKernel σ (increment β j) (x + t • y) u)‖ := by
        gcongr
        exact norm_sum_le _ _
      _ ≤ ∑ j : Fin d, |y j| * (|σ⁻¹| *
            stdGaussianKernelBound σ R (increment β j) u) := by
        rw [one_mul]
        apply Finset.sum_le_sum
        intro j _
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hker := abs_stdGaussianKernel_le_bound hσ (increment β j)
          (x + t • y) u hzR
        gcongr
      _ = bound u := rfl
  have h_diff : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ => Ft z u) (Ft' t u) t := by
    filter_upwards with u
    intro t ht
    let xt : Vec d := x + t • y
    have hkernel_base := hasDerivAt_stdGaussianKernel_vec hσ.ne' β y xt u
    have hshift : HasDerivAt (fun z : ℝ => z - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hcomp := HasDerivAt.comp_of_eq t hkernel_base hshift (by ring : (0 : ℝ) = t - t)
    have hcomp' : HasDerivAt
        (fun z : ℝ => stdGaussianKernel σ β (xt + (z - t) • y) u)
        (∑ j : Fin d, y j * ((σ⁻¹) *
          stdGaussianKernel σ (increment β j) xt u)) t := by
      simpa [Function.comp_def, mul_one] using hcomp
    have hfun : (fun z : ℝ => stdGaussianKernel σ β (xt + (z - t) • y) u) =
        fun z : ℝ => stdGaussianKernel σ β (x + z • y) u := by
      funext z
      have hv : xt + (z - t) • y = x + z • y := by
        simp only [xt, sub_smul]
        abel
      rw [hv]
    rw [hfun] at hcomp'
    have hconst := hcomp'.const_mul (g u)
    convert hconst using 1
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Ft) (F' := Ft') (bound := bound)
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hint : ∫ u : Vec d, Ft' 0 u =
      ∑ j : Fin d, y j * ((σ⁻¹) * kernelConv σ (increment β j) g x) := by
    calc
      ∫ u : Vec d, Ft' 0 u
          = ∫ u : Vec d, ∑ j : Fin d,
              y j * ((σ⁻¹) * (g u * stdGaussianKernel σ (increment β j) x u)) := by
            apply integral_congr_ae
            filter_upwards with u
            simp only [Ft', zero_smul, add_zero, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ j : Fin d, ∫ u : Vec d,
              y j * ((σ⁻¹) * (g u * stdGaussianKernel σ (increment β j) x u)) := by
            apply integral_finset_sum
            intro j _
            exact ((integrable_g_mul_stdGaussianKernel hσ (increment β j) hg_meas hg_bound x).const_mul
              (σ⁻¹)).const_mul (y j)
      _ = ∑ j : Fin d, y j * ((σ⁻¹) * kernelConv σ (increment β j) g x) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [integral_const_mul, integral_const_mul]
            simp [kernelConv, mul_assoc]
  have hmain' := hmain.2
  rw [hint] at hmain'
  simpa [kernelConv] using hmain'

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

lemma seqDeriv_append_singleton {d : ℕ} (l : List (Fin d)) (j : Fin d) (f : Vec d → ℝ) :
    seqDeriv (l ++ [j]) f = coordDeriv j (seqDeriv l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, seqDeriv]
    exact ih (coordDeriv k f)

lemma seqDeriv_gaussianConv_eq_kernelConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) :
    seqDeriv l (gaussianConv σ g) =
      fun x => (σ⁻¹) ^ (d + l.length) * kernelConv σ (seqCount l) g x := by
  funext x
  rw [seqDeriv_gaussianConv hσ hg_meas hg_bound l x]
  have hker := kernelConv_eq_gaussianHermiteE hσ hg_meas hg_bound (seqCount l) x
  have hE : gaussianHermiteE σ g (seqCount l) x =
      (σ⁻¹) ^ d * kernelConv σ (seqCount l) g x := by
    have hpow : (σ⁻¹) ^ d * σ ^ d = 1 := by
      rw [← mul_pow]
      simp [hσ.ne']
    calc
      gaussianHermiteE σ g (seqCount l) x
          = (σ⁻¹) ^ d * (σ ^ d * gaussianHermiteE σ g (seqCount l) x) := by
            rw [← mul_assoc, hpow, one_mul]
      _ = (σ⁻¹) ^ d * kernelConv σ (seqCount l) g x := by rw [← hker]
  rw [hE]
  rw [← mul_assoc, ← pow_add, Nat.add_comm l.length d]

lemma hasDerivAt_seqDeriv_gaussianConv_vec_zero {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) (y x : Vec d) :
    HasDerivAt (fun t : ℝ => seqDeriv l (gaussianConv σ g) (x + t • y))
      (∑ j : Fin d, y j * seqDeriv (l ++ [j]) (gaussianConv σ g) x) 0 := by
  let c : ℝ := (σ⁻¹) ^ (d + l.length)
  have hfun : (fun t : ℝ => seqDeriv l (gaussianConv σ g) (x + t • y)) =
      fun t : ℝ => c * kernelConv σ (seqCount l) g (x + t • y) := by
    funext t
    exact congrFun (seqDeriv_gaussianConv_eq_kernelConv hσ hg_meas hg_bound l) _
  have hkernel := hasDerivAt_kernelConv_vec hσ hg_meas hg_bound (seqCount l) y x
  have hscaled := hkernel.const_mul c
  rw [hfun]
  convert hscaled using 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hseq : seqDeriv (l ++ [j]) (gaussianConv σ g) x =
        (σ⁻¹) ^ (d + (l ++ [j]).length) * kernelConv σ (seqCount (l ++ [j])) g x := by
      exact congrFun (seqDeriv_gaussianConv_eq_kernelConv hσ hg_meas hg_bound (l ++ [j])) x
    have hlen : (l ++ [j]).length = l.length + 1 := by simp
    have hcount : seqCount (l ++ [j]) = increment (seqCount l) j := by
      simp only [seqCount, incrementBy_append]
      rfl
    rw [hseq, hlen, hcount, pow_add]
    simp only [pow_one, c]
    ring

lemma hasDerivAt_seqDeriv_gaussianConv_vec {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) (y x : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => seqDeriv l (gaussianConv σ g) (x + s • y))
      (∑ j : Fin d, y j * seqDeriv (l ++ [j]) (gaussianConv σ g) (x + t • y)) t := by
  let xt : Vec d := x + t • y
  have hbase := hasDerivAt_seqDeriv_gaussianConv_vec_zero hσ hg_meas hg_bound l y xt
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.comp_of_eq t hbase hshift (by ring : (0 : ℝ) = t - t)
  have hcomp' : HasDerivAt
      (fun s : ℝ => seqDeriv l (gaussianConv σ g) (xt + (s - t) • y))
      (∑ j : Fin d, y j * seqDeriv (l ++ [j]) (gaussianConv σ g) xt) t := by
    simpa [Function.comp_def, mul_one] using hcomp
  have hfun : (fun s : ℝ => seqDeriv l (gaussianConv σ g) (xt + (s - t) • y)) =
      fun s : ℝ => seqDeriv l (gaussianConv σ g) (x + s • y) := by
    funext s
    have hv : xt + (s - t) • y = x + s • y := by
      simp only [xt, sub_smul]
      abel
    rw [hv]
  rw [hfun] at hcomp'
  simpa [xt] using hcomp'

def finSeqWeight {d r : ℕ} (y : Vec d) (s : Fin r → Fin d) : ℝ :=
  ∏ i : Fin r, y (s i)

lemma ofFn_fin_snoc {d r : ℕ} (s : Fin r → Fin d) (j : Fin d) :
    List.ofFn (Fin.snoc s j) = List.ofFn s ++ [j] := by
  rw [Fin.snoc_eq_append, List.ofFn_fin_append]
  simp

lemma finSeqWeight_snoc {d r : ℕ} (y : Vec d) (s : Fin r → Fin d) (j : Fin d) :
    finSeqWeight y (Fin.snoc s j) = finSeqWeight y s * y j := by
  unfold finSeqWeight
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

def finSeqSnocEquiv (d r : ℕ) :
    ((Fin r → Fin d) × Fin d) ≃ (Fin (r + 1) → Fin d) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i : Fin r => f i.castSucc, f (Fin.last r))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · simp

lemma iteratedDeriv_seqDeriv_gaussianConv_line {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) (y x : Vec d) (t : ℝ) (r : ℕ) :
    iteratedDeriv r (fun s : ℝ => seqDeriv l (gaussianConv σ g) (x + s • y)) t =
      ∑ s : Fin r → Fin d, finSeqWeight y s *
        seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + t • y) := by
  induction r generalizing t with
  | zero =>
    simp [finSeqWeight]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv r (fun s : ℝ =>
        seqDeriv l (gaussianConv σ g) (x + s • y)) =
        fun u : ℝ => ∑ s : Fin r → Fin d, finSeqWeight y s *
          seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + u • y) := by
      funext u
      exact ih u
    rw [hEq]
    have hderiv : HasDerivAt
        (fun u : ℝ => ∑ s : Fin r → Fin d, finSeqWeight y s *
          seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + u • y))
        (∑ s : Fin r → Fin d, finSeqWeight y s *
          ∑ j : Fin d, y j * seqDeriv ((l ++ List.ofFn s) ++ [j]) (gaussianConv σ g)
            (x + t • y)) t := by
      apply HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin r → Fin d)))
      intro s _
      have hbase := hasDerivAt_seqDeriv_gaussianConv_vec hσ hg_meas hg_bound
        (l ++ List.ofFn s) y x t
      exact hbase.const_mul (finSeqWeight y s)
    rw [hderiv.deriv]
    let e := finSeqSnocEquiv d r
    calc
      (∑ s : Fin r → Fin d, finSeqWeight y s *
          ∑ j : Fin d, y j * seqDeriv ((l ++ List.ofFn s) ++ [j]) (gaussianConv σ g)
            (x + t • y))
          = ∑ p : (Fin r → Fin d) × Fin d, finSeqWeight y p.1 *
              (y p.2 * seqDeriv ((l ++ List.ofFn p.1) ++ [p.2])
                (gaussianConv σ g) (x + t • y)) := by
            rw [Fintype.sum_prod_type]
            apply Fintype.sum_congr
            intro s
            rw [Finset.mul_sum]
      _ = ∑ s' : Fin (r + 1) → Fin d, finSeqWeight y s' *
            seqDeriv (l ++ List.ofFn s') (gaussianConv σ g) (x + t • y) := by
            apply Fintype.sum_equiv e
            intro p
            rcases p with ⟨s, j⟩
            simp only [e, finSeqSnocEquiv, Equiv.coe_fn_mk]
            rw [finSeqWeight_snoc, ofFn_fin_snoc, List.append_assoc]
            ring

lemma continuous_seqDeriv_gaussianConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) :
    Continuous (seqDeriv l (gaussianConv σ g)) := by
  rw [seqDeriv_gaussianConv_eq_kernelConv hσ hg_meas hg_bound l]
  exact continuous_const.mul (continuous_kernelConv hσ hg_meas hg_bound (seqCount l))

lemma contDiff_seqDeriv_gaussianConv_line {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) (y x : Vec d) (n : ℕ) :
    ContDiff ℝ n (fun s : ℝ => seqDeriv l (gaussianConv σ g) (x + s • y)) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro m hm
    have hfun : iteratedDeriv m (fun s : ℝ =>
        seqDeriv l (gaussianConv σ g) (x + s • y)) =
        fun t : ℝ => ∑ s : Fin m → Fin d, finSeqWeight y s *
          seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + t • y) := by
      funext t
      exact iteratedDeriv_seqDeriv_gaussianConv_line hσ hg_meas hg_bound l y x t m
    rw [hfun]
    apply continuous_finset_sum
    intro s _
    have hcont_x : Continuous (seqDeriv (l ++ List.ofFn s) (gaussianConv σ g)) :=
      continuous_seqDeriv_gaussianConv hσ hg_meas hg_bound _
    exact continuous_const.mul (hcont_x.comp (by fun_prop : Continuous (fun t : ℝ => x + t • y)))
  · intro m hm
    have hfun : iteratedDeriv m (fun s : ℝ =>
        seqDeriv l (gaussianConv σ g) (x + s • y)) =
        fun t : ℝ => ∑ s : Fin m → Fin d, finSeqWeight y s *
          seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + t • y) := by
      funext t
      exact iteratedDeriv_seqDeriv_gaussianConv_line hσ hg_meas hg_bound l y x t m
    rw [hfun]
    have hsum : Differentiable ℝ (∑ s : Fin m → Fin d, fun t : ℝ =>
        finSeqWeight y s * seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + t • y)) := by
      apply Differentiable.sum (u := (Finset.univ : Finset (Fin m → Fin d)))
      intro s _
      have hline : Differentiable ℝ (fun t : ℝ =>
          seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + t • y)) := by
        intro t
        exact (hasDerivAt_seqDeriv_gaussianConv_vec hσ hg_meas hg_bound
          (l ++ List.ofFn s) y x t).differentiableAt
      exact hline.const_mul (finSeqWeight y s)
    have hsum_fun : (∑ s : Fin m → Fin d, fun t : ℝ =>
        finSeqWeight y s * seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + t • y)) =
        fun t : ℝ => ∑ s : Fin m → Fin d, finSeqWeight y s *
          seqDeriv (l ++ List.ofFn s) (gaussianConv σ g) (x + t • y) := by
      funext t
      simp only [Finset.sum_apply]
    rw [hsum_fun] at hsum
    exact hsum

lemma degree_increment {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    degree (increment α j) = degree α + 1 := by
  unfold degree increment
  rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
  have hsum : α j + ∑ x ∈ (Finset.univ : Finset (Fin d)).erase j, α x =
      ∑ x, α x :=
    Finset.add_sum_erase (Finset.univ : Finset (Fin d)) α (Finset.mem_univ j)
  simp only [Finset.erase_eq] at hsum ⊢
  omega

lemma degree_pred {d : ℕ} (β : Fin d → ℕ) (j : Fin d) (hj : β j ≠ 0) :
    degree (Function.update β j (β j - 1)) + 1 = degree β := by
  unfold degree
  rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
  have hsum : β j + ∑ x ∈ (Finset.univ : Finset (Fin d)).erase j, β x =
      ∑ x, β x :=
    Finset.add_sum_erase (Finset.univ : Finset (Fin d)) β (Finset.mem_univ j)
  simp only [Finset.erase_eq] at hsum ⊢
  have hjpos : 0 < β j := Nat.pos_of_ne_zero hj
  omega

lemma alphaFactorial_pred_mul {d : ℕ} (β : Fin d → ℕ) (j : Fin d) (hj : β j ≠ 0) :
    alphaFactorial (Function.update β j (β j - 1)) * β j = alphaFactorial β := by
  have hjpos : 0 < β j := Nat.pos_of_ne_zero hj
  have hβ : β j - 1 + 1 = β j := Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)
  have hfacj : (β j - 1).factorial * β j = (β j).factorial := by
    calc
      (β j - 1).factorial * β j
          = (β j - 1).factorial * (β j - 1 + 1) := by rw [hβ]
      _ = (β j - 1 + 1).factorial := by rw [Nat.factorial_succ, mul_comm]
      _ = (β j).factorial := by rw [hβ]
  have hfun : (fun x => (Function.update β j (β j - 1) x).factorial) =
      Function.update (fun x => (β x).factorial) j ((β j - 1).factorial) := by
    funext x
    by_cases hxj : x = j
    · subst hxj
      simp [Function.update_apply]
    · simp [Function.update_apply, hxj]
  have hprod := Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
    (fun k => (β k).factorial) (Finset.mem_univ j)
  simp only [Finset.erase_eq] at hprod
  unfold alphaFactorial
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ j)]
  calc
    ((β j - 1).factorial * ∏ x ∈ (Finset.univ : Finset (Fin d)) \ {j},
        (β x).factorial) * β j
        = ((β j - 1).factorial * β j) * ∏ x ∈ (Finset.univ : Finset (Fin d)) \ {j},
            (β x).factorial := by ring
    _ = (β j).factorial * ∏ x ∈ (Finset.univ : Finset (Fin d)) \ {j},
          (β x).factorial := by rw [hfacj]
    _ = ∏ x, (β x).factorial := hprod

lemma alphaFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < alphaFactorial α := by
  unfold alphaFactorial
  exact Nat.prod_factorial_pos Finset.univ α

lemma increment_update_pred {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    Function.update (increment α j) j ((increment α j) j - 1) = α := by
  funext x
  by_cases hxj : x = j
  · subst hxj
    simp [increment, Function.update_apply]
  · simp [increment, Function.update_apply, hxj]

noncomputable def incPredEquiv (d m : ℕ) :
    (({α : Fin d → ℕ // α ∈ Finset.finAntidiagonal d m} × Fin d) ≃
      (Σ β : {β : Fin d → ℕ // β ∈ Finset.finAntidiagonal d (m + 1)},
        {j : Fin d // β.1 j ≠ 0})) where
  toFun p := by
    let β : Fin d → ℕ := increment p.1.1 p.2
    have hmem : β ∈ Finset.finAntidiagonal d (m + 1) := by
      rw [Finset.mem_finAntidiagonal]
      have hα : degree p.1.1 = m := Finset.mem_finAntidiagonal.mp p.1.2
      have h := degree_increment p.1.1 p.2
      simpa [β, hα] using h
    have hpos : β p.2 ≠ 0 := by
      simp [β, increment]
    exact ⟨⟨β, hmem⟩, ⟨p.2, hpos⟩⟩
  invFun q := by
    let β := q.1.1
    let j := q.2.1
    have hj : β j ≠ 0 := q.2.2
    let α : Fin d → ℕ := Function.update β j (β j - 1)
    have hmem : α ∈ Finset.finAntidiagonal d m := by
      rw [Finset.mem_finAntidiagonal]
      have hβ : degree β = m + 1 := Finset.mem_finAntidiagonal.mp q.1.2
      have h := degree_pred β j hj
      change degree (Function.update β j (β j - 1)) = m
      omega
    exact (⟨α, hmem⟩, j)
  left_inv p := by
    rcases p with ⟨⟨α, hα⟩, j⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases hxj : x = j
      · subst hxj
        simp [increment, Function.update_apply]
      · simp [increment, Function.update_apply, hxj]
    · rfl
  right_inv q := by
    rcases q with ⟨⟨β, hβ⟩, ⟨j, hj⟩⟩
    have hβjpos : 0 < β j := Nat.pos_of_ne_zero hj
    have hsubadd : β j - 1 + 1 = β j := Nat.sub_add_cancel (Nat.succ_le_of_lt hβjpos)
    have hfun : increment (Function.update β j (β j - 1)) j = β := by
      funext x
      by_cases hxj : x = j
      · subst hxj
        simp [increment, Function.update_apply, hsubadd]
      · simp [increment, Function.update_apply, hxj]
    apply Sigma.ext (Subtype.ext hfun)
    · rw [Subtype.heq_iff_coe_eq
        (p := fun x : Fin d => increment (Function.update β j (β j - 1)) j x ≠ 0)
        (q := fun x : Fin d => β x ≠ 0) (fun x => by rw [hfun])]

lemma sum_increment_weighted {d m : ℕ} (F : (Fin d → ℕ) → ℝ) :
    (∑ α ∈ Finset.finAntidiagonal d m, ∑ j : Fin d,
      ((m.factorial : ℝ) / (alphaFactorial α : ℝ)) * F (increment α j)) =
    ∑ β ∈ Finset.finAntidiagonal d (m + 1),
      (((m + 1).factorial : ℝ) / (alphaFactorial β : ℝ)) * F β := by
  let A := Finset.finAntidiagonal d m
  let B := Finset.finAntidiagonal d (m + 1)
  let e := incPredEquiv d m
  have hstep1 :
      (∑ α : {α : Fin d → ℕ // α ∈ A}, ∑ j : Fin d,
        ((m.factorial : ℝ) / (alphaFactorial α.1 : ℝ)) * F (increment α.1 j)) =
      ∑ p : ({α : Fin d → ℕ // α ∈ A} × Fin d),
        ((m.factorial : ℝ) / (alphaFactorial p.1.1 : ℝ)) * F (increment p.1.1 p.2) := by
    rw [Fintype.sum_prod_type]
  have hstep2 :
      (∑ p : ({α : Fin d → ℕ // α ∈ A} × Fin d),
        ((m.factorial : ℝ) / (alphaFactorial p.1.1 : ℝ)) * F (increment p.1.1 p.2)) =
      ∑ q : (Σ β : {β : Fin d → ℕ // β ∈ B}, {j : Fin d // β.1 j ≠ 0}),
        ((m.factorial : ℝ) /
          (alphaFactorial (Function.update q.1.1 q.2.1 (q.1.1 q.2.1 - 1)) : ℝ)) * F q.1.1 := by
    apply Fintype.sum_equiv e
    intro p
    simp [e, incPredEquiv, A, B, increment_update_pred]
  have hstep3 :
      (∑ q : (Σ β : {β : Fin d → ℕ // β ∈ B}, {j : Fin d // β.1 j ≠ 0}),
        ((m.factorial : ℝ) /
          (alphaFactorial (Function.update q.1.1 q.2.1 (q.1.1 q.2.1 - 1)) : ℝ)) * F q.1.1) =
      ∑ β : {β : Fin d → ℕ // β ∈ B},
        ∑ j : {j : Fin d // β.1 j ≠ 0},
          ((m.factorial : ℝ) /
            (alphaFactorial (Function.update β.1 j.1 (β.1 j.1 - 1)) : ℝ)) * F β.1 := by
    rw [Fintype.sum_sigma]
  calc
    (∑ α ∈ Finset.finAntidiagonal d m, ∑ j : Fin d,
      ((m.factorial : ℝ) / (alphaFactorial α : ℝ)) * F (increment α j))
        = ∑ α : {α : Fin d → ℕ // α ∈ A}, ∑ j : Fin d,
            ((m.factorial : ℝ) / (alphaFactorial α.1 : ℝ)) * F (increment α.1 j) := by
          exact Finset.sum_subtype A (fun α => Iff.rfl) (fun α =>
            ∑ j : Fin d,
              ((m.factorial : ℝ) / (alphaFactorial α : ℝ)) * F (increment α j))
    _ = ∑ p : ({α : Fin d → ℕ // α ∈ A} × Fin d),
          ((m.factorial : ℝ) / (alphaFactorial p.1.1 : ℝ)) * F (increment p.1.1 p.2) := hstep1
    _ = ∑ q : (Σ β : {β : Fin d → ℕ // β ∈ B}, {j : Fin d // β.1 j ≠ 0}),
          ((m.factorial : ℝ) /
            (alphaFactorial (Function.update q.1.1 q.2.1 (q.1.1 q.2.1 - 1)) : ℝ)) * F q.1.1 := hstep2
    _ = ∑ β : {β : Fin d → ℕ // β ∈ B},
          ∑ j : {j : Fin d // β.1 j ≠ 0},
            ((m.factorial : ℝ) /
              (alphaFactorial (Function.update β.1 j.1 (β.1 j.1 - 1)) : ℝ)) * F β.1 := hstep3
    _ = ∑ β ∈ Finset.finAntidiagonal d (m + 1),
          (((m + 1).factorial : ℝ) / (alphaFactorial β : ℝ)) * F β := by
        have hbase :
            (∑ β : {β : Fin d → ℕ // β ∈ Finset.finAntidiagonal d (m + 1)},
              ∑ j : {j : Fin d // β.1 j ≠ 0},
                ((m.factorial : ℝ) /
                  (alphaFactorial (Function.update β.1 j.1 (β.1 j.1 - 1)) : ℝ)) * F β.1) =
            ∑ β ∈ Finset.finAntidiagonal d (m + 1),
              ∑ j : {j : Fin d // β j ≠ 0},
                ((m.factorial : ℝ) /
                  (alphaFactorial (Function.update β j (β j - 1)) : ℝ)) * F β := by
          exact (Finset.sum_subtype (Finset.finAntidiagonal d (m + 1)) (fun β => Iff.rfl) (fun β =>
            ∑ j : {j : Fin d // β j ≠ 0},
              ((m.factorial : ℝ) /
                (alphaFactorial (Function.update β j (β j - 1)) : ℝ)) * F β)).symm
        rw [hbase]
        apply Finset.sum_congr rfl
        intro β hβ
        have hβsum : degree β = m + 1 := by
          simpa [degree, Finset.mem_finAntidiagonal] using hβ
        have hinner :
            (∑ j : {j : Fin d // β j ≠ 0},
              ((m.factorial : ℝ) /
                (alphaFactorial (Function.update β j.1 (β j.1 - 1)) : ℝ)) * F β) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => β j ≠ 0),
              ((m.factorial : ℝ) /
                (alphaFactorial (Function.update β j (β j - 1)) : ℝ)) * F β := by
          simpa using (Finset.sum_subtype_eq_sum_filter
            (s := (Finset.univ : Finset (Fin d)))
            (f := fun j : Fin d =>
              ((m.factorial : ℝ) /
                (alphaFactorial (Function.update β j (β j - 1)) : ℝ)) * F β)
            (p := fun j : Fin d => β j ≠ 0))
        rw [hinner]
        have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin d => β j ≠ 0),
            ((m.factorial : ℝ) /
                (alphaFactorial (Function.update β j (β j - 1)) : ℝ)) * F β =
            (m.factorial : ℝ) * (β j : ℝ) / (alphaFactorial β : ℝ) * F β := by
          intro j hj
          have hjne : β j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hfac := alphaFactorial_pred_mul β j hjne
          have hfacpos : (0 : ℝ) < (alphaFactorial β : ℝ) := by exact_mod_cast alphaFactorial_pos β
          have hpredpos : (0 : ℝ) < (alphaFactorial (Function.update β j (β j - 1)) : ℝ) := by
            exact_mod_cast alphaFactorial_pos _
          have hjpos : (0 : ℝ) < (β j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hjne
          have hfacR : (alphaFactorial (Function.update β j (β j - 1)) : ℝ) * (β j : ℝ) =
              (alphaFactorial β : ℝ) := by exact_mod_cast hfac
          have hcoef : (m.factorial : ℝ) /
                (alphaFactorial (Function.update β j (β j - 1)) : ℝ) =
              (m.factorial : ℝ) * (β j : ℝ) / (alphaFactorial β : ℝ) := by
            rw [← hfacR]
            field_simp [hpredpos.ne', hjpos.ne']
          rw [hcoef]
        rw [Finset.sum_congr rfl hterm]
        rw [← Finset.sum_mul]
        have hsumj : (∑ j ∈ Finset.univ.filter (fun j : Fin d => β j ≠ 0), β j) = m + 1 := by
          rw [Finset.sum_filter]
          calc
            (∑ j : Fin d, if β j ≠ 0 then β j else 0) = ∑ j : Fin d, β j := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hj0 : β j = 0
              · simp [hj0]
              · simp [hj0]
            _ = m + 1 := hβsum
        have hfacpos : (0 : ℝ) < (alphaFactorial β : ℝ) := by exact_mod_cast alphaFactorial_pos β
        have hsumcoef :
            (∑ j ∈ Finset.univ.filter (fun j : Fin d => β j ≠ 0),
              (m.factorial : ℝ) * (β j : ℝ) / (alphaFactorial β : ℝ)) =
            ((m + 1).factorial : ℝ) / (alphaFactorial β : ℝ) := by
          calc
            (∑ j ∈ Finset.univ.filter (fun j : Fin d => β j ≠ 0),
                (m.factorial : ℝ) * (β j : ℝ) / (alphaFactorial β : ℝ))
                = (m.factorial : ℝ) / (alphaFactorial β : ℝ) *
                    ∑ j ∈ Finset.univ.filter (fun j : Fin d => β j ≠ 0), (β j : ℝ) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  ring
            _ = (m.factorial : ℝ) / (alphaFactorial β : ℝ) * (m + 1 : ℝ) := by
                  have hsumjR :
                      (∑ j ∈ Finset.univ.filter (fun j : Fin d => β j ≠ 0), (β j : ℝ)) =
                      (m + 1 : ℝ) := by exact_mod_cast hsumj
                  rw [hsumjR]
            _ = ((m + 1).factorial : ℝ) / (alphaFactorial β : ℝ) := by
                  rw [Nat.factorial_succ]
                  push_cast
                  field_simp [hfacpos.ne']
        rw [hsumcoef]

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

/-- The discrepancy term `Δ(s)` from the paper. -/
def Delta (n d k : ℕ) (δbar : (Fin d → ℕ) → ℝ) (s : ℝ) : ℝ :=
  ((n : ℝ) / 2) * Real.sqrt
    (∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
      (δbar α) ^ 2 * s ^ (2 * ℓ) / (alphaFactorial α : ℝ))

/-- The homogenization term `Γ_η(s)` from the paper. -/
def Gamma (n d k m : ℕ) (γ s η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Fin n → Ω → Vec d) (kell : ℕ → ℕ) : ℝ :=
  ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k,
    ((2 * s) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
      (betaBar μ p X Y (kell ℓ) γ + beta μ p (X i) (Y i) (kell ℓ) γ) *
      Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (delta μ (X i) (Y i) α) ^ 2 / (alphaFactorial α : ℝ))

/-- The dimension-dependent Gaussian-norm function `φ_{p,d}(t)`. -/
def phi (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (t : ℝ) : ℝ :=
  if p = ⊤ then Real.sqrt (2 * Real.log (2 * d)) + t
  else if p < 2 then
    (Real.sqrt p.toReal * d ^ (1 / p.toReal) + d ^ (1 / p.toReal - 1 / 2) * t)
  else
    (Real.sqrt p.toReal * d ^ (1 / p.toReal) + t)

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
    unfold delta HigherOrderYurinskii.moment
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
  have hbeta_eval : (HigherOrderYurinskii.beta μ p Xi Yi ℓ 0) ^ 2 = (EX + EY) ^ 2 / (ℓ.factorial : ℝ) := by
    unfold HigherOrderYurinskii.beta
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

section HigherOrderCore

noncomputable section

/-- Coordinatewise sum of multi-indices. -/
def madd {d : ℕ} (α β : Fin d → ℕ) : Fin d → ℕ := fun j => α j + β j

lemma degree_madd {d : ℕ} (α β : Fin d → ℕ) :
    degree (madd α β) = degree α + degree β := by
  unfold degree madd
  rw [Finset.sum_add_distrib]

lemma degree_zero_eq_zero_of_sum_zero {d : ℕ} {α : Fin d → ℕ} (h : degree α = 0) :
    α = 0 := by
  funext j
  have hzero : α j = 0 := by
    unfold degree at h
    have hle : α j ≤ ∑ i, α i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j)
    omega
  simpa using hzero

lemma seqCount_append {d : ℕ} (l₁ l₂ : List (Fin d)) :
    seqCount (l₁ ++ l₂) = incrementBy (seqCount l₁) l₂ := by
  unfold seqCount
  rw [incrementBy_append]

lemma seqCount_append_singleton {d : ℕ} (l : List (Fin d)) (j : Fin d) :
    seqCount (l ++ [j]) = increment (seqCount l) j := by
  rw [seqCount_append]
  rfl

lemma degree_incrementBy {d : ℕ} (β : Fin d → ℕ) (l : List (Fin d)) :
    degree (incrementBy β l) = degree β + l.length := by
  induction l generalizing β with
  | nil => simp [incrementBy]
  | cons j js ih =>
    simp only [incrementBy, List.length_cons, ih]
    rw [degree_increment]
    omega

lemma degree_seqCount {d : ℕ} (l : List (Fin d)) :
    degree (seqCount l) = l.length := by
  simpa [seqCount, degree] using degree_incrementBy (0 : Fin d → ℕ) l

lemma increment_pred_eq_of_ne_zero {d : ℕ} (α : Fin d → ℕ) (j : Fin d) (hj : α j ≠ 0) :
    increment (Function.update α j (α j - 1)) j = α := by
  funext x
  by_cases hxj : x = j
  · rw [hxj]
    have hpos : 0 < α j := Nat.pos_of_ne_zero hj
    have hsub : α j - 1 + 1 = α j := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
    simp [increment, Function.update_apply, hsub]
  · simp [increment, Function.update_apply, hxj]

lemma exists_list_seqCount {d : ℕ} (α : Fin d → ℕ) :
    ∃ l : List (Fin d), seqCount l = α ∧ l.length = degree α := by
  induction hdeg : degree α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases hzero : degree α = 0
    · have hα0 : α = 0 := degree_zero_eq_zero_of_sum_zero hzero
      have hn0 : n = 0 := by omega
      exact ⟨[], by simp [seqCount, incrementBy, hα0], by simp [hn0]⟩
    · have hpos : 0 < degree α := Nat.pos_of_ne_zero hzero
      have hex : ∃ j, α j ≠ 0 := by
        by_contra h
        push_neg at h
        have : degree α = 0 := by
          unfold degree
          simp [h]
        exact hzero this
      rcases hex with ⟨j, hj⟩
      let β : Fin d → ℕ := Function.update α j (α j - 1)
      have hdegβ : degree β + 1 = degree α := degree_pred α j hj
      have hlt : degree β < n := by omega
      obtain ⟨l, hlcount, hllen⟩ := ih (degree β) hlt β rfl
      refine ⟨l ++ [j], ?_, ?_⟩
      · rw [seqCount_append_singleton, hlcount]
        exact increment_pred_eq_of_ne_zero α j hj
      · simp only [List.length_append, List.length_singleton, hllen]
        omega

/-- Multi-index derivative of a Gaussian convolution, normalized by `σ^{-|α|}`. -/
def mdDeriv {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (α : Fin d → ℕ) (x : Vec d) : ℝ :=
  (σ⁻¹) ^ (degree α) * gaussianHermiteE σ g α x

lemma seqDeriv_gaussianConv_eq_mdDeriv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (l : List (Fin d)) (x : Vec d) :
    seqDeriv l (gaussianConv σ g) x = mdDeriv σ g (seqCount l) x := by
  rw [seqDeriv_gaussianConv hσ hg_meas hg_bound l x]
  unfold mdDeriv
  rw [degree_seqCount]

lemma mdDeriv_zero_eq_gaussianConv {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (x : Vec d) :
    mdDeriv σ g (0 : Fin d → ℕ) x = gaussianConv σ g x := by
  unfold mdDeriv gaussianHermiteE gaussianConv
  simp [degree, alphaFactorial, multHermite_zero]

end

end HigherOrderCore

section MultiIndexCalculus

noncomputable section

lemma monomial_increment {d : ℕ} (α : Fin d → ℕ) (j : Fin d) (y : Vec d) :
    monomial (increment α j) y = monomial α y * y j := by
  have hfun : (fun k : Fin d => y k ^ Function.update α j (α j + 1) k) =
      Function.update (fun k : Fin d => y k ^ α k) j (y j ^ (α j + 1)) := by
    funext k
    by_cases hkj : k = j
    · subst hkj
      simp [Function.update_apply]
    · simp [Function.update_apply, hkj]
  unfold monomial increment
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ j)]
  have hprod := Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
    (fun k => y k ^ α k) (Finset.mem_univ j)
  simp only [Finset.erase_eq] at hprod
  rw [← hprod, pow_succ]
  ring

lemma finAntidiagonal_zero_eq {d : ℕ} :
    Finset.finAntidiagonal d 0 = ({0} : Finset (Fin d → ℕ)) := by
  ext α
  simp only [Finset.mem_finAntidiagonal, Finset.mem_singleton]
  constructor
  · intro h
    funext j
    have hj := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    simpa using hj
  · intro h
    subst h
    simp

lemma hasDerivAt_mdDeriv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (α : Fin d → ℕ) (y x : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mdDeriv σ g α (x + s • y))
      (∑ j : Fin d, y j * mdDeriv σ g (increment α j) (x + t • y)) t := by
  let hEx := exists_list_seqCount α
  let l : List (Fin d) := Classical.choose hEx
  have hl_spec := Classical.choose_spec hEx
  have hl_count : seqCount l = α := hl_spec.1
  have hbase := hasDerivAt_seqDeriv_gaussianConv_vec hσ hg_meas hg_bound l y x t
  have hfun : (fun s : ℝ => seqDeriv l (gaussianConv σ g) (x + s • y)) =
      fun s : ℝ => mdDeriv σ g α (x + s • y) := by
    funext s
    rw [seqDeriv_gaussianConv_eq_mdDeriv hσ hg_meas hg_bound l, hl_count]
  rw [hfun] at hbase
  convert hbase using 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [seqDeriv_gaussianConv_eq_mdDeriv hσ hg_meas hg_bound (l ++ [j])]
  rw [seqCount_append_singleton, hl_count]

def polyDeriv {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (r : ℕ) (x y : Vec d) : ℝ :=
  ∑ α ∈ Finset.finAntidiagonal d r,
    ((r.factorial : ℝ) / (alphaFactorial α : ℝ)) * monomial α y * mdDeriv σ g α x

lemma hasDerivAt_polyDeriv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (r : ℕ) (y x : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => polyDeriv σ g r (x + s • y) y)
      (polyDeriv σ g (r + 1) (x + t • y) y) t := by
  unfold polyDeriv
  have hsum : HasDerivAt (fun s : ℝ =>
      ∑ α ∈ Finset.finAntidiagonal d r,
        ((r.factorial : ℝ) / (alphaFactorial α : ℝ)) * monomial α y *
          mdDeriv σ g α (x + s • y))
      (∑ α ∈ Finset.finAntidiagonal d r,
        ((r.factorial : ℝ) / (alphaFactorial α : ℝ)) * monomial α y *
          ∑ j : Fin d, y j * mdDeriv σ g (increment α j) (x + t • y)) t := by
    apply HasDerivAt.fun_sum (u := Finset.finAntidiagonal d r)
    intro α _
    exact (hasDerivAt_mdDeriv hσ hg_meas hg_bound α y x t).const_mul _
  convert hsum using 1
  symm
  calc
      (∑ α ∈ Finset.finAntidiagonal d r,
        ((r.factorial : ℝ) / (alphaFactorial α : ℝ)) * monomial α y *
          ∑ j : Fin d, y j * mdDeriv σ g (increment α j) (x + t • y))
          = ∑ α ∈ Finset.finAntidiagonal d r, ∑ j : Fin d,
              ((r.factorial : ℝ) / (alphaFactorial α : ℝ)) *
                monomial (increment α j) y * mdDeriv σ g (increment α j) (x + t • y) := by
            apply Finset.sum_congr rfl
            intro α _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [monomial_increment]
            ring
      _ = ∑ β ∈ Finset.finAntidiagonal d (r + 1),
              (((r + 1).factorial : ℝ) / (alphaFactorial β : ℝ)) *
                monomial β y * mdDeriv σ g β (x + t • y) := by
            simpa [mul_assoc] using (sum_increment_weighted
              (F := fun β => monomial β y * mdDeriv σ g β (x + t • y)))

lemma iteratedDeriv_gaussianConv_eq_polyDeriv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (r : ℕ) (x y : Vec d) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ => gaussianConv σ g (x + s • y)) t =
      polyDeriv σ g r (x + t • y) y := by
  induction r generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, polyDeriv, finAntidiagonal_zero_eq, Finset.sum_singleton]
    simp [mdDeriv_zero_eq_gaussianConv, alphaFactorial, monomial]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv r (fun s : ℝ => gaussianConv σ g (x + s • y)) =
        fun u : ℝ => polyDeriv σ g r (x + u • y) y := by
      funext u
      exact ih u
    rw [hEq]
    have hderiv := hasDerivAt_polyDeriv hσ hg_meas hg_bound r y x t
    exact hderiv.deriv

end

end MultiIndexCalculus

section TaylorGaussianConv

noncomputable section

lemma polyDeriv_div_factorial {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (r : ℕ)
    (x y : Vec d) :
    polyDeriv σ g r x y / (r.factorial : ℝ) =
      ∑ α ∈ Finset.finAntidiagonal d r,
        monomial α y * mdDeriv σ g α x / (alphaFactorial α : ℝ) := by
  unfold polyDeriv
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro α hα
  have hfacpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hαpos : (0 : ℝ) < (alphaFactorial α : ℝ) := by exact_mod_cast alphaFactorial_pos α
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp [hfacpos.ne', hαpos.ne']

lemma contDiff_gaussianConv_line {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (y x : Vec d) (n : ℕ) :
    ContDiff ℝ n (fun s : ℝ => gaussianConv σ g (x + s • y)) := by
  simpa [seqDeriv] using
    contDiff_seqDeriv_gaussianConv_line hσ hg_meas hg_bound [] y x n

lemma exists_taylor_gaussianConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (k : ℕ) (hk : 0 < k) (x y : Vec d) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      gaussianConv σ g (x + y) - gaussianConv σ g x =
        (∑ r ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d r,
          monomial α y * mdDeriv σ g α x / (alphaFactorial α : ℝ)) +
        (polyDeriv σ g k (x + θ • y) y - polyDeriv σ g k x y) /
          (k.factorial : ℝ) := by
  let F : ℝ → ℝ := fun s => gaussianConv σ g (x + s • y)
  have hcont : ContDiff ℝ k F := contDiff_gaussianConv_line hσ hg_meas hg_bound y x k
  have hx01 : (0 : ℝ) < 1 := by norm_num
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hcontOn : ContDiffOn ℝ (((k - 1 + 1 : ℕ)) : WithTop ℕ∞) F (Set.Icc (0 : ℝ) 1) := by
    rw [hk']
    exact hcont.contDiffOn
  obtain ⟨θ, hθ, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := F) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := k - 1) hx01
    hcontOn
  have hF1 : F 1 = gaussianConv σ g (x + y) := by
    simp [F]
  have hF0 : F 0 = gaussianConv σ g x := by
    simp [F]
  have hT : taylorWithinEval F (k - 1) (Set.Icc (0 : ℝ) 1) 0 1 =
      ∑ m ∈ Finset.range k, (m.factorial : ℝ)⁻¹ * iteratedDeriv m F 0 := by
    rw [taylor_within_apply]
    have hrange : Finset.range ((k - 1) + 1) = Finset.range k := by rw [hk']
    rw [hrange]
    apply Finset.sum_congr rfl
    intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    have hm_le : m ≤ k := le_of_lt hmk
    have hcontm : ContDiffAt ℝ m F 0 :=
      (hcont.of_le (by exact_mod_cast hm_le)).contDiffAt
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc hx01) hcontm (by simp)
    simp [hwithin]
  have hderiv0 : ∀ m, iteratedDeriv m F 0 = polyDeriv σ g m x y := by
    intro m
    simpa [F, zero_smul, add_zero] using
      iteratedDeriv_gaussianConv_eq_polyDeriv hσ hg_meas hg_bound m x y 0
  have hderivθ : iteratedDeriv k F θ = polyDeriv σ g k (x + θ • y) y :=
    iteratedDeriv_gaussianConv_eq_polyDeriv hσ hg_meas hg_bound k x y θ
  have hsum0 : (∑ m ∈ Finset.range k, (m.factorial : ℝ)⁻¹ * iteratedDeriv m F 0) - F 0 =
      ∑ r ∈ Finset.Icc 1 (k - 1),
        ∑ α ∈ Finset.finAntidiagonal d r,
          monomial α y * mdDeriv σ g α x / (alphaFactorial α : ℝ) := by
    have hpoly0 : polyDeriv σ g 0 x y = gaussianConv σ g x := by
      rw [polyDeriv, finAntidiagonal_zero_eq, Finset.sum_singleton]
      simp [mdDeriv_zero_eq_gaussianConv, alphaFactorial, monomial]
    have hrange_split : Finset.range k = insert 0 ((Finset.range k).erase 0) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
      constructor
      · intro hm
        by_cases hm0 : m = 0
        · exact Or.inl hm0
        · exact Or.inr ⟨hm0, hm⟩
      · rintro (rfl | ⟨_, hm⟩)
        · omega
        · exact hm
    rw [hrange_split, Finset.sum_insert (by simp)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, hderiv0 0]
    rw [hpoly0, hF0]
    ring
    have hErase : (Finset.range k).erase 0 = Finset.Icc 1 (k - 1) := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hErase]
    apply Finset.sum_congr rfl
    intro r hr
    have hrpos : 0 < r := by
      have := (Finset.mem_Icc.mp hr).1
      omega
    have hpoly : (r.factorial : ℝ)⁻¹ * iteratedDeriv r F 0 =
        polyDeriv σ g r x y / (r.factorial : ℝ) := by
      rw [hderiv0 r, div_eq_mul_inv, mul_comm]
    rw [hpoly]
    exact polyDeriv_div_factorial σ g r x y
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hknot : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsumIcc : (∑ r ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d r,
        monomial α y * mdDeriv σ g α x / (alphaFactorial α : ℝ)) =
      (∑ r ∈ Finset.Icc 1 (k - 1), ∑ α ∈ Finset.finAntidiagonal d r,
        monomial α y * mdDeriv σ g α x / (alphaFactorial α : ℝ)) +
      polyDeriv σ g k x y / (k.factorial : ℝ) := by
    rw [hIcc, Finset.sum_insert hknot, add_comm]
    congr 1
    exact (polyDeriv_div_factorial σ g k x y).symm
  refine ⟨θ, hθ, ?_⟩
  have hTaylor' : F 1 - F 0 =
      ((∑ m ∈ Finset.range k, (m.factorial : ℝ)⁻¹ * iteratedDeriv m F 0) - F 0) +
        iteratedDeriv k F θ / (k.factorial : ℝ) := by
    rw [hT] at hTaylor
    rw [hk'] at hTaylor
    simp only [sub_zero, one_pow, mul_one] at hTaylor
    linarith
  have hTaylor'' : F 1 - F 0 =
      ((∑ r ∈ Finset.Icc 1 (k - 1), ∑ α ∈ Finset.finAntidiagonal d r,
          monomial α y * mdDeriv σ g α x / (alphaFactorial α : ℝ)) +
        polyDeriv σ g k x y / (k.factorial : ℝ)) +
        (polyDeriv σ g k (x + θ • y) y - polyDeriv σ g k x y) / (k.factorial : ℝ) := by
    rw [hTaylor', hsum0]
    rw [hderivθ]
    ring
  rw [hsumIcc]
  simpa [F, one_smul] using hTaylor''

end

end TaylorGaussianConv

section HermiteDifferenceBounds

noncomputable section

lemma borelSmoothing_translation_bound {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {η γ : ℝ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (A : Set (Vec d)) (x y : Vec d) :
    |borelSmoothing p η A (x + y) - borelSmoothing p η A x| ≤ (pNorm p y / η) ^ γ := by
  let u : ℝ := pNorm p y / η
  have hu_nonneg : 0 ≤ u := div_nonneg (pNorm_nonneg p y) hη.le
  have hlip := borelSmoothing_lipschitz p hη A (x + y) x
  have hdist : pNorm p ((x + y) - x) = pNorm p y := by
    congr 1
    abel
  have hlip' : |borelSmoothing p η A (x + y) - borelSmoothing p η A x| ≤ u := by
    simpa [u, hdist] using hlip
  by_cases hu1 : u ≤ 1
  · have hpow : u ^ (1 : ℝ) ≤ u ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge_of_imp hu_nonneg hu1 hγ1 (by simp)
    have hpow' : u ≤ u ^ γ := by simpa using hpow
    simpa [u] using hlip'.trans hpow'
  · have hu_ge : 1 ≤ u := le_of_not_ge hu1
    have h1 := borelSmoothing_le_one p η hη.le A (x + y)
    have h2 := borelSmoothing_le_one p η hη.le A x
    have n1 := borelSmoothing_nonneg p η A (x + y)
    have n2 := borelSmoothing_nonneg p η A x
    have habs_one : |borelSmoothing p η A (x + y) - borelSmoothing p η A x| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have hpow : 1 ≤ u ^ γ := Real.one_le_rpow hu_ge hγ0.le
    exact habs_one.trans hpow

lemma integrable_mul_multHermite_stdGaussian {d : ℕ} {f : Vec d → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ z, |f z| ≤ M)
    (α : Fin d → ℕ) :
    Integrable (fun z : Vec d => f z * multHermite α z) (stdGaussian d) := by
  have hbase : Integrable (fun z => M * |multHermite α z|) (stdGaussian d) :=
    (integrable_multHermite_stdGaussian α).abs.const_mul M
  refine hbase.mono' (hf_meas.mul (measurable_multHermite α)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hf_bound z) (abs_nonneg _)

lemma abs_integral_mul_multHermite_le {d : ℕ} {f : Vec d → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ z, |f z| ≤ M)
    (α : Fin d → ℕ) :
    |∫ z : Vec d, f z * multHermite α z ∂(stdGaussian d)| ≤
      M * Real.sqrt (alphaFactorial α : ℝ) := by
  let g : Vec d → ℝ := multHermite α
  have hf2_bound : ∀ z, f z ^ 2 ≤ M ^ 2 := by
    intro z
    have h := hf_bound z
    have ha := abs_nonneg (f z)
    nlinarith [sq_abs (f z), sq_nonneg (M - |f z|), sq_nonneg (M + |f z|)]
  have hf2 : Integrable (fun z => f z ^ 2) (stdGaussian d) := by
    refine Integrable.of_bound (μ := stdGaussian d) (C := M ^ 2)
      (hf_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hf2_bound z
  have hg2 := integrable_multHermite_sq_stdGaussian α
  have hg_abs : Integrable (fun z => |g z|) (stdGaussian d) :=
    (integrable_multHermite_stdGaussian α).abs
  have hfg : Integrable (fun z => f z * g z) (stdGaussian d) := by
    refine (hg_abs.const_mul M).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (hf_meas.mul (measurable_multHermite α)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf_bound z) (abs_nonneg _)
  have hcs := integral_mul_sq_le_sqrt_mul_sqrt hf2 hg2 hfg
  have h_int_f : ∫ z, f z ^ 2 ∂(stdGaussian d) ≤ M ^ 2 := by
    have hconst : Integrable (fun _ : Vec d => M ^ 2) (stdGaussian d) := integrable_const _
    calc
      ∫ z, f z ^ 2 ∂(stdGaussian d) ≤ ∫ _z : Vec d, M ^ 2 ∂(stdGaussian d) := by
        apply integral_mono hf2 hconst
        intro z
        exact hf2_bound z
      _ = M ^ 2 := by simp
  have hsqrt_f : Real.sqrt (∫ z, f z ^ 2 ∂(stdGaussian d)) ≤ M := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact hM
    · nlinarith [sq_nonneg M]
  have h_int_h : ∫ z, g z ^ 2 ∂(stdGaussian d) = (alphaFactorial α : ℝ) := by
    have hsq : (fun z : Vec d => g z ^ 2) =
        fun z => multHermite α z * multHermite α z := by
      funext z
      simp [g, sq]
    rw [hsq]
    simpa [g] using multHermite_orthonormal α α
  have hnorm_h : Real.sqrt (∫ z, g z ^ 2 ∂(stdGaussian d)) =
      Real.sqrt (alphaFactorial α : ℝ) := by rw [h_int_h]
  have hcs' : |∫ z, f z * g z ∂(stdGaussian d)| ≤
      Real.sqrt (∫ z, f z ^ 2 ∂(stdGaussian d)) *
        Real.sqrt (∫ z, g z ^ 2 ∂(stdGaussian d)) := by
    simpa [g] using hcs
  rw [hnorm_h] at hcs'
  exact hcs'.trans (mul_le_mul_of_nonneg_right hsqrt_f (Real.sqrt_nonneg _))

lemma mdDeriv_sub_eq_integral {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (α : Fin d → ℕ) (w v : Vec d) :
    mdDeriv σ g α (w + v) - mdDeriv σ g α w =
      (σ⁻¹) ^ (degree α) *
        ∫ z : Vec d,
          (g (w + v + σ • z) - g (w + σ • z)) * multHermite α z ∂(stdGaussian d) := by
  have hmeas1 : Measurable (fun z : Vec d => g (w + v + σ • z)) := by
    exact hg_meas.comp (by fun_prop)
  have hmeas2 : Measurable (fun z : Vec d => g (w + σ • z)) := by
    exact hg_meas.comp (by fun_prop)
  have h1 : Integrable (fun z : Vec d => g (w + v + σ • z) * multHermite α z)
      (stdGaussian d) :=
    integrable_mul_multHermite_stdGaussian hmeas1 zero_le_one
      (fun z => hg_bound (w + v + σ • z)) α
  have h2 : Integrable (fun z : Vec d => g (w + σ • z) * multHermite α z)
      (stdGaussian d) :=
    integrable_mul_multHermite_stdGaussian hmeas2 zero_le_one
      (fun z => hg_bound (w + σ • z)) α
  unfold mdDeriv gaussianHermiteE
  rw [← mul_sub, ← integral_sub h1 h2]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  ring

lemma alphaFactorial_madd_le_two_pow {d : ℕ} (α ν : Fin d → ℕ) :
    alphaFactorial (madd α ν) ≤
      2 ^ (degree α + degree ν) * alphaFactorial α * alphaFactorial ν := by
  have hcoord : ∀ j : Fin d,
      Nat.choose (α j + ν j) (α j) * (α j).factorial * (ν j).factorial =
        (madd α ν j).factorial := by
    intro j
    unfold madd
    have hle : α j ≤ α j + ν j := by omega
    simpa [Nat.add_sub_cancel_left] using
      (Nat.choose_mul_factorial_mul_factorial (n := α j + ν j) (k := α j) hle)
  have hprod : alphaFactorial (madd α ν) =
      (∏ j : Fin d, Nat.choose (α j + ν j) (α j)) *
        alphaFactorial α * alphaFactorial ν := by
    calc
      alphaFactorial (madd α ν)
          = ∏ j : Fin d,
              (Nat.choose (α j + ν j) (α j) * (α j).factorial * (ν j).factorial) := by
            apply Finset.prod_congr rfl
            intro j _
            exact (hcoord j).symm
      _ = (∏ j : Fin d, Nat.choose (α j + ν j) (α j)) *
              (∏ j : Fin d, (α j).factorial) * (∏ j : Fin d, (ν j).factorial) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (∏ j : Fin d, Nat.choose (α j + ν j) (α j)) *
            alphaFactorial α * alphaFactorial ν := rfl
  have hchoose : (∏ j : Fin d, Nat.choose (α j + ν j) (α j)) ≤
      2 ^ (degree α + degree ν) := by
    calc
      (∏ j : Fin d, Nat.choose (α j + ν j) (α j))
          ≤ ∏ j : Fin d, 2 ^ (α j + ν j) := by
            apply Finset.prod_le_prod
            · intro j _
              exact Nat.zero_le _
            · intro j _
              exact Nat.choose_le_two_pow (α j + ν j) (α j)
      _ = 2 ^ (∑ j : Fin d, (α j + ν j)) := by
            rw [← Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ (degree α + degree ν) := by
            congr 1
            unfold degree
            rw [Finset.sum_add_distrib]
  rw [hprod]
  calc
    (∏ j : Fin d, Nat.choose (α j + ν j) (α j)) * alphaFactorial α *
          alphaFactorial ν
        ≤ 2 ^ (degree α + degree ν) * alphaFactorial α * alphaFactorial ν := by
          gcongr

lemma card_filter_finAntidiagonal_le_two_pow {d ℓ : ℕ} (θ : Fin d → ℕ) :
    ((Finset.finAntidiagonal d ℓ).filter (fun α => ∀ j, α j ≤ θ j)).card ≤
      2 ^ degree θ := by
  let s := (Finset.finAntidiagonal d ℓ).filter (fun α => ∀ j, α j ≤ θ j)
  let t : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun j : Fin d => Finset.range (θ j + 1))
  have hcard : s.card ≤ t.card := by
    refine Finset.card_le_card_of_injOn (fun α => α) ?_ ?_
    · intro α hα
      have hle : ∀ j, α j ≤ θ j := (Finset.mem_filter.mp hα).2
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      simp only [Finset.mem_range]
      exact Nat.lt_succ_of_le (hle j)
    · intro α _ β _ h
      exact h
  have htcard : t.card = ∏ j : Fin d, (θ j + 1) := by
    simp [t, Fintype.card_piFinset]
  have hsucc : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      omega
  have hprod : (∏ j : Fin d, (θ j + 1)) ≤ 2 ^ degree θ := by
    calc
      (∏ j : Fin d, (θ j + 1)) ≤ ∏ j : Fin d, 2 ^ (θ j) := by
        apply Finset.prod_le_prod
        · intro j _
          exact Nat.zero_le _
        · intro j _
          exact hsucc (θ j)
      _ = 2 ^ (∑ j : Fin d, θ j) := by
        rw [← Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ degree θ := rfl
  exact hcard.trans (by rw [htcard]; exact hprod)

lemma multinomial_monomial_sq_sum {d : ℕ} (q : ℕ) (V : Vec d) :
    (∑ ν ∈ Finset.finAntidiagonal d q,
      monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) =
      (norm2 V) ^ (2 * q) / (q.factorial : ℝ) := by
  rw [multinomial_monomial_sum_eq q V V]
  have hsumsq : (∑ j : Fin d, V j * V j) = norm2 V ^ 2 := by
    have hnn : 0 ≤ ∑ j : Fin d, V j ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg (V j)
    rw [norm2_eq_sqrt_sum_sq]
    rw [Real.sq_sqrt hnn]
    exact Finset.sum_congr rfl fun j _ => by rw [sq]
  rw [hsumsq, pow_mul]

end

end HermiteDifferenceBounds

section CouplingInterpolation

noncomputable section

/-- Vector sum of a finite family of random vectors. -/
def randomSum {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → Vec d) (ω : Ω) : Vec d :=
  ∑ i : Fin n, X i ω

/-- The two independent samples placed on the product space `Ω × Ω`. -/
def prodFamily {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d) :
    Fin n ⊕ Fin n → Ω × Ω → Vec d
  | Sum.inl i, z => X i z.1
  | Sum.inr i, z => Y i z.2

lemma measurable_prodFamily {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    ∀ k, Measurable (prodFamily X Y k) := by
  intro k
  cases k with
  | inl i => exact (hX i).comp measurable_fst
  | inr i => exact (hY i).comp measurable_snd

/-- The `X` and `Y` families remain jointly independent after placing `X` on the first
coordinate and `Y` on the second coordinate of the product space. -/
lemma iIndepFun_prodFamily {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ) :
    iIndepFun (prodFamily X Y) (μ.prod μ) := by
  classical
  let F : Ω × Ω → (Fin n ⊕ Fin n → Vec d) := fun z k => prodFamily X Y k z
  let jX : Ω → (Fin n → Vec d) := fun ω i => X i ω
  let jY : Ω → (Fin n → Vec d) := fun ω i => Y i ω
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => Vec d)
  have hjX_meas : Measurable jX := measurable_pi_iff.mpr hX
  have hjY_meas : Measurable jY := measurable_pi_iff.mpr hY
  have hF_meas : Measurable F := by
    apply measurable_pi_iff.mpr
    intro k
    exact measurable_prodFamily hX hY k
  have hmapX : μ.map jX = Measure.pi (fun i => μ.map (X i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).1 hXind
  have hmapY : μ.map jY = Measure.pi (fun i => μ.map (Y i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY i).aemeasurable)).1 hYind
  let ν : Fin n ⊕ Fin n → Measure (Vec d) := fun k => (μ.prod μ).map (prodFamily X Y k)
  have hν_inl : (fun i => ν (Sum.inl i)) = fun i => μ.map (X i) := by
    funext i
    change (μ.prod μ).map (fun z : Ω × Ω => prodFamily X Y (Sum.inl i) z) = μ.map (X i)
    have hcomp : (fun z : Ω × Ω => prodFamily X Y (Sum.inl i) z) = X i ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (hX i) measurable_fst, measurePreserving_fst.map_eq]
  have hν_inr : (fun i => ν (Sum.inr i)) = fun i => μ.map (Y i) := by
    funext i
    change (μ.prod μ).map (fun z : Ω × Ω => prodFamily X Y (Sum.inr i) z) = μ.map (Y i)
    have hcomp : (fun z : Ω × Ω => prodFamily X Y (Sum.inr i) z) = Y i ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (hY i) measurable_snd, measurePreserving_snd.map_eq]
  have hpi : Measure.map e.symm ((Measure.pi fun i => μ.map (X i)).prod
      (Measure.pi fun i => μ.map (Y i))) = Measure.pi ν := by
    have hmpe := (measurePreserving_sumPiEquivProdPi ν).symm
    have hmap := hmpe.map_eq
    simpa [hν_inl, hν_inr] using hmap
  have heF : e ∘ F = Prod.map jX jY := by
    funext z
    ext i <;> rfl
  have hcalc : Measure.map F (μ.prod μ) = Measure.pi ν := by
    calc
      Measure.map F (μ.prod μ)
          = Measure.map e.symm (Measure.map (e ∘ F) (μ.prod μ)) := by
              rw [Measure.map_map e.symm.measurable (e.measurable.comp hF_meas)]
              congr 1
              funext z
              simp
      _ = Measure.map e.symm (Measure.map (Prod.map jX jY) (μ.prod μ)) := by rw [heF]
      _ = Measure.map e.symm ((μ.map jX).prod (μ.map jY)) := by
              rw [Measure.map_prod_map μ μ hjX_meas hjY_meas]
      _ = Measure.pi ν := by rw [hmapX, hmapY, hpi]
  exact (iIndepFun_iff_map_fun_eq_pi_map
    (fun k => (measurable_prodFamily hX hY k).aemeasurable)).2 hcalc

/-- Sum of all coordinates except `i`, with `X` on `A` and `Y` elsewhere. -/
def leaveOutSum {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (A : Finset (Fin n)) (i : Fin n) (z : Ω × Ω) : Vec d :=
  (∑ s ∈ A, X s z.1) + ∑ s ∈ (Finset.univ.erase i) \ A, Y s z.2

lemma measurable_leaveOutSum {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (A : Finset (Fin n)) (i : Fin n) :
    Measurable (leaveOutSum X Y A i) := by
  unfold leaveOutSum
  exact (Finset.measurable_sum A fun s _ => (hX s).comp measurable_fst).add
    (Finset.measurable_sum _ fun s _ => (hY s).comp measurable_snd)

/-- The supporting coordinate set of `leaveOutSum`. -/
def leaveOutSupport {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n ⊕ Fin n) :=
  A.image (fun s => (Sum.inl s : Fin n ⊕ Fin n)) ∪
    (((Finset.univ.erase i) \ A).image (fun s => (Sum.inr s : Fin n ⊕ Fin n)))

lemma leaveOutSum_eq_sum_support {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (A : Finset (Fin n)) (i : Fin n) (z : Ω × Ω) :
    leaveOutSum X Y A i z = ∑ k ∈ leaveOutSupport A i, prodFamily X Y k z := by
  classical
  let SX : Finset (Fin n ⊕ Fin n) := A.image (fun s => (Sum.inl s : Fin n ⊕ Fin n))
  let SY : Finset (Fin n ⊕ Fin n) :=
    ((Finset.univ.erase i) \ A).image (fun s => (Sum.inr s : Fin n ⊕ Fin n))
  have hdisj : Disjoint SX SY := by
    rw [Finset.disjoint_left]
    intro k hkX hkY
    rcases Finset.mem_image.mp hkX with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hkY with ⟨t, _, ht⟩
    exact Sum.inl_ne_inr ht.symm
  have hsumX : (∑ k ∈ SX, prodFamily X Y k z) = ∑ s ∈ A, X s z.1 := by
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      exact Sum.inl.inj h
  have hsumY : (∑ k ∈ SY, prodFamily X Y k z) =
      ∑ s ∈ (Finset.univ.erase i) \ A, Y s z.2 := by
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      exact Sum.inr.inj h
  simp only [leaveOutSupport, leaveOutSum]
  rw [Finset.sum_union hdisj, hsumX, hsumY]

lemma iIndepFun_leaveOutSum_left {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ)
    (A : Finset (Fin n)) {i : Fin n} (hi : i ∉ A) :
    leaveOutSum X Y A i ⟂ᵢ[μ.prod μ] (fun z : Ω × Ω => X i z.1) := by
  have hZ := iIndepFun_prodFamily hX hY hXind hYind
  have hZmeas := measurable_prodFamily (Ω := Ω) hX hY
  have hnot : (Sum.inl i : Fin n ⊕ Fin n) ∉ leaveOutSupport A i := by
    simp [leaveOutSupport, hi]
  have hsum := hZ.indepFun_finset_sum_of_notMem hZmeas hnot
  have hsum_eq : (∑ j ∈ leaveOutSupport A i, prodFamily X Y j) =
      fun z : Ω × Ω => ∑ k ∈ leaveOutSupport A i, prodFamily X Y k z := by
    funext z
    exact Finset.sum_apply z _ (fun j => prodFamily X Y j)
  have hsum_fun : (fun z : Ω × Ω => ∑ k ∈ leaveOutSupport A i, prodFamily X Y k z) ⟂ᵢ[μ.prod μ]
      (fun z : Ω × Ω => prodFamily X Y (Sum.inl i) z) := by
    rw [hsum_eq] at hsum
    exact hsum
  have hleft : (fun z : Ω × Ω => ∑ k ∈ leaveOutSupport A i, prodFamily X Y k z) =
      leaveOutSum X Y A i := by
    funext z
    exact (leaveOutSum_eq_sum_support X Y A i z).symm
  have hright : (fun z : Ω × Ω => prodFamily X Y (Sum.inl i) z) =
      fun z => X i z.1 := rfl
  have hsum' : leaveOutSum X Y A i ⟂ᵢ[μ.prod μ] (fun z => X i z.1) := by
    rw [← hleft, ← hright]
    exact hsum_fun
  exact hsum'

lemma iIndepFun_leaveOutSum_right {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ)
    (A : Finset (Fin n)) {i : Fin n} (hi : i ∉ A) :
    leaveOutSum X Y A i ⟂ᵢ[μ.prod μ] (fun z : Ω × Ω => Y i z.2) := by
  have hZ := iIndepFun_prodFamily hX hY hXind hYind
  have hZmeas := measurable_prodFamily (Ω := Ω) hX hY
  have hnot : (Sum.inr i : Fin n ⊕ Fin n) ∉ leaveOutSupport A i := by
    simp [leaveOutSupport, hi]
  have hsum := hZ.indepFun_finset_sum_of_notMem hZmeas hnot
  have hsum_eq : (∑ j ∈ leaveOutSupport A i, prodFamily X Y j) =
      fun z : Ω × Ω => ∑ k ∈ leaveOutSupport A i, prodFamily X Y k z := by
    funext z
    exact Finset.sum_apply z _ (fun j => prodFamily X Y j)
  have hsum_fun : (fun z : Ω × Ω => ∑ k ∈ leaveOutSupport A i, prodFamily X Y k z) ⟂ᵢ[μ.prod μ]
      (fun z : Ω × Ω => prodFamily X Y (Sum.inr i) z) := by
    rw [hsum_eq] at hsum
    exact hsum
  have hleft : (fun z : Ω × Ω => ∑ k ∈ leaveOutSupport A i, prodFamily X Y k z) =
      leaveOutSum X Y A i := by
    funext z
    exact (leaveOutSum_eq_sum_support X Y A i z).symm
  have hright : (fun z : Ω × Ω => prodFamily X Y (Sum.inr i) z) =
      fun z => Y i z.2 := rfl
  rw [hleft, hright] at hsum_fun
  exact hsum_fun

end

end CouplingInterpolation

section HermiteOrthogonalityBounds

noncomputable section

lemma continuous_mdDeriv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (α : Fin d → ℕ) :
    Continuous (mdDeriv σ g α) := by
  have hfun : mdDeriv σ g α =
      fun x => (σ⁻¹) ^ (d + degree α) * kernelConv σ α g x := by
    funext x
    unfold mdDeriv
    have hker := kernelConv_eq_gaussianHermiteE hσ (g := g) hg_meas hg_bound α x
    have hσpow : (σ⁻¹) ^ d * σ ^ d = 1 := by
      rw [← mul_pow]
      simp [hσ.ne']
    rw [hker]
    calc
      (σ⁻¹) ^ degree α * gaussianHermiteE σ g α x
          = ((σ⁻¹ ^ d * σ ^ d) * (σ⁻¹) ^ degree α) * gaussianHermiteE σ g α x := by
              rw [hσpow, one_mul]
      _ = (σ⁻¹) ^ (d + degree α) * (σ ^ d * gaussianHermiteE σ g α x) := by
              rw [pow_add]
              ring
  rw [hfun]
  exact continuous_const.mul (continuous_kernelConv hσ hg_meas hg_bound α)

lemma measurable_mdDeriv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (α : Fin d → ℕ) :
    Measurable (mdDeriv σ g α) :=
  (continuous_mdDeriv hσ hg_meas hg_bound α).measurable

lemma abs_mdDeriv_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_le_one : ∀ u, g u ≤ 1) (α : Fin d → ℕ) (x : Vec d) :
    |mdDeriv σ g α x| ≤ (σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ) := by
  unfold mdDeriv
  rw [abs_mul]
  have hpow : 0 ≤ (σ⁻¹) ^ (degree α) := pow_nonneg (inv_nonneg.mpr hσ.le) _
  have hE := abs_gaussianHermiteE_le hσ hg_meas hg_nonneg hg_le_one α x
  rw [abs_of_nonneg hpow]
  exact mul_le_mul_of_nonneg_left hE hpow

lemma integrable_multHermite_mul_stdGaussian {d : ℕ} (α β : Fin d → ℕ) :
    Integrable (fun z : Vec d => multHermite α z * multHermite β z) (stdGaussian d) := by
  have hA := integrable_multHermite_sq_stdGaussian α
  have hB := integrable_multHermite_sq_stdGaussian β
  have hdom : Integrable (fun z : Vec d =>
      (1 / 2 : ℝ) * (multHermite α z ^ 2 + multHermite β z ^ 2)) (stdGaussian d) :=
    (hA.add hB).const_mul (1 / 2 : ℝ)
  refine hdom.mono' ((measurable_multHermite α).mul (measurable_multHermite β)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  set x : ℝ := |multHermite α z|
  set y : ℝ := |multHermite β z|
  have hxy : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have hx : x ^ 2 = multHermite α z ^ 2 := by
    simp [x, sq_abs]
  have hy : y ^ 2 = multHermite β z ^ 2 := by
    simp [y, sq_abs]
  rw [sub_sq] at hxy
  nlinarith

lemma integral_sq_sum_multHermite {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    (∫ z : Vec d,
      (∑ α ∈ s, c α * multHermite α z) * (∑ β ∈ s, c β * multHermite β z)
        ∂(stdGaussian d)) =
      ∑ α ∈ s, (c α) ^ 2 * (alphaFactorial α : ℝ) := by
  classical
  let Q : Vec d → ℝ := fun z => ∑ α ∈ s, c α * multHermite α z
  have hterm_int : ∀ α ∈ s, ∀ β ∈ s,
      Integrable (fun z : Vec d => c α * c β * (multHermite α z * multHermite β z))
        (stdGaussian d) := by
    intro α _ β _
    exact (integrable_multHermite_mul_stdGaussian α β).const_mul (c α * c β)
  have hQ2_eq : (fun z : Vec d => Q z * Q z) =
      fun z => ∑ α ∈ s, ∑ β ∈ s,
        c α * c β * (multHermite α z * multHermite β z) := by
    funext z
    simp only [Q, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    ring
  have hQ2_int : Integrable (fun z : Vec d => Q z * Q z) (stdGaussian d) := by
    rw [hQ2_eq]
    exact integrable_finset_sum s fun α hα =>
      integrable_finset_sum s fun β hβ => hterm_int α hα β hβ
  change (∫ z : Vec d, Q z * Q z ∂(stdGaussian d)) = _
  rw [hQ2_eq]
  rw [integral_finset_sum s (fun α hα => integrable_finset_sum s fun β hβ =>
    hterm_int α hα β hβ)]
  apply Finset.sum_congr rfl
  intro α hα
  rw [integral_finset_sum s (fun β hβ => hterm_int α hα β hβ)]
  rw [Finset.sum_eq_single α]
  · rw [integral_const_mul, integral_multHermite_mul_stdGaussian]
    simp [pow_two]
  · intro β hβ hβα
    have hαβ : α ≠ β := fun h => hβα h.symm
    rw [integral_const_mul, integral_multHermite_mul_stdGaussian]
    simp [hαβ]
  · intro hαnot
    exact (hαnot hα).elim

lemma integrable_sum_mul_multHermite {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    Integrable (fun z : Vec d => ∑ α ∈ s, c α * multHermite α z) (stdGaussian d) :=
  integrable_finset_sum s fun α _ =>
    (integrable_multHermite_stdGaussian α).const_mul (c α)

lemma integral_sum_mul_multHermite_eq_zero {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (hne : ∀ α ∈ s, α ≠ 0) :
    (∫ z : Vec d, ∑ α ∈ s, c α * multHermite α z ∂(stdGaussian d)) = 0 := by
  rw [integral_finset_sum s (fun α _ =>
    (integrable_multHermite_stdGaussian α).const_mul (c α))]
  apply Finset.sum_eq_zero
  intro α hα
  rw [integral_const_mul]
  have hortho := multHermite_orthonormal α (0 : Fin d → ℕ)
  simp [multHermite_zero] at hortho
  have hα0 : α ≠ 0 := hne α hα
  simp [hα0] at hortho
  rw [hortho, mul_zero]

/-- Orthogonality of Hermite polynomials bounds any finite linear combination of derivatives of
a bounded Gaussian convolution, after subtracting `1/2` from the smoothed indicator. -/
lemma abs_sum_mdDeriv_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_le_one : ∀ u, g u ≤ 1)
    (s : Finset (Fin d → ℕ)) (hne : ∀ α ∈ s, α ≠ 0)
    (c : (Fin d → ℕ) → ℝ) (x : Vec d) :
    |∑ α ∈ s, c α * mdDeriv σ g α x| ≤
      (1 / 2 : ℝ) * Real.sqrt
        (∑ α ∈ s, (c α) ^ 2 * (σ⁻¹) ^ (2 * degree α) * (alphaFactorial α : ℝ)) := by
  classical
  let dcoef : (Fin d → ℕ) → ℝ := fun α => c α * (σ⁻¹) ^ (degree α)
  let Q : Vec d → ℝ := fun z => ∑ α ∈ s, dcoef α * multHermite α z
  let F : Vec d → ℝ := fun z => g (x + σ • z) - (1 / 2 : ℝ)
  have hQ_meas : Measurable Q := by
    unfold Q
    exact Finset.measurable_sum s fun α _ =>
      measurable_const.mul (measurable_multHermite α)
  have hF_meas : Measurable F := by
    unfold F
    exact (hg_meas.comp (by fun_prop : Measurable fun z : Vec d => x + σ • z)).sub measurable_const
  have hF_bound : ∀ z, |F z| ≤ 1 / 2 := by
    intro z
    unfold F
    rw [abs_le]
    constructor
    · linarith [hg_nonneg (x + σ • z)]
    · linarith [hg_le_one (x + σ • z)]
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  have hQ_int : Integrable Q (stdGaussian d) := by
    simpa [Q] using integrable_sum_mul_multHermite s dcoef
  have hF2_int : Integrable (fun z => F z ^ 2) (stdGaussian d) := by
    refine Integrable.of_bound (μ := stdGaussian d) (C := (1 / 2 : ℝ) ^ 2)
      (hF_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := hF_bound z
    have hsq : |F z| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using hsq
  have hQ2_int : Integrable (fun z => Q z ^ 2) (stdGaussian d) := by
    have h := integral_sq_sum_multHermite s dcoef
    have hQ2_eq : (fun z => Q z ^ 2) = fun z => Q z * Q z := by
      funext z
      ring
    rw [hQ2_eq]
    -- the same double-sum integrability used in `integral_sq_sum_multHermite`
    have hterm_int : ∀ α ∈ s, ∀ β ∈ s,
        Integrable (fun z : Vec d => dcoef α * dcoef β *
          (multHermite α z * multHermite β z)) (stdGaussian d) := by
      intro α _ β _
      exact (integrable_multHermite_mul_stdGaussian α β).const_mul (dcoef α * dcoef β)
    have hpoint : (fun z : Vec d => Q z * Q z) =
        fun z => ∑ α ∈ s, ∑ β ∈ s, dcoef α * dcoef β *
          (multHermite α z * multHermite β z) := by
      funext z
      simp only [Q, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      ring
    rw [hpoint]
    exact integrable_finset_sum s fun α hα =>
      integrable_finset_sum s fun β hβ => hterm_int α hα β hβ
  have hFQ_int : Integrable (fun z => F z * Q z) (stdGaussian d) := by
    refine ((hQ_int.abs).const_mul (1 / 2 : ℝ)).mono' (hF_meas.mul hQ_meas).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hF_bound z) (abs_nonneg _)
  have hsum_eq : (∑ α ∈ s, c α * mdDeriv σ g α x) =
      ∫ z, F z * Q z ∂(stdGaussian d) := by
    have hleft : (∑ α ∈ s, c α * mdDeriv σ g α x) =
        ∫ z, g (x + σ • z) * Q z ∂(stdGaussian d) := by
      unfold Q
      have hpoint : (fun z : Vec d => g (x + σ • z) *
          ∑ α ∈ s, dcoef α * multHermite α z) =
          fun z => ∑ α ∈ s, g (x + σ • z) * (dcoef α * multHermite α z) := by
        funext z
        rw [Finset.mul_sum]
      rw [hpoint]
      have hint : ∀ α ∈ s,
          Integrable (fun z : Vec d => g (x + σ • z) * (dcoef α * multHermite α z))
            (stdGaussian d) := by
        intro α _
        have hgshift : Measurable (fun z : Vec d => g (x + σ • z)) :=
          hg_meas.comp (by fun_prop)
        have hb := integrable_mul_multHermite_stdGaussian hgshift
          (show (0 : ℝ) ≤ 1 by norm_num) (fun z => hg_bound (x + σ • z)) α
        simpa [mul_assoc, mul_left_comm, mul_comm] using hb.const_mul (dcoef α)
      rw [integral_finset_sum s hint]
      apply Finset.sum_congr rfl
      intro α _
      rw [show (fun z : Vec d => g (x + σ • z) * (dcoef α * multHermite α z)) =
          fun z => dcoef α * (g (x + σ • z) * multHermite α z) by
        funext z
        ring]
      rw [integral_const_mul]
      unfold mdDeriv gaussianHermiteE
      simp only [dcoef]
      ring
    have hintQ : Integrable (fun z : Vec d => g (x + σ • z) * Q z) (stdGaussian d) := by
      have hQ_abs := hQ_int.abs
      refine (hQ_abs.const_mul (1 : ℝ)).mono'
        ((hg_meas.comp (by fun_prop : Measurable fun z : Vec d => x + σ • z)).mul hQ_meas).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul]
      have hgabs : |g (x + σ • z)| ≤ 1 := by
        rw [abs_le]
        constructor
        · linarith [hg_nonneg (x + σ • z)]
        · exact hg_le_one (x + σ • z)
      simpa using mul_le_mul_of_nonneg_right hgabs (abs_nonneg (Q z))
    have hhalfQ : (∫ z, (1 / 2 : ℝ) * Q z ∂(stdGaussian d)) = 0 := by
      rw [integral_const_mul]
      have hzero := integral_sum_mul_multHermite_eq_zero s dcoef hne
      simp [Q, hzero]
    have hF_eq : (fun z : Vec d => F z * Q z) =
        fun z => g (x + σ • z) * Q z - (1 / 2 : ℝ) * Q z := by
      funext z
      unfold F
      ring
    rw [hleft, hF_eq, integral_sub hintQ (hQ_int.const_mul (1 / 2 : ℝ)), hhalfQ, sub_zero]
  rw [hsum_eq]
  have hcs := integral_mul_sq_le_sqrt_mul_sqrt hF2_int hQ2_int hFQ_int
  have hF2_le : ∫ z, F z ^ 2 ∂(stdGaussian d) ≤ (1 / 2 : ℝ) ^ 2 := by
    have hone : Integrable (fun _ : Vec d => (1 / 2 : ℝ) ^ 2) (stdGaussian d) :=
      integrable_const _
    calc
      ∫ z, F z ^ 2 ∂(stdGaussian d) ≤ ∫ _z : Vec d, (1 / 2 : ℝ) ^ 2 ∂(stdGaussian d) := by
        apply integral_mono hF2_int hone
        intro z
        have h := hF_bound z
        have hsq : |F z| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa [sq_abs] using hsq
      _ = (1 / 2 : ℝ) ^ 2 := by simp
  have hsqrtF : Real.sqrt (∫ z, F z ^ 2 ∂(stdGaussian d)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
    nlinarith
  have hQ2_eval : (∫ z : Vec d, Q z ^ 2 ∂(stdGaussian d)) =
      ∑ α ∈ s, (c α) ^ 2 * (σ⁻¹) ^ (2 * degree α) * (alphaFactorial α : ℝ) := by
    have hQ2_eq : (∫ z : Vec d, Q z ^ 2 ∂(stdGaussian d)) =
        ∫ z : Vec d, Q z * Q z ∂(stdGaussian d) := by
      congr 1
      funext z
      ring
    rw [hQ2_eq]
    have hsq := integral_sq_sum_multHermite s dcoef
    rw [hsq]
    apply Finset.sum_congr rfl
    intro α _
    unfold dcoef
    rw [mul_pow, pow_mul]
    ring
  calc
    |∫ z : Vec d, F z * Q z ∂(stdGaussian d)|
        ≤ Real.sqrt (∫ z : Vec d, F z ^ 2 ∂(stdGaussian d)) *
          Real.sqrt (∫ z : Vec d, Q z ^ 2 ∂(stdGaussian d)) := hcs
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (∫ z : Vec d, Q z ^ 2 ∂(stdGaussian d)) := by
          exact mul_le_mul_of_nonneg_right hsqrtF (Real.sqrt_nonneg _)
    _ = (1 / 2 : ℝ) * Real.sqrt
          (∑ α ∈ s, (c α) ^ 2 * (σ⁻¹) ^ (2 * degree α) * (alphaFactorial α : ℝ)) := by
          rw [hQ2_eval]

end

end HermiteOrthogonalityBounds

section TaylorRemainderBounds

noncomputable section

lemma integrable_sq_sum_multHermite {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    Integrable (fun z : Vec d =>
      (∑ α ∈ s, c α * multHermite α z) * (∑ α ∈ s, c α * multHermite α z))
      (stdGaussian d) := by
  classical
  let Q : Vec d → ℝ := fun z => ∑ α ∈ s, c α * multHermite α z
  have hterm_int : ∀ α ∈ s, ∀ β ∈ s,
      Integrable (fun z : Vec d => c α * c β * (multHermite α z * multHermite β z))
        (stdGaussian d) := by
    intro α _ β _
    exact (integrable_multHermite_mul_stdGaussian α β).const_mul (c α * c β)
  have hQ2_eq : (fun z : Vec d => Q z * Q z) =
      fun z => ∑ α ∈ s, ∑ β ∈ s,
        c α * c β * (multHermite α z * multHermite β z) := by
    funext z
    simp only [Q, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    ring
  rw [hQ2_eq]
  exact integrable_finset_sum s fun α hα =>
    integrable_finset_sum s fun β hβ => hterm_int α hα β hβ

lemma abs_mdDeriv_diff_sum_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (s : Finset (Fin d → ℕ)) (k : ℕ) (hdeg : ∀ α ∈ s, degree α = k)
    (c : (Fin d → ℕ) → ℝ) (x w : Vec d) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z : Vec d, |g (x + w + σ • z) - g (x + σ • z)| ≤ R) :
    |∑ α ∈ s, c α * (mdDeriv σ g α (x + w) - mdDeriv σ g α x)| ≤
      (σ⁻¹) ^ k * R *
        Real.sqrt (∑ α ∈ s, (c α) ^ 2 * (alphaFactorial α : ℝ)) := by
  classical
  let G : Vec d → ℝ := fun z => g (x + w + σ • z) - g (x + σ • z)
  let Q : Vec d → ℝ := fun z => ∑ α ∈ s, c α * multHermite α z
  have hG_meas : Measurable G := by
    unfold G
    exact (hg_meas.comp (by fun_prop : Measurable fun z : Vec d => x + w + σ • z)).sub
      (hg_meas.comp (by fun_prop : Measurable fun z : Vec d => x + σ • z))
  have hQ_meas : Measurable Q := by
    unfold Q
    exact Finset.measurable_sum s fun α _ =>
      measurable_const.mul (measurable_multHermite α)
  have hG2_ae : ∀ᵐ z : Vec d ∂(stdGaussian d), ‖G z ^ 2‖ ≤ R ^ 2 := by
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := hR z
    have hsq : |G z| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [G, sq_abs] using hsq
  have hG2_int : Integrable (fun z => G z ^ 2) (stdGaussian d) :=
    Integrable.of_bound (hG_meas.pow_const 2).aestronglyMeasurable (R ^ 2) hG2_ae
  have hQ2_int : Integrable (fun z => Q z ^ 2) (stdGaussian d) := by
    have heq : (fun z => Q z ^ 2) = fun z => Q z * Q z := by
      funext z
      ring
    rw [heq]
    simpa [Q] using integrable_sq_sum_multHermite s c
  have hQ_int : Integrable Q (stdGaussian d) := by
    simpa [Q] using integrable_sum_mul_multHermite s c
  have hGQ_ae : ∀ᵐ z : Vec d ∂(stdGaussian d),
      ‖G z * Q z‖ ≤ R * |Q z| := by
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hR z) (abs_nonneg _)
  have hGQ_int : Integrable (fun z => G z * Q z) (stdGaussian d) :=
    Integrable.mono' (hQ_int.abs.const_mul R) (hG_meas.mul hQ_meas).aestronglyMeasurable hGQ_ae
  have hdiff_int : ∀ α ∈ s,
      Integrable (fun z : Vec d => G z * multHermite α z) (stdGaussian d) := by
    intro α _
    exact integrable_mul_multHermite_stdGaussian hG_meas hR0 hR α
  have hsum_eq : (∑ α ∈ s, c α * (mdDeriv σ g α (x + w) - mdDeriv σ g α x)) =
      (σ⁻¹) ^ k * ∫ z, G z * Q z ∂(stdGaussian d) := by
    have hpoint : (fun z : Vec d => G z * Q z) =
        fun z => ∑ α ∈ s, c α * (G z * multHermite α z) := by
      funext z
      simp only [Q, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      ring
    have hsum_repr : (∑ α ∈ s, c α * (mdDeriv σ g α (x + w) - mdDeriv σ g α x)) =
        (σ⁻¹) ^ k * ∑ α ∈ s, c α * ∫ z, G z * multHermite α z ∂(stdGaussian d) := by
      have h1 : (∑ α ∈ s, c α * (mdDeriv σ g α (x + w) - mdDeriv σ g α x)) =
          ∑ α ∈ s, (σ⁻¹) ^ k * (c α * ∫ z, G z * multHermite α z ∂(stdGaussian d)) := by
        apply Finset.sum_congr rfl
        intro α hα
        rw [mdDeriv_sub_eq_integral hσ hg_meas hg_bound α x w, hdeg α hα]
        simp only [G]
        ring
      rw [h1, Finset.mul_sum]
    rw [hsum_repr]
    congr 1
    have hint : ∀ α ∈ s,
        Integrable (fun z : Vec d => c α * (G z * multHermite α z)) (stdGaussian d) := by
      intro α hα
      exact (hdiff_int α hα).const_mul (c α)
    rw [hpoint, integral_finset_sum s hint]
    apply Finset.sum_congr rfl
    intro α _
    rw [integral_const_mul]
  have hcs := integral_mul_sq_le_sqrt_mul_sqrt hG2_int hQ2_int hGQ_int
  have hG2_le : ∫ z, G z ^ 2 ∂(stdGaussian d) ≤ R ^ 2 := by
    have hconst : Integrable (fun _ : Vec d => R ^ 2) (stdGaussian d) := integrable_const _
    calc
      ∫ z, G z ^ 2 ∂(stdGaussian d) ≤ ∫ _z : Vec d, R ^ 2 ∂(stdGaussian d) := by
        apply integral_mono hG2_int hconst
        intro z
        have h := hR z
        have hsq : |G z| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa [sq_abs] using hsq
      _ = R ^ 2 := by simp
  have hsqrtG : Real.sqrt (∫ z, G z ^ 2 ∂(stdGaussian d)) ≤ R := by
    rw [Real.sqrt_le_iff]
    exact ⟨hR0, hG2_le⟩
  have hQ2_eval : (∫ z, Q z ^ 2 ∂(stdGaussian d)) =
      ∑ α ∈ s, (c α) ^ 2 * (alphaFactorial α : ℝ) := by
    have heq : (fun z : Vec d => Q z ^ 2) = fun z => Q z * Q z := by
      funext z
      ring
    rw [heq]
    simpa [Q] using integral_sq_sum_multHermite s c
  have hpow_nonneg : 0 ≤ (σ⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr hσ.le) k
  rw [hsum_eq, abs_mul, abs_of_nonneg hpow_nonneg]
  calc
    (σ⁻¹) ^ k * |∫ z, G z * Q z ∂(stdGaussian d)|
        ≤ (σ⁻¹) ^ k * (Real.sqrt (∫ z, G z ^ 2 ∂(stdGaussian d)) *
            Real.sqrt (∫ z, Q z ^ 2 ∂(stdGaussian d))) := by
          exact mul_le_mul_of_nonneg_left hcs hpow_nonneg
    _ ≤ (σ⁻¹) ^ k * (R * Real.sqrt (∫ z, Q z ^ 2 ∂(stdGaussian d))) := by
          apply mul_le_mul_of_nonneg_left _ hpow_nonneg
          exact mul_le_mul_of_nonneg_right hsqrtG (Real.sqrt_nonneg _)
    _ = (σ⁻¹) ^ k * R * Real.sqrt (∑ α ∈ s, (c α) ^ 2 * (alphaFactorial α : ℝ)) := by
          rw [hQ2_eval]
          ring

end

end TaylorRemainderBounds

lemma sqrt_norm2_pow_div_factorial {d : ℕ} (y : Vec d) (k : ℕ) :
    Real.sqrt ((norm2 y) ^ (2 * k) / (k.factorial : ℝ)) =
      (norm2 y) ^ k / Real.sqrt (k.factorial : ℝ) := by
  have hy0 : 0 ≤ norm2 y := norm2_nonneg y
  have hfac0 : 0 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.zero_le k.factorial
  have hpow : (norm2 y) ^ (2 * k) = ((norm2 y) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2]
  rw [Real.sqrt_div (pow_nonneg hy0 _), hpow, Real.sqrt_sq (pow_nonneg hy0 k)]

lemma abs_polyDeriv_diff_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (k : ℕ) (c : Vec d) (x w : Vec d) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z : Vec d, |g (x + w + σ • z) - g (x + σ • z)| ≤ R) :
    |(polyDeriv σ g k (x + w) c - polyDeriv σ g k x c) / (k.factorial : ℝ)| ≤
      (σ⁻¹) ^ k * R * ((norm2 c) ^ k / Real.sqrt (k.factorial : ℝ)) := by
  classical
  let s : Finset (Fin d → ℕ) := Finset.finAntidiagonal d k
  let coef : (Fin d → ℕ) → ℝ := fun α => monomial α c / (alphaFactorial α : ℝ)
  have hdeg : ∀ α ∈ s, degree α = k := by
    intro α hα
    simpa [s, degree, Finset.mem_finAntidiagonal] using hα
  have hrep : (polyDeriv σ g k (x + w) c - polyDeriv σ g k x c) /
        (k.factorial : ℝ) =
      ∑ α ∈ s, coef α * (mdDeriv σ g α (x + w) - mdDeriv σ g α x) := by
    have hdiv : (polyDeriv σ g k (x + w) c - polyDeriv σ g k x c) /
        (k.factorial : ℝ) =
        polyDeriv σ g k (x + w) c / (k.factorial : ℝ) -
          polyDeriv σ g k x c / (k.factorial : ℝ) := by
      ring
    rw [hdiv, polyDeriv_div_factorial, polyDeriv_div_factorial]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro α _
    unfold coef
    ring
  rw [hrep]
  have hmain := abs_mdDeriv_diff_sum_le hσ hg_meas hg_bound s k hdeg coef x w hR0 hR
  refine hmain.trans_eq ?_
  congr 3
  have hsum : (∑ α ∈ s, (coef α) ^ 2 * (alphaFactorial α : ℝ)) =
      (norm2 c) ^ (2 * k) / (k.factorial : ℝ) := by
    rw [← multinomial_monomial_sq_sum k c]
    apply Finset.sum_congr rfl
    intro α hα
    have hfacpos : (0 : ℝ) < (alphaFactorial α : ℝ) := by
      exact_mod_cast alphaFactorial_pos α
    unfold coef
    rw [div_pow, sq]
    field_simp [hfacpos.ne']
  rw [hsum, sqrt_norm2_pow_div_factorial]

lemma abs_taylor_remainder_borelSmoothing_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {η γ σ : ℝ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ : 0 < σ)
    (B : Set (Vec d)) (k : ℕ) (hk : 0 < k) (x y : Vec d) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      gaussianConv σ (borelSmoothing p η B) (x + y) -
          gaussianConv σ (borelSmoothing p η B) x =
        (∑ r ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d r,
          monomial α y * mdDeriv σ (borelSmoothing p η B) α x /
            (alphaFactorial α : ℝ)) +
        (polyDeriv σ (borelSmoothing p η B) k (x + θ • y) y -
          polyDeriv σ (borelSmoothing p η B) k x y) / (k.factorial : ℝ) ∧
      |(polyDeriv σ (borelSmoothing p η B) k (x + θ • y) y -
          polyDeriv σ (borelSmoothing p η B) k x y) / (k.factorial : ℝ)| ≤
        (σ⁻¹) ^ k * ((pNorm p y / η) ^ γ) *
          ((norm2 y) ^ k / Real.sqrt (k.factorial : ℝ)) := by
  have hg_meas : Measurable (borelSmoothing p η B) := measurable_borelSmoothing p η B
  have hg_bound : ∀ u, |borelSmoothing p η B u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η B u], borelSmoothing_le_one p η hη.le B u⟩
  obtain ⟨θ, hθ, heq⟩ := exists_taylor_gaussianConv hσ hg_meas hg_bound k hk x y
  refine ⟨θ, hθ, heq, ?_⟩
  let R : ℝ := (pNorm p y / η) ^ γ
  have hR0 : 0 ≤ R := Real.rpow_nonneg (div_nonneg (pNorm_nonneg p y) hη.le) _
  have hR : ∀ z : Vec d,
      |borelSmoothing p η B (x + θ • y + σ • z) - borelSmoothing p η B (x + σ • z)| ≤ R := by
    intro z
    have htrans := borelSmoothing_translation_bound p hη hγ0 hγ1 B (x + σ • z) (θ • y)
    have harg : x + θ • y + σ • z = (x + σ • z) + θ • y := by abel
    rw [harg]
    have hnorm : pNorm p (θ • y) ≤ pNorm p y := by
      rw [pNorm_smul, abs_of_pos hθ.1]
      calc
        θ * pNorm p y ≤ 1 * pNorm p y := by
          exact mul_le_mul_of_nonneg_right hθ.2.le (pNorm_nonneg p y)
        _ = pNorm p y := one_mul _
    have hquot : pNorm p (θ • y) / η ≤ pNorm p y / η :=
      div_le_div_of_nonneg_right hnorm hη.le
    have hpow := Real.rpow_le_rpow
      (div_nonneg (pNorm_nonneg p (θ • y)) hη.le) hquot hγ0.le
    exact htrans.trans hpow
  simpa [R] using abs_polyDeriv_diff_le hσ hg_meas hg_bound k y x (θ • y) hR0 hR

section ProductMeasureIntegrals

open MeasureTheory

lemma integral_prod_fst_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ z : Ω × Ω, f z.1 ∂(μ.prod μ) = ∫ ω, f ω ∂μ := by
  have hf' : AEStronglyMeasurable f (Measure.map Prod.fst (μ.prod μ)) := by
    rwa [measurePreserving_fst.map_eq]
  calc
    ∫ z : Ω × Ω, f z.1 ∂(μ.prod μ)
        = ∫ ω, f ω ∂(Measure.map Prod.fst (μ.prod μ)) := by
          symm
          exact integral_map measurable_fst.aemeasurable hf'
    _ = ∫ ω, f ω ∂μ := by rw [measurePreserving_fst.map_eq]

lemma integral_prod_snd_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ z : Ω × Ω, f z.2 ∂(μ.prod μ) = ∫ ω, f ω ∂μ := by
  have hf' : AEStronglyMeasurable f (Measure.map Prod.snd (μ.prod μ)) := by
    rwa [measurePreserving_snd.map_eq]
  calc
    ∫ z : Ω × Ω, f z.2 ∂(μ.prod μ)
        = ∫ ω, f ω ∂(Measure.map Prod.snd (μ.prod μ)) := by
          symm
          exact integral_map measurable_snd.aemeasurable hf'
    _ = ∫ ω, f ω ∂μ := by rw [measurePreserving_snd.map_eq]

end ProductMeasureIntegrals

section InterpolationSetup

open MeasureTheory

/-- Sum over a general support in the two-sample product family. -/
def sumOverSupport {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (S : Finset (Fin n ⊕ Fin n)) (z : Ω × Ω) : Vec d :=
  ∑ k ∈ S, prodFamily X Y k z

lemma measurable_sumOverSupport {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (S : Finset (Fin n ⊕ Fin n)) :
    Measurable (sumOverSupport X Y S) := by
  unfold sumOverSupport
  exact Finset.measurable_sum S fun k _ => measurable_prodFamily hX hY k

lemma iIndepFun_sumOverSupport_notMem {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ)
    (S : Finset (Fin n ⊕ Fin n)) (k : Fin n ⊕ Fin n) (hk : k ∉ S) :
    sumOverSupport X Y S ⟂ᵢ[μ.prod μ] (prodFamily X Y k) := by
  have hZ := iIndepFun_prodFamily hX hY hXind hYind
  have hZmeas := measurable_prodFamily (Ω := Ω) hX hY
  have hsum := hZ.indepFun_finset_sum_of_notMem hZmeas hk
  have hsum_eq : (∑ j ∈ S, prodFamily X Y j) =
      fun z : Ω × Ω => ∑ j ∈ S, prodFamily X Y j z := by
    funext z
    exact Finset.sum_apply z S (fun j => prodFamily X Y j)
  rw [hsum_eq] at hsum
  exact hsum

/-- `combSum X Y A` equals `leaveOutSum X Y A i + Y i` when `i ∉ A`. -/
def combSum {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (A : Finset (Fin n)) (z : Ω × Ω) : Vec d :=
  (∑ s ∈ A, X s z.1) + ∑ s ∈ (Finset.univ \ A), Y s z.2

def combSupport {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n ⊕ Fin n) :=
  A.image (fun s => (Sum.inl s : Fin n ⊕ Fin n)) ∪
    ((Finset.univ \ A).image (fun s => (Sum.inr s : Fin n ⊕ Fin n)))

lemma combSum_eq_sumOverSupport {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (A : Finset (Fin n)) (z : Ω × Ω) :
    combSum X Y A z = sumOverSupport X Y (combSupport A) z := by
  classical
  let SX : Finset (Fin n ⊕ Fin n) := A.image (fun s => (Sum.inl s : Fin n ⊕ Fin n))
  let SY : Finset (Fin n ⊕ Fin n) :=
    (Finset.univ \ A).image (fun s => (Sum.inr s : Fin n ⊕ Fin n))
  have hdisj : Disjoint SX SY := by
    rw [Finset.disjoint_left]
    intro k hkX hkY
    rcases Finset.mem_image.mp hkX with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hkY with ⟨t, _, ht⟩
    exact Sum.inl_ne_inr ht.symm
  have hsumX : (∑ k ∈ SX, prodFamily X Y k z) = ∑ s ∈ A, X s z.1 := by
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      exact Sum.inl.inj h
  have hsumY : (∑ k ∈ SY, prodFamily X Y k z) =
      ∑ s ∈ Finset.univ \ A, Y s z.2 := by
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      exact Sum.inr.inj h
  simp only [combSum, sumOverSupport, combSupport]
  rw [Finset.sum_union hdisj, hsumX, hsumY]

/-- Sum over all coordinates except `i` and `j`, with `X` on `C` and `Y` elsewhere. -/
def baseSum {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (C : Finset (Fin n)) (i j : Fin n) (z : Ω × Ω) : Vec d :=
  (∑ s ∈ C, X s z.1) + ∑ s ∈ ((Finset.univ.erase i).erase j \ C), Y s z.2

def baseSupport {n : ℕ} (C : Finset (Fin n)) (i j : Fin n) : Finset (Fin n ⊕ Fin n) :=
  C.image (fun s => (Sum.inl s : Fin n ⊕ Fin n)) ∪
    (((Finset.univ.erase i).erase j \ C).image (fun s => (Sum.inr s : Fin n ⊕ Fin n)))

lemma baseSum_eq_sumOverSupport {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (C : Finset (Fin n)) (i j : Fin n) (z : Ω × Ω) :
    baseSum X Y C i j z = sumOverSupport X Y (baseSupport C i j) z := by
  classical
  let SX : Finset (Fin n ⊕ Fin n) := C.image (fun s => (Sum.inl s : Fin n ⊕ Fin n))
  let SY : Finset (Fin n ⊕ Fin n) :=
    (((Finset.univ.erase i).erase j \ C).image (fun s => (Sum.inr s : Fin n ⊕ Fin n)))
  have hdisj : Disjoint SX SY := by
    rw [Finset.disjoint_left]
    intro k hkX hkY
    rcases Finset.mem_image.mp hkX with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hkY with ⟨t, _, ht⟩
    exact Sum.inl_ne_inr ht.symm
  have hsumX : (∑ k ∈ SX, prodFamily X Y k z) = ∑ s ∈ C, X s z.1 := by
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      exact Sum.inl.inj h
  have hsumY : (∑ k ∈ SY, prodFamily X Y k z) =
      ∑ s ∈ ((Finset.univ.erase i).erase j \ C), Y s z.2 := by
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      exact Sum.inr.inj h
  simp only [baseSum, sumOverSupport, baseSupport]
  rw [Finset.sum_union hdisj, hsumX, hsumY]

lemma leaveOutSum_eq_sumOverSupport {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (A : Finset (Fin n)) (i : Fin n) (z : Ω × Ω) :
    leaveOutSum X Y A i z = sumOverSupport X Y (leaveOutSupport A i) z := by
  simpa [sumOverSupport, leaveOutSupport] using leaveOutSum_eq_sum_support X Y A i z


lemma combSum_eq_leaveOutSum_add_Y {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (A : Finset (Fin n)) {i : Fin n} (hi : i ∉ A) (z : Ω × Ω) :
    combSum X Y A z = leaveOutSum X Y A i z + Y i z.2 := by
  classical
  have hset : Finset.univ \ A = insert i ((Finset.univ.erase i) \ A) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.insert_sdiff_of_notMem _ hi]
  have hnot : i ∉ (Finset.univ.erase i) \ A := by
    simp [Finset.mem_sdiff, Finset.mem_erase]
  unfold combSum leaveOutSum
  rw [hset, Finset.sum_insert hnot]
  ring

lemma combSum_insert_eq_leaveOutSum_add_X {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (A : Finset (Fin n)) {i : Fin n} (hi : i ∉ A) (z : Ω × Ω) :
    combSum X Y (insert i A) z = leaveOutSum X Y A i z + X i z.1 := by
  classical
  have hset : Finset.univ \ insert i A = (Finset.univ.erase i) \ A := by
    rw [Finset.sdiff_insert, ← Finset.erase_sdiff_comm]
  unfold combSum leaveOutSum
  rw [hset, Finset.sum_insert hi]
  ring

lemma leaveOutSum_insert_eq_baseSum_add_X {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (C : Finset (Fin n)) {i j : Fin n} (hi : i ∉ C) (hj : j ∉ C) (hij : i ≠ j) (z : Ω × Ω) :
    leaveOutSum X Y (insert j C) i z = baseSum X Y C i j z + X j z.1 := by
  classical
  have hset : (Finset.univ.erase i) \ insert j C = ((Finset.univ.erase i).erase j) \ C := by
    rw [Finset.sdiff_insert, ← Finset.erase_sdiff_comm]
  unfold leaveOutSum baseSum
  rw [hset, Finset.sum_insert hj]
  ring

lemma leaveOutSum_eq_baseSum_add_Y {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (C : Finset (Fin n)) {i j : Fin n} (hj : j ∉ C) (hij : i ≠ j) (z : Ω × Ω) :
    leaveOutSum X Y C i z = baseSum X Y C i j z + Y j z.2 := by
  classical
  have hjmem : j ∈ Finset.univ.erase i := by
    rw [Finset.mem_erase]
    exact ⟨hij.symm, Finset.mem_univ j⟩
  have hset : (Finset.univ.erase i) \ C = insert j (((Finset.univ.erase i).erase j) \ C) := by
    conv_lhs => rw [← Finset.insert_erase hjmem]
    rw [Finset.insert_sdiff_of_notMem _ hj]
  have hnot : j ∉ ((Finset.univ.erase i).erase j) \ C := by
    simp [Finset.mem_sdiff, Finset.mem_erase]
  unfold leaveOutSum baseSum
  rw [hset, Finset.sum_insert hnot]
  ring

lemma combSupport_notMem_inl_iff {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (Sum.inl i : Fin n ⊕ Fin n) ∉ combSupport A ↔ i ∉ A := by
  simp [combSupport]

lemma combSupport_notMem_inr_iff {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (Sum.inr i : Fin n ⊕ Fin n) ∉ combSupport A ↔ i ∈ A := by
  simp [combSupport]

lemma baseSupport_notMem_inl_left {n : ℕ} (C : Finset (Fin n)) {i j : Fin n} (hi : i ∉ C) :
    (Sum.inl i : Fin n ⊕ Fin n) ∉ baseSupport C i j := by
  simp [baseSupport, hi]

lemma baseSupport_notMem_inl_right {n : ℕ} (C : Finset (Fin n)) {i j : Fin n} (hj : j ∉ C) :
    (Sum.inl j : Fin n ⊕ Fin n) ∉ baseSupport C i j := by
  simp [baseSupport, hj]

lemma baseSupport_notMem_inr_left {n : ℕ} (C : Finset (Fin n)) {i j : Fin n} (hi : i ∉ C) :
    (Sum.inr i : Fin n ⊕ Fin n) ∉ baseSupport C i j := by
  simp [baseSupport, Finset.mem_sdiff, Finset.mem_erase]

section SubsetTelescoping

lemma choose_mul_pred_eq {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (n.choose r : ℝ) * (r : ℝ) = (n : ℝ) * ((n - 1).choose (r - 1) : ℝ) := by
  have hnat : n.choose r * r = n * (n - 1).choose (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hr1] at h
    exact h.symm
  exact_mod_cast hnat

lemma choose_pred_mul_sub_eq {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (n.choose (r - 1) : ℝ) * ((n - (r - 1) : ℕ) : ℝ) =
      (n : ℝ) * ((n - 1).choose (r - 1) : ℝ) := by
  have hnat : (n - 1).choose (r - 1) * n = n.choose (r - 1) * (n - (r - 1)) := by
    have h := Nat.choose_mul_succ_eq (n - 1) (r - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    exact h
  have hcomm : n * (n - 1).choose (r - 1) = n.choose (r - 1) * (n - (r - 1)) := by
    rw [Nat.mul_comm]
    exact hnat
  exact_mod_cast hcomm.symm

lemma card_powersetCard_univ {n r : ℕ} :
    ((Finset.univ : Finset (Fin n)).powersetCard r).card = n.choose r := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_powersetCard_erase {n r : ℕ} (i : Fin n) :
    ((Finset.univ.erase i).powersetCard r).card = (n - 1).choose r := by
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

lemma powersetCard_erase_eq_filter {n r : ℕ} (i : Fin n) :
    (Finset.univ.erase i).powersetCard r =
      ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun A => i ∉ A) := by
  ext A
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hsub, hcard⟩
    refine ⟨⟨?_, hcard⟩, fun hi => (Finset.mem_erase.mp (hsub hi)).1 rfl⟩
    intro s hs
    exact (Finset.mem_erase.mp (hsub hs)).2
  · rintro ⟨⟨hsub, hcard⟩, hi⟩
    refine ⟨fun s hs => ?_, hcard⟩
    rw [Finset.mem_erase]
    exact ⟨fun hsi => hi (hsi ▸ hs), hsub hs⟩

lemma sum_insert_powersetCard {n r : ℕ} (hr1 : 1 ≤ r) (F : Finset (Fin n) → ℝ) :
    (r : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r, F B =
      ∑ i : Fin n, ∑ A ∈ (Finset.univ.erase i).powersetCard (r - 1), F (insert i A) := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  have hinner : ∀ i : Fin n,
      (∑ A ∈ (Finset.univ.erase i).powersetCard (r - 1), F (insert i A)) =
      ∑ B ∈ P, if i ∈ B then F B else 0 := by
    intro i
    have hbij : (∑ A ∈ (Finset.univ.erase i).powersetCard (r - 1), F (insert i A)) =
        ∑ B ∈ P.filter (fun B => i ∈ B), F B := by
      apply Finset.sum_bij (fun A _ => insert i A)
      · intro A hA
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hA' := Finset.mem_powersetCard.mp hA
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self i A⟩
        · intro s hs
          exact Finset.mem_univ s
        · have hiA : i ∉ A := fun h => (Finset.mem_erase.mp (hA'.1 h)).1 rfl
          rw [Finset.card_insert_of_notMem hiA, hA'.2]
          omega
      · intro A₁ hA₁ A₂ hA₂ heq
        have hnot1 : i ∉ A₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA₁).1 h)).1 rfl
        have hnot2 : i ∉ A₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA₂).1 h)).1 rfl
        rw [← Finset.erase_insert hnot1, ← Finset.erase_insert hnot2, heq]
      · intro B hB
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
        rcases hB with ⟨⟨hsub, hcard⟩, hiB⟩
        refine ⟨B.erase i, ?_, Finset.insert_erase hiB⟩
        rw [Finset.mem_powersetCard]
        refine ⟨?_, by rw [Finset.card_erase_of_mem hiB, hcard]⟩
        intro s hs
        rw [Finset.mem_erase]
        exact ⟨(Finset.mem_erase.mp hs).1, hsub (Finset.mem_erase.mp hs).2⟩
      · intro A _
        rfl
    rw [hbij, Finset.sum_filter]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  symm
  calc
    (∑ B ∈ P, ∑ i : Fin n, if i ∈ B then F B else 0)
        = ∑ B ∈ P, (B.card : ℝ) * F B := by
          apply Finset.sum_congr rfl
          intro B _
          have hBsum : (∑ i : Fin n, if i ∈ B then F B else 0) = (B.card : ℝ) * F B := by
            rw [show (∑ i : Fin n, if i ∈ B then F B else 0) = ∑ i ∈ B, F B by
              rw [← Finset.sum_filter]
              congr 1
              ext i
              simp]
            rw [Finset.sum_const, nsmul_eq_mul]
          exact hBsum
    _ = ∑ B ∈ P, (r : ℝ) * F B := by
          apply Finset.sum_congr rfl
          intro B hB
          rw [(Finset.mem_powersetCard.mp hB).2]
    _ = (r : ℝ) * ∑ B ∈ P, F B := by
          rw [Finset.mul_sum]

lemma sum_notMem_powersetCard {n r : ℕ} (F : Finset (Fin n) → ℝ) :
    ∑ i : Fin n, ∑ A ∈ (Finset.univ.erase i).powersetCard r, F A =
      (n - r : ℕ) * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, F A := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  have hset : ∀ i : Fin n, (Finset.univ.erase i).powersetCard r =
      P.filter (fun A => i ∉ A) := fun i => powersetCard_erase_eq_filter i
  simp_rw [hset, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    (∑ A ∈ P, ∑ i : Fin n, if i ∉ A then F A else 0)
        = ∑ A ∈ P, ((n - A.card : ℕ) : ℝ) * F A := by
          apply Finset.sum_congr rfl
          intro A _
          have hAsum : (∑ i : Fin n, if i ∉ A then F A else 0) =
              ((n - A.card : ℕ) : ℝ) * F A := by
            rw [show (∑ i : Fin n, if i ∉ A then F A else 0) =
                ∑ i ∈ (Finset.univ \ A : Finset (Fin n)), F A by
              rw [← Finset.sum_filter]
              congr 1
              ext i
              simp [Finset.mem_sdiff, Finset.mem_univ]]
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ A)]
            simp [Fintype.card_fin]
          exact hAsum
    _ = ∑ A ∈ P, ((n - r : ℕ) : ℝ) * F A := by
          apply Finset.sum_congr rfl
          intro A hA
          rw [(Finset.mem_powersetCard.mp hA).2]
    _ = ((n - r : ℕ) : ℝ) * ∑ A ∈ P, F A := by
          rw [Finset.mul_sum]

lemma powersetCard_telescoping {n : ℕ} (hn : 0 < n) (F : Finset (Fin n) → ℝ) :
    F (Finset.univ : Finset (Fin n)) - F ∅ =
      ∑ r ∈ Finset.Icc 1 n,
        (1 / (n : ℝ)) * ∑ i : Fin n,
          (1 / ((n - 1).choose (r - 1) : ℝ)) *
            ∑ A ∈ (Finset.univ.erase i).powersetCard (r - 1),
              (F (insert i A) - F A) := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  let S : ℕ → ℝ := fun r => ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r, F B
  let a : ℕ → ℝ := fun r => S r / (n.choose r : ℝ)
  have hterm : ∀ r ∈ Finset.Icc 1 n,
      (1 / (n : ℝ)) * ∑ i : Fin n,
          (1 / ((n - 1).choose (r - 1) : ℝ)) *
            ∑ A ∈ (Finset.univ.erase i).powersetCard (r - 1),
              (F (insert i A) - F A) =
      a r - a (r - 1) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
    have hCn : ((n.choose r : ℝ) ≠ 0) := by
      have : 0 < n.choose r := Nat.choose_pos hrn
      exact_mod_cast Nat.ne_of_gt this
    have hCn1 : (((n - 1).choose (r - 1) : ℝ) ≠ 0) := by
      have hle : r - 1 ≤ n - 1 := by omega
      have : 0 < (n - 1).choose (r - 1) := Nat.choose_pos hle
      exact_mod_cast Nat.ne_of_gt this
    have hsub : n - (r - 1) = n - r + 1 := by omega
    have hsubreal : ((n - r + 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - r + 1 := by omega
      exact_mod_cast Nat.ne_of_gt this
    let I : Fin n → ℝ := fun i =>
      ∑ A ∈ (Finset.univ.erase i).powersetCard (r - 1), F (insert i A)
    let J : Fin n → ℝ := fun i =>
      ∑ A ∈ (Finset.univ.erase i).powersetCard (r - 1), F A
    have hIbase := sum_insert_powersetCard (n := n) (r := r) hr1 F
    have hI : S r = (1 / (r : ℝ)) * ∑ i : Fin n, I i := by
      have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0 < r)
      change S r = (1 / (r : ℝ)) * ∑ i : Fin n, I i
      field_simp [hrne]
      simpa [I, mul_comm] using hIbase
    have hJbase := sum_notMem_powersetCard (n := n) (r := r - 1) F
    rw [hsub] at hJbase
    have hJ : S (r - 1) = (1 / ((n - r + 1 : ℕ) : ℝ)) * ∑ i : Fin n, J i := by
      change S (r - 1) = (1 / ((n - r + 1 : ℕ) : ℝ)) * ∑ i : Fin n, J i
      field_simp [hsubreal]
      simpa [J, mul_comm] using hJbase.symm
    have hcoeff : (1 / (r : ℝ)) / (n.choose r : ℝ) =
        1 / ((n : ℝ) * ((n - 1).choose (r - 1) : ℝ)) := by
      have hc := choose_mul_pred_eq (n := n) (r := r) hr1 hrn
      calc
        (1 / (r : ℝ)) / (n.choose r : ℝ)
            = 1 / ((r : ℝ) * (n.choose r : ℝ)) := by ring
        _ = 1 / ((n : ℝ) * ((n - 1).choose (r - 1) : ℝ)) := by
              congr 1
              simpa [mul_comm] using hc
    have hcoeff' : (1 / ((n - r + 1 : ℕ) : ℝ)) / (n.choose (r - 1) : ℝ) =
        1 / ((n : ℝ) * ((n - 1).choose (r - 1) : ℝ)) := by
      have hc := choose_pred_mul_sub_eq (n := n) (r := r) hr1 hrn
      calc
        (1 / ((n - r + 1 : ℕ) : ℝ)) / (n.choose (r - 1) : ℝ)
            = 1 / (((n - r + 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ)) := by ring
        _ = 1 / ((n : ℝ) * ((n - 1).choose (r - 1) : ℝ)) := by
              congr 1
              rw [← hsub]
              simpa [mul_comm] using hc
    simp_rw [Finset.sum_sub_distrib]
    change (1 / (n : ℝ)) * ∑ i : Fin n,
      (1 / ((n - 1).choose (r - 1) : ℝ)) * (I i - J i) = a r - a (r - 1)
    rw [show (∑ i : Fin n, (1 / ((n - 1).choose (r - 1) : ℝ)) * (I i - J i)) =
        (1 / ((n - 1).choose (r - 1) : ℝ)) *
          ((∑ i : Fin n, I i) - (∑ i : Fin n, J i)) by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]]
    unfold a
    rw [hI, hJ]
    rw [show ((1 / (r : ℝ)) * ∑ i : Fin n, I i) / (n.choose r : ℝ) =
        ((1 / (r : ℝ)) / (n.choose r : ℝ)) * ∑ i : Fin n, I i by ring]
    rw [show ((1 / ((n - r + 1 : ℕ) : ℝ)) * ∑ i : Fin n, J i) /
        (n.choose (r - 1) : ℝ) =
        ((1 / ((n - r + 1 : ℕ) : ℝ)) / (n.choose (r - 1) : ℝ)) *
          ∑ i : Fin n, J i by ring]
    rw [hcoeff, hcoeff']
    field_simp [hnR, hCn1]
  have hsum := Finset.sum_congr rfl hterm
  rw [hsum]
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (fun k => k + 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hr
      exact ⟨r - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image]
  · simp_rw [Nat.add_sub_cancel]
    rw [Finset.sum_range_sub a n]
    have hpowfull : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      have h := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
      simpa using h
    simp [a, S, Finset.powersetCard_zero, hpowfull, Nat.choose_self, Nat.choose_zero_right]
  · intro x _ y _ h
    exact Nat.succ.inj h

end SubsetTelescoping

section ConvolutionCoefficientBounds

noncomputable section

/-- Grouped coefficients for the nested Taylor remainder. -/
def convCoef {d : ℕ} (δ : (Fin d → ℕ) → ℝ) (V : Vec d) (ℓ q : ℕ)
    (θ : Fin d → ℕ) : ℝ :=
  ∑ α ∈ (Finset.finAntidiagonal d ℓ).filter (fun α => ∀ j, α j ≤ θ j),
    δ α * monomial (fun j => θ j - α j) V /
      ((alphaFactorial α : ℝ) * (alphaFactorial (fun j => θ j - α j) : ℝ))

lemma fi_degree_eq {d : ℕ} {k : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ Finset.finAntidiagonal d k) : degree α = k := by
  simpa [degree, Finset.mem_finAntidiagonal] using hα

lemma sum_finAntidiagonal_sub_filter {d ℓ q : ℕ} (α : Fin d → ℕ) (hα : degree α = ℓ)
    (f : (Fin d → ℕ) → ℝ) :
    (∑ θ ∈ (Finset.finAntidiagonal d (ℓ + q)).filter (fun θ => ∀ j, α j ≤ θ j),
        f (fun j => θ j - α j)) =
      ∑ ν ∈ Finset.finAntidiagonal d q, f ν := by
  classical
  apply Finset.sum_bij (fun θ _ => fun j => θ j - α j)
  · intro θ hθ
    rw [Finset.mem_finAntidiagonal]
    have hθ' := Finset.mem_filter.mp hθ
    have hle : ∀ j, α j ≤ θ j := hθ'.2
    have hdegθ : degree θ = ℓ + q := by
      simpa [degree, Finset.mem_finAntidiagonal] using hθ'.1
    have hsub : (∑ j : Fin d, (θ j - α j)) + ∑ j : Fin d, α j = ∑ j : Fin d, θ j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact Nat.sub_add_cancel (hle j)
    have hαsum : (∑ j : Fin d, α j) = ℓ := by simpa [degree] using hα
    have hθsum : (∑ j : Fin d, θ j) = ℓ + q := by simpa [degree] using hdegθ
    rw [hαsum, hθsum] at hsub
    change (∑ j : Fin d, (θ j - α j)) = q
    omega
  · intro θ₁ h₁ θ₂ h₂ heq
    have hle₁ : ∀ j, α j ≤ θ₁ j := (Finset.mem_filter.mp h₁).2
    have hle₂ : ∀ j, α j ≤ θ₂ j := (Finset.mem_filter.mp h₂).2
    funext j
    have hj := congr_fun heq j
    have := hle₁ j
    have := hle₂ j
    omega
  · intro ν hν
    refine ⟨fun j => α j + ν j, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_finAntidiagonal]
      have hνdeg : degree ν = q := fi_degree_eq hν
      refine ⟨?_, fun j => Nat.le_add_right (α j) (ν j)⟩
      show ∑ j : Fin d, (α j + ν j) = ℓ + q
      rw [Finset.sum_add_distrib, ← degree, hα, ← degree, hνdeg]
    · funext j
      simp [madd]
  · intro θ _
    rfl

lemma convCoef_sq_sum_le {d ℓ q : ℕ} (δ : (Fin d → ℕ) → ℝ) (V : Vec d) :
    (∑ θ ∈ Finset.finAntidiagonal d (ℓ + q),
      (convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ)) ≤
      ((2 : ℝ) ^ (2 * (ℓ + q))) * (norm2 V) ^ (2 * q) / (q.factorial : ℝ) *
        ∑ α ∈ Finset.finAntidiagonal d ℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ) := by
  classical
  let Pℓ := Finset.finAntidiagonal d ℓ
  let Pq := Finset.finAntidiagonal d q
  let Ptot := Finset.finAntidiagonal d (ℓ + q)
  let S : (Fin d → ℕ) → Finset (Fin d → ℕ) := fun θ =>
    Pℓ.filter (fun α => ∀ j, α j ≤ θ j)
  let t : (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun θ α =>
    δ α * monomial (fun j => θ j - α j) V /
      ((alphaFactorial α : ℝ) * (alphaFactorial (fun j => θ j - α j) : ℝ))
  have hcs : ∀ θ : Fin d → ℕ, (convCoef δ V ℓ q θ) ^ 2 ≤
      ((S θ).card : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2 := by
    intro θ
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (S θ) (fun _ => (1 : ℝ)) (fun α => t θ α)
    have hc' : (∑ α ∈ S θ, (1 : ℝ) * t θ α) ^ 2 ≤
        (∑ α ∈ S θ, (1 : ℝ) ^ 2) * ∑ α ∈ S θ, (t θ α) ^ 2 := hc
    simpa [convCoef, S, t, Finset.sum_const, nsmul_eq_mul] using hc'
  have hterm : ∀ θ ∈ Ptot,
      (convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ) ≤
        ((2 : ℝ) ^ (ℓ + q)) * ((alphaFactorial θ : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) := by
    intro θ hθ
    have hdeg : degree θ = ℓ + q := fi_degree_eq hθ
    have hcard : ((S θ).card : ℝ) ≤ ((2 : ℝ) ^ (ℓ + q)) := by
      have hnat := card_filter_finAntidiagonal_le_two_pow (d := d) (ℓ := ℓ) θ
      have hnat' : (S θ).card ≤ 2 ^ degree θ := hnat
      rw [hdeg] at hnat'
      exact_mod_cast hnat'
    have hfac_nonneg : 0 ≤ (alphaFactorial θ : ℝ) := by positivity
    calc
      (convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ)
          ≤ (((S θ).card : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) * (alphaFactorial θ : ℝ) :=
            mul_le_mul_of_nonneg_right (hcs θ) hfac_nonneg
      _ ≤ ((2 : ℝ) ^ (ℓ + q) * ∑ α ∈ S θ, (t θ α) ^ 2) * (alphaFactorial θ : ℝ) := by
            gcongr
      _ = ((2 : ℝ) ^ (ℓ + q)) * ((alphaFactorial θ : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) := by
            ring
  have hsum_le := Finset.sum_le_sum hterm
  have hreindex : (∑ θ ∈ Ptot, (alphaFactorial θ : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) =
      ∑ α ∈ Pℓ, ∑ ν ∈ Pq,
        ((alphaFactorial (madd α ν) : ℝ) *
          (δ α * monomial ν V /
            ((alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ))) ^ 2) := by
    have hstep1 : (∑ θ ∈ Ptot, (alphaFactorial θ : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) =
        ∑ θ ∈ Ptot, ∑ α ∈ Pℓ,
          (if ∀ j, α j ≤ θ j then (alphaFactorial θ : ℝ) * (t θ α) ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro θ _
      have hS : (∑ α ∈ S θ, (t θ α) ^ 2) =
          ∑ α ∈ Pℓ, if ∀ j, α j ≤ θ j then (t θ α) ^ 2 else 0 := by
        dsimp [S]
        rw [Finset.sum_filter]
      rw [hS, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      by_cases h : ∀ j, α j ≤ θ j <;> simp [h]
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α hα
    have hαdeg : degree α = ℓ := fi_degree_eq hα
    have hsub := sum_finAntidiagonal_sub_filter (d := d) (ℓ := ℓ) (q := q) α hαdeg
      (fun ν => (alphaFactorial (madd α ν) : ℝ) *
        (δ α * monomial ν V / ((alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ))) ^ 2)
    change (∑ θ ∈ Ptot, if ∀ j, α j ≤ θ j then
      (alphaFactorial θ : ℝ) * (t θ α) ^ 2 else 0) = _
    rw [show (∑ θ ∈ Ptot, if ∀ j, α j ≤ θ j then
      (alphaFactorial θ : ℝ) * (t θ α) ^ 2 else 0) =
      ∑ θ ∈ Ptot.filter (fun θ => ∀ j, α j ≤ θ j),
        (alphaFactorial θ : ℝ) * (t θ α) ^ 2 by rw [Finset.sum_filter]]
    rw [show (∑ θ ∈ Ptot.filter (fun θ => ∀ j, α j ≤ θ j),
        (alphaFactorial θ : ℝ) * (t θ α) ^ 2) =
        ∑ ν ∈ Pq, (alphaFactorial (madd α ν) : ℝ) *
          (δ α * monomial ν V / ((alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ))) ^ 2 by
      dsimp [Ptot, Pq]
      trans (∑ θ ∈ (Finset.finAntidiagonal d (ℓ + q)).filter
          (fun θ => ∀ j, α j ≤ θ j),
        (alphaFactorial (madd α (fun j => θ j - α j)) : ℝ) *
          (δ α * monomial (fun j => θ j - α j) V /
            ((alphaFactorial α : ℝ) * (alphaFactorial (fun j => θ j - α j) : ℝ))) ^ 2)
      · apply Finset.sum_congr rfl
        intro θ hθ
        have hle : ∀ j, α j ≤ θ j := (Finset.mem_filter.mp hθ).2
        have hmadd : madd α (fun j => θ j - α j) = θ := by
          funext j
          simp [madd, Nat.add_sub_cancel' (hle j)]
        simp [t, hmadd]
      · exact hsub]
  have hbound : ∀ α ∈ Pℓ, ∀ ν ∈ Pq,
      ((alphaFactorial (madd α ν) : ℝ) *
        (δ α * monomial ν V / ((alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ))) ^ 2) ≤
      ((2 : ℝ) ^ (ℓ + q)) *
        ((δ α) ^ 2 / (alphaFactorial α : ℝ)) *
          (monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) := by
    intro α hα ν hν
    have hαdeg : degree α = ℓ := fi_degree_eq hα
    have hνdeg : degree ν = q := fi_degree_eq hν
    have hfacα : (0 : ℝ) < (alphaFactorial α : ℝ) := by exact_mod_cast alphaFactorial_pos α
    have hfacν : (0 : ℝ) < (alphaFactorial ν : ℝ) := by exact_mod_cast alphaFactorial_pos ν
    have hfacm : (0 : ℝ) ≤ (alphaFactorial (madd α ν) : ℝ) := by positivity
    have hfac_le_nat := alphaFactorial_madd_le_two_pow α ν
    rw [hαdeg, hνdeg] at hfac_le_nat
    have hfac_le : (alphaFactorial (madd α ν) : ℝ) ≤
        ((2 : ℝ) ^ (ℓ + q)) * (alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ) := by
      exact_mod_cast hfac_le_nat
    have hsq_nonneg : 0 ≤ (δ α * monomial ν V /
        ((alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ))) ^ 2 := sq_nonneg _
    calc
      ((alphaFactorial (madd α ν) : ℝ) *
          (δ α * monomial ν V / ((alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ))) ^ 2)
          ≤ (((2 : ℝ) ^ (ℓ + q)) * (alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ)) *
              (δ α * monomial ν V / ((alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ))) ^ 2 := by
                exact mul_le_mul_of_nonneg_right hfac_le hsq_nonneg
      _ = ((2 : ℝ) ^ (ℓ + q)) * ((δ α) ^ 2 / (alphaFactorial α : ℝ)) *
            (monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) := by
              field_simp [hfacα.ne', hfacν.ne']
  have hsum_bound := Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun ν hν => hbound α hα ν hν
  have hfactor : (∑ α ∈ Pℓ, ∑ ν ∈ Pq,
      ((2 : ℝ) ^ (ℓ + q)) * ((δ α) ^ 2 / (alphaFactorial α : ℝ)) *
        (monomial ν V * monomial ν V / (alphaFactorial ν : ℝ))) =
      ((2 : ℝ) ^ (ℓ + q)) *
        (∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ)) *
          (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) := by
    calc
      (∑ α ∈ Pℓ, ∑ ν ∈ Pq,
        ((2 : ℝ) ^ (ℓ + q)) * ((δ α) ^ 2 / (alphaFactorial α : ℝ)) *
          (monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)))
          = ∑ α ∈ Pℓ, ((2 : ℝ) ^ (ℓ + q)) * ((δ α) ^ 2 / (alphaFactorial α : ℝ)) *
              (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) := by
                apply Finset.sum_congr rfl
                intro α _
                exact (Finset.mul_sum Pq
                  (fun ν => monomial ν V * monomial ν V / (alphaFactorial ν : ℝ))
                  (((2 : ℝ) ^ (ℓ + q)) * ((δ α) ^ 2 / (alphaFactorial α : ℝ)))).symm
      _ = ((2 : ℝ) ^ (ℓ + q)) *
            (∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ)) *
              (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) := by
                calc
                  (∑ α ∈ Pℓ, ((2 : ℝ) ^ (ℓ + q)) *
                      ((δ α) ^ 2 / (alphaFactorial α : ℝ)) *
                        (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)))
                      = (∑ α ∈ Pℓ, ((2 : ℝ) ^ (ℓ + q)) *
                          ((δ α) ^ 2 / (alphaFactorial α : ℝ))) *
                            (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) := by
                        exact (Finset.sum_mul Pℓ
                          (fun α => ((2 : ℝ) ^ (ℓ + q)) *
                            ((δ α) ^ 2 / (alphaFactorial α : ℝ)))
                          (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ))).symm
                  _ = ((2 : ℝ) ^ (ℓ + q)) *
                        (∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ)) *
                          (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) := by
                        congr 1
                        exact (Finset.mul_sum Pℓ
                          (fun α => (δ α) ^ 2 / (alphaFactorial α : ℝ))
                          ((2 : ℝ) ^ (ℓ + q))).symm
  have hmono : (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ)) =
      (norm2 V) ^ (2 * q) / (q.factorial : ℝ) := by
    simpa [Pq] using multinomial_monomial_sq_sum q V
  have houter : (∑ θ ∈ Ptot, (convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ)) ≤
      ((2 : ℝ) ^ (ℓ + q)) *
        (∑ θ ∈ Ptot, (alphaFactorial θ : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) := by
    calc
      (∑ θ ∈ Ptot, (convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ))
          = ∑ θ ∈ Ptot, ((convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ)) := rfl
      _ ≤ ∑ θ ∈ Ptot, ((2 : ℝ) ^ (ℓ + q)) *
            ((alphaFactorial θ : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) := hsum_le
      _ = ((2 : ℝ) ^ (ℓ + q)) *
            (∑ θ ∈ Ptot, (alphaFactorial θ : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) := by
              rw [Finset.mul_sum]
  calc
    (∑ θ ∈ Ptot, (convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ))
        ≤ ((2 : ℝ) ^ (ℓ + q)) *
            (∑ θ ∈ Ptot, (alphaFactorial θ : ℝ) * ∑ α ∈ S θ, (t θ α) ^ 2) := houter
    _ = ((2 : ℝ) ^ (ℓ + q)) *
          (∑ α ∈ Pℓ, ∑ ν ∈ Pq,
            ((alphaFactorial (madd α ν) : ℝ) *
              (δ α * monomial ν V /
                ((alphaFactorial α : ℝ) * (alphaFactorial ν : ℝ))) ^ 2)) := by rw [hreindex]
    _ ≤ ((2 : ℝ) ^ (ℓ + q)) *
          (((2 : ℝ) ^ (ℓ + q)) *
            (∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ)) *
              (∑ ν ∈ Pq, monomial ν V * monomial ν V / (alphaFactorial ν : ℝ))) := by
          rw [← hfactor]
          exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = ((2 : ℝ) ^ (2 * (ℓ + q))) * (norm2 V) ^ (2 * q) / (q.factorial : ℝ) *
          ∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ) := by
          rw [hmono]
          have hpow : ((2 : ℝ) ^ (ℓ + q)) * ((2 : ℝ) ^ (ℓ + q)) =
              (2 : ℝ) ^ (2 * (ℓ + q)) := by
            rw [← pow_add]
            congr 1
            ring
          calc
            ((2 : ℝ) ^ (ℓ + q)) * ((((2 : ℝ) ^ (ℓ + q)) *
                (∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ))) *
                  ((norm2 V) ^ (2 * q) / (q.factorial : ℝ)))
                = (((2 : ℝ) ^ (ℓ + q)) * ((2 : ℝ) ^ (ℓ + q))) *
                  (∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ)) *
                    ((norm2 V) ^ (2 * q) / (q.factorial : ℝ)) := by ring
            _ = ((2 : ℝ) ^ (2 * (ℓ + q))) *
                  (∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ)) *
                    ((norm2 V) ^ (2 * q) / (q.factorial : ℝ)) := by rw [hpow]
            _ = ((2 : ℝ) ^ (2 * (ℓ + q))) * (norm2 V) ^ (2 * q) /
                  (q.factorial : ℝ) *
                    (∑ α ∈ Pℓ, (δ α) ^ 2 / (alphaFactorial α : ℝ)) := by ring

end

end ConvolutionCoefficientBounds

section ShiftedTaylorCalculus

noncomputable section

/-- Directional derivative of order `r` of a multi-index derivative. -/
def mdPolyDeriv {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (α : Fin d → ℕ) (r : ℕ)
    (x y : Vec d) : ℝ :=
  ∑ ν ∈ Finset.finAntidiagonal d r,
    ((r.factorial : ℝ) / (alphaFactorial ν : ℝ)) * monomial ν y *
      mdDeriv σ g (madd α ν) x

lemma hasDerivAt_mdPolyDeriv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (α : Fin d → ℕ) (r : ℕ) (y x : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mdPolyDeriv σ g α r (x + s • y) y)
      (mdPolyDeriv σ g α (r + 1) (x + t • y) y) t := by
  unfold mdPolyDeriv
  have hsum : HasDerivAt (fun s : ℝ =>
      ∑ ν ∈ Finset.finAntidiagonal d r,
        ((r.factorial : ℝ) / (alphaFactorial ν : ℝ)) * monomial ν y *
          mdDeriv σ g (madd α ν) (x + s • y))
      (∑ ν ∈ Finset.finAntidiagonal d r,
        ((r.factorial : ℝ) / (alphaFactorial ν : ℝ)) * monomial ν y *
          ∑ j : Fin d, y j * mdDeriv σ g (increment (madd α ν) j) (x + t • y)) t := by
    apply HasDerivAt.fun_sum (u := Finset.finAntidiagonal d r)
    intro ν _
    exact (hasDerivAt_mdDeriv hσ hg_meas hg_bound (madd α ν) y x t).const_mul _
  convert hsum using 1
  symm
  calc
    (∑ ν ∈ Finset.finAntidiagonal d r,
        ((r.factorial : ℝ) / (alphaFactorial ν : ℝ)) * monomial ν y *
          ∑ j : Fin d, y j * mdDeriv σ g (increment (madd α ν) j) (x + t • y))
        = ∑ ν ∈ Finset.finAntidiagonal d r, ∑ j : Fin d,
            ((r.factorial : ℝ) / (alphaFactorial ν : ℝ)) *
              monomial (increment ν j) y *
                mdDeriv σ g (madd α (increment ν j)) (x + t • y) := by
          apply Finset.sum_congr rfl
          intro ν _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          have hmadd : increment (madd α ν) j = madd α (increment ν j) := by
            funext k
            by_cases hkj : k = j
            · subst k
              simp [increment, madd]
              omega
            · simp [increment, madd, hkj]
          rw [hmadd]
          calc
            ((r.factorial : ℝ) / (alphaFactorial ν : ℝ)) * monomial ν y *
                (y j * mdDeriv σ g (madd α (increment ν j)) (x + t • y))
                = ((r.factorial : ℝ) / (alphaFactorial ν : ℝ)) *
                    (monomial ν y * y j) *
                      mdDeriv σ g (madd α (increment ν j)) (x + t • y) := by ring
            _ = ((r.factorial : ℝ) / (alphaFactorial ν : ℝ)) *
                  monomial (increment ν j) y *
                    mdDeriv σ g (madd α (increment ν j)) (x + t • y) := by
                  rw [← monomial_increment]
    _ = ∑ β ∈ Finset.finAntidiagonal d (r + 1),
          (((r + 1).factorial : ℝ) / (alphaFactorial β : ℝ)) * monomial β y *
            mdDeriv σ g (madd α β) (x + t • y) := by
          simpa [mul_assoc] using (sum_increment_weighted
            (F := fun β => monomial β y * mdDeriv σ g (madd α β) (x + t • y)))

lemma iteratedDeriv_mdDeriv_line {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (α : Fin d → ℕ) (r : ℕ) (x y : Vec d) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ => mdDeriv σ g α (x + s • y)) t =
      mdPolyDeriv σ g α r (x + t • y) y := by
  induction r generalizing t with
  | zero =>
    rw [iteratedDeriv_zero]
    unfold mdPolyDeriv
    rw [finAntidiagonal_zero_eq, Finset.sum_singleton]
    have hmadd0 : madd α (0 : Fin d → ℕ) = α := by
      funext j
      simp [madd]
    rw [hmadd0]
    simp [alphaFactorial, monomial]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv r (fun s : ℝ => mdDeriv σ g α (x + s • y)) =
        fun u : ℝ => mdPolyDeriv σ g α r (x + u • y) y := by
      funext u
      exact ih u
    rw [hEq]
    exact (hasDerivAt_mdPolyDeriv hσ hg_meas hg_bound α r y x t).deriv

lemma contDiff_mdDeriv_line {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (α : Fin d → ℕ) (y x : Vec d) (n : ℕ) :
    ContDiff ℝ n (fun s : ℝ => mdDeriv σ g α (x + s • y)) := by
  obtain ⟨l, hl, _⟩ := exists_list_seqCount α
  have hfun : (fun s : ℝ => mdDeriv σ g α (x + s • y)) =
      fun s : ℝ => seqDeriv l (gaussianConv σ g) (x + s • y) := by
    funext s
    rw [seqDeriv_gaussianConv_eq_mdDeriv hσ hg_meas hg_bound l, hl]
  rw [hfun]
  exact contDiff_seqDeriv_gaussianConv_line hσ hg_meas hg_bound l y x n

lemma iteratedDeriv_mdDeriv_sum_line {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ) (r : ℕ)
    (x y : Vec d) (t : ℝ) :
    iteratedDeriv r (fun u : ℝ => ∑ α ∈ s, c α * mdDeriv σ g α (x + u • y)) t =
      ∑ α ∈ s, c α * mdPolyDeriv σ g α r (x + t • y) y := by
  induction r generalizing t with
  | zero =>
    rw [iteratedDeriv_zero]
    apply Finset.sum_congr rfl
    intro α _
    unfold mdPolyDeriv
    rw [finAntidiagonal_zero_eq, Finset.sum_singleton]
    have hmadd0 : madd α (0 : Fin d → ℕ) = α := by
      funext j
      simp [madd]
    rw [hmadd0]
    simp [alphaFactorial, monomial]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv r (fun u : ℝ => ∑ α ∈ s, c α * mdDeriv σ g α (x + u • y)) =
        fun u : ℝ => ∑ α ∈ s, c α * mdPolyDeriv σ g α r (x + u • y) y := by
      funext u
      exact ih u
    rw [hEq]
    have hderiv := HasDerivAt.fun_sum (u := s) (fun α _ =>
      (hasDerivAt_mdPolyDeriv hσ hg_meas hg_bound α r y x t).const_mul (c α))
    exact hderiv.deriv

lemma sum_convCoef_mdDeriv {d ℓ q : ℕ} {σ : ℝ} (g : Vec d → ℝ)
    (δ : (Fin d → ℕ) → ℝ) (V x : Vec d) :
    (∑ θ ∈ Finset.finAntidiagonal d (ℓ + q), convCoef δ V ℓ q θ * mdDeriv σ g θ x) =
      ∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) *
          (mdPolyDeriv σ g α q x V / (q.factorial : ℝ)) := by
  classical
  let Pℓ := Finset.finAntidiagonal d ℓ
  let Pq := Finset.finAntidiagonal d q
  rw [show (∑ α ∈ Pℓ, (δ α / (alphaFactorial α : ℝ)) *
        (mdPolyDeriv σ g α q x V / (q.factorial : ℝ))) =
      ∑ α ∈ Pℓ, ∑ ν ∈ Pq,
        (δ α / (alphaFactorial α : ℝ)) * (monomial ν V / (alphaFactorial ν : ℝ)) *
          mdDeriv σ g (madd α ν) x by
    apply Finset.sum_congr rfl
    intro α _
    unfold mdPolyDeriv
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν hν
    have hq : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
    have hν : (0 : ℝ) < (alphaFactorial ν : ℝ) := by exact_mod_cast alphaFactorial_pos ν
    field_simp [hq.ne', hν.ne']
    ]
  have hreindex :
      (∑ θ ∈ Finset.finAntidiagonal d (ℓ + q), convCoef δ V ℓ q θ * mdDeriv σ g θ x) =
      ∑ θ ∈ Finset.finAntidiagonal d (ℓ + q), ∑ α ∈ Pℓ,
        if ∀ j, α j ≤ θ j then
          (δ α * monomial (fun j => θ j - α j) V /
            ((alphaFactorial α : ℝ) * (alphaFactorial (fun j => θ j - α j) : ℝ))) *
              mdDeriv σ g θ x
        else 0 := by
    apply Finset.sum_congr rfl
    intro θ _
    unfold convCoef
    dsimp [Pℓ]
    rw [Finset.sum_mul]
    rw [Finset.sum_filter]
  rw [hreindex, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α hα
  have hαdeg : degree α = ℓ := fi_degree_eq hα
  rw [← Finset.sum_filter]
  have hsub := sum_finAntidiagonal_sub_filter (d := d) (ℓ := ℓ) (q := q) α hαdeg
    (fun ν => (δ α / (alphaFactorial α : ℝ)) *
      (monomial ν V / (alphaFactorial ν : ℝ)) * mdDeriv σ g (madd α ν) x)
  dsimp [Pq]
  trans (∑ θ ∈ (Finset.finAntidiagonal d (ℓ + q)).filter
      (fun θ => ∀ j, α j ≤ θ j),
        (δ α / (alphaFactorial α : ℝ)) *
          (monomial (fun j => θ j - α j) V /
            (alphaFactorial (fun j => θ j - α j) : ℝ)) *
          mdDeriv σ g (madd α (fun j => θ j - α j)) x)
  · apply Finset.sum_congr rfl
    intro θ hθ
    have hle : ∀ j, α j ≤ θ j := (Finset.mem_filter.mp hθ).2
    have hmadd : madd α (fun j => θ j - α j) = θ := by
      funext j
      simp [madd, Nat.add_sub_cancel' (hle j)]
    rw [hmadd]
    have hfacα : (alphaFactorial α : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos α))
    have hfacν : (alphaFactorial (fun j => θ j - α j) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos (fun j => θ j - α j)))
    field_simp [hfacα, hfacν]
  · rw [hsub]

lemma sum_convCoef_mdDeriv_div {d ℓ q : ℕ} {σ : ℝ} (g : Vec d → ℝ)
    (δ : (Fin d → ℕ) → ℝ) (V x : Vec d) :
    (∑ θm ∈ Finset.finAntidiagonal d (ℓ + q),
        convCoef δ V ℓ q θm * mdDeriv σ g θm x) =
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) * mdPolyDeriv σ g α q x V) /
          (q.factorial : ℝ) := by
  rw [sum_convCoef_mdDeriv]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro α _
  ring

lemma exists_taylor_mdDeriv_sum {d ℓ q : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (δ : (Fin d → ℕ) → ℝ) (base V : Vec d) (hq : 0 < q) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
          (δ α / (alphaFactorial α : ℝ)) *
            (mdDeriv σ g α (base + V) - mdDeriv σ g α base)) =
        (∑ r ∈ Finset.Icc 1 q, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α / (alphaFactorial α : ℝ)) *
              (mdPolyDeriv σ g α r base V / (r.factorial : ℝ))) +
        (∑ θm ∈ Finset.finAntidiagonal d (ℓ + q),
            convCoef δ V ℓ q θm *
              (mdDeriv σ g θm (base + θ • V) - mdDeriv σ g θm base)) := by
  classical
  let P := Finset.finAntidiagonal d ℓ
  let c : (Fin d → ℕ) → ℝ := fun α => δ α / (alphaFactorial α : ℝ)
  let F : ℝ → ℝ := fun t => ∑ α ∈ P, c α * mdDeriv σ g α (base + t • V)
  have hcont : ContDiff ℝ q F := by
    apply ContDiff.sum
    intro α _
    exact contDiff_const.mul (contDiff_mdDeriv_line hσ hg_meas hg_bound α V base q)
  have hq' : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have hcontOn : ContDiffOn ℝ (((q - 1 + 1 : ℕ)) : WithTop ℕ∞) F (Set.Icc (0 : ℝ) 1) := by
    rw [hq']
    exact hcont.contDiffOn
  obtain ⟨θ, hθ, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := F) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := q - 1) (by norm_num) hcontOn
  have hF1 : F 1 = F 1 := rfl
  have hsum0 : taylorWithinEval F (q - 1) (Set.Icc (0 : ℝ) 1) 0 1 =
      ∑ m ∈ Finset.range q, (m.factorial : ℝ)⁻¹ * iteratedDeriv m F 0 := by
    rw [taylor_within_apply]
    have hrange : Finset.range ((q - 1) + 1) = Finset.range q := by rw [hq']
    rw [hrange]
    apply Finset.sum_congr rfl
    intro m hm
    have hmq : m < q := Finset.mem_range.mp hm
    have hcontm : ContDiffAt ℝ m F 0 :=
      (hcont.of_le (by exact_mod_cast le_of_lt hmq)).contDiffAt
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hcontm (by simp)
    simp [hwithin]
  have hTaylor' : F 1 - F 0 =
      ((∑ m ∈ Finset.range q, (m.factorial : ℝ)⁻¹ * iteratedDeriv m F 0) - F 0) +
        iteratedDeriv q F θ / (q.factorial : ℝ) := by
    rw [hsum0] at hTaylor
    rw [hq'] at hTaylor
    simp only [sub_zero, one_pow, mul_one] at hTaylor
    linarith
  have hrange_split : Finset.range q = insert 0 ((Finset.range q).erase 0) := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
    constructor
    · intro hm
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · exact Or.inr ⟨hm0, hm⟩
    · rintro (rfl | ⟨_, hm⟩)
      · exact hq
      · exact hm
  have hF0 : F 0 = ∑ α ∈ P, c α * mdDeriv σ g α base := by
    simp [F]
  have hsplit0 : (∑ m ∈ Finset.range q, (m.factorial : ℝ)⁻¹ * iteratedDeriv m F 0) - F 0 =
      ∑ r ∈ Finset.Icc 1 (q - 1), (r.factorial : ℝ)⁻¹ * iteratedDeriv r F 0 := by
    rw [hrange_split, Finset.sum_insert (by simp)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [hF0]
    ring
    have hErase : (Finset.range q).erase 0 = Finset.Icc 1 (q - 1) := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hErase]
  have hIcc : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hqnot : q ∉ Finset.Icc 1 (q - 1) := by simp only [Finset.mem_Icc]; omega
  have hiter0 : ∀ r,
      iteratedDeriv r F 0 = ∑ α ∈ P, c α * mdPolyDeriv σ g α r base V := by
    intro r
    simpa [F, zero_smul, add_zero] using
      iteratedDeriv_mdDeriv_sum_line hσ hg_meas hg_bound P c r base V 0
  have hiterθ : iteratedDeriv q F θ =
      ∑ α ∈ P, c α * mdPolyDeriv σ g α q (base + θ • V) V :=
    iteratedDeriv_mdDeriv_sum_line hσ hg_meas hg_bound P c q base V θ
  let L : ℝ := ∑ r ∈ Finset.Icc 1 q, ∑ α ∈ P, c α * mdPolyDeriv σ g α r base V /
      (r.factorial : ℝ)
  have hsum0' : (∑ r ∈ Finset.Icc 1 (q - 1), (r.factorial : ℝ)⁻¹ * iteratedDeriv r F 0) =
      ∑ r ∈ Finset.Icc 1 (q - 1), ∑ α ∈ P,
        c α * mdPolyDeriv σ g α r base V / (r.factorial : ℝ) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hiter0 r, ← Finset.sum_div, div_eq_mul_inv, mul_comm]
  have hIccsum : L = (∑ r ∈ Finset.Icc 1 (q - 1), ∑ α ∈ P,
        c α * mdPolyDeriv σ g α r base V / (r.factorial : ℝ)) +
      ∑ α ∈ P, c α * mdPolyDeriv σ g α q base V / (q.factorial : ℝ) := by
    unfold L
    rw [hIcc, Finset.sum_insert hqnot, add_comm]
  have hrem :
      (iteratedDeriv q F θ - iteratedDeriv q F 0) / (q.factorial : ℝ) =
        ∑ θm ∈ Finset.finAntidiagonal d (ℓ + q),
          convCoef δ V ℓ q θm *
            (mdDeriv σ g θm (base + θ • V) - mdDeriv σ g θm base) := by
    rw [hiterθ, hiter0 q]
    have hsplitDiv :
        (∑ α ∈ P, c α * mdPolyDeriv σ g α q (base + θ • V) V -
            ∑ α ∈ P, c α * mdPolyDeriv σ g α q base V) / (q.factorial : ℝ) =
          (∑ α ∈ P, c α * mdPolyDeriv σ g α q (base + θ • V) V) / (q.factorial : ℝ) -
            (∑ α ∈ P, c α * mdPolyDeriv σ g α q base V) / (q.factorial : ℝ) := by
      ring
    rw [hsplitDiv]
    rw [← sum_convCoef_mdDeriv_div (g := g) (δ := δ) (V := V) (x := base + θ • V),
      ← sum_convCoef_mdDeriv_div (g := g) (δ := δ) (V := V) (x := base)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro θm _
    ring
  refine ⟨θ, hθ, ?_⟩
  have hFdiff : (∑ α ∈ P, c α * (mdDeriv σ g α (base + V) - mdDeriv σ g α base)) =
      F 1 - F 0 := by
    simp only [F, one_smul, zero_smul, add_zero, c, mul_sub, Finset.sum_sub_distrib]
  have hLdef :
      (∑ r ∈ Finset.Icc 1 q, ∑ α ∈ P,
          c α * mdPolyDeriv σ g α r base V / (r.factorial : ℝ)) =
        ∑ r ∈ Finset.Icc 1 q, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          δ α / (alphaFactorial α : ℝ) *
            (mdPolyDeriv σ g α r base V / (r.factorial : ℝ)) := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro α _
    simp [c]
    ring
  change (∑ α ∈ P, c α * (mdDeriv σ g α (base + V) - mdDeriv σ g α base)) = _
  rw [hFdiff]
  rw [← hLdef]
  calc
    F 1 - F 0 =
        (∑ r ∈ Finset.Icc 1 (q - 1), ∑ α ∈ P,
            c α * mdPolyDeriv σ g α r base V / (r.factorial : ℝ)) +
          iteratedDeriv q F θ / (q.factorial : ℝ) := by
      rw [hTaylor', hsplit0, hsum0']
    _ = (∑ r ∈ Finset.Icc 1 (q - 1), ∑ α ∈ P,
            c α * mdPolyDeriv σ g α r base V / (r.factorial : ℝ)) +
          ((∑ α ∈ P, c α * mdPolyDeriv σ g α q base V / (q.factorial : ℝ)) +
            (iteratedDeriv q F θ - iteratedDeriv q F 0) / (q.factorial : ℝ)) := by
      have hiter_split : iteratedDeriv q F θ / (q.factorial : ℝ) =
          (∑ α ∈ P, c α * mdPolyDeriv σ g α q base V / (q.factorial : ℝ)) +
            (iteratedDeriv q F θ - iteratedDeriv q F 0) / (q.factorial : ℝ) := by
        rw [hiter0 q]
        rw [← Finset.sum_div]
        ring
      rw [hiter_split]
    _ = (∑ r ∈ Finset.Icc 1 (q - 1), ∑ α ∈ P,
            c α * mdPolyDeriv σ g α r base V / (r.factorial : ℝ)) +
          ((∑ α ∈ P, c α * mdPolyDeriv σ g α q base V / (q.factorial : ℝ)) +
            ∑ θm ∈ Finset.finAntidiagonal d (ℓ + q),
              convCoef δ V ℓ q θm *
                (mdDeriv σ g θm (base + θ • V) - mdDeriv σ g θm base)) := by
      rw [hrem]
    _ = L + ∑ θm ∈ Finset.finAntidiagonal d (ℓ + q),
          convCoef δ V ℓ q θm *
            (mdDeriv σ g θm (base + θ • V) - mdDeriv σ g θm base) := by
      rw [hIccsum]
      ring
    _ = (∑ r ∈ Finset.Icc 1 q, ∑ α ∈ P,
            c α * mdPolyDeriv σ g α r base V / (r.factorial : ℝ)) +
          ∑ θm ∈ Finset.finAntidiagonal d (ℓ + q),
            convCoef δ V ℓ q θm *
              (mdDeriv σ g θm (base + θ • V) - mdDeriv σ g θm base) := by
      rfl

end

end ShiftedTaylorCalculus

section ShiftedTaylorBounds

noncomputable section

lemma convCoef_sq_sum_sqrt_le {d ℓ q : ℕ} (δ : (Fin d → ℕ) → ℝ) (V : Vec d) :
    Real.sqrt (∑ θ ∈ Finset.finAntidiagonal d (ℓ + q),
      (convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ)) ≤
      (2 : ℝ) ^ (ℓ + q) * (norm2 V) ^ q / Real.sqrt (q.factorial : ℝ) *
        Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
          (δ α) ^ 2 / (alphaFactorial α : ℝ)) := by
  let A : ℝ := ∑ α ∈ Finset.finAntidiagonal d ℓ,
    (δ α) ^ 2 / (alphaFactorial α : ℝ)
  let B : ℝ := (2 : ℝ) ^ (ℓ + q)
  let X : ℝ := (norm2 V) ^ q
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun α _ => div_nonneg (sq_nonneg _) (by positivity)
  have hB0 : 0 ≤ B := pow_nonneg (by norm_num) _
  have hX0 : 0 ≤ X := pow_nonneg (norm2_nonneg V) _
  have hfac0 : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hle := convCoef_sq_sum_le (d := d) (ℓ := ℓ) (q := q) δ V
  have hsqrt := Real.sqrt_le_sqrt hle
  have hpow2 : B ^ 2 = (2 : ℝ) ^ (2 * (ℓ + q)) := by
    rw [← pow_mul]
    congr 1
    ring
  have hpowx : X ^ 2 = (norm2 V) ^ (2 * q) := by
    rw [← pow_mul]
    congr 1
    ring
  have hrad :
      (2 : ℝ) ^ (2 * (ℓ + q)) * (norm2 V) ^ (2 * q) / (q.factorial : ℝ) * A =
        (B * X) ^ 2 * (A / (q.factorial : ℝ)) := by
    rw [← hpow2, ← hpowx, mul_pow]
    ring
  have hsq : Real.sqrt ((2 : ℝ) ^ (2 * (ℓ + q)) * (norm2 V) ^ (2 * q) /
        (q.factorial : ℝ) * A) =
      B * X * (Real.sqrt A / Real.sqrt (q.factorial : ℝ)) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hB0 hX0),
      Real.sqrt_div hA0]
  calc
    Real.sqrt (∑ θ ∈ Finset.finAntidiagonal d (ℓ + q),
        (convCoef δ V ℓ q θ) ^ 2 * (alphaFactorial θ : ℝ)) ≤
        Real.sqrt ((2 : ℝ) ^ (2 * (ℓ + q)) * (norm2 V) ^ (2 * q) /
          (q.factorial : ℝ) * A) := hsqrt
    _ = B * X * (Real.sqrt A / Real.sqrt (q.factorial : ℝ)) := hsq
    _ = (2 : ℝ) ^ (ℓ + q) * (norm2 V) ^ q / Real.sqrt (q.factorial : ℝ) *
          Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α) ^ 2 / (alphaFactorial α : ℝ)) := by
      simp only [B, X, A]
      ring

lemma abs_convCoef_mdDeriv_diff_le {d ℓ q : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ η γ s : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (B : Set (Vec d))
    (δ : (Fin d → ℕ) → ℝ) (base V : Vec d) :
    |∑ θm ∈ Finset.finAntidiagonal d (ℓ + q),
        convCoef δ V ℓ q θm *
          (mdDeriv σ (borelSmoothing p η B) θm (base + s • V) -
            mdDeriv σ (borelSmoothing p η B) θm base)| ≤
      ((2 / σ) ^ (ℓ + q) / η ^ γ) *
        ((norm2 V) ^ q * (pNorm p V) ^ γ / Real.sqrt (q.factorial : ℝ)) *
          Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α) ^ 2 / (alphaFactorial α : ℝ)) := by
  classical
  let g : Vec d → ℝ := borelSmoothing p η B
  let sg : Finset (Fin d → ℕ) := Finset.finAntidiagonal d (ℓ + q)
  let c : (Fin d → ℕ) → ℝ := convCoef δ V ℓ q
  let R : ℝ := (pNorm p V / η) ^ γ
  have hg_meas : Measurable g := measurable_borelSmoothing p η B
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η B u],
      borelSmoothing_le_one p η hη.le B u⟩
  have hsVnonneg : 0 ≤ pNorm p (s • V) := pNorm_nonneg p _
  have hs_le : pNorm p (s • V) ≤ pNorm p V := by
    rw [pNorm_smul, abs_of_nonneg hs0]
    have := pNorm_nonneg p V
    nlinarith
  have hR0 : 0 ≤ R := Real.rpow_nonneg (div_nonneg (pNorm_nonneg p V) hη.le) _
  have hR : ∀ z : Vec d, |g (base + s • V + σ • z) - g (base + σ • z)| ≤ R := by
    intro z
    have htr := borelSmoothing_translation_bound p hη hγ0 hγ1 B
      (base + σ • z) (s • V)
    have harg : base + s • V + σ • z = (base + σ • z) + s • V := by abel
    rw [harg]
    have hquot : pNorm p (s • V) / η ≤ pNorm p V / η :=
      div_le_div_of_nonneg_right hs_le hη.le
    exact htr.trans (Real.rpow_le_rpow (div_nonneg hsVnonneg hη.le) hquot hγ0.le)
  have hdeg : ∀ θm ∈ sg, degree θm = ℓ + q := fun θm hθm => fi_degree_eq hθm
  have hmain := abs_mdDeriv_diff_sum_le hσ hg_meas hg_bound sg (ℓ + q) hdeg c base (s • V)
    hR0 hR
  have hsq := convCoef_sq_sum_sqrt_le (d := d) (ℓ := ℓ) (q := q) δ V
  have hmain' : |∑ θm ∈ sg, c θm * (mdDeriv σ g θm (base + s • V) - mdDeriv σ g θm base)| ≤
      (σ⁻¹) ^ (ℓ + q) * R *
        ((2 : ℝ) ^ (ℓ + q) * (norm2 V) ^ q / Real.sqrt (q.factorial : ℝ) *
          Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α) ^ 2 / (alphaFactorial α : ℝ))) := by
    calc
      |∑ θm ∈ sg, c θm * (mdDeriv σ g θm (base + s • V) - mdDeriv σ g θm base)| ≤
          (σ⁻¹) ^ (ℓ + q) * R * Real.sqrt (∑ θm ∈ sg, c θm ^ 2 * (alphaFactorial θm : ℝ)) :=
            hmain
      _ ≤ (σ⁻¹) ^ (ℓ + q) * R *
            ((2 : ℝ) ^ (ℓ + q) * (norm2 V) ^ q / Real.sqrt (q.factorial : ℝ) *
              Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
                (δ α) ^ 2 / (alphaFactorial α : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hsq
          exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hσ.le) _) hR0
  refine hmain'.trans_eq ?_
  have hdivpow : (pNorm p V / η) ^ γ = (pNorm p V) ^ γ / η ^ γ := by
    exact Real.div_rpow (pNorm_nonneg p V) hη.le γ
  have hspow : (σ⁻¹) ^ (ℓ + q) * (2 : ℝ) ^ (ℓ + q) = (2 / σ) ^ (ℓ + q) := by
    rw [← mul_pow]
    congr 1
    field_simp [hσ.ne']
  simp only [R, hdivpow]
  rw [show (σ⁻¹) ^ (ℓ + q) * ((pNorm p V) ^ γ / η ^ γ) *
        ((2 : ℝ) ^ (ℓ + q) * (norm2 V) ^ q / Real.sqrt (q.factorial : ℝ) *
          Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α) ^ 2 / (alphaFactorial α : ℝ))) =
      ((σ⁻¹) ^ (ℓ + q) * (2 : ℝ) ^ (ℓ + q)) / η ^ γ *
        ((norm2 V) ^ q * (pNorm p V) ^ γ / Real.sqrt (q.factorial : ℝ)) *
          Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α) ^ 2 / (alphaFactorial α : ℝ)) by ring]
  rw [hspow]

lemma mdDeriv_sum_diff_eq_convCoef_zero {d ℓ : ℕ} {σ : ℝ} (g : Vec d → ℝ)
    (δ : (Fin d → ℕ) → ℝ) (base V : Vec d) :
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) *
          (mdDeriv σ g α (base + V) - mdDeriv σ g α base)) =
      ∑ θm ∈ Finset.finAntidiagonal d ℓ,
        convCoef δ V ℓ 0 θm *
          (mdDeriv σ g θm (base + V) - mdDeriv σ g θm base) := by
  have h1 := sum_convCoef_mdDeriv_div (d := d) (ℓ := ℓ) (q := 0) (σ := σ) g δ V (base + V)
  have h2 := sum_convCoef_mdDeriv_div (d := d) (ℓ := ℓ) (q := 0) (σ := σ) g δ V base
  have hmd0 : ∀ θm : Fin d → ℕ,
      mdPolyDeriv σ g θm 0 (base + V) V = mdDeriv σ g θm (base + V) := by
    intro θm
    unfold mdPolyDeriv
    rw [finAntidiagonal_zero_eq, Finset.sum_singleton]
    have hm : madd θm (0 : Fin d → ℕ) = θm := by funext j; simp [madd]
    rw [hm]
    simp [alphaFactorial, monomial]
  have hmd0' : ∀ θm : Fin d → ℕ,
      mdPolyDeriv σ g θm 0 base V = mdDeriv σ g θm base := by
    intro θm
    unfold mdPolyDeriv
    rw [finAntidiagonal_zero_eq, Finset.sum_singleton]
    have hm : madd θm (0 : Fin d → ℕ) = θm := by funext j; simp [madd]
    rw [hm]
    simp [alphaFactorial, monomial]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one] at h1 h2
  simp only [Nat.add_zero] at h1 h2
  simp only [hmd0, hmd0'] at h1 h2
  have hL : (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) *
          (mdDeriv σ g α (base + V) - mdDeriv σ g α base)) =
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) * mdDeriv σ g α (base + V)) -
      ∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) * mdDeriv σ g α base := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro α _
    ring
  have hR : (∑ θm ∈ Finset.finAntidiagonal d ℓ,
        convCoef δ V ℓ 0 θm *
          (mdDeriv σ g θm (base + V) - mdDeriv σ g θm base)) =
      (∑ θm ∈ Finset.finAntidiagonal d ℓ,
        convCoef δ V ℓ 0 θm * mdDeriv σ g θm (base + V)) -
      ∑ θm ∈ Finset.finAntidiagonal d ℓ,
        convCoef δ V ℓ 0 θm * mdDeriv σ g θm base := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro θm _
    ring
  rw [hL, hR, h1, h2]

end

end ShiftedTaylorBounds

section NormAndIntegrability

noncomputable section

lemma pNorm_eq_zero_iff {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Vec d) :
    pNorm p x = 0 ↔ x = 0 := by
  simp [pNorm]

lemma pNorm_le_norm2_mul {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Vec d) :
    pNorm p x ≤ ((d : ℝ) + 2) * norm2 x := by
  by_cases hp : p = ⊤
  · subst p
    have hpin : pNorm ⊤ x = ‖x‖ := by
      simp only [pNorm]
      exact PiLp.norm_toLp x
    rw [hpin]
    have hle : ‖x‖ ≤ norm2 x := by
      rw [pi_norm_le_iff_of_nonneg (norm2_nonneg x)]
      intro j
      simpa [Real.norm_eq_abs] using abs_coord_le_norm2 x j
    have hC : (1 : ℝ) ≤ (d : ℝ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith [norm2_nonneg x]
  · let r : ℝ := p.toReal
    have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hp_ne_zero : p ≠ 0 := by
      intro hzero
      rw [hzero] at hle1
      simp at hle1
    have hr0 : 0 < r := by
      dsimp [r]
      exact ENNReal.toReal_pos hp_ne_zero hp
    have hr1 : 1 ≤ r := by
      dsimp [r]
      have hle := ENNReal.toReal_mono (a := (1 : ℝ≥0∞)) (b := p) hp hle1
      simpa using hle
    have hform : pNorm p x = (∑ j : Fin d, |x j| ^ r) ^ (1 / r) := by
      unfold pNorm
      have h := PiLp.norm_eq_sum hr0 (WithLp.toLp p x : PiLp p (fun _ : Fin d => ℝ))
      simpa [r, Real.norm_eq_abs] using h
    by_cases hx0 : norm2 x = 0
    · have h2zero : pNorm (2 : ℝ≥0∞) x = 0 := by simpa [norm2] using hx0
      have hxzero : x = 0 := (pNorm_eq_zero_iff (2 : ℝ≥0∞) x).mp h2zero
      have hpzero : pNorm p x = 0 := (pNorm_eq_zero_iff p x).mpr hxzero
      rw [hpzero, hx0]
      simp
    · have hxpos : 0 < norm2 x := lt_of_le_of_ne (norm2_nonneg x) (Ne.symm hx0)
      have hsum : (∑ j : Fin d, |x j| ^ r) ≤ ((d : ℝ) + 2) * norm2 x ^ r := by
        calc
          (∑ j : Fin d, |x j| ^ r) ≤ ∑ _j : Fin d, norm2 x ^ r := by
            apply Finset.sum_le_sum
            intro j _
            exact Real.rpow_le_rpow (abs_nonneg _) (abs_coord_le_norm2 x j) hr0.le
          _ = (d : ℝ) * norm2 x ^ r := by simp
          _ ≤ ((d : ℝ) + 2) * norm2 x ^ r := by
            have hpow : 0 ≤ norm2 x ^ r := Real.rpow_nonneg (norm2_nonneg x) _
            nlinarith
      have hsum0 : 0 ≤ ∑ j : Fin d, |x j| ^ r :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
      have hpowmono : (∑ j : Fin d, |x j| ^ r) ^ (1 / r) ≤
          (((d : ℝ) + 2) * norm2 x ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow hsum0 hsum (one_div_pos.mpr hr0).le
      have hinv : 1 / r ≤ 1 := by
        rw [div_le_iff₀ hr0]
        linarith
      have hbase1 : (1 : ℝ) ≤ (d : ℝ) + 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) d]
      have hCpow : ((d : ℝ) + 2) ^ (1 / r) ≤ (d : ℝ) + 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hbase1 hinv
      have hmul1 : (norm2 x ^ r) ^ (1 / r) = norm2 x := by
        rw [← Real.rpow_mul (norm2_nonneg x) r (1 / r)]
        have hrne : r ≠ 0 := ne_of_gt hr0
        have hmulr : r * (1 / r) = 1 := by field_simp [hrne]
        rw [hmulr, Real.rpow_one]
      have hmul : (((d : ℝ) + 2) * norm2 x ^ r) ^ (1 / r) =
          ((d : ℝ) + 2) ^ (1 / r) * norm2 x := by
        rw [Real.mul_rpow (by
          linarith [Nat.cast_nonneg (α := ℝ) d]) (Real.rpow_nonneg (norm2_nonneg x) _)]
        rw [hmul1]
      rw [hform]
      calc
        (∑ j : Fin d, |x j| ^ r) ^ (1 / r) ≤
            (((d : ℝ) + 2) * norm2 x ^ r) ^ (1 / r) := hpowmono
        _ = ((d : ℝ) + 2) ^ (1 / r) * norm2 x := hmul
        _ ≤ ((d : ℝ) + 2) * norm2 x := by
          exact mul_le_mul_of_nonneg_right hCpow (norm2_nonneg x)
end

end NormAndIntegrability

section CouplingTechnical

noncomputable section

open MeasureTheory ProbabilityTheory

lemma pNorm_rpow_le_const_mul_norm2_rpow {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {γ : ℝ} (hγ : 0 ≤ γ) (x : Vec d) :
    pNorm p x ^ γ ≤ ((d : ℝ) + 2) ^ γ * norm2 x ^ γ := by
  have hle := pNorm_le_norm2_mul p x
  have hC : 0 ≤ (d : ℝ) + 2 := by positivity
  have hx : 0 ≤ norm2 x := norm2_nonneg x
  calc
    pNorm p x ^ γ ≤ (((d : ℝ) + 2) * norm2 x) ^ γ :=
      Real.rpow_le_rpow (pNorm_nonneg p x) hle hγ
    _ = ((d : ℝ) + 2) ^ γ * norm2 x ^ γ :=
      Real.mul_rpow hC hx

lemma integrable_norm2_pow_mul_pNorm_rpow {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Ω → Vec d} (hf : Measurable f)
    {K q : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hq : q ≤ K)
    (hpow : Integrable (fun ω => norm2 (f ω) ^ (K + γ)) μ) :
    Integrable (fun ω => norm2 (f ω) ^ q * pNorm p (f ω) ^ γ) μ := by
  have hγnonneg : 0 ≤ γ := hγ0.le
  have hCpow_nonneg : 0 ≤ ((d : ℝ) + 2) ^ γ := Real.rpow_nonneg (by positivity) _
  have hnorm_meas : Measurable (fun ω => norm2 (f ω)) := by
    unfold norm2
    exact (continuous_pNorm (d := d) (p := (2 : ℝ≥0∞))).measurable.comp hf
  have hpnorm_meas : Measurable (fun ω => pNorm p (f ω)) :=
    (continuous_pNorm (d := d) (p := p)).measurable.comp hf
  have hmeas : Measurable (fun ω => norm2 (f ω) ^ q * pNorm p (f ω) ^ γ) :=
    (hnorm_meas.pow_const q).mul
      ((Real.continuous_rpow_const hγnonneg).measurable.comp hpnorm_meas)
  have hdom : Integrable (fun ω =>
      (1 : ℝ) + ((d : ℝ) + 2) ^ γ * (1 + norm2 (f ω) ^ (K + γ))) μ := by
    have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
    have h := h1.add ((h1.add hpow).const_mul (((d : ℝ) + 2) ^ γ))
    exact h
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hx0 : 0 ≤ norm2 (f ω) := norm2_nonneg (f ω)
  have hp := pNorm_rpow_le_const_mul_norm2_rpow p hγnonneg (f ω)
  have hprod : norm2 (f ω) ^ q * pNorm p (f ω) ^ γ ≤
      ((d : ℝ) + 2) ^ γ * norm2 (f ω) ^ (q + γ) := by
    calc
      norm2 (f ω) ^ q * pNorm p (f ω) ^ γ
          ≤ norm2 (f ω) ^ q * (((d : ℝ) + 2) ^ γ * norm2 (f ω) ^ γ) :=
            mul_le_mul_of_nonneg_left hp (pow_nonneg hx0 q)
      _ = ((d : ℝ) + 2) ^ γ * (norm2 (f ω) ^ q * norm2 (f ω) ^ γ) := by ring
      _ = ((d : ℝ) + 2) ^ γ * norm2 (f ω) ^ (q + γ) := by
            congr 1
            rw [← Real.rpow_natCast (norm2 (f ω)) q]
            exact (Real.rpow_add_of_nonneg hx0 (by positivity) hγnonneg).symm
  have hbound_pow : norm2 (f ω) ^ (q + γ) ≤ 1 + norm2 (f ω) ^ (K + γ) := by
    by_cases hxle : norm2 (f ω) ≤ 1
    · have hqγ : 0 ≤ norm2 (f ω) ^ (q + γ) := Real.rpow_nonneg hx0 _
      have hmul : norm2 (f ω) ^ (q + γ) ≤ 1 := by
        have := Real.rpow_le_one hx0 hxle (by positivity : 0 ≤ (q : ℝ) + γ)
        exact this
      have hK : 0 ≤ norm2 (f ω) ^ (K + γ) := Real.rpow_nonneg hx0 _
      linarith
    · push_neg at hxle
      have hqK : (q : ℝ) + γ ≤ (K : ℝ) + γ := by
        have : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hq
        linarith
      have hle := Real.rpow_le_rpow_of_exponent_le hxle.le hqK
      have hnonneg : 0 ≤ norm2 (f ω) ^ (K + γ) := Real.rpow_nonneg hx0 _
      linarith
  have hnonneg_lhs : 0 ≤ norm2 (f ω) ^ q * pNorm p (f ω) ^ γ :=
    mul_nonneg (pow_nonneg hx0 q) (Real.rpow_nonneg (pNorm_nonneg p _) _)
  have habs : |norm2 (f ω) ^ q * pNorm p (f ω) ^ γ| =
      norm2 (f ω) ^ q * pNorm p (f ω) ^ γ := abs_of_nonneg hnonneg_lhs
  rw [Real.norm_eq_abs, habs]
  calc
    norm2 (f ω) ^ q * pNorm p (f ω) ^ γ
        ≤ ((d : ℝ) + 2) ^ γ * norm2 (f ω) ^ (q + γ) := hprod
    _ ≤ ((d : ℝ) + 2) ^ γ * (1 + norm2 (f ω) ^ (K + γ)) :=
          mul_le_mul_of_nonneg_left hbound_pow hCpow_nonneg
    _ ≤ 1 + ((d : ℝ) + 2) ^ γ * (1 + norm2 (f ω) ^ (K + γ)) := by
          have h1 : 0 ≤ 1 + ((d : ℝ) + 2) ^ γ * (1 + norm2 (f ω) ^ (K + γ)) := by positivity
          linarith [show 0 ≤ 1 by norm_num]

lemma integrable_fst_mul_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) {h : Ω × Ω → ℝ} (hh : Measurable h)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, |h z| ≤ C) :
    Integrable (fun z : Ω × Ω => f z.1 * h z) (μ.prod μ) := by
  have hdom : Integrable (fun z : Ω × Ω => C * ‖f z.1‖) (μ.prod μ) :=
    ((hf.comp_fst μ).norm).const_mul C
  refine hdom.mono' ((hf.comp_fst μ).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb z) (abs_nonneg (f z.1))

lemma integrable_snd_mul_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) {h : Ω × Ω → ℝ} (hh : Measurable h)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, |h z| ≤ C) :
    Integrable (fun z : Ω × Ω => f z.2 * h z) (μ.prod μ) := by
  have hdom : Integrable (fun z : Ω × Ω => C * ‖f z.2‖) (μ.prod μ) :=
    ((hf.comp_snd μ).norm).const_mul C
  refine hdom.mono' ((hf.comp_snd μ).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb z) (abs_nonneg (f z.2))

lemma measurable_monomial {d : ℕ} (α : Fin d → ℕ) : Measurable (monomial α) := by
  unfold monomial
  exact Finset.measurable_prod _ fun j _ => (measurable_pi_apply j).pow_const (α j)

lemma integral_mul_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {F G : Ω → ℝ}
    (h : F ⟂ᵢ[ν] G) (hF : Measurable F) (hG : Measurable G) :
    ∫ ω, F ω * G ω ∂ν = (∫ ω, F ω ∂ν) * ∫ ω, G ω ∂ν := by
  exact h.integral_fun_comp_mul_comp hF.aemeasurable hG.aemeasurable
    aestronglyMeasurable_id aestronglyMeasurable_id

lemma integral_leaveOut_mul_X_le {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ)
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_bound : ∀ u, |g u| ≤ 1) (i : Fin n) (A : Finset (Fin n)) (hi : i ∉ A)
    (α : Fin d → ℕ) :
    ∫ z : Ω × Ω,
        monomial α (X i z.1) * mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ) =
      HigherOrderYurinskii.moment μ (X i) α *
        ∫ z : Ω × Ω, mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ) := by
  classical
  have hWmeas : Measurable (leaveOutSum X Y A i) :=
    measurable_leaveOutSum hX hY A i
  have hmd_meas : Measurable (mdDeriv σ g α) := measurable_mdDeriv hσ hg hg_bound α
  have hind : (leaveOutSum X Y A i) ⟂ᵢ[μ.prod μ]
      (prodFamily X Y (Sum.inl i)) := by
    have h := iIndepFun_sumOverSupport_notMem hX hY hXind hYind (μ := μ)
      (leaveOutSupport A i) (Sum.inl i) (by
        simp [leaveOutSupport, hi])
    have hw : leaveOutSum X Y A i = sumOverSupport X Y (leaveOutSupport A i) := by
      funext z
      exact leaveOutSum_eq_sumOverSupport X Y A i z
    rwa [hw]
  have hind' : (fun z : Ω × Ω => mdDeriv σ g α (leaveOutSum X Y A i z)) ⟂ᵢ[μ.prod μ]
      (fun z : Ω × Ω => monomial α (X i z.1)) := by
    have hcomp := hind.comp hmd_meas (measurable_monomial α)
    have hfun : (fun z : Ω × Ω => prodFamily X Y (Sum.inl i) z) = fun z => X i z.1 := rfl
    simpa [Function.comp, hfun] using hcomp
  have h1 := integral_mul_eq_of_indepFun hind'
    (hmd_meas.comp hWmeas) ((measurable_monomial α).comp (hX i |>.comp measurable_fst))
  have h2 : (∫ z : Ω × Ω, monomial α (X i z.1) ∂(μ.prod μ)) = HigherOrderYurinskii.moment μ (X i) α := by
    unfold HigherOrderYurinskii.moment
    have hmeas : AEStronglyMeasurable (fun ω => monomial α (X i ω)) μ :=
      ((measurable_monomial α).comp (hX i)).aestronglyMeasurable
    simpa using integral_prod_fst_eq (μ := μ) hmeas
  calc
    ∫ z : Ω × Ω, monomial α (X i z.1) * mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ)
        = ∫ z : Ω × Ω, mdDeriv σ g α (leaveOutSum X Y A i z) *
            monomial α (X i z.1) ∂(μ.prod μ) := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => mul_comm _ _
    _ = (∫ z : Ω × Ω, mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ)) *
          ∫ z : Ω × Ω, monomial α (X i z.1) ∂(μ.prod μ) := h1
    _ = HigherOrderYurinskii.moment μ (X i) α *
          ∫ z : Ω × Ω, mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ) := by
          rw [h2, mul_comm]

lemma integral_leaveOut_mul_Y_le {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ)
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_bound : ∀ u, |g u| ≤ 1) (i : Fin n) (A : Finset (Fin n)) (hi : i ∉ A)
    (α : Fin d → ℕ) :
    ∫ z : Ω × Ω,
        monomial α (Y i z.2) * mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ) =
      HigherOrderYurinskii.moment μ (Y i) α *
        ∫ z : Ω × Ω, mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ) := by
  classical
  have hWmeas : Measurable (leaveOutSum X Y A i) :=
    measurable_leaveOutSum hX hY A i
  have hmd_meas : Measurable (mdDeriv σ g α) := measurable_mdDeriv hσ hg hg_bound α
  have hind : (leaveOutSum X Y A i) ⟂ᵢ[μ.prod μ]
      (prodFamily X Y (Sum.inr i)) := by
    have h := iIndepFun_sumOverSupport_notMem hX hY hXind hYind (μ := μ)
      (leaveOutSupport A i) (Sum.inr i) (by
        simp [leaveOutSupport, Finset.mem_sdiff, hi])
    have hw : leaveOutSum X Y A i = sumOverSupport X Y (leaveOutSupport A i) := by
      funext z
      exact leaveOutSum_eq_sumOverSupport X Y A i z
    rwa [hw]
  have hind' : (fun z : Ω × Ω => mdDeriv σ g α (leaveOutSum X Y A i z)) ⟂ᵢ[μ.prod μ]
      (fun z : Ω × Ω => monomial α (Y i z.2)) := by
    have hcomp := hind.comp hmd_meas (measurable_monomial α)
    have hfun : (fun z : Ω × Ω => prodFamily X Y (Sum.inr i) z) = fun z => Y i z.2 := rfl
    simpa [Function.comp, hfun] using hcomp
  have h1 := integral_mul_eq_of_indepFun hind'
    (hmd_meas.comp hWmeas) ((measurable_monomial α).comp (hY i |>.comp measurable_snd))
  have h2 : (∫ z : Ω × Ω, monomial α (Y i z.2) ∂(μ.prod μ)) = HigherOrderYurinskii.moment μ (Y i) α := by
    unfold HigherOrderYurinskii.moment
    have hmeas : AEStronglyMeasurable (fun ω => monomial α (Y i ω)) μ :=
      ((measurable_monomial α).comp (hY i)).aestronglyMeasurable
    simpa using integral_prod_snd_eq (μ := μ) hmeas
  calc
    ∫ z : Ω × Ω, monomial α (Y i z.2) * mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ)
        = ∫ z : Ω × Ω, mdDeriv σ g α (leaveOutSum X Y A i z) *
            monomial α (Y i z.2) ∂(μ.prod μ) := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => mul_comm _ _
    _ = (∫ z : Ω × Ω, mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ)) *
          ∫ z : Ω × Ω, monomial α (Y i z.2) ∂(μ.prod μ) := h1
    _ = HigherOrderYurinskii.moment μ (Y i) α *
          ∫ z : Ω × Ω, mdDeriv σ g α (leaveOutSum X Y A i z) ∂(μ.prod μ) := by
          rw [h2, mul_comm]

def betaX {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Ω → Vec d) (a : ℕ) (b : ℝ) : ℝ :=
  (Real.sqrt (a.factorial : ℝ))⁻¹ *
    ∫ ω, norm2 (X ω) ^ a * pNorm p (X ω) ^ b ∂μ

def betaY {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (Y : Ω → Vec d) (a : ℕ) (b : ℝ) : ℝ :=
  (Real.sqrt (a.factorial : ℝ))⁻¹ *
    ∫ ω, norm2 (Y ω) ^ a * pNorm p (Y ω) ^ b ∂μ

lemma beta_eq_betaX_add_betaY {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X Y : Ω → Vec d) (a : ℕ) (b : ℝ) :
    HigherOrderYurinskii.beta μ p X Y a b = betaX μ p X a b + betaY μ p Y a b := by
  unfold HigherOrderYurinskii.beta betaX betaY
  ring

def weightedMdDiff {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (δ : (Fin d → ℕ) → ℝ)
    (ℓ : ℕ) (base V : Vec d) : ℝ :=
  ∑ α ∈ Finset.finAntidiagonal d ℓ,
    (δ α / (alphaFactorial α : ℝ)) *
      (mdDeriv σ g α (base + V) - mdDeriv σ g α base)

def linearTaylorTerm {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (δ : (Fin d → ℕ) → ℝ)
    (ℓ q : ℕ) (base V : Vec d) : ℝ :=
  ∑ r ∈ Finset.Icc 1 q, ∑ α ∈ Finset.finAntidiagonal d ℓ,
    (δ α / (alphaFactorial α : ℝ)) *
      (mdPolyDeriv σ g α r base V / (r.factorial : ℝ))

def deltaL2 {d : ℕ} (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) : ℝ :=
  Real.sqrt (∑ α ∈ Finset.finAntidiagonal d ℓ,
    (δ α) ^ 2 / (alphaFactorial α : ℝ))

def remBound {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {σ η γ : ℝ} (ℓ q : ℕ) (V : Vec d) : ℝ :=
  ((2 / σ) ^ (ℓ + q) / η ^ γ) *
    ((norm2 V) ^ q * (pNorm p V) ^ γ / Real.sqrt (q.factorial : ℝ))

lemma deltaL2_nonneg {d : ℕ} (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) :
    0 ≤ deltaL2 δ ℓ := Real.sqrt_nonneg _

lemma measurable_baseSum {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (C : Finset (Fin n)) (i j : Fin n) :
    Measurable (baseSum X Y C i j) := by
  unfold baseSum
  exact (Finset.measurable_sum C fun s _ => (hX s).comp measurable_fst).add
    (Finset.measurable_sum _ fun s _ => (hY s).comp measurable_snd)

lemma baseSum_indep_inl {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ)
    (C : Finset (Fin n)) (i j k : Fin n) (hk : k ∉ C) :
    baseSum X Y C i j ⟂ᵢ[μ.prod μ] prodFamily X Y (Sum.inl k) := by
  have h := iIndepFun_sumOverSupport_notMem hX hY hXind hYind (μ := μ)
    (baseSupport C i j) (Sum.inl k) (by simpa [baseSupport, hk])
  have hb : baseSum X Y C i j = sumOverSupport X Y (baseSupport C i j) := by
    funext z
    exact baseSum_eq_sumOverSupport X Y C i j z
  rwa [hb]

lemma baseSum_indep_inr {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ)
    (C : Finset (Fin n)) (i j k : Fin n) (hki : k = i ∨ k = j) :
    baseSum X Y C i j ⟂ᵢ[μ.prod μ] prodFamily X Y (Sum.inr k) := by
  have hnot : (Sum.inr k : Fin n ⊕ Fin n) ∉ baseSupport C i j := by
    have hk3 : k ∉ ((Finset.univ.erase i).erase j \ C) := by
      intro hmem
      have hs := (Finset.mem_sdiff.mp hmem).1
      have h_j := Finset.mem_erase.mp hs
      have h_i := Finset.mem_erase.mp h_j.2
      rcases hki with rfl | rfl
      · exact h_i.1 rfl
      · exact h_j.1 rfl
    intro hmem
    rw [baseSupport, Finset.mem_union] at hmem
    rcases hmem with h | h
    · rcases Finset.mem_image.mp h with ⟨s, _, hs⟩
      exact Sum.inl_ne_inr hs
    · rcases Finset.mem_image.mp h with ⟨s, hs_mem, hs⟩
      cases hs
      exact hk3 hs_mem
  have h := iIndepFun_sumOverSupport_notMem hX hY hXind hYind (μ := μ)
    (baseSupport C i j) (Sum.inr k) hnot
  have hb : baseSum X Y C i j = sumOverSupport X Y (baseSupport C i j) := by
    funext z
    exact baseSum_eq_sumOverSupport X Y C i j z
  rwa [hb]

lemma integral_base_mdDeriv_mul_X {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_bound : ∀ u, |g u| ≤ 1) (B : Ω × Ω → Vec d) (hB : Measurable B)
    (k : Fin n)
    (hInd : B ⟂ᵢ[μ.prod μ] prodFamily X Y (Sum.inl k))
    (α β : Fin d → ℕ) :
    ∫ z : Ω × Ω,
        mdDeriv σ g β (B z) * monomial α (X k z.1) ∂(μ.prod μ) =
      (∫ z : Ω × Ω, mdDeriv σ g β (B z) ∂(μ.prod μ)) *
        HigherOrderYurinskii.moment μ (X k) α := by
  have hmd_meas : Measurable (mdDeriv σ g β) := measurable_mdDeriv hσ hg hg_bound β
  have hInd' : (fun z : Ω × Ω => mdDeriv σ g β (B z)) ⟂ᵢ[μ.prod μ]
      (fun z : Ω × Ω => monomial α (X k z.1)) := by
    have hcomp := hInd.comp hmd_meas (measurable_monomial α)
    simpa [Function.comp, prodFamily] using hcomp
  have h1 := integral_mul_eq_of_indepFun hInd'
    (hmd_meas.comp hB) ((measurable_monomial α).comp ((hX k).comp measurable_fst))
  have h2 : (∫ z : Ω × Ω, monomial α (X k z.1) ∂(μ.prod μ)) =
      HigherOrderYurinskii.moment μ (X k) α := by
    unfold HigherOrderYurinskii.moment
    have hmeas : AEStronglyMeasurable (fun ω => monomial α (X k ω)) μ :=
      ((measurable_monomial α).comp (hX k)).aestronglyMeasurable
    simpa using integral_prod_fst_eq (μ := μ) hmeas
  rw [h1, h2]

lemma integral_base_mdDeriv_mul_Y {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_bound : ∀ u, |g u| ≤ 1) (B : Ω × Ω → Vec d) (hB : Measurable B)
    (k : Fin n)
    (hInd : B ⟂ᵢ[μ.prod μ] prodFamily X Y (Sum.inr k))
    (α β : Fin d → ℕ) :
    ∫ z : Ω × Ω,
        mdDeriv σ g β (B z) * monomial α (Y k z.2) ∂(μ.prod μ) =
      (∫ z : Ω × Ω, mdDeriv σ g β (B z) ∂(μ.prod μ)) *
        HigherOrderYurinskii.moment μ (Y k) α := by
  have hmd_meas : Measurable (mdDeriv σ g β) := measurable_mdDeriv hσ hg hg_bound β
  have hInd' : (fun z : Ω × Ω => mdDeriv σ g β (B z)) ⟂ᵢ[μ.prod μ]
      (fun z : Ω × Ω => monomial α (Y k z.2)) := by
    have hcomp := hInd.comp hmd_meas (measurable_monomial α)
    simpa [Function.comp, prodFamily] using hcomp
  have h1 := integral_mul_eq_of_indepFun hInd'
    (hmd_meas.comp hB) ((measurable_monomial α).comp ((hY k).comp measurable_snd))
  have h2 : (∫ z : Ω × Ω, monomial α (Y k z.2) ∂(μ.prod μ)) =
      HigherOrderYurinskii.moment μ (Y k) α := by
    unfold HigherOrderYurinskii.moment
    have hmeas : AEStronglyMeasurable (fun ω => monomial α (Y k ω)) μ :=
      ((measurable_monomial α).comp (hY k)).aestronglyMeasurable
    simpa using integral_prod_snd_eq (μ := μ) hmeas
  rw [h1, h2]

lemma linearTaylorTerm_eq {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (δ : (Fin d → ℕ) → ℝ)
    (ℓ q : ℕ) (base V : Vec d) :
    linearTaylorTerm σ g δ ℓ q base V =
      ∑ r ∈ Finset.Icc 1 q, ∑ ν ∈ Finset.finAntidiagonal d r,
        (monomial ν V / (alphaFactorial ν : ℝ)) *
          ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α / (alphaFactorial α : ℝ)) *
              mdDeriv σ g (madd α ν) base := by
  classical
  unfold linearTaylorTerm
  apply Finset.sum_congr rfl
  intro r hr
  have hrfac : (r.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero r)
  calc
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) *
          (mdPolyDeriv σ g α r base V / (r.factorial : ℝ)))
        = ∑ α ∈ Finset.finAntidiagonal d ℓ, ∑ ν ∈ Finset.finAntidiagonal d r,
            (δ α / (alphaFactorial α : ℝ)) *
              ((monomial ν V / (alphaFactorial ν : ℝ)) *
                mdDeriv σ g (madd α ν) base) := by
          apply Finset.sum_congr rfl
          intro α _
          unfold mdPolyDeriv
          rw [Finset.sum_div, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ν hν
          have hνfac : (alphaFactorial ν : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos ν))
          field_simp [hrfac, hνfac]
    _ = ∑ ν ∈ Finset.finAntidiagonal d r, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α / (alphaFactorial α : ℝ)) *
              ((monomial ν V / (alphaFactorial ν : ℝ)) *
                mdDeriv σ g (madd α ν) base) := by
          rw [Finset.sum_comm]
    _ = ∑ ν ∈ Finset.finAntidiagonal d r,
        (monomial ν V / (alphaFactorial ν : ℝ)) *
          ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α / (alphaFactorial α : ℝ)) *
              mdDeriv σ g (madd α ν) base := by
          apply Finset.sum_congr rfl
          intro ν _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro α _
          ring

lemma integrable_X_monomial_mul_base_bounded {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Vec d) (hX : ∀ i, Measurable (X i)) {k : Fin n}
    {α : Fin d → ℕ} (hmono : Integrable (fun ω => monomial α (X k ω)) μ)
    {B : Ω × Ω → Vec d} (hB : Measurable B) {C : ℝ} (hC : 0 ≤ C)
    {h : Vec d → ℝ} (hh : Measurable h) (hb : ∀ u, |h u| ≤ C) :
    Integrable (fun z : Ω × Ω => monomial α (X k z.1) * h (B z)) (μ.prod μ) :=
  integrable_fst_mul_bounded hmono (hh.comp hB) hC (fun z => hb (B z))

lemma integrable_Y_monomial_mul_base_bounded {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Fin n → Ω → Vec d) (hY : ∀ i, Measurable (Y i)) {k : Fin n}
    {α : Fin d → ℕ} (hmono : Integrable (fun ω => monomial α (Y k ω)) μ)
    {B : Ω × Ω → Vec d} (hB : Measurable B) {C : ℝ} (hC : 0 ≤ C)
    {h : Vec d → ℝ} (hh : Measurable h) (hb : ∀ u, |h u| ≤ C) :
    Integrable (fun z : Ω × Ω => monomial α (Y k z.2) * h (B z)) (μ.prod μ) :=
  integrable_snd_mul_bounded hmono (hh.comp hB) hC (fun z => hb (B z))

def taylorCoeff {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (δ : (Fin d → ℕ) → ℝ)
    (ℓ : ℕ) (ν : Fin d → ℕ) (base : Vec d) : ℝ :=
  ∑ α ∈ Finset.finAntidiagonal d ℓ,
    (δ α / (alphaFactorial α : ℝ)) * mdDeriv σ g (madd α ν) base

lemma linearTaylorTerm_eq_taylorCoeff {d : ℕ} (σ : ℝ) (g : Vec d → ℝ)
    (δ : (Fin d → ℕ) → ℝ) (ℓ q : ℕ) (base V : Vec d) :
    linearTaylorTerm σ g δ ℓ q base V =
      ∑ r ∈ Finset.Icc 1 q, ∑ ν ∈ Finset.finAntidiagonal d r,
        (monomial ν V / (alphaFactorial ν : ℝ)) * taylorCoeff σ g δ ℓ ν base := by
  rw [linearTaylorTerm_eq]
  rfl

lemma taylorCoeff_bound {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_le_one : ∀ u, g u ≤ 1)
    (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) (ν : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ base : Vec d,
      |taylorCoeff σ g δ ℓ ν base| ≤ C := by
  classical
  let C : ℝ := ∑ α ∈ Finset.finAntidiagonal d ℓ,
    |δ α / (alphaFactorial α : ℝ)| *
      ((σ⁻¹) ^ (degree (madd α ν)) * Real.sqrt (alphaFactorial (madd α ν) : ℝ))
  have hC0 : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro α _
    exact mul_nonneg (abs_nonneg _)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hσ.le) _) (Real.sqrt_nonneg _))
  refine ⟨C, hC0, fun base => ?_⟩
  unfold taylorCoeff
  calc
    |∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) * mdDeriv σ g (madd α ν) base|
        ≤ ∑ α ∈ Finset.finAntidiagonal d ℓ,
            |(δ α / (alphaFactorial α : ℝ)) * mdDeriv σ g (madd α ν) base| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ Finset.finAntidiagonal d ℓ,
          |δ α / (alphaFactorial α : ℝ)| *
            ((σ⁻¹) ^ (degree (madd α ν)) *
              Real.sqrt (alphaFactorial (madd α ν) : ℝ)) := by
          apply Finset.sum_le_sum
          intro α _
          rw [abs_mul]
          have hmd : |mdDeriv σ g (madd α ν) base| ≤
              (σ⁻¹) ^ (degree (madd α ν)) *
                Real.sqrt (alphaFactorial (madd α ν) : ℝ) :=
            abs_mdDeriv_le hσ hg hg_nonneg hg_le_one (madd α ν) base
          exact mul_le_mul_of_nonneg_left hmd (abs_nonneg _)
    _ = C := rfl

lemma measurable_taylorCoeff {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) (ν : Fin d → ℕ) :
    Measurable (taylorCoeff σ g δ ℓ ν) := by
  unfold taylorCoeff
  exact Finset.measurable_sum _ fun α _ =>
    measurable_const.mul (measurable_mdDeriv hσ hg hg_bound (madd α ν))

lemma integral_base_taylorCoeff_mul_X {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_bound : ∀ u, |g u| ≤ 1) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) (ν : Fin d → ℕ)
    (B : Ω × Ω → Vec d) (hB : Measurable B) (k : Fin n)
    (hInd : B ⟂ᵢ[μ.prod μ] prodFamily X Y (Sum.inl k)) :
    ∫ z : Ω × Ω,
        taylorCoeff σ g δ ℓ ν (B z) * monomial ν (X k z.1) ∂(μ.prod μ) =
      (∫ z : Ω × Ω, taylorCoeff σ g δ ℓ ν (B z) ∂(μ.prod μ)) *
        HigherOrderYurinskii.moment μ (X k) ν := by
  have hcoef_meas : Measurable (taylorCoeff σ g δ ℓ ν) :=
    measurable_taylorCoeff hσ hg hg_bound δ ℓ ν
  have hInd' : (fun z : Ω × Ω => taylorCoeff σ g δ ℓ ν (B z)) ⟂ᵢ[μ.prod μ]
      (fun z : Ω × Ω => monomial ν (X k z.1)) := by
    have hcomp := hInd.comp hcoef_meas (measurable_monomial ν)
    simpa [Function.comp, prodFamily] using hcomp
  have h1 := integral_mul_eq_of_indepFun hInd'
    (hcoef_meas.comp hB) ((measurable_monomial ν).comp ((hX k).comp measurable_fst))
  have h2 : (∫ z : Ω × Ω, monomial ν (X k z.1) ∂(μ.prod μ)) =
      HigherOrderYurinskii.moment μ (X k) ν := by
    unfold HigherOrderYurinskii.moment
    have hmeas : AEStronglyMeasurable (fun ω => monomial ν (X k ω)) μ :=
      ((measurable_monomial ν).comp (hX k)).aestronglyMeasurable
    simpa using integral_prod_fst_eq (μ := μ) hmeas
  rw [h1, h2]

lemma integral_base_taylorCoeff_mul_Y {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_bound : ∀ u, |g u| ≤ 1) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) (ν : Fin d → ℕ)
    (B : Ω × Ω → Vec d) (hB : Measurable B) (k : Fin n)
    (hInd : B ⟂ᵢ[μ.prod μ] prodFamily X Y (Sum.inr k)) :
    ∫ z : Ω × Ω,
        taylorCoeff σ g δ ℓ ν (B z) * monomial ν (Y k z.2) ∂(μ.prod μ) =
      (∫ z : Ω × Ω, taylorCoeff σ g δ ℓ ν (B z) ∂(μ.prod μ)) *
        HigherOrderYurinskii.moment μ (Y k) ν := by
  have hcoef_meas : Measurable (taylorCoeff σ g δ ℓ ν) :=
    measurable_taylorCoeff hσ hg hg_bound δ ℓ ν
  have hInd' : (fun z : Ω × Ω => taylorCoeff σ g δ ℓ ν (B z)) ⟂ᵢ[μ.prod μ]
      (fun z : Ω × Ω => monomial ν (Y k z.2)) := by
    have hcomp := hInd.comp hcoef_meas (measurable_monomial ν)
    simpa [Function.comp, prodFamily] using hcomp
  have h1 := integral_mul_eq_of_indepFun hInd'
    (hcoef_meas.comp hB) ((measurable_monomial ν).comp ((hY k).comp measurable_snd))
  have h2 : (∫ z : Ω × Ω, monomial ν (Y k z.2) ∂(μ.prod μ)) =
      HigherOrderYurinskii.moment μ (Y k) ν := by
    unfold HigherOrderYurinskii.moment
    have hmeas : AEStronglyMeasurable (fun ω => monomial ν (Y k ω)) μ :=
      ((measurable_monomial ν).comp (hY k)).aestronglyMeasurable
    simpa using integral_prod_snd_eq (μ := μ) hmeas
  rw [h1, h2]

lemma integral_linearTaylor_X_expand {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_le_one : ∀ u, g u ≤ 1)
    (ℓ q : ℕ) (hq : q ≤ m) (Cbase : Finset (Fin n)) (i j : Fin n)
    (k0 : Fin n) (hk0 : k0 ∉ Cbase) :
    ∫ z : Ω × Ω,
        linearTaylorTerm σ g (delta A.μ (A.X i) (A.Y i)) ℓ q
          (baseSum A.X A.Y Cbase i j z) (A.X k0 z.1) ∂(A.μ.prod A.μ) =
      ∑ r ∈ Finset.Icc 1 q, ∑ ν ∈ Finset.finAntidiagonal d r,
        (1 / (alphaFactorial ν : ℝ)) *
          (∫ z : Ω × Ω,
            taylorCoeff σ g (delta A.μ (A.X i) (A.Y i)) ℓ ν
              (baseSum A.X A.Y Cbase i j z) ∂(A.μ.prod A.μ)) *
          HigherOrderYurinskii.moment A.μ (A.X k0) ν := by
  classical
  let μ := A.μ
  let X := A.X
  let Y := A.Y
  let B : Ω × Ω → Vec d := baseSum X Y Cbase i j
  let δ : (Fin d → ℕ) → ℝ := delta μ (X i) (Y i)
  haveI : IsProbabilityMeasure μ := A.prob
  have hBmeas : Measurable B := measurable_baseSum A.measX A.measY Cbase i j
  have hInd : B ⟂ᵢ[μ.prod μ] prodFamily X Y (Sum.inl k0) :=
    baseSum_indep_inl A.measX A.measY A.indepX A.indepY Cbase i j k0 hk0
  have hgbound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  have hfun : (fun z : Ω × Ω =>
      linearTaylorTerm σ g δ ℓ q (B z) (X k0 z.1)) =
      fun z => ∑ r ∈ Finset.Icc 1 q, ∑ ν ∈ Finset.finAntidiagonal d r,
        (monomial ν (X k0 z.1) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z) := by
    funext z
    exact linearTaylorTerm_eq_taylorCoeff σ g δ ℓ q (B z) (X k0 z.1)
  rw [hfun]
  have hinner_int : ∀ r ∈ Finset.Icc 1 q,
      Integrable (fun z : Ω × Ω =>
        ∑ ν ∈ Finset.finAntidiagonal d r,
          (monomial ν (X k0 z.1) / (alphaFactorial ν : ℝ)) *
            taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) := by
    intro r hr
    apply integrable_finset_sum
    intro ν hν
    have hrle : r ≤ m := (Finset.mem_Icc.mp hr).2 |>.trans hq
    have hνdeg : degree ν = r := fi_degree_eq hν
    have hmono : Integrable (fun ω => monomial ν (X k0 ω)) μ := by
      have hdegk : degree ν ≤ k := by
        rw [hνdeg]
        exact hrle.trans A.hm
      exact integrable_monomial_nat_degree (A.measX k0) A.hgamma0
        (A.finiteMoments k0).1 hdegk
    obtain ⟨C, hC0, hCbound⟩ :=
      taylorCoeff_bound hσ hg hg_nonneg hg_le_one δ ℓ ν
    have hprod_int : Integrable (fun z : Ω × Ω =>
        monomial ν (X k0 z.1) * taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) :=
      integrable_X_monomial_mul_base_bounded X A.measX hmono hBmeas hC0
        (measurable_taylorCoeff hσ hg hgbound δ ℓ ν) hCbound
    have hνfac : (alphaFactorial ν : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos ν))
    have hscaled : (fun z : Ω × Ω =>
        (monomial ν (X k0 z.1) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z)) =
        fun z => (1 / (alphaFactorial ν : ℝ)) *
          (monomial ν (X k0 z.1) * taylorCoeff σ g δ ℓ ν (B z)) := by
      funext z
      field_simp [hνfac]
    rw [hscaled]
    exact hprod_int.const_mul _
  rw [integral_finset_sum _ hinner_int]
  apply Finset.sum_congr rfl
  intro r hr
  have hterm_int : ∀ ν ∈ Finset.finAntidiagonal d r,
      Integrable (fun z : Ω × Ω =>
        (monomial ν (X k0 z.1) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) := by
    intro ν hν
    have hrle : r ≤ m := (Finset.mem_Icc.mp hr).2 |>.trans hq
    have hνdeg : degree ν = r := fi_degree_eq hν
    have hmono : Integrable (fun ω => monomial ν (X k0 ω)) μ := by
      have hdegk : degree ν ≤ k := by
        rw [hνdeg]
        exact hrle.trans A.hm
      exact integrable_monomial_nat_degree (A.measX k0) A.hgamma0
        (A.finiteMoments k0).1 hdegk
    obtain ⟨C, hC0, hCbound⟩ :=
      taylorCoeff_bound hσ hg hg_nonneg hg_le_one δ ℓ ν
    have hprod_int : Integrable (fun z : Ω × Ω =>
        monomial ν (X k0 z.1) * taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) :=
      integrable_X_monomial_mul_base_bounded X A.measX hmono hBmeas hC0
        (measurable_taylorCoeff hσ hg hgbound δ ℓ ν) hCbound
    have hνfac : (alphaFactorial ν : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos ν))
    have hscaled : (fun z : Ω × Ω =>
        (monomial ν (X k0 z.1) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z)) =
        fun z => (1 / (alphaFactorial ν : ℝ)) *
          (monomial ν (X k0 z.1) * taylorCoeff σ g δ ℓ ν (B z)) := by
      funext z
      field_simp [hνfac]
    rw [hscaled]
    exact hprod_int.const_mul _
  rw [integral_finset_sum _ hterm_int]
  apply Finset.sum_congr rfl
  intro ν hν
  have hνfac : (alphaFactorial ν : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos ν))
  have hcomm : (fun z : Ω × Ω =>
      (monomial ν (X k0 z.1) / (alphaFactorial ν : ℝ)) *
        taylorCoeff σ g δ ℓ ν (B z)) =
      fun z => (1 / (alphaFactorial ν : ℝ)) *
        (taylorCoeff σ g δ ℓ ν (B z) * monomial ν (X k0 z.1)) := by
    funext z
    field_simp [hνfac]
  rw [hcomm, integral_const_mul]
  rw [integral_base_taylorCoeff_mul_X A.measX A.measY hσ hg hgbound δ ℓ ν B hBmeas k0 hInd]
  ring

lemma integral_linearTaylor_X_eq {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_le_one : ∀ u, g u ≤ 1)
    (ℓ q : ℕ) (hq : q ≤ m) (Cbase : Finset (Fin n)) (i j : Fin n)
    (hij : i ≠ j) (hi : i ∉ Cbase) (hj : j ∉ Cbase) :
    ∫ z : Ω × Ω,
        linearTaylorTerm σ g (delta A.μ (A.X i) (A.Y i)) ℓ q
          (baseSum A.X A.Y Cbase i j z) (A.X j z.1) ∂(A.μ.prod A.μ) =
      ∫ z : Ω × Ω,
        linearTaylorTerm σ g (delta A.μ (A.X i) (A.Y i)) ℓ q
          (baseSum A.X A.Y Cbase i j z) (A.X i z.1) ∂(A.μ.prod A.μ) := by
  classical
  have hj_ind := integral_linearTaylor_X_expand A hσ hg hg_nonneg hg_le_one
    ℓ q hq Cbase i j j hj
  have hii := integral_linearTaylor_X_expand A hσ hg hg_nonneg hg_le_one
    ℓ q hq Cbase i j i hi
  rw [hj_ind, hii]
  obtain ⟨mX, hXmom⟩ := A.matchX
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro ν hν
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrq : r ≤ q := (Finset.mem_Icc.mp hr).2
  have hνdeg : degree ν = r := fi_degree_eq hν
  have hmom : HigherOrderYurinskii.moment A.μ (A.X j) ν = HigherOrderYurinskii.moment A.μ (A.X i) ν := by
    rw [hXmom j ν (by omega) (by omega), hXmom i ν (by omega) (by omega)]
  rw [hmom]

lemma integral_linearTaylor_Y_expand {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_le_one : ∀ u, g u ≤ 1)
    (ℓ q : ℕ) (hq : q ≤ m) (Cbase : Finset (Fin n)) (i j : Fin n)
    (k0 : Fin n) (hk0 : k0 = i ∨ k0 = j) :
    ∫ z : Ω × Ω,
        linearTaylorTerm σ g (delta A.μ (A.X i) (A.Y i)) ℓ q
          (baseSum A.X A.Y Cbase i j z) (A.Y k0 z.2) ∂(A.μ.prod A.μ) =
      ∑ r ∈ Finset.Icc 1 q, ∑ ν ∈ Finset.finAntidiagonal d r,
        (1 / (alphaFactorial ν : ℝ)) *
          (∫ z : Ω × Ω,
            taylorCoeff σ g (delta A.μ (A.X i) (A.Y i)) ℓ ν
              (baseSum A.X A.Y Cbase i j z) ∂(A.μ.prod A.μ)) *
          HigherOrderYurinskii.moment A.μ (A.Y k0) ν := by
  classical
  let μ := A.μ
  let X := A.X
  let Y := A.Y
  let B : Ω × Ω → Vec d := baseSum X Y Cbase i j
  let δ : (Fin d → ℕ) → ℝ := delta μ (X i) (Y i)
  haveI : IsProbabilityMeasure μ := A.prob
  have hBmeas : Measurable B := measurable_baseSum A.measX A.measY Cbase i j
  have hInd : B ⟂ᵢ[μ.prod μ] prodFamily X Y (Sum.inr k0) :=
    baseSum_indep_inr A.measX A.measY A.indepX A.indepY Cbase i j k0 hk0
  have hgbound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  have hfun : (fun z : Ω × Ω =>
      linearTaylorTerm σ g δ ℓ q (B z) (Y k0 z.2)) =
      fun z => ∑ r ∈ Finset.Icc 1 q, ∑ ν ∈ Finset.finAntidiagonal d r,
        (monomial ν (Y k0 z.2) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z) := by
    funext z
    exact linearTaylorTerm_eq_taylorCoeff σ g δ ℓ q (B z) (Y k0 z.2)
  rw [hfun]
  have hterm_int : ∀ r ∈ Finset.Icc 1 q, ∀ ν ∈ Finset.finAntidiagonal d r,
      Integrable (fun z : Ω × Ω =>
        (monomial ν (Y k0 z.2) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) := by
    intro r hr ν hν
    have hrle : r ≤ m := (Finset.mem_Icc.mp hr).2 |>.trans hq
    have hνdeg : degree ν = r := fi_degree_eq hν
    have hmono : Integrable (fun ω => monomial ν (Y k0 ω)) μ := by
      have hdegk : degree ν ≤ k := by
        rw [hνdeg]
        exact hrle.trans A.hm
      exact integrable_monomial_nat_degree (A.measY k0) A.hgamma0
        (A.finiteMoments k0).2 hdegk
    obtain ⟨C, hC0, hCbound⟩ :=
      taylorCoeff_bound hσ hg hg_nonneg hg_le_one δ ℓ ν
    have hprod_int : Integrable (fun z : Ω × Ω =>
        monomial ν (Y k0 z.2) * taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) :=
      integrable_Y_monomial_mul_base_bounded Y A.measY hmono hBmeas hC0
        (measurable_taylorCoeff hσ hg hgbound δ ℓ ν) hCbound
    have hνfac : (alphaFactorial ν : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos ν))
    have hscaled : (fun z : Ω × Ω =>
        (monomial ν (Y k0 z.2) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z)) =
        fun z => (1 / (alphaFactorial ν : ℝ)) *
          (monomial ν (Y k0 z.2) * taylorCoeff σ g δ ℓ ν (B z)) := by
      funext z
      field_simp [hνfac]
    rw [hscaled]
    exact hprod_int.const_mul _
  have hinner_int : ∀ r ∈ Finset.Icc 1 q,
      Integrable (fun z : Ω × Ω =>
        ∑ ν ∈ Finset.finAntidiagonal d r,
          (monomial ν (Y k0 z.2) / (alphaFactorial ν : ℝ)) *
            taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) := by
    intro r hr
    apply integrable_finset_sum
    intro ν hν
    exact hterm_int r hr ν hν
  rw [integral_finset_sum _ hinner_int]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_finset_sum _ (hterm_int r hr)]
  apply Finset.sum_congr rfl
  intro ν hν
  have hνfac : (alphaFactorial ν : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos ν))
  have hcomm : (fun z : Ω × Ω =>
      (monomial ν (Y k0 z.2) / (alphaFactorial ν : ℝ)) *
        taylorCoeff σ g δ ℓ ν (B z)) =
      fun z => (1 / (alphaFactorial ν : ℝ)) *
        (taylorCoeff σ g δ ℓ ν (B z) * monomial ν (Y k0 z.2)) := by
    funext z
    field_simp [hνfac]
  rw [hcomm, integral_const_mul]
  rw [integral_base_taylorCoeff_mul_Y A.measX A.measY hσ hg hgbound δ ℓ ν B hBmeas k0 hInd]
  ring

lemma integral_linearTaylor_Y_eq {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_le_one : ∀ u, g u ≤ 1)
    (ℓ q : ℕ) (hq : q ≤ m) (Cbase : Finset (Fin n)) (i j : Fin n) :
    ∫ z : Ω × Ω,
        linearTaylorTerm σ g (delta A.μ (A.X i) (A.Y i)) ℓ q
          (baseSum A.X A.Y Cbase i j z) (A.Y j z.2) ∂(A.μ.prod A.μ) =
      ∫ z : Ω × Ω,
        linearTaylorTerm σ g (delta A.μ (A.X i) (A.Y i)) ℓ q
          (baseSum A.X A.Y Cbase i j z) (A.Y i z.2) ∂(A.μ.prod A.μ) := by
  classical
  have hj := integral_linearTaylor_Y_expand A hσ hg hg_nonneg hg_le_one
    ℓ q hq Cbase i j j (Or.inr rfl)
  have hi := integral_linearTaylor_Y_expand A hσ hg hg_nonneg hg_le_one
    ℓ q hq Cbase i j i (Or.inl rfl)
  rw [hj, hi]
  obtain ⟨mY, hYmom⟩ := A.matchY
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro ν hν
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrq : r ≤ q := (Finset.mem_Icc.mp hr).2
  have hνdeg : degree ν = r := fi_degree_eq hν
  have hmom : HigherOrderYurinskii.moment A.μ (A.Y j) ν = HigherOrderYurinskii.moment A.μ (A.Y i) ν := by
    rw [hYmom j ν (by omega) (by omega), hYmom i ν (by omega) (by omega)]
  rw [hmom]

lemma weightedMdDiff_qzero_bound {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ η γ : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Bset : Set (Vec d)) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) (base V : Vec d) :
    |weightedMdDiff σ (borelSmoothing p η Bset) δ ℓ base V| ≤
      remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 V * deltaL2 δ ℓ := by
  let g := borelSmoothing p η Bset
  have hEq := mdDeriv_sum_diff_eq_convCoef_zero (ℓ := ℓ) (σ := σ) g δ base V
  have hbound := abs_convCoef_mdDeriv_diff_le (d := d) (ℓ := ℓ) (q := 0)
    (p := p) (σ := σ) (η := η) (γ := γ) (s := 1)
    hσ hη hγ0 hγ1 (by norm_num) (by norm_num) Bset δ base V
  rw [show weightedMdDiff σ g δ ℓ base V =
      ∑ θm ∈ Finset.finAntidiagonal d ℓ,
        convCoef δ V ℓ 0 θm *
          (mdDeriv σ g θm (base + (1 : ℝ) • V) - mdDeriv σ g θm base) by
        rw [one_smul]
        exact hEq]
  refine hbound.trans_eq ?_
  simp [remBound, deltaL2]

lemma weightedMdDiff_sub_linear_bound {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ η γ : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Bset : Set (Vec d)) (δ : (Fin d → ℕ) → ℝ) (ℓ q : ℕ) (hqpos : 0 < q)
    (base V : Vec d) :
    |weightedMdDiff σ (borelSmoothing p η Bset) δ ℓ base V -
        linearTaylorTerm σ (borelSmoothing p η Bset) δ ℓ q base V| ≤
      remBound p (σ := σ) (η := η) (γ := γ) ℓ q V * deltaL2 δ ℓ := by
  let g := borelSmoothing p η Bset
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η Bset u],
      borelSmoothing_le_one p η hη.le Bset u⟩
  obtain ⟨θ, hθ, heq⟩ :=
    exists_taylor_mdDeriv_sum (ℓ := ℓ) (q := q) hσ hg_meas hg_bound δ base V hqpos
  have hsub : weightedMdDiff σ g δ ℓ base V -
        linearTaylorTerm σ g δ ℓ q base V =
      ∑ θm ∈ Finset.finAntidiagonal d (ℓ + q),
        convCoef δ V ℓ q θm *
          (mdDeriv σ g θm (base + θ • V) - mdDeriv σ g θm base) := by
    unfold weightedMdDiff linearTaylorTerm
    rw [heq]
    ring
  rw [hsub]
  have hbound := abs_convCoef_mdDeriv_diff_le (d := d) (ℓ := ℓ) (q := q)
    (p := p) (σ := σ) (η := η) (γ := γ) (s := θ)
    hσ hη hγ0 hγ1 hθ.1.le hθ.2.le Bset δ base V
  refine hbound.trans_eq ?_
  simp [remBound, deltaL2]

lemma abs_weightedMdDiff_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_le_one : ∀ u, g u ≤ 1) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ)
    (base V : Vec d) :
    |weightedMdDiff σ g δ ℓ base V| ≤
      2 * ∑ α ∈ Finset.finAntidiagonal d ℓ,
        |δ α / (alphaFactorial α : ℝ)| *
          ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ)) := by
  classical
  have hterm : ∀ α ∈ Finset.finAntidiagonal d ℓ,
      |(δ α / (alphaFactorial α : ℝ)) *
          (mdDeriv σ g α (base + V) - mdDeriv σ g α base)| ≤
        |δ α / (alphaFactorial α : ℝ)| *
          (2 * ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ))) := by
    intro α _
    rw [abs_mul]
    have h1 := abs_mdDeriv_le hσ hg hg_nonneg hg_le_one α (base + V)
    have h2 := abs_mdDeriv_le hσ hg hg_nonneg hg_le_one α base
    have hdiff : |mdDeriv σ g α (base + V) - mdDeriv σ g α base| ≤
        2 * ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ)) := by
      calc
        |mdDeriv σ g α (base + V) - mdDeriv σ g α base|
            ≤ |mdDeriv σ g α (base + V)| + |mdDeriv σ g α base| := abs_sub _ _
        _ ≤ ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ)) +
              ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ)) := add_le_add h1 h2
        _ = 2 * ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ)) := by ring
    exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
  calc
    |weightedMdDiff σ g δ ℓ base V|
        ≤ ∑ α ∈ Finset.finAntidiagonal d ℓ,
            |(δ α / (alphaFactorial α : ℝ)) *
              (mdDeriv σ g α (base + V) - mdDeriv σ g α base)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ Finset.finAntidiagonal d ℓ,
          |δ α / (alphaFactorial α : ℝ)| *
            (2 * ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ))) :=
          Finset.sum_le_sum hterm
    _ = 2 * ∑ α ∈ Finset.finAntidiagonal d ℓ,
          |δ α / (alphaFactorial α : ℝ)| *
            ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro α _
          ring

lemma integrable_weightedMdDiff_comp {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_le_one : ∀ u, g u ≤ 1) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ)
    {base V : α → Vec d} (hbase : Measurable base) (hV : Measurable V) :
    Integrable (fun z => weightedMdDiff σ g δ ℓ (base z) (V z)) ν := by
  classical
  let C : ℝ := 2 * ∑ α ∈ Finset.finAntidiagonal d ℓ,
        |δ α / (alphaFactorial α : ℝ)| *
          ((σ⁻¹) ^ (degree α) * Real.sqrt (alphaFactorial α : ℝ))
  have hC0 : 0 ≤ C := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro α _
    exact mul_nonneg (abs_nonneg _)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hσ.le) _) (Real.sqrt_nonneg _))
  have hmeas_fun : Measurable (fun z => weightedMdDiff σ g δ ℓ (base z) (V z)) := by
    unfold weightedMdDiff
    apply Finset.measurable_sum
    intro α _
    apply measurable_const.mul
    exact (measurable_mdDeriv hσ hg (by
      intro u
      rw [abs_le]
      exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩) α).comp (hbase.add hV) |>.sub
      ((measurable_mdDeriv hσ hg (by
        intro u
        rw [abs_le]
        exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩) α).comp hbase)
  refine Integrable.of_bound hmeas_fun.aestronglyMeasurable C (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_weightedMdDiff_le hσ hg hg_nonneg hg_le_one δ ℓ (base z) (V z)

lemma integrable_linearTaylor_X_comp {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_le_one : ∀ u, g u ≤ 1)
    (ℓ q : ℕ) (hq : q ≤ m) (Cbase : Finset (Fin n)) (i j : Fin n)
    (k0 : Fin n) (hk0 : k0 ∉ Cbase) :
    Integrable (fun z : Ω × Ω =>
      linearTaylorTerm σ g (delta A.μ (A.X i) (A.Y i)) ℓ q
        (baseSum A.X A.Y Cbase i j z) (A.X k0 z.1)) (A.μ.prod A.μ) := by
  classical
  let μ := A.μ
  let B : Ω × Ω → Vec d := baseSum A.X A.Y Cbase i j
  let δ : (Fin d → ℕ) → ℝ := delta μ (A.X i) (A.Y i)
  haveI : IsProbabilityMeasure μ := A.prob
  have hB : Measurable B := measurable_baseSum A.measX A.measY Cbase i j
  have hgbound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  have hfun : (fun z : Ω × Ω =>
      linearTaylorTerm σ g δ ℓ q (B z) (A.X k0 z.1)) =
      fun z => ∑ r ∈ Finset.Icc 1 q, ∑ ν ∈ Finset.finAntidiagonal d r,
        (monomial ν (A.X k0 z.1) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z) := by
    funext z
    exact linearTaylorTerm_eq_taylorCoeff σ g δ ℓ q (B z) (A.X k0 z.1)
  rw [hfun]
  apply integrable_finset_sum
  intro r hr
  apply integrable_finset_sum
  intro ν hν
  have hrle : r ≤ m := (Finset.mem_Icc.mp hr).2 |>.trans hq
  have hνdeg : degree ν = r := fi_degree_eq hν
  have hdegk : degree ν ≤ k := by rw [hνdeg]; exact hrle.trans A.hm
  have hmono : Integrable (fun ω => monomial ν (A.X k0 ω)) μ :=
    integrable_monomial_nat_degree (A.measX k0) A.hgamma0
      (A.finiteMoments k0).1 hdegk
  obtain ⟨C, hC0, hCbound⟩ := taylorCoeff_bound hσ hg hg_nonneg hg_le_one δ ℓ ν
  have hprod_int : Integrable (fun z : Ω × Ω =>
      monomial ν (A.X k0 z.1) * taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) :=
    integrable_X_monomial_mul_base_bounded A.X A.measX hmono hB hC0
      (measurable_taylorCoeff hσ hg hgbound δ ℓ ν) hCbound
  have hνfac : (alphaFactorial ν : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos ν))
  have hscaled : (fun z : Ω × Ω =>
      (monomial ν (A.X k0 z.1) / (alphaFactorial ν : ℝ)) *
        taylorCoeff σ g δ ℓ ν (B z)) =
      fun z => (1 / (alphaFactorial ν : ℝ)) *
        (monomial ν (A.X k0 z.1) * taylorCoeff σ g δ ℓ ν (B z)) := by
    funext z
    field_simp [hνfac]
  rw [hscaled]
  exact hprod_int.const_mul _

lemma integrable_linearTaylor_Y_comp {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ : ℝ} (hσ : 0 < σ) {g : Vec d → ℝ} (hg : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_le_one : ∀ u, g u ≤ 1)
    (ℓ q : ℕ) (hq : q ≤ m) (Cbase : Finset (Fin n)) (i j : Fin n)
    (k0 : Fin n) :
    Integrable (fun z : Ω × Ω =>
      linearTaylorTerm σ g (delta A.μ (A.X i) (A.Y i)) ℓ q
        (baseSum A.X A.Y Cbase i j z) (A.Y k0 z.2)) (A.μ.prod A.μ) := by
  classical
  let μ := A.μ
  let B : Ω × Ω → Vec d := baseSum A.X A.Y Cbase i j
  let δ : (Fin d → ℕ) → ℝ := delta μ (A.X i) (A.Y i)
  haveI : IsProbabilityMeasure μ := A.prob
  have hB : Measurable B := measurable_baseSum A.measX A.measY Cbase i j
  have hgbound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  have hfun : (fun z : Ω × Ω =>
      linearTaylorTerm σ g δ ℓ q (B z) (A.Y k0 z.2)) =
      fun z => ∑ r ∈ Finset.Icc 1 q, ∑ ν ∈ Finset.finAntidiagonal d r,
        (monomial ν (A.Y k0 z.2) / (alphaFactorial ν : ℝ)) *
          taylorCoeff σ g δ ℓ ν (B z) := by
    funext z
    exact linearTaylorTerm_eq_taylorCoeff σ g δ ℓ q (B z) (A.Y k0 z.2)
  rw [hfun]
  apply integrable_finset_sum
  intro r hr
  apply integrable_finset_sum
  intro ν hν
  have hrle : r ≤ m := (Finset.mem_Icc.mp hr).2 |>.trans hq
  have hνdeg : degree ν = r := fi_degree_eq hν
  have hdegk : degree ν ≤ k := by rw [hνdeg]; exact hrle.trans A.hm
  have hmono : Integrable (fun ω => monomial ν (A.Y k0 ω)) μ :=
    integrable_monomial_nat_degree (A.measY k0) A.hgamma0
      (A.finiteMoments k0).2 hdegk
  obtain ⟨C, hC0, hCbound⟩ := taylorCoeff_bound hσ hg hg_nonneg hg_le_one δ ℓ ν
  have hprod_int : Integrable (fun z : Ω × Ω =>
      monomial ν (A.Y k0 z.2) * taylorCoeff σ g δ ℓ ν (B z)) (μ.prod μ) :=
    integrable_Y_monomial_mul_base_bounded A.Y A.measY hmono hB hC0
      (measurable_taylorCoeff hσ hg hgbound δ ℓ ν) hCbound
  have hνfac : (alphaFactorial ν : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos ν))
  have hscaled : (fun z : Ω × Ω =>
      (monomial ν (A.Y k0 z.2) / (alphaFactorial ν : ℝ)) *
        taylorCoeff σ g δ ℓ ν (B z)) =
      fun z => (1 / (alphaFactorial ν : ℝ)) *
        (monomial ν (A.Y k0 z.2) * taylorCoeff σ g δ ℓ ν (B z)) := by
    funext z
    field_simp [hνfac]
  rw [hscaled]
  exact hprod_int.const_mul _

lemma integrable_remBound_X {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) {σ η : ℝ} (ℓ q : ℕ) (hq : q ≤ k) (k0 : Fin n) :
    Integrable (fun z : Ω × Ω =>
      remBound p (σ := σ) (η := η) (γ := γ) ℓ q (A.X k0 z.1)) (A.μ.prod A.μ) := by
  classical
  let μ := A.μ
  haveI : IsProbabilityMeasure μ := A.prob
  let C : ℝ := ((2 / σ) ^ (ℓ + q) / η ^ γ) / Real.sqrt (q.factorial : ℝ)
  have hbase := integrable_norm2_pow_mul_pNorm_rpow (μ := μ) (p := p) (A.measX k0)
    A.hgamma0 A.hgamma1 hq (A.finiteMoments k0).1
  have hcomp := (hbase.comp_fst μ).const_mul C
  refine hcomp.congr (ae_of_all _ fun z => ?_)
  unfold remBound
  dsimp [C]
  ring

lemma integrable_remBound_Y {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) {σ η : ℝ} (ℓ q : ℕ) (hq : q ≤ k) (k0 : Fin n) :
    Integrable (fun z : Ω × Ω =>
      remBound p (σ := σ) (η := η) (γ := γ) ℓ q (A.Y k0 z.2)) (A.μ.prod A.μ) := by
  classical
  let μ := A.μ
  haveI : IsProbabilityMeasure μ := A.prob
  let C : ℝ := ((2 / σ) ^ (ℓ + q) / η ^ γ) / Real.sqrt (q.factorial : ℝ)
  have hbase := integrable_norm2_pow_mul_pNorm_rpow (μ := μ) (p := p) (A.measY k0)
    A.hgamma0 A.hgamma1 hq (A.finiteMoments k0).2
  have hcomp := (hbase.comp_snd μ).const_mul C
  refine hcomp.congr (ae_of_all _ fun z => ?_)
  unfold remBound
  dsimp [C]
  ring

lemma abs_integral_weightedMdDiff_diff_qzero_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ η γ : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Bset : Set (Vec d)) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ)
    {base V U : α → Vec d} (hbase : Measurable base) (hV : Measurable V) (hU : Measurable U)
    (hVint : Integrable (fun z => remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (V z)) ν)
    (hUint : Integrable (fun z => remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (U z)) ν) :
    |∫ z, (weightedMdDiff σ (borelSmoothing p η Bset) δ ℓ (base z) (V z) -
        weightedMdDiff σ (borelSmoothing p η Bset) δ ℓ (base z) (U z)) ∂ν| ≤
      deltaL2 δ ℓ *
        (∫ z, remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (V z) ∂ν +
          ∫ z, remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (U z) ∂ν) := by
  let g := borelSmoothing p η Bset
  have hgnonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hgle : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hgmeas : Measurable g := measurable_borelSmoothing p η Bset
  have hWV : Integrable (fun z => weightedMdDiff σ g δ ℓ (base z) (V z)) ν :=
    integrable_weightedMdDiff_comp hσ hgmeas hgnonneg hgle δ ℓ hbase hV
  have hWU : Integrable (fun z => weightedMdDiff σ g δ ℓ (base z) (U z)) ν :=
    integrable_weightedMdDiff_comp hσ hgmeas hgnonneg hgle δ ℓ hbase hU
  have hpoint : ∀ z,
      |weightedMdDiff σ g δ ℓ (base z) (V z) -
        weightedMdDiff σ g δ ℓ (base z) (U z)| ≤
        deltaL2 δ ℓ * (remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (V z) +
          remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (U z)) := by
    intro z
    calc
      |weightedMdDiff σ g δ ℓ (base z) (V z) -
          weightedMdDiff σ g δ ℓ (base z) (U z)|
          ≤ |weightedMdDiff σ g δ ℓ (base z) (V z)| +
              |weightedMdDiff σ g δ ℓ (base z) (U z)| := abs_sub _ _
      _ ≤ deltaL2 δ ℓ * remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (V z) +
            deltaL2 δ ℓ * remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (U z) :=
            add_le_add
              (by
                simpa [mul_comm] using
                  weightedMdDiff_qzero_bound (p := p) hσ hη hγ0 hγ1 Bset δ ℓ (base z) (V z))
              (by
                simpa [mul_comm] using
                  weightedMdDiff_qzero_bound (p := p) hσ hη hγ0 hγ1 Bset δ ℓ (base z) (U z))
      _ = deltaL2 δ ℓ * (remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (V z) +
            remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (U z)) := by ring
  have hdom : Integrable (fun z =>
      deltaL2 δ ℓ * (remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (V z) +
        remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (U z))) ν :=
    (hVint.add hUint).const_mul (deltaL2 δ ℓ)
  have hnorm := norm_integral_le_integral_norm (μ := ν)
    (fun z => weightedMdDiff σ g δ ℓ (base z) (V z) -
      weightedMdDiff σ g δ ℓ (base z) (U z))
  calc
    |∫ z, (weightedMdDiff σ g δ ℓ (base z) (V z) -
        weightedMdDiff σ g δ ℓ (base z) (U z)) ∂ν|
        ≤ ∫ z, ‖weightedMdDiff σ g δ ℓ (base z) (V z) -
            weightedMdDiff σ g δ ℓ (base z) (U z)‖ ∂ν :=
          by simpa [Real.norm_eq_abs] using hnorm
    _ = ∫ z, |weightedMdDiff σ g δ ℓ (base z) (V z) -
            weightedMdDiff σ g δ ℓ (base z) (U z)| ∂ν := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => Real.norm_eq_abs _
    _ ≤ ∫ z, deltaL2 δ ℓ *
          (remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (V z) +
            remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (U z)) ∂ν := by
          apply integral_mono (hWV.sub hWU).abs hdom
          exact hpoint
    _ = deltaL2 δ ℓ *
        (∫ z, remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (V z) ∂ν +
          ∫ z, remBound p (σ := σ) (η := η) (γ := γ) ℓ 0 (U z) ∂ν) := by
          rw [integral_const_mul, integral_add hVint hUint]

lemma abs_integral_weightedMdDiff_diff_qpos_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ η γ : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (Bset : Set (Vec d)) (δ : (Fin d → ℕ) → ℝ) (ℓ q : ℕ) (hqpos : 0 < q)
    {base V U : α → Vec d} (hbase : Measurable base) (hV : Measurable V) (hU : Measurable U)
    (hLinEq :
      ∫ z, linearTaylorTerm σ (borelSmoothing p η Bset) δ ℓ q (base z) (V z) ∂ν =
        ∫ z, linearTaylorTerm σ (borelSmoothing p η Bset) δ ℓ q (base z) (U z) ∂ν)
    (hLinVint : Integrable (fun z => linearTaylorTerm σ (borelSmoothing p η Bset) δ ℓ q (base z) (V z)) ν)
    (hLinUint : Integrable (fun z => linearTaylorTerm σ (borelSmoothing p η Bset) δ ℓ q (base z) (U z)) ν)
    (hVint : Integrable (fun z => remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z)) ν)
    (hUint : Integrable (fun z => remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z)) ν) :
    |∫ z, (weightedMdDiff σ (borelSmoothing p η Bset) δ ℓ (base z) (V z) -
        weightedMdDiff σ (borelSmoothing p η Bset) δ ℓ (base z) (U z)) ∂ν| ≤
      deltaL2 δ ℓ *
        (∫ z, remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z) ∂ν +
          ∫ z, remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z) ∂ν) := by
  let g := borelSmoothing p η Bset
  have hgnonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hgle : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hgmeas : Measurable g := measurable_borelSmoothing p η Bset
  let RV : α → ℝ := fun z => weightedMdDiff σ g δ ℓ (base z) (V z) -
    linearTaylorTerm σ g δ ℓ q (base z) (V z)
  let RU : α → ℝ := fun z => weightedMdDiff σ g δ ℓ (base z) (U z) -
    linearTaylorTerm σ g δ ℓ q (base z) (U z)
  have hRVpoint : ∀ z, |RV z| ≤
      deltaL2 δ ℓ * remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z) := by
    intro z
    simpa [mul_comm] using
      weightedMdDiff_sub_linear_bound (p := p) hσ hη hγ0 hγ1 Bset δ ℓ q hqpos (base z) (V z)
  have hRUpoint : ∀ z, |RU z| ≤
      deltaL2 δ ℓ * remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z) := by
    intro z
    simpa [mul_comm] using
      weightedMdDiff_sub_linear_bound (p := p) hσ hη hγ0 hγ1 Bset δ ℓ q hqpos (base z) (U z)
  have hWV_ae : AEStronglyMeasurable
      (fun z => weightedMdDiff σ g δ ℓ (base z) (V z)) ν :=
    (integrable_weightedMdDiff_comp hσ hgmeas hgnonneg hgle δ ℓ hbase hV).aestronglyMeasurable
  have hWU_ae : AEStronglyMeasurable
      (fun z => weightedMdDiff σ g δ ℓ (base z) (U z)) ν :=
    (integrable_weightedMdDiff_comp hσ hgmeas hgnonneg hgle δ ℓ hbase hU).aestronglyMeasurable
  have hRV_ae : AEStronglyMeasurable RV ν := hWV_ae.sub hLinVint.aestronglyMeasurable
  have hRU_ae : AEStronglyMeasurable RU ν := hWU_ae.sub hLinUint.aestronglyMeasurable
  have hRVint : Integrable RV ν :=
    (hVint.const_mul (deltaL2 δ ℓ)).mono' hRV_ae (ae_of_all _ hRVpoint)
  have hRUint : Integrable RU ν :=
    (hUint.const_mul (deltaL2 δ ℓ)).mono' hRU_ae (ae_of_all _ hRUpoint)
  have hWVint : Integrable (fun z => weightedMdDiff σ g δ ℓ (base z) (V z)) ν := by
    have hfun : (fun z => weightedMdDiff σ g δ ℓ (base z) (V z)) =
        fun z => RV z + linearTaylorTerm σ g δ ℓ q (base z) (V z) := by
      funext z
      dsimp [RV]
      ring
    rw [hfun]
    exact hRVint.add hLinVint
  have hWUint : Integrable (fun z => weightedMdDiff σ g δ ℓ (base z) (U z)) ν := by
    have hfun : (fun z => weightedMdDiff σ g δ ℓ (base z) (U z)) =
        fun z => RU z + linearTaylorTerm σ g δ ℓ q (base z) (U z) := by
      funext z
      dsimp [RU]
      ring
    rw [hfun]
    exact hRUint.add hLinUint
  have hIntV : (∫ z, weightedMdDiff σ g δ ℓ (base z) (V z) ∂ν) =
      (∫ z, RV z ∂ν) + ∫ z, linearTaylorTerm σ g δ ℓ q (base z) (V z) ∂ν := by
    have hfun : (fun z => weightedMdDiff σ g δ ℓ (base z) (V z)) =
        fun z => RV z + linearTaylorTerm σ g δ ℓ q (base z) (V z) := by
      funext z
      dsimp [RV]
      ring
    rw [hfun]
    exact integral_add hRVint hLinVint
  have hIntU : (∫ z, weightedMdDiff σ g δ ℓ (base z) (U z) ∂ν) =
      (∫ z, RU z ∂ν) + ∫ z, linearTaylorTerm σ g δ ℓ q (base z) (U z) ∂ν := by
    have hfun : (fun z => weightedMdDiff σ g δ ℓ (base z) (U z)) =
        fun z => RU z + linearTaylorTerm σ g δ ℓ q (base z) (U z) := by
      funext z
      dsimp [RU]
      ring
    rw [hfun]
    exact integral_add hRUint hLinUint
  have hsplit : (∫ z, (weightedMdDiff σ g δ ℓ (base z) (V z) -
        weightedMdDiff σ g δ ℓ (base z) (U z)) ∂ν) = ∫ z, (RV z - RU z) ∂ν := by
    calc
      ∫ z, (weightedMdDiff σ g δ ℓ (base z) (V z) -
          weightedMdDiff σ g δ ℓ (base z) (U z)) ∂ν
          = (∫ z, weightedMdDiff σ g δ ℓ (base z) (V z) ∂ν) -
              ∫ z, weightedMdDiff σ g δ ℓ (base z) (U z) ∂ν :=
            integral_sub hWVint hWUint
      _ = ((∫ z, RV z ∂ν) +
            ∫ z, linearTaylorTerm σ g δ ℓ q (base z) (V z) ∂ν) -
          ((∫ z, RU z ∂ν) +
            ∫ z, linearTaylorTerm σ g δ ℓ q (base z) (U z) ∂ν) := by
            rw [hIntV, hIntU]
      _ = (∫ z, RV z ∂ν) - ∫ z, RU z ∂ν := by
            rw [hLinEq]
            ring
      _ = ∫ z, (RV z - RU z) ∂ν := by
            rw [integral_sub hRVint hRUint]
  have hdiff_point : ∀ z, |RV z - RU z| ≤
      deltaL2 δ ℓ * (remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z) +
        remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z)) := by
    intro z
    calc
      |RV z - RU z| ≤ |RV z| + |RU z| := abs_sub _ _
      _ ≤ deltaL2 δ ℓ * remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z) +
            deltaL2 δ ℓ * remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z) :=
          add_le_add (hRVpoint z) (hRUpoint z)
      _ = deltaL2 δ ℓ * (remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z) +
            remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z)) := by ring
  have hdom : Integrable (fun z =>
      deltaL2 δ ℓ * (remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z) +
        remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z))) ν :=
    (hVint.add hUint).const_mul (deltaL2 δ ℓ)
  rw [hsplit]
  have hnorm := norm_integral_le_integral_norm (μ := ν) (fun z => RV z - RU z)
  calc
    |∫ z, (RV z - RU z) ∂ν|
        ≤ ∫ z, ‖RV z - RU z‖ ∂ν := by simpa [Real.norm_eq_abs] using hnorm
    _ = ∫ z, |RV z - RU z| ∂ν := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => Real.norm_eq_abs _
    _ ≤ ∫ z, deltaL2 δ ℓ *
          (remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z) +
            remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z)) ∂ν := by
          apply integral_mono (hRVint.sub hRUint).abs hdom
          exact hdiff_point
    _ = deltaL2 δ ℓ *
        (∫ z, remBound p (σ := σ) (η := η) (γ := γ) ℓ q (V z) ∂ν +
          ∫ z, remBound p (σ := σ) (η := η) (γ := γ) ℓ q (U z) ∂ν) := by
          rw [integral_const_mul, integral_add hVint hUint]

lemma integral_remBound_X {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) {σ η : ℝ} (ℓ q : ℕ) (hq : q ≤ k) (k0 : Fin n) :
    ∫ z : Ω × Ω,
        remBound p (σ := σ) (η := η) (γ := γ) ℓ q (A.X k0 z.1) ∂(A.μ.prod A.μ) =
      ((2 / σ) ^ (ℓ + q) / η ^ γ) * betaX A.μ p (A.X k0) q γ := by
  classical
  let μ := A.μ
  haveI : IsProbabilityMeasure μ := A.prob
  let C : ℝ := ((2 / σ) ^ (ℓ + q) / η ^ γ) / Real.sqrt (q.factorial : ℝ)
  have hprod := integrable_norm2_pow_mul_pNorm_rpow (μ := μ) (p := p) (A.measX k0)
    A.hgamma0 A.hgamma1 hq (A.finiteMoments k0).1
  have hfun : (fun z : Ω × Ω =>
      remBound p (σ := σ) (η := η) (γ := γ) ℓ q (A.X k0 z.1)) =
      fun z => C * (norm2 (A.X k0 z.1) ^ q * pNorm p (A.X k0 z.1) ^ γ) := by
    funext z
    unfold remBound
    dsimp [C]
    ring
  rw [hfun, integral_const_mul]
  have hprod_ae : AEStronglyMeasurable
      (fun ω => norm2 (A.X k0 ω) ^ q * pNorm p (A.X k0 ω) ^ γ) μ :=
    hprod.aestronglyMeasurable
  have hcomp := integral_prod_fst_eq (μ := μ) hprod_ae
  rw [hcomp]
  unfold betaX
  dsimp [C]
  ring

lemma integral_remBound_Y {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) {σ η : ℝ} (ℓ q : ℕ) (hq : q ≤ k) (k0 : Fin n) :
    ∫ z : Ω × Ω,
        remBound p (σ := σ) (η := η) (γ := γ) ℓ q (A.Y k0 z.2) ∂(A.μ.prod A.μ) =
      ((2 / σ) ^ (ℓ + q) / η ^ γ) * betaY A.μ p (A.Y k0) q γ := by
  classical
  let μ := A.μ
  haveI : IsProbabilityMeasure μ := A.prob
  let C : ℝ := ((2 / σ) ^ (ℓ + q) / η ^ γ) / Real.sqrt (q.factorial : ℝ)
  have hprod := integrable_norm2_pow_mul_pNorm_rpow (μ := μ) (p := p) (A.measY k0)
    A.hgamma0 A.hgamma1 hq (A.finiteMoments k0).2
  have hfun : (fun z : Ω × Ω =>
      remBound p (σ := σ) (η := η) (γ := γ) ℓ q (A.Y k0 z.2)) =
      fun z => C * (norm2 (A.Y k0 z.2) ^ q * pNorm p (A.Y k0 z.2) ^ γ) := by
    funext z
    unfold remBound
    dsimp [C]
    ring
  rw [hfun, integral_const_mul]
  have hprod_ae : AEStronglyMeasurable
      (fun ω => norm2 (A.Y k0 ω) ^ q * pNorm p (A.Y k0 ω) ^ γ) μ :=
    hprod.aestronglyMeasurable
  have hcomp := integral_prod_snd_eq (μ := μ) hprod_ae
  rw [hcomp]
  unfold betaY
  dsimp [C]
  ring

lemma abs_integral_weightedMdDiff_X_qzero_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ : ℕ) (Cbase : Finset (Fin n)) (i j : Fin n)
    (hi : i ∉ Cbase) (hj : j ∉ Cbase) :
    |∫ z : Ω × Ω,
        (weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.X j z.1) -
          weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.X i z.1)) ∂(A.μ.prod A.μ)| ≤
      deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ *
        ((2 / σ) ^ ℓ / η ^ γ) *
          (betaX A.μ p (A.X j) 0 γ + betaX A.μ p (A.X i) 0 γ) := by
  classical
  let μ := A.μ
  let B : Ω × Ω → Vec d := baseSum A.X A.Y Cbase i j
  haveI : IsProbabilityMeasure μ := A.prob
  have hB : Measurable B := measurable_baseSum A.measX A.measY Cbase i j
  have hbase : Measurable (fun z : Ω × Ω => B z) := hB
  have hV : Measurable (fun z : Ω × Ω => A.X j z.1) := (A.measX j).comp measurable_fst
  have hU : Measurable (fun z : Ω × Ω => A.X i z.1) := (A.measX i).comp measurable_fst
  have hVint := integrable_remBound_X A (σ := σ) (η := η) ℓ 0 (Nat.zero_le k) j
  have hUint := integrable_remBound_X A (σ := σ) (η := η) ℓ 0 (Nat.zero_le k) i
  have hmain := abs_integral_weightedMdDiff_diff_qzero_le (ν := μ.prod μ)
    (p := p) (σ := σ) (η := η) (γ := γ) hσ hη A.hgamma0 A.hgamma1
    Bset (delta μ (A.X i) (A.Y i)) ℓ hbase hV hU hVint hUint
  rw [integral_remBound_X A (σ := σ) (η := η) ℓ 0 (Nat.zero_le k) j,
    integral_remBound_X A (σ := σ) (η := η) ℓ 0 (Nat.zero_le k) i] at hmain
  dsimp [μ, B] at hmain ⊢
  ring_nf at hmain ⊢
  exact hmain


lemma abs_integral_weightedMdDiff_X_qpos_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ q : ℕ) (hq : q ≤ m) (hqpos : 0 < q)
    (Cbase : Finset (Fin n)) (i j : Fin n)
    (hij : i ≠ j) (hi : i ∉ Cbase) (hj : j ∉ Cbase) :
    |∫ z : Ω × Ω,
        (weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.X j z.1) -
          weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.X i z.1)) ∂(A.μ.prod A.μ)| ≤
      deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ *
        ((2 / σ) ^ (ℓ + q) / η ^ γ) *
          (betaX A.μ p (A.X j) q γ + betaX A.μ p (A.X i) q γ) := by
  classical
  let μ := A.μ
  let B : Ω × Ω → Vec d := baseSum A.X A.Y Cbase i j
  let g := borelSmoothing p η Bset
  haveI : IsProbabilityMeasure μ := A.prob
  have hB : Measurable B := measurable_baseSum A.measX A.measY Cbase i j
  have hbase : Measurable (fun z : Ω × Ω => B z) := hB
  have hV : Measurable (fun z : Ω × Ω => A.X j z.1) := (A.measX j).comp measurable_fst
  have hU : Measurable (fun z : Ω × Ω => A.X i z.1) := (A.measX i).comp measurable_fst
  have hgnonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hgle : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hgmeas : Measurable g := measurable_borelSmoothing p η Bset
  have hLinEq : (∫ z : Ω × Ω,
      linearTaylorTerm σ g (delta μ (A.X i) (A.Y i)) ℓ q (B z) (A.X j z.1) ∂(μ.prod μ)) =
      ∫ z : Ω × Ω,
        linearTaylorTerm σ g (delta μ (A.X i) (A.Y i)) ℓ q (B z) (A.X i z.1) ∂(μ.prod μ) :=
    integral_linearTaylor_X_eq A hσ hgmeas hgnonneg hgle ℓ q hq Cbase i j hij hi hj
  have hLinVint : Integrable (fun z : Ω × Ω =>
      linearTaylorTerm σ g (delta μ (A.X i) (A.Y i)) ℓ q (B z) (A.X j z.1)) (μ.prod μ) :=
    integrable_linearTaylor_X_comp A hσ hgmeas hgnonneg hgle ℓ q hq Cbase i j j hj
  have hLinUint : Integrable (fun z : Ω × Ω =>
      linearTaylorTerm σ g (delta μ (A.X i) (A.Y i)) ℓ q (B z) (A.X i z.1)) (μ.prod μ) :=
    integrable_linearTaylor_X_comp A hσ hgmeas hgnonneg hgle ℓ q hq Cbase i j i hi
  have hqk : q ≤ k := hq.trans A.hm
  have hVint := integrable_remBound_X A (σ := σ) (η := η) ℓ q hqk j
  have hUint := integrable_remBound_X A (σ := σ) (η := η) ℓ q hqk i
  have hmain := abs_integral_weightedMdDiff_diff_qpos_le (ν := μ.prod μ)
    (p := p) (σ := σ) (η := η) (γ := γ) hσ hη A.hgamma0 A.hgamma1
    Bset (delta μ (A.X i) (A.Y i)) ℓ q hqpos hbase hV hU hLinEq hLinVint hLinUint hVint hUint
  rw [integral_remBound_X A (σ := σ) (η := η) ℓ q hqk j,
    integral_remBound_X A (σ := σ) (η := η) ℓ q hqk i] at hmain
  dsimp [μ, B, g] at hmain ⊢
  ring_nf at hmain ⊢
  exact hmain

lemma abs_integral_weightedMdDiff_Y_qzero_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ : ℕ) (Cbase : Finset (Fin n)) (i j : Fin n) :
    |∫ z : Ω × Ω,
        (weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.Y j z.2) -
          weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.Y i z.2)) ∂(A.μ.prod A.μ)| ≤
      deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ *
        ((2 / σ) ^ ℓ / η ^ γ) *
          (betaY A.μ p (A.Y j) 0 γ + betaY A.μ p (A.Y i) 0 γ) := by
  classical
  let μ := A.μ
  let B : Ω × Ω → Vec d := baseSum A.X A.Y Cbase i j
  haveI : IsProbabilityMeasure μ := A.prob
  have hB : Measurable B := measurable_baseSum A.measX A.measY Cbase i j
  have hbase : Measurable (fun z : Ω × Ω => B z) := hB
  have hV : Measurable (fun z : Ω × Ω => A.Y j z.2) := (A.measY j).comp measurable_snd
  have hU : Measurable (fun z : Ω × Ω => A.Y i z.2) := (A.measY i).comp measurable_snd
  have hVint := integrable_remBound_Y A (σ := σ) (η := η) ℓ 0 (Nat.zero_le k) j
  have hUint := integrable_remBound_Y A (σ := σ) (η := η) ℓ 0 (Nat.zero_le k) i
  have hmain := abs_integral_weightedMdDiff_diff_qzero_le (ν := μ.prod μ)
    (p := p) (σ := σ) (η := η) (γ := γ) hσ hη A.hgamma0 A.hgamma1
    Bset (delta μ (A.X i) (A.Y i)) ℓ hbase hV hU hVint hUint
  rw [integral_remBound_Y A (σ := σ) (η := η) ℓ 0 (Nat.zero_le k) j,
    integral_remBound_Y A (σ := σ) (η := η) ℓ 0 (Nat.zero_le k) i] at hmain
  dsimp [μ, B] at hmain ⊢
  ring_nf at hmain ⊢
  exact hmain

lemma abs_integral_weightedMdDiff_Y_qpos_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ q : ℕ) (hq : q ≤ m) (hqpos : 0 < q)
    (Cbase : Finset (Fin n)) (i j : Fin n) :
    |∫ z : Ω × Ω,
        (weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.Y j z.2) -
          weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.Y i z.2)) ∂(A.μ.prod A.μ)| ≤
      deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ *
        ((2 / σ) ^ (ℓ + q) / η ^ γ) *
          (betaY A.μ p (A.Y j) q γ + betaY A.μ p (A.Y i) q γ) := by
  classical
  let μ := A.μ
  let B : Ω × Ω → Vec d := baseSum A.X A.Y Cbase i j
  let g := borelSmoothing p η Bset
  haveI : IsProbabilityMeasure μ := A.prob
  have hB : Measurable B := measurable_baseSum A.measX A.measY Cbase i j
  have hbase : Measurable (fun z : Ω × Ω => B z) := hB
  have hV : Measurable (fun z : Ω × Ω => A.Y j z.2) := (A.measY j).comp measurable_snd
  have hU : Measurable (fun z : Ω × Ω => A.Y i z.2) := (A.measY i).comp measurable_snd
  have hgnonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hgle : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hgmeas : Measurable g := measurable_borelSmoothing p η Bset
  have hLinEq : (∫ z : Ω × Ω,
      linearTaylorTerm σ g (delta μ (A.X i) (A.Y i)) ℓ q (B z) (A.Y j z.2) ∂(μ.prod μ)) =
      ∫ z : Ω × Ω,
        linearTaylorTerm σ g (delta μ (A.X i) (A.Y i)) ℓ q (B z) (A.Y i z.2) ∂(μ.prod μ) :=
    integral_linearTaylor_Y_eq A hσ hgmeas hgnonneg hgle ℓ q hq Cbase i j
  have hLinVint : Integrable (fun z : Ω × Ω =>
      linearTaylorTerm σ g (delta μ (A.X i) (A.Y i)) ℓ q (B z) (A.Y j z.2)) (μ.prod μ) :=
    integrable_linearTaylor_Y_comp A hσ hgmeas hgnonneg hgle ℓ q hq Cbase i j j
  have hLinUint : Integrable (fun z : Ω × Ω =>
      linearTaylorTerm σ g (delta μ (A.X i) (A.Y i)) ℓ q (B z) (A.Y i z.2)) (μ.prod μ) :=
    integrable_linearTaylor_Y_comp A hσ hgmeas hgnonneg hgle ℓ q hq Cbase i j i
  have hqk : q ≤ k := hq.trans A.hm
  have hVint := integrable_remBound_Y A (σ := σ) (η := η) ℓ q hqk j
  have hUint := integrable_remBound_Y A (σ := σ) (η := η) ℓ q hqk i
  have hmain := abs_integral_weightedMdDiff_diff_qpos_le (ν := μ.prod μ)
    (p := p) (σ := σ) (η := η) (γ := γ) hσ hη A.hgamma0 A.hgamma1
    Bset (delta μ (A.X i) (A.Y i)) ℓ q hqpos hbase hV hU hLinEq hLinVint hLinUint hVint hUint
  rw [integral_remBound_Y A (σ := σ) (η := η) ℓ q hqk j,
    integral_remBound_Y A (σ := σ) (η := η) ℓ q hqk i] at hmain
  dsimp [μ, B, g] at hmain ⊢
  ring_nf at hmain ⊢
  exact hmain

lemma sum_powersetCard_filter_mem_insert {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (G : Finset (Fin n) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ A ∈ (Finset.univ.erase i).powersetCard k,
        if j ∈ A then G A else 0) =
      ∑ C ∈ ((Finset.univ.erase i).erase j).powersetCard (k - 1),
        G (insert j C) := by
  classical
  let E : Finset (Fin n) := Finset.univ.erase i
  let F : Finset (Fin n) := E.erase j
  have hjE : j ∈ E := by
    simp [E, hij.symm]
  have hleft : (∑ A ∈ E.powersetCard k, if j ∈ A then G A else 0) =
      ∑ A ∈ (E.powersetCard k).filter (fun A => j ∈ A), G A := by
    rw [Finset.sum_filter]
  rw [hleft]
  symm
  apply Finset.sum_bij (fun C _ => insert j C)
  · intro C hC
    rw [Finset.mem_powersetCard] at hC
    rcases hC with ⟨hsub, hcard⟩
    have hjC : j ∉ C := by
      intro hmem
      have := hsub hmem
      simp [F] at this
    refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self j C⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hsC
      · exact hjE
      · exact (Finset.mem_erase.mp (hsub hsC)).2
    · rw [Finset.card_insert_of_notMem hjC, hcard]
      exact Nat.sub_add_cancel hk
  · intro C₁ hC1 C₂ hC2 heq
    have hj1 : j ∉ C₁ := by
      intro hmem
      have hsub := (Finset.mem_powersetCard.mp hC1).1 hmem
      simp [F] at hsub
    have hj2 : j ∉ C₂ := by
      intro hmem
      have hsub := (Finset.mem_powersetCard.mp hC2).1 hmem
      simp [F] at hsub
    rw [← Finset.erase_insert hj1, ← Finset.erase_insert hj2, heq]
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
    rcases hA with ⟨⟨hsub, hcard⟩, hjA⟩
    refine ⟨A.erase j, ?_, Finset.insert_erase hjA⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro s hs
      have hsA : s ∈ A := Finset.mem_of_mem_erase hs
      have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
      have hsE := hsub hsA
      rw [Finset.mem_erase]
      exact ⟨hsj, hsE⟩
    · rw [Finset.card_erase_of_mem hjA, hcard]
  · intro C _
    simp

lemma sum_powersetCard_filter_notMem {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (G : Finset (Fin n) → ℝ) (k : ℕ) :
    (∑ A ∈ (Finset.univ.erase i).powersetCard k,
        if j ∉ A then G A else 0) =
      ∑ C ∈ ((Finset.univ.erase i).erase j).powersetCard k, G C := by
  classical
  let E : Finset (Fin n) := Finset.univ.erase i
  let F : Finset (Fin n) := E.erase j
  have hleft : (∑ A ∈ E.powersetCard k, if j ∉ A then G A else 0) =
      ∑ A ∈ (E.powersetCard k).filter (fun A => j ∉ A), G A := by
    rw [Finset.sum_filter]
  rw [hleft]
  symm
  apply Finset.sum_bij (fun A _ => A)
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    rcases hA with ⟨hsubF, hcard⟩
    refine ⟨⟨?_, hcard⟩, ?_⟩
    · intro s hs
      have hsF := hsubF hs
      exact (Finset.mem_erase.mp hsF).2
    · intro hjA
      have hjF := hsubF hjA
      exact (Finset.mem_erase.mp hjF).1 rfl
  · intro A₁ _ A₂ _ heq
    exact heq
  · intro C hC
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
    rcases hC with ⟨⟨hsubE, hcard⟩, hjC⟩
    refine ⟨C, ?_, rfl⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hcard⟩
    · intro s hs
      have hsE := hsubE hs
      have hsj : s ≠ j := by
        intro h
        exact hjC (h ▸ hs)
      rw [Finset.mem_erase]
      exact ⟨hsj, hsE⟩
  · intro A _
    rfl

section InterpolationTaylorLayer

noncomputable section

def linMdDeriv {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (k : ℕ) (base V : Vec d) : ℝ :=
  ∑ r ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d r,
    monomial α V * mdDeriv σ g α base / (alphaFactorial α : ℝ)

def taylorRem {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (k : ℕ) (base V : Vec d) : ℝ :=
  gaussianConv σ g (base + V) - gaussianConv σ g base - linMdDeriv σ g k base V

def taylorRemBound {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (σ η γ : ℝ) (k : ℕ) (V : Vec d) : ℝ :=
  (σ⁻¹) ^ k / η ^ γ *
    ((norm2 V) ^ k * (pNorm p V) ^ γ / Real.sqrt (k.factorial : ℝ))

lemma measurable_gaussianConv {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1) :
    Measurable (gaussianConv σ g) := by
  have hfun : gaussianConv σ g = fun y => (σ⁻¹) ^ d * kernelConv σ 0 g y := by
    funext y
    exact gaussianConv_eq_sigma_pow_mul_kernelConv hσ hg y
  rw [hfun]
  exact measurable_const.mul ((continuous_kernelConv hσ hg hg_bound 0).measurable)

lemma measurable_linMdDeriv_comp {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (k : ℕ) {α : Type*} [MeasurableSpace α] {B V : α → Vec d}
    (hB : Measurable B) (hV : Measurable V) :
    Measurable (fun z => linMdDeriv σ g k (B z) (V z)) := by
  unfold linMdDeriv
  refine Finset.measurable_sum _ fun r _ => Finset.measurable_sum _ fun β _ => ?_
  have hm : Measurable (fun z => monomial β (V z)) := (measurable_monomial β).comp hV
  have hd : Measurable (fun z => mdDeriv σ g β (B z)) :=
    (measurable_mdDeriv hσ hg hg_bound β).comp hB
  exact (hm.mul hd).div_const _

lemma integrable_linMdDeriv_comp {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_le_one : ∀ u, g u ≤ 1) (k : ℕ)
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {B V : α → Vec d} (hB : Measurable B) (hV : Measurable V)
    {γ : ℝ} (hγ0 : 0 < γ)
    (hVpow : Integrable (fun z => norm2 (V z) ^ (k + γ)) ν) :
    Integrable (fun z => linMdDeriv σ g k (B z) (V z)) ν := by
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  unfold linMdDeriv
  refine integrable_finset_sum _ fun r hr => integrable_finset_sum _ fun β hβ => ?_
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
  have hdeg : degree β = r := by
    simpa [degree, Finset.mem_finAntidiagonal] using hβ
  have hmono : Integrable (fun z => monomial β (V z)) ν :=
    integrable_monomial_nat_degree hV hγ0 (by simpa using hVpow) (by simpa [hdeg] using hrk)
  have hmd_meas : Measurable (fun z => mdDeriv σ g β (B z)) :=
    (measurable_mdDeriv hσ hg hg_bound β).comp hB
  have hmd_bound : ∀ z, |mdDeriv σ g β (B z)| ≤
      (σ⁻¹) ^ (degree β) * Real.sqrt (alphaFactorial β : ℝ) := by
    intro z
    exact abs_mdDeriv_le hσ hg hg_nonneg hg_le_one β (B z)
  have hprod : Integrable (fun z => monomial β (V z) * mdDeriv σ g β (B z)) ν :=
    hmono.mul_bdd hmd_meas.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact hmd_bound z)
  exact hprod.div_const _

lemma integrable_monomial_mdDeriv_div_comp {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_le_one : ∀ u, g u ≤ 1)
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {B V : α → Vec d} (hB : Measurable B) (hV : Measurable V)
    {γ : ℝ} (hγ0 : 0 < γ) {kn : ℕ}
    (hVpow : Integrable (fun z => norm2 (V z) ^ (kn + γ)) ν)
    (β : Fin d → ℕ) (hdeg : degree β ≤ kn) :
    Integrable (fun z => monomial β (V z) * mdDeriv σ g β (B z) /
      (alphaFactorial β : ℝ)) ν := by
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  have hmono : Integrable (fun z => monomial β (V z)) ν :=
    integrable_monomial_nat_degree hV hγ0 hVpow hdeg
  have hmd_meas : Measurable (fun z => mdDeriv σ g β (B z)) :=
    (measurable_mdDeriv hσ hg hg_bound β).comp hB
  have hprod : Integrable (fun z => monomial β (V z) * mdDeriv σ g β (B z)) ν :=
    hmono.mul_bdd hmd_meas.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact abs_mdDeriv_le hσ hg hg_nonneg hg_le_one β (B z))
  exact hprod.div_const _

lemma measurable_taylorRem_comp {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1) (k : ℕ)
    {α : Type*} [MeasurableSpace α] {B V : α → Vec d}
    (hB : Measurable B) (hV : Measurable V) :
    Measurable (fun z => taylorRem σ g k (B z) (V z)) := by
  unfold taylorRem
  have hfg := measurable_gaussianConv hσ hg hg_bound
  have h1 : Measurable (fun z => gaussianConv σ g (B z + V z)) :=
    hfg.comp (hB.add hV)
  have h2 : Measurable (fun z => gaussianConv σ g (B z)) := hfg.comp hB
  have h3 := measurable_linMdDeriv_comp hσ hg hg_bound k hB hV
  exact (h1.sub h2).sub h3

lemma abs_taylorRem_borelSmoothing_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {η γ σ : ℝ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ : 0 < σ)
    (Bset : Set (Vec d)) (k : ℕ) (base V : Vec d) :
    |taylorRem σ (borelSmoothing p η Bset) k base V| ≤
      taylorRemBound (d := d) p σ η γ k V := by
  let g := borelSmoothing p η Bset
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_nonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hg_le_one : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  by_cases hk : k = 0
  · subst k
    have hlin : linMdDeriv σ g 0 base V = 0 := by
      simp [linMdDeriv]
    have hfun : taylorRem σ g 0 base V =
        gaussianConv σ g (base + V) - gaussianConv σ g base := by
      simp [taylorRem, hlin]
    rw [hfun]
    have hR0 : 0 ≤ (pNorm p V / η) ^ γ :=
      Real.rpow_nonneg (div_nonneg (pNorm_nonneg p V) hη.le) _
    have htrans : ∀ x : Vec d,
        |g (x + V) - g x| ≤ (pNorm p V / η) ^ γ := by
      intro x
      exact borelSmoothing_translation_bound p hη hγ0 hγ1 Bset x V
    have hconv_diff : gaussianConv σ g (base + V) - gaussianConv σ g base =
        ∫ z : Vec d, (g (base + V + σ • z) - g (base + σ • z)) ∂(stdGaussian d) := by
      unfold gaussianConv
      have harg : ∀ z : Vec d, base + V + σ • z = (base + V) + σ • z := by intro z; abel
      have harg0 : ∀ z : Vec d, base + σ • z = base + σ • z := by intro z; rfl
      have hint1 : Integrable (fun z : Vec d => g (base + V + σ • z)) (stdGaussian d) :=
        integrable_borelSmoothing_comp p hη.le Bset (base + V) σ
      have hint0 : Integrable (fun z : Vec d => g (base + σ • z)) (stdGaussian d) :=
        integrable_borelSmoothing_comp p hη.le Bset base σ
      rw [← integral_sub hint1 hint0]
    rw [hconv_diff]
    have hint : Integrable (fun z : Vec d =>
        g (base + V + σ • z) - g (base + σ • z)) (stdGaussian d) := by
      have hint1 : Integrable (fun z : Vec d => g (base + V + σ • z)) (stdGaussian d) :=
        integrable_borelSmoothing_comp p hη.le Bset (base + V) σ
      have hint0 : Integrable (fun z : Vec d => g (base + σ • z)) (stdGaussian d) :=
        integrable_borelSmoothing_comp p hη.le Bset base σ
      exact hint1.sub hint0
    have hnorm := norm_integral_le_integral_norm (μ := stdGaussian d)
      (fun z : Vec d => g (base + V + σ • z) - g (base + σ • z))
    calc
      |∫ z : Vec d, (g (base + V + σ • z) - g (base + σ • z)) ∂(stdGaussian d)|
          ≤ ∫ z : Vec d, ‖g (base + V + σ • z) - g (base + σ • z)‖ ∂(stdGaussian d) := by
            simpa [Real.norm_eq_abs] using hnorm
      _ = ∫ z : Vec d, |g (base + V + σ • z) - g (base + σ • z)| ∂(stdGaussian d) := by
            apply integral_congr_ae
            exact ae_of_all _ fun z => Real.norm_eq_abs _
      _ ≤ ∫ _z : Vec d, (pNorm p V / η) ^ γ ∂(stdGaussian d) := by
            apply integral_mono hint.norm (integrable_const _)
            intro z
            have harg : base + V + σ • z = (base + σ • z) + V := by abel
            simp only [Real.norm_eq_abs]
            rw [harg]
            exact htrans (base + σ • z)
      _ = (pNorm p V / η) ^ γ := by simp
      _ = taylorRemBound (d := d) p σ η γ 0 V := by
            unfold taylorRemBound
            have hdiv : (pNorm p V / η) ^ γ = (pNorm p V) ^ γ / η ^ γ :=
              Real.div_rpow (pNorm_nonneg p V) hη.le γ
            rw [hdiv]
            simp [Real.sqrt_one, div_eq_mul_inv, mul_comm]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨θ, hθ, heq, hbound⟩ :=
      abs_taylor_remainder_borelSmoothing_le (p := p) (B := Bset)
        hη hγ0 hγ1 hσ k hkpos base V
    have hrem_eq : taylorRem σ g k base V =
        (polyDeriv σ g k (base + θ • V) V - polyDeriv σ g k base V) /
          (k.factorial : ℝ) := by
      unfold taylorRem linMdDeriv
      linarith
    rw [hrem_eq]
    refine hbound.trans_eq ?_
    unfold taylorRemBound
    have hdiv : (pNorm p V / η) ^ γ = (pNorm p V) ^ γ / η ^ γ :=
      Real.div_rpow (pNorm_nonneg p V) hη.le γ
    rw [hdiv]
    ring

lemma integrable_taylorRem_comp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {η γ σ : ℝ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hσ : 0 < σ)
    (Bset : Set (Vec d)) (k : ℕ)
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {B V : α → Vec d} (hB : Measurable B) (hV : Measurable V)
    (hVpow : Integrable (fun z => norm2 (V z) ^ (k + γ)) ν) :
    Integrable (fun z => taylorRem σ (borelSmoothing p η Bset) k (B z) (V z)) ν := by
  let g := borelSmoothing p η Bset
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η Bset u],
      borelSmoothing_le_one p η hη.le Bset u⟩
  have hmeas : AEStronglyMeasurable (fun z => taylorRem σ g k (B z) (V z)) ν :=
    (measurable_taylorRem_comp hσ hg_meas hg_bound k hB hV).aestronglyMeasurable
  let C : ℝ := (σ⁻¹) ^ k / η ^ γ / Real.sqrt (k.factorial : ℝ)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hdom : Integrable (fun z => C * (norm2 (V z) ^ k * pNorm p (V z) ^ γ)) ν :=
    (integrable_norm2_pow_mul_pNorm_rpow hV hγ0 hγ1 (Nat.le_refl k) hVpow).const_mul C
  refine hdom.mono' hmeas (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  have hb := abs_taylorRem_borelSmoothing_le (p := p) hη hγ0 hγ1 hσ Bset k (B z) (V z)
  refine hb.trans_eq ?_
  unfold taylorRemBound
  dsimp [C]
  ring

lemma integral_linMdDeriv_X_leaveOut_eq_sum {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (i : Fin n) (Aset : Finset (Fin n)) (hi : i ∉ Aset) :
    ∫ z : Ω × Ω,
        linMdDeriv σ (borelSmoothing p η Bset) k (leaveOutSum A.X A.Y Aset i z)
          (A.X i z.1) ∂(A.μ.prod A.μ) =
      ∑ r ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d r,
        (HigherOrderYurinskii.moment A.μ (A.X i) α / (alphaFactorial α : ℝ)) *
          ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y Aset i z)
              ∂(A.μ.prod A.μ) := by
  classical
  let μ := A.μ
  let g := borelSmoothing p η Bset
  let W : Ω × Ω → Vec d := leaveOutSum A.X A.Y Aset i
  let V : Ω × Ω → Vec d := fun z => A.X i z.1
  haveI : IsProbabilityMeasure μ := A.prob
  have hW : Measurable W := measurable_leaveOutSum A.measX A.measY Aset i
  have hV : Measurable V := (A.measX i).comp measurable_fst
  have hgmeas : Measurable g := measurable_borelSmoothing p η Bset
  have hgnonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hgle : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hVpow : Integrable (fun z : Ω × Ω => norm2 (V z) ^ (k + γ)) (μ.prod μ) :=
    (A.finiteMoments i).1.comp_fst μ
  have hterm_int : ∀ r ∈ Finset.Icc 1 k, ∀ α ∈ Finset.finAntidiagonal d r,
      Integrable (fun z : Ω × Ω =>
        monomial α (V z) * mdDeriv σ g α (W z) / (alphaFactorial α : ℝ)) (μ.prod μ) := by
    intro r hr α hα
    have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    have hdeg : degree α = r := by
      simpa [degree, Finset.mem_finAntidiagonal] using hα
    exact integrable_monomial_mdDeriv_div_comp hσ hgmeas hgnonneg hgle hW hV A.hgamma0
      hVpow α (by simpa [hdeg] using hrk)
  have hlin_int : Integrable (fun z : Ω × Ω => linMdDeriv σ g k (W z) (V z)) (μ.prod μ) :=
    integrable_linMdDeriv_comp hσ hgmeas hgnonneg hgle k hW hV A.hgamma0 hVpow
  change ∫ z : Ω × Ω, linMdDeriv σ g k (W z) (V z) ∂(μ.prod μ) = _
  unfold linMdDeriv
  rw [integral_finset_sum _ fun r hr =>
    integrable_finset_sum _ fun α hα => hterm_int r hr α hα]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_finset_sum _ fun α hα => hterm_int r hr α hα]
  apply Finset.sum_congr rfl
  intro α hα
  have hterm_eq : (fun z : Ω × Ω =>
      monomial α (V z) * mdDeriv σ g α (W z) / (alphaFactorial α : ℝ)) =
      fun z => (monomial α (A.X i z.1) * mdDeriv σ g α (W z)) /
        (alphaFactorial α : ℝ) := rfl
  rw [hterm_eq, integral_div]
  have hfac := integral_leaveOut_mul_X_le A.measX A.measY A.indepX A.indepY hσ hgmeas
    (by
      intro u
      rw [abs_le]
      exact ⟨by linarith [hgnonneg u], hgle u⟩)
    i Aset hi α
  dsimp [g, W] at hfac
  rw [hfac]
  ring

lemma integral_linMdDeriv_Y_leaveOut_eq_sum {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (i : Fin n) (Aset : Finset (Fin n)) (hi : i ∉ Aset) :
    ∫ z : Ω × Ω,
        linMdDeriv σ (borelSmoothing p η Bset) k (leaveOutSum A.X A.Y Aset i z)
          (A.Y i z.2) ∂(A.μ.prod A.μ) =
      ∑ r ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d r,
        (HigherOrderYurinskii.moment A.μ (A.Y i) α / (alphaFactorial α : ℝ)) *
          ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y Aset i z)
              ∂(A.μ.prod A.μ) := by
  classical
  let μ := A.μ
  let g := borelSmoothing p η Bset
  let W : Ω × Ω → Vec d := leaveOutSum A.X A.Y Aset i
  let V : Ω × Ω → Vec d := fun z => A.Y i z.2
  haveI : IsProbabilityMeasure μ := A.prob
  have hW : Measurable W := measurable_leaveOutSum A.measX A.measY Aset i
  have hV : Measurable V := (A.measY i).comp measurable_snd
  have hgmeas : Measurable g := measurable_borelSmoothing p η Bset
  have hgnonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hgle : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hVpow : Integrable (fun z : Ω × Ω => norm2 (V z) ^ (k + γ)) (μ.prod μ) :=
    (A.finiteMoments i).2.comp_snd μ
  have hterm_int : ∀ r ∈ Finset.Icc 1 k, ∀ α ∈ Finset.finAntidiagonal d r,
      Integrable (fun z : Ω × Ω =>
        monomial α (V z) * mdDeriv σ g α (W z) / (alphaFactorial α : ℝ)) (μ.prod μ) := by
    intro r hr α hα
    have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    have hdeg : degree α = r := by
      simpa [degree, Finset.mem_finAntidiagonal] using hα
    exact integrable_monomial_mdDeriv_div_comp hσ hgmeas hgnonneg hgle hW hV A.hgamma0
      hVpow α (by simpa [hdeg] using hrk)
  change ∫ z : Ω × Ω, linMdDeriv σ g k (W z) (V z) ∂(μ.prod μ) = _
  unfold linMdDeriv
  rw [integral_finset_sum _ fun r hr =>
    integrable_finset_sum _ fun α hα => hterm_int r hr α hα]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_finset_sum _ fun α hα => hterm_int r hr α hα]
  apply Finset.sum_congr rfl
  intro α hα
  have hterm_eq : (fun z : Ω × Ω =>
      monomial α (V z) * mdDeriv σ g α (W z) / (alphaFactorial α : ℝ)) =
      fun z => (monomial α (A.Y i z.2) * mdDeriv σ g α (W z)) /
        (alphaFactorial α : ℝ) := rfl
  rw [hterm_eq, integral_div]
  have hfac := integral_leaveOut_mul_Y_le A.measX A.measY A.indepX A.indepY hσ hgmeas
    (by
      intro u
      rw [abs_le]
      exact ⟨by linarith [hgnonneg u], hgle u⟩)
    i Aset hi α
  dsimp [g, W] at hfac
  rw [hfac]
  ring

lemma integral_linMdDeriv_X_sub_Y_leaveOut_eq {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (i : Fin n) (Aset : Finset (Fin n)) (hi : i ∉ Aset) :
    (∫ z : Ω × Ω,
        linMdDeriv σ (borelSmoothing p η Bset) k (leaveOutSum A.X A.Y Aset i z)
          (A.X i z.1) ∂(A.μ.prod A.μ)) -
      (∫ z : Ω × Ω,
        linMdDeriv σ (borelSmoothing p η Bset) k (leaveOutSum A.X A.Y Aset i z)
          (A.Y i z.2) ∂(A.μ.prod A.μ)) =
      ∑ r ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d r,
        (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
          ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y Aset i z)
              ∂(A.μ.prod A.μ) := by
  rw [integral_linMdDeriv_X_leaveOut_eq_sum A hσ hη Bset i Aset hi,
    integral_linMdDeriv_Y_leaveOut_eq_sum A hσ hη Bset i Aset hi]
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro α hα
  unfold delta
  ring

lemma abs_integral_taylorRem_X_leaveOut_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (i : Fin n) (Aset : Finset (Fin n)) (hi : i ∉ Aset) :
    |∫ z : Ω × Ω,
        taylorRem σ (borelSmoothing p η Bset) k
          (leaveOutSum A.X A.Y Aset i z) (A.X i z.1) ∂(A.μ.prod A.μ)| ≤
      (σ⁻¹) ^ k / η ^ γ * betaX A.μ p (A.X i) k γ := by
  classical
  let μ := A.μ
  let g := borelSmoothing p η Bset
  let W : Ω × Ω → Vec d := leaveOutSum A.X A.Y Aset i
  let V : Ω × Ω → Vec d := fun z => A.X i z.1
  haveI : IsProbabilityMeasure μ := A.prob
  have hW : Measurable W := measurable_leaveOutSum A.measX A.measY Aset i
  have hV : Measurable V := (A.measX i).comp measurable_fst
  have hVpow : Integrable (fun z : Ω × Ω => norm2 (V z) ^ (k + γ)) (μ.prod μ) :=
    (A.finiteMoments i).1.comp_fst μ
  have hrem_int : Integrable (fun z : Ω × Ω => taylorRem σ g k (W z) (V z)) (μ.prod μ) :=
    integrable_taylorRem_comp hη A.hgamma0 A.hgamma1 hσ Bset k hW hV hVpow
  let C : ℝ := (σ⁻¹) ^ k / η ^ γ / Real.sqrt (k.factorial : ℝ)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let F : Ω → ℝ := fun ω => norm2 (A.X i ω) ^ k * pNorm p (A.X i ω) ^ γ
  have hFint : Integrable F μ :=
    integrable_norm2_pow_mul_pNorm_rpow (A.measX i) A.hgamma0 A.hgamma1
      (Nat.le_refl k) (A.finiteMoments i).1
  have hdom : Integrable (fun z : Ω × Ω => C * F z.1) (μ.prod μ) :=
    hFint.comp_fst μ |>.const_mul C
  have hpoint : ∀ z : Ω × Ω,
      |taylorRem σ g k (W z) (V z)| ≤ C * F z.1 := by
    intro z
    have hb := abs_taylorRem_borelSmoothing_le (p := p) hη A.hgamma0 A.hgamma1 hσ Bset k (W z) (V z)
    refine hb.trans_eq ?_
    unfold taylorRemBound
    dsimp [C, F, V]
    ring
  have hnorm := norm_integral_le_integral_norm (μ := μ.prod μ)
    (fun z : Ω × Ω => taylorRem σ g k (W z) (V z))
  calc
    |∫ z : Ω × Ω, taylorRem σ g k (W z) (V z) ∂(μ.prod μ)|
        ≤ ∫ z : Ω × Ω, ‖taylorRem σ g k (W z) (V z)‖ ∂(μ.prod μ) := by
          simpa [Real.norm_eq_abs] using hnorm
    _ = ∫ z : Ω × Ω, |taylorRem σ g k (W z) (V z)| ∂(μ.prod μ) := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => Real.norm_eq_abs _
    _ ≤ ∫ z : Ω × Ω, C * F z.1 ∂(μ.prod μ) := by
          apply integral_mono hrem_int.abs hdom
          exact hpoint
    _ = C * ∫ z : Ω × Ω, F z.1 ∂(μ.prod μ) := by rw [integral_const_mul]
    _ = C * ∫ ω, F ω ∂μ := by
          rw [integral_prod_fst_eq hFint.aestronglyMeasurable]
    _ = (σ⁻¹) ^ k / η ^ γ * betaX μ p (A.X i) k γ := by
          unfold betaX
          dsimp [C, F]
          ring

lemma abs_integral_taylorRem_Y_leaveOut_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (i : Fin n) (Aset : Finset (Fin n)) (hi : i ∉ Aset) :
    |∫ z : Ω × Ω,
        taylorRem σ (borelSmoothing p η Bset) k
          (leaveOutSum A.X A.Y Aset i z) (A.Y i z.2) ∂(A.μ.prod A.μ)| ≤
      (σ⁻¹) ^ k / η ^ γ * betaY A.μ p (A.Y i) k γ := by
  classical
  let μ := A.μ
  let g := borelSmoothing p η Bset
  let W : Ω × Ω → Vec d := leaveOutSum A.X A.Y Aset i
  let V : Ω × Ω → Vec d := fun z => A.Y i z.2
  haveI : IsProbabilityMeasure μ := A.prob
  have hW : Measurable W := measurable_leaveOutSum A.measX A.measY Aset i
  have hV : Measurable V := (A.measY i).comp measurable_snd
  have hVpow : Integrable (fun z : Ω × Ω => norm2 (V z) ^ (k + γ)) (μ.prod μ) :=
    (A.finiteMoments i).2.comp_snd μ
  have hrem_int : Integrable (fun z : Ω × Ω => taylorRem σ g k (W z) (V z)) (μ.prod μ) :=
    integrable_taylorRem_comp hη A.hgamma0 A.hgamma1 hσ Bset k hW hV hVpow
  let C : ℝ := (σ⁻¹) ^ k / η ^ γ / Real.sqrt (k.factorial : ℝ)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let F : Ω → ℝ := fun ω => norm2 (A.Y i ω) ^ k * pNorm p (A.Y i ω) ^ γ
  have hFint : Integrable F μ :=
    integrable_norm2_pow_mul_pNorm_rpow (A.measY i) A.hgamma0 A.hgamma1
      (Nat.le_refl k) (A.finiteMoments i).2
  have hdom : Integrable (fun z : Ω × Ω => C * F z.2) (μ.prod μ) :=
    hFint.comp_snd μ |>.const_mul C
  have hpoint : ∀ z : Ω × Ω,
      |taylorRem σ g k (W z) (V z)| ≤ C * F z.2 := by
    intro z
    have hb := abs_taylorRem_borelSmoothing_le (p := p) hη A.hgamma0 A.hgamma1 hσ Bset k (W z) (V z)
    refine hb.trans_eq ?_
    unfold taylorRemBound
    dsimp [C, F, V]
    ring
  have hnorm := norm_integral_le_integral_norm (μ := μ.prod μ)
    (fun z : Ω × Ω => taylorRem σ g k (W z) (V z))
  calc
    |∫ z : Ω × Ω, taylorRem σ g k (W z) (V z) ∂(μ.prod μ)|
        ≤ ∫ z : Ω × Ω, ‖taylorRem σ g k (W z) (V z)‖ ∂(μ.prod μ) := by
          simpa [Real.norm_eq_abs] using hnorm
    _ = ∫ z : Ω × Ω, |taylorRem σ g k (W z) (V z)| ∂(μ.prod μ) := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => Real.norm_eq_abs _
    _ ≤ ∫ z : Ω × Ω, C * F z.2 ∂(μ.prod μ) := by
          apply integral_mono hrem_int.abs hdom
          exact hpoint
    _ = C * ∫ z : Ω × Ω, F z.2 ∂(μ.prod μ) := by rw [integral_const_mul]
    _ = C * ∫ ω, F ω ∂μ := by
          rw [integral_prod_snd_eq hFint.aestronglyMeasurable]
    _ = (σ⁻¹) ^ k / η ^ γ * betaY μ p (A.Y i) k γ := by
          unfold betaY
          dsimp [C, F]
          ring

end

end InterpolationTaylorLayer

section InterpolationCombinatorics

noncomputable section

lemma deltaBar_pair_decomposition {n : ℕ} (hn : 0 < n) (δ E : Fin n → ℝ) :
    (∑ i : Fin n, δ i * E i) =
      ((∑ i : Fin n, δ i) / (n : ℝ)) * (∑ j : Fin n, E j) +
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i * (E i - E j) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hdouble : (∑ i : Fin n, ∑ j : Fin n, δ i * (E i - E j)) =
      (n : ℝ) * (∑ i : Fin n, δ i * E i) -
        (∑ i : Fin n, δ i) * (∑ j : Fin n, E j) := by
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, δ i * (E i - E j)) =
          δ i * ((n : ℝ) * E i - ∑ j : Fin n, E j) := by
      intro i
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner]
    calc
      (∑ i : Fin n, δ i * ((n : ℝ) * E i - ∑ j : Fin n, E j)) =
          ∑ i : Fin n, ((n : ℝ) * (δ i * E i) -
            δ i * ∑ j : Fin n, E j) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = (n : ℝ) * (∑ i : Fin n, δ i * E i) -
            (∑ i : Fin n, δ i) * (∑ j : Fin n, E j) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_mul]
  rw [hdouble]
  field_simp [hnR]
  ring

lemma betaX_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Ω → Vec d) (a : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ betaX μ p X a b := by
  unfold betaX
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (integral_nonneg fun ω => mul_nonneg (pow_nonneg (norm2_nonneg _) _)
      (Real.rpow_nonneg (pNorm_nonneg p _) _))

lemma betaY_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (Y : Ω → Vec d) (a : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ betaY μ p Y a b := by
  unfold betaY
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (integral_nonneg fun ω => mul_nonneg (pow_nonneg (norm2_nonneg _) _)
      (Real.rpow_nonneg (pNorm_nonneg p _) _))

lemma beta_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X Y : Ω → Vec d) (a : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ HigherOrderYurinskii.beta μ p X Y a b := by
  rw [beta_eq_betaX_add_betaY]
  exact add_nonneg (betaX_nonneg p X a hb) (betaY_nonneg p Y a hb)

lemma betaBar_nonneg {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X Y : Fin n → Ω → Vec d) (a : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ betaBar μ p X Y a b := by
  unfold betaBar
  exact div_nonneg (Finset.sum_nonneg fun i _ => beta_nonneg μ p (X i) (Y i) a hb)
    (Nat.cast_nonneg n)

lemma card_powersetCard_erase_erase {n r : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((((Finset.univ : Finset (Fin n)).erase i).erase j).powersetCard r).card =
      (n - 2).choose r := by
  rw [Finset.card_powersetCard]
  have hjE : j ∈ (Finset.univ : Finset (Fin n)).erase i := by
    simp [hij.symm]
  have hcard : ((((Finset.univ : Finset (Fin n)).erase i).erase j).card) = n - 2 := by
    rw [Finset.card_erase_of_mem hjE, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  rw [hcard]

lemma choose_ratio_mem_Icc {n r : ℕ} (hn : 2 ≤ n) (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    (((n - 2).choose (r - 2) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ) =
      ((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  have h1 : 1 ≤ r - 1 := by omega
  have h2 : r - 1 ≤ n - 1 := by omega
  have hchoose := choose_mul_pred_eq (n := n - 1) (r := r - 1) h1 h2
  rw [Nat.sub_sub, Nat.sub_sub] at hchoose
  have hdenpos : (0 : ℝ) < (((n - 1).choose (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos h2
  have hnpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - 1)
  apply (mul_left_cancel₀ hdenpos.ne')
  field_simp [hdenpos.ne', hnpos.ne']
  norm_num at hchoose
  simpa [mul_comm] using hchoose.symm

lemma choose_ratio_notMem_Icc {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    (((n - 2).choose (r - 1) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ) =
      ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  have hchoose := choose_pred_mul_sub_eq (n := n - 1) (r := r) hr1 (by omega : r ≤ n - 1)
  have hsub : (n - 1) - (r - 1) = n - r := by omega
  rw [hsub] at hchoose
  have hnm2 : n - 1 - 1 = n - 2 := by omega
  rw [hnm2] at hchoose
  have hdenpos : (0 : ℝ) < (((n - 1).choose (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ n - 1)
  have hnpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - 1)
  apply (mul_left_cancel₀ hdenpos.ne')
  field_simp [hdenpos.ne', hnpos.ne']
  simpa [mul_comm] using hchoose.symm

lemma sum_Icc_mem_choose_ratio {n : ℕ} (hn : 2 ≤ n) :
    (∑ r ∈ Finset.Icc 2 n,
      (((n - 2).choose (r - 2) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ)) =
      (n : ℝ) / 2 := by
  have hterm : ∀ r ∈ Finset.Icc 2 n,
      (((n - 2).choose (r - 2) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ) =
        (((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr2, hrn⟩
    exact choose_ratio_mem_Icc hn hr2 hrn
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum : (∑ r ∈ Finset.Icc 2 n, ((r - 1 : ℕ) : ℝ)) =
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2 := by
    have himg : Finset.Icc 2 n = (Finset.range (n - 1)).image (fun k => k + 2) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr
        exact ⟨r - 2, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [himg, Finset.sum_image]
    · have hcast : ∀ k ∈ Finset.range (n - 1), ((k + 2 - 1 : ℕ) : ℝ) =
          (k : ℝ) + 1 := by
        intro k _
        have hk : k + 2 - 1 = k + 1 := by omega
        rw [hk, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_congr rfl hcast, Finset.sum_add_distrib]
      have hcard : (∑ _k ∈ Finset.range (n - 1), (1 : ℝ)) = ((n - 1 : ℕ) : ℝ) := by
        simp
      have hnat := Finset.sum_range_id_mul_two (n - 1)
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub] at hnat
      have htwice : (∑ k ∈ Finset.range (n - 1), (k : ℝ)) * 2 =
          ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
        have hreal : ((∑ k ∈ Finset.range (n - 1), k : ℕ) : ℝ) * 2 =
            ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa using hreal
      rw [hcard]
      apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      rw [add_mul, htwice]
      have hncast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have : n = (n - 1) + 1 := by omega
        exact_mod_cast this
      have hnsub : ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 := by
        have : n - 2 = (n - 1) - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_one]
      rw [hnsub]
      rw [hncast]
      ring
    · intro a _ b _ h
      exact Nat.add_right_cancel h
  rw [hsum]
  have hnpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - 1)
  field_simp [hnpos.ne']

lemma sum_Icc_notMem_choose_ratio {n : ℕ} (hn : 2 ≤ n) :
    (∑ r ∈ Finset.Icc 1 (n - 1),
      (((n - 2).choose (r - 1) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ)) =
      (n : ℝ) / 2 := by
  have hterm : ∀ r ∈ Finset.Icc 1 (n - 1),
      (((n - 2).choose (r - 1) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ) =
        (((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
    exact choose_ratio_notMem_Icc hr1 hrn
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum : (∑ r ∈ Finset.Icc 1 (n - 1), ((n - r : ℕ) : ℝ)) =
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / 2 := by
    have himg : Finset.Icc 1 (n - 1) = (Finset.range (n - 1)).image (fun k => k + 1) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr
        exact ⟨r - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [himg, Finset.sum_image]
    · have hcast : ∀ k ∈ Finset.range (n - 1), ((n - (k + 1) : ℕ) : ℝ) =
          ((n - 1 : ℕ) : ℝ) - (k : ℝ) := by
        intro k _
        have hk : k ≤ n - 2 := by rw [Finset.mem_range] at *; omega
        have hn1 : n - (k + 1) = (n - 1) - k := by omega
        rw [hn1, Nat.cast_sub (by omega : k ≤ n - 1)]
      rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib]
      have hcard : (∑ _k ∈ Finset.range (n - 1), ((n - 1 : ℕ) : ℝ)) =
          ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnat := Finset.sum_range_id_mul_two (n - 1)
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub] at hnat
      have htwice : (∑ k ∈ Finset.range (n - 1), (k : ℝ)) * 2 =
          ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
        have hreal : ((∑ k ∈ Finset.range (n - 1), k : ℕ) : ℝ) * 2 =
            ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa using hreal
      rw [hcard]
      apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      rw [sub_mul, htwice]
      have hncast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have : n = (n - 1) + 1 := by omega
        exact_mod_cast this
      have hnsub : ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 := by
        have : n - 2 = (n - 1) - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_one]
      rw [hnsub]
      rw [hncast]
      ring
    · intro a _ b _ h
      exact Nat.add_right_cancel h
  rw [hsum]
  have hnpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - 1)
  field_simp [hnpos.ne']

end

end InterpolationCombinatorics

end

end CouplingTechnical

section InterpolationEstimate

noncomputable section

lemma baseSum_comm {n d : ℕ} {Ω : Type*} (X Y : Fin n → Ω → Vec d)
    (C : Finset (Fin n)) (i j : Fin n) (z : Ω × Ω) :
    baseSum X Y C i j z = baseSum X Y C j i z := by
  unfold baseSum
  have hset : ((Finset.univ.erase i).erase j \ C) =
      ((Finset.univ.erase j).erase i \ C) := by
    rw [Finset.erase_right_comm]
  rw [hset]

lemma map_swap_mem_erase_powersetCard {n k : ℕ} {i j : Fin n} (hij : i ≠ j)
    {A : Finset (Fin n)}
    (hA : A ∈ (Finset.univ.erase i).powersetCard k) :
    A.map (Equiv.swap i j).toEmbedding ∈
      (Finset.univ.erase j).powersetCard k := by
  rw [Finset.mem_powersetCard] at hA ⊢
  rcases hA with ⟨hsub, hcard⟩
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [Finset.mem_map] at hs
    rcases hs with ⟨a, ha, rfl⟩
    rw [Finset.mem_erase]
    constructor
    · intro hsj
      have hai : a = i := by
        have h := congrArg (Equiv.swap i j) hsj
        simpa [Equiv.swap_apply_self, Equiv.swap_apply_right] using h
      exact (Finset.mem_erase.mp (hsub ha)).1 hai
    · exact Finset.mem_univ _
  · rw [Finset.card_map, hcard]

lemma sum_erase_powersetCard_swap {n k : ℕ} {i j : Fin n} (hij : i ≠ j)
    (F : Finset (Fin n) → ℝ) :
    (∑ B ∈ (Finset.univ.erase j).powersetCard k, F B) =
      ∑ A ∈ (Finset.univ.erase i).powersetCard k,
        F (A.map (Equiv.swap i j).toEmbedding) := by
  classical
  let I := (Finset.univ.erase i).powersetCard k
  let J := (Finset.univ.erase j).powersetCard k
  let e : Fin n ↪ Fin n := (Equiv.swap i j).toEmbedding
  change (∑ B ∈ J, F B) = ∑ A ∈ I, F (A.map e)
  have hset : J = I.image (fun A => A.map e) := by
    ext B
    constructor
    · intro hB
      refine Finset.mem_image.mpr ⟨B.map e, ?_, ?_⟩
      · have hB' : B.map e ∈ (Finset.univ.erase i).powersetCard k := by
          have h := map_swap_mem_erase_powersetCard (i := j) (j := i) hij.symm hB
          simpa [e, Equiv.swap_comm] using h
        exact hB'
      · rw [Finset.map_map]
        have hcomp : e.trans e = Function.Embedding.refl (Fin n) := by
          ext x
          simp [e, Equiv.swap_apply_self]
        rw [hcomp]
        simp
    · intro hBI
      rw [Finset.mem_image] at hBI
      rcases hBI with ⟨A, hA, hAB⟩
      rw [← hAB]
      exact map_swap_mem_erase_powersetCard hij hA
  rw [hset, Finset.sum_image]
  intro A₁ _ A₂ _ h
  exact Finset.map_injective e h

lemma map_swap_eq_self_of_notMem_notMem {n : ℕ} {i j : Fin n}
    {C : Finset (Fin n)} (hi : i ∉ C) (hj : j ∉ C) :
    C.map (Equiv.swap i j).toEmbedding = C := by
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hai : a ≠ i := fun h => hi (h ▸ ha)
    have haj : a ≠ j := fun h => hj (h ▸ ha)
    have heq : (Equiv.swap i j).toEmbedding a = a := by
      change (Equiv.swap i j) a = a
      exact Equiv.swap_apply_of_ne_of_ne hai haj
    simpa [heq] using ha
  · intro hx
    have hxi : x ≠ i := fun h => hi (h ▸ hx)
    have hxj : x ≠ j := fun h => hj (h ▸ hx)
    refine ⟨x, hx, ?_⟩
    change (Equiv.swap i j) x = x
    exact Equiv.swap_apply_of_ne_of_ne hxi hxj

lemma leaveOut_map_swap_decomp_pointwise {n d : ℕ} {Ω : Type*}
    (X Y : Fin n → Ω → Vec d) {i j : Fin n} (hij : i ≠ j)
    {k : ℕ} (φ : Vec d → ℝ) (z : Ω × Ω)
    {A : Finset (Fin n)}
    (hA : A ∈ (Finset.univ.erase i).powersetCard k) :
    φ (leaveOutSum X Y A i z) -
        φ (leaveOutSum X Y (A.map (Equiv.swap i j).toEmbedding) j z) =
      if j ∈ A then
        φ (baseSum X Y (A.erase j) i j z + X j z.1) -
          φ (baseSum X Y (A.erase j) i j z + X i z.1)
      else
        φ (baseSum X Y A i j z + Y j z.2) -
          φ (baseSum X Y A i j z + Y i z.2) := by
  classical
  have hsub : A ⊆ Finset.univ.erase i := (Finset.mem_powersetCard.mp hA).1
  have hiA : i ∉ A := by
    intro h
    exact (Finset.mem_erase.mp (hsub h)).1 rfl
  let e := (Equiv.swap i j).toEmbedding
  by_cases hmem : j ∈ A
  · rw [if_pos hmem]
    let C := A.erase j
    have hCj : j ∉ C := Finset.notMem_erase j A
    have hCi : i ∉ C := by
      intro h
      exact hiA (Finset.mem_of_mem_erase h)
    have hInsert : insert j C = A := Finset.insert_erase hmem
    have hmapC : C.map e = C := by
      simpa [e] using map_swap_eq_self_of_notMem_notMem (i := i) (j := j) hCi hCj
    have hmapA : A.map e = insert i C := by
      rw [← hInsert]
      simp [e, hmapC, Equiv.swap_apply_right]
    have hleftEq : leaveOutSum X Y A i z = baseSum X Y C i j z + X j z.1 := by
      have h := leaveOutSum_insert_eq_baseSum_add_X (X := X) (Y := Y) (C := C)
        (i := i) (j := j) hCi hCj hij z
      simpa [hInsert] using h
    have hrightEq : leaveOutSum X Y (A.map e) j z = baseSum X Y C i j z + X i z.1 := by
      have htmp := leaveOutSum_insert_eq_baseSum_add_X (X := X) (Y := Y) (C := C)
        (i := j) (j := i) hCj hCi hij.symm z
      rw [hmapA, htmp]
      rw [baseSum_comm X Y C j i z]
    rw [hleftEq, hrightEq]
  · rw [if_neg hmem]
    have hmapA : A.map e = A := by
      simpa [e] using map_swap_eq_self_of_notMem_notMem (i := i) (j := j) hiA hmem
    have hleftEq : leaveOutSum X Y A i z = baseSum X Y A i j z + Y j z.2 :=
      leaveOutSum_eq_baseSum_add_Y (X := X) (Y := Y) (C := A) (i := i) (j := j) hmem hij z
    have hrightEq : leaveOutSum X Y (A.map e) j z = baseSum X Y A i j z + Y i z.2 := by
      rw [hmapA]
      have htmp := leaveOutSum_eq_baseSum_add_Y (X := X) (Y := Y) (C := A)
        (i := j) (j := i) hiA hij.symm z
      rw [htmp, baseSum_comm X Y A j i z]
    rw [hleftEq, hrightEq]

lemma sum_leaveOut_swap_decomp {n d : ℕ} {Ω : Type*}
    (X Y : Fin n → Ω → Vec d) {i j : Fin n} (hij : i ≠ j)
    {k : ℕ} (hk : 1 ≤ k) (φ : Vec d → ℝ) (z : Ω × Ω) :
    (∑ A ∈ (Finset.univ.erase i).powersetCard k,
        φ (leaveOutSum X Y A i z)) -
      (∑ A ∈ (Finset.univ.erase i).powersetCard k,
        φ (leaveOutSum X Y (A.map (Equiv.swap i j).toEmbedding) j z)) =
      (∑ C ∈ ((Finset.univ.erase i).erase j).powersetCard (k - 1),
          (φ (baseSum X Y C i j z + X j z.1) -
            φ (baseSum X Y C i j z + X i z.1))) +
        ∑ C ∈ ((Finset.univ.erase i).erase j).powersetCard k,
          (φ (baseSum X Y C i j z + Y j z.2) -
            φ (baseSum X Y C i j z + Y i z.2)) := by
  classical
  let I := (Finset.univ.erase i).powersetCard k
  let F := ((Finset.univ.erase i).erase j)
  have hdiff : (∑ A ∈ I, φ (leaveOutSum X Y A i z)) -
      (∑ A ∈ I, φ (leaveOutSum X Y (A.map (Equiv.swap i j).toEmbedding) j z)) =
      ∑ A ∈ I,
        (φ (leaveOutSum X Y A i z) -
          φ (leaveOutSum X Y (A.map (Equiv.swap i j).toEmbedding) j z)) := by
    rw [Finset.sum_sub_distrib]
  have hA : ∀ A ∈ I,
      (φ (leaveOutSum X Y A i z) -
          φ (leaveOutSum X Y (A.map (Equiv.swap i j).toEmbedding) j z)) =
        if j ∈ A then
          (φ (baseSum X Y (A.erase j) i j z + X j z.1) -
            φ (baseSum X Y (A.erase j) i j z + X i z.1))
        else
          (φ (baseSum X Y A i j z + Y j z.2) -
            φ (baseSum X Y A i j z + Y i z.2)) := by
    intro A hA
    exact leaveOut_map_swap_decomp_pointwise X Y hij φ z hA
  rw [hdiff, Finset.sum_congr rfl hA]
  have hsplit : (∑ A ∈ I,
        (if j ∈ A then
          (φ (baseSum X Y (A.erase j) i j z + X j z.1) -
            φ (baseSum X Y (A.erase j) i j z + X i z.1))
        else
          (φ (baseSum X Y A i j z + Y j z.2) -
            φ (baseSum X Y A i j z + Y i z.2)))) =
      (∑ A ∈ I, (if j ∈ A then
          (φ (baseSum X Y (A.erase j) i j z + X j z.1) -
            φ (baseSum X Y (A.erase j) i j z + X i z.1)) else 0)) +
      (∑ A ∈ I, (if j ∈ A then 0 else
          (φ (baseSum X Y A i j z + Y j z.2) -
            φ (baseSum X Y A i j z + Y i z.2)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hmem : j ∈ A <;> simp [hmem]
  rw [hsplit]
  congr 1
  · let G : Finset (Fin n) → ℝ := fun A =>
      φ (baseSum X Y (A.erase j) i j z + X j z.1) -
        φ (baseSum X Y (A.erase j) i j z + X i z.1)
    have hmem := sum_powersetCard_filter_mem_insert (n := n) (i := i) (j := j) hij G hk
    change (∑ A ∈ (Finset.univ.erase i).powersetCard k, if j ∈ A then G A else 0) = _
      at hmem
    rw [hmem]
    apply Finset.sum_congr rfl
    intro C hC
    have hjC : j ∉ C := by
      have hsub := (Finset.mem_powersetCard.mp hC).1
      intro hmemC
      exact (Finset.mem_erase.mp (hsub hmemC)).1 rfl
    simp [G, Finset.erase_insert hjC]
  · let G : Finset (Fin n) → ℝ := fun A =>
      φ (baseSum X Y A i j z + Y j z.2) -
        φ (baseSum X Y A i j z + Y i z.2)
    have hnot := sum_powersetCard_filter_notMem (n := n) (i := i) (j := j) hij G k
    have hcongr : (∑ A ∈ (Finset.univ.erase i).powersetCard k,
        (if j ∈ A then (0 : ℝ) else G A)) =
        ∑ A ∈ (Finset.univ.erase i).powersetCard k, if j ∉ A then G A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hmem : j ∈ A <;> simp [hmem]
    rw [hcongr, hnot]

lemma sum_leaveOut_swap_decomp_zero {n d : ℕ} {Ω : Type*}
    (X Y : Fin n → Ω → Vec d) {i j : Fin n} (hij : i ≠ j)
    (φ : Vec d → ℝ) (z : Ω × Ω) :
    (∑ A ∈ (Finset.univ.erase i).powersetCard 0,
        φ (leaveOutSum X Y A i z)) -
      (∑ A ∈ (Finset.univ.erase i).powersetCard 0,
        φ (leaveOutSum X Y (A.map (Equiv.swap i j).toEmbedding) j z)) =
      φ (baseSum X Y ∅ i j z + Y j z.2) -
        φ (baseSum X Y ∅ i j z + Y i z.2) := by
  simp only [Finset.powersetCard_zero, Finset.mem_singleton, Finset.sum_singleton]
  have hmap : (∅ : Finset (Fin n)).map (Equiv.swap i j).toEmbedding = ∅ := by simp
  rw [hmap]
  have hL := leaveOutSum_eq_baseSum_add_Y (X := X) (Y := Y) (C := ∅)
    (i := i) (j := j) (by simp) hij z
  have hRtmp := leaveOutSum_eq_baseSum_add_Y (X := X) (Y := Y) (C := ∅)
    (i := j) (j := i) (by simp) hij.symm z
  rw [hL, hRtmp, baseSum_comm X Y ∅ j i z]

lemma choose_ratio_notMem_Icc_top {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (((n - 2).choose (r - 1) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ) =
      ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  by_cases hle : r ≤ n - 1
  · exact choose_ratio_notMem_Icc hr1 hle
  · have hrn' : r = n := by omega
    subst r
    have hzero : (n - 2).choose (n - 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

lemma integrable_mdDeriv_comp_prob {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_le_one : ∀ u, g u ≤ 1) (β : Fin d → ℕ)
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {B : α → Vec d} (hB : Measurable B) :
    Integrable (fun z => mdDeriv σ g β (B z)) ν := by
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  refine Integrable.of_bound ((measurable_mdDeriv hσ hg hg_bound β).comp hB).aestronglyMeasurable
    ((σ⁻¹) ^ (degree β) * Real.sqrt (alphaFactorial β : ℝ)) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact abs_mdDeriv_le hσ hg hg_nonneg hg_le_one β (B z)

def weightedDerivSum {d : ℕ} (σ : ℝ) (g : Vec d → ℝ) (δ : (Fin d → ℕ) → ℝ)
    (ℓ : ℕ) (x : Vec d) : ℝ :=
  ∑ α ∈ Finset.finAntidiagonal d ℓ,
    (δ α / (alphaFactorial α : ℝ)) * mdDeriv σ g α x

lemma measurable_weightedDerivSum_comp {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {g : Vec d → ℝ} (hg : Measurable g) (hg_bound : ∀ u, |g u| ≤ 1)
    (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ)
    {α : Type*} [MeasurableSpace α] {B : α → Vec d} (hB : Measurable B) :
    Measurable (fun z => weightedDerivSum σ g δ ℓ (B z)) := by
  unfold weightedDerivSum
  exact Finset.measurable_sum _ fun β _ =>
    measurable_const.mul ((measurable_mdDeriv hσ hg hg_bound β).comp hB)

lemma integrable_weightedDerivSum_comp_prob {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ)
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {B : α → Vec d} (hB : Measurable B) :
    Integrable (fun z => weightedDerivSum σ (borelSmoothing p η Bset) δ ℓ (B z)) ν := by
  let g := borelSmoothing p η Bset
  have hg_nonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hg_le_one : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  unfold weightedDerivSum
  exact integrable_finset_sum _ fun β _ =>
    (integrable_mdDeriv_comp_prob hσ hg_meas hg_nonneg hg_le_one β hB).const_mul _

lemma integral_weightedDerivSum_sub_eq_weightedMdDiff {d : ℕ}
    {σ : ℝ} {g : Vec d → ℝ} (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ)
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {base V U : α → Vec d} :
    (∫ z, (weightedDerivSum σ g δ ℓ (base z + V z) -
        weightedDerivSum σ g δ ℓ (base z + U z)) ∂ν) =
      ∫ z, (weightedMdDiff σ g δ ℓ (base z) (V z) -
        weightedMdDiff σ g δ ℓ (base z) (U z)) ∂ν := by
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    unfold weightedMdDiff weightedDerivSum
    dsimp only
    conv_rhs => rw [← Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro β _
    ring

lemma weightedMdDiff_sub_eq_weightedDerivSum {d : ℕ} {σ : ℝ} {g : Vec d → ℝ}
    (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) (base V U : Vec d) :
    weightedMdDiff σ g δ ℓ base V - weightedMdDiff σ g δ ℓ base U =
      weightedDerivSum σ g δ ℓ (base + V) - weightedDerivSum σ g δ ℓ (base + U) := by
  unfold weightedMdDiff weightedDerivSum
  conv_lhs => rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro β _
  ring

lemma integral_leaveOut_swap_decomp_weighted {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ r : ℕ) (i j : Fin n) (hij : i ≠ j)
    (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    let μ := A.μ
    let ν := μ.prod μ
    let g := borelSmoothing p η Bset
    let δ := delta μ (A.X i) (A.Y i)
    let e : Fin n ↪ Fin n := (Equiv.swap i j).toEmbedding
    let PX := (((Finset.univ.erase i).erase j).powersetCard (r - 2))
    let PY := (((Finset.univ.erase i).erase j).powersetCard (r - 1))
    (∫ z : Ω × Ω,
        ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
          (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) ∂ν) =
      (∑ C ∈ PX, ∫ z : Ω × Ω,
          (weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.X j z.1) -
            weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.X i z.1)) ∂ν) +
      (∑ C ∈ PY, ∫ z : Ω × Ω,
          (weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.Y j z.2) -
            weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.Y i z.2)) ∂ν) := by
  classical
  dsimp only
  let μ := A.μ
  let ν := μ.prod μ
  haveI : IsProbabilityMeasure μ := A.prob
  haveI : IsProbabilityMeasure ν := inferInstance
  let g := borelSmoothing p η Bset
  have hg_nonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hg_le_one : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [hg_nonneg u], hg_le_one u⟩
  let δ := delta μ (A.X i) (A.Y i)
  let e : Fin n ↪ Fin n := (Equiv.swap i j).toEmbedding
  let PX := (((Finset.univ.erase i).erase j).powersetCard (r - 2))
  let PY := (((Finset.univ.erase i).erase j).powersetCard (r - 1))
  let edgeX : Finset (Fin n) → Ω × Ω → ℝ := fun C z =>
    weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.X j z.1) -
      weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.X i z.1)
  let edgeY : Finset (Fin n) → Ω × Ω → ℝ := fun C z =>
    weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.Y j z.2) -
      weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.Y i z.2)
  have hbaseMeas : ∀ C : Finset (Fin n), Measurable (baseSum A.X A.Y C i j) :=
    fun C => measurable_baseSum A.measX A.measY C i j
  have hedgeXt : ∀ C ∈ PX, Integrable (edgeX C) ν := by
    intro C _
    have hJmeas : Measurable (fun z : Ω × Ω => baseSum A.X A.Y C i j z + A.X j z.1) :=
      (hbaseMeas C).add ((A.measX j).comp measurable_fst)
    have hImeas : Measurable (fun z : Ω × Ω => baseSum A.X A.Y C i j z + A.X i z.1) :=
      (hbaseMeas C).add ((A.measX i).comp measurable_fst)
    exact (integrable_weightedDerivSum_comp_prob hσ hη Bset δ ℓ hJmeas).sub
      (integrable_weightedDerivSum_comp_prob hσ hη Bset δ ℓ hImeas)
  have hEdgeYint : ∀ C ∈ PY, Integrable (edgeY C) ν := by
    intro C _
    have hJmeas : Measurable (fun z : Ω × Ω => baseSum A.X A.Y C i j z + A.Y j z.2) :=
      (hbaseMeas C).add ((A.measY j).comp measurable_snd)
    have hImeas : Measurable (fun z : Ω × Ω => baseSum A.X A.Y C i j z + A.Y i z.2) :=
      (hbaseMeas C).add ((A.measY i).comp measurable_snd)
    exact (integrable_weightedDerivSum_comp_prob hσ hη Bset δ ℓ hJmeas).sub
      (integrable_weightedDerivSum_comp_prob hσ hη Bset δ ℓ hImeas)
  have hpoint : ∀ z : Ω × Ω,
      ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
        (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) =
      ((∑ C ∈ PX, edgeX C z) + (∑ C ∈ PY, edgeY C z)) := by
    intro z
    have hk : 1 ≤ r - 1 := by omega
    have h := sum_leaveOut_swap_decomp A.X A.Y hij hk
      (weightedDerivSum σ g δ ℓ) z
    have hsub : r - 1 - 1 = r - 2 := by omega
    simpa [PX, PY, edgeX, edgeY, e, hsub] using h
  trans (∫ z : Ω × Ω, ((∑ C ∈ PX, edgeX C z) + (∑ C ∈ PY, edgeY C z)) ∂ν)
  · apply integral_congr_ae
    exact ae_of_all _ hpoint
  · rw [integral_add]
    · rw [integral_finset_sum PX hedgeXt, integral_finset_sum PY hEdgeYint]
    · exact integrable_finset_sum PX hedgeXt
    · exact integrable_finset_sum PY hEdgeYint

lemma abs_integral_weightedMdDiff_X_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ q : ℕ) (hq : q ≤ m)
    (Cbase : Finset (Fin n)) (i j : Fin n) (hij : i ≠ j)
    (hi : i ∉ Cbase) (hj : j ∉ Cbase) :
    |∫ z : Ω × Ω,
        (weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.X j z.1) -
          weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.X i z.1)) ∂(A.μ.prod A.μ)| ≤
      deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ *
        ((2 / σ) ^ (ℓ + q) / η ^ γ) *
          (betaX A.μ p (A.X j) q γ + betaX A.μ p (A.X i) q γ) := by
  by_cases hq0 : q = 0
  · subst q
    simpa using abs_integral_weightedMdDiff_X_qzero_le A hσ hη (η := η) (γ := γ) Bset ℓ
      Cbase i j hi hj
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    exact abs_integral_weightedMdDiff_X_qpos_le A hσ hη (η := η) (γ := γ) Bset ℓ q hq hqpos
      Cbase i j hij hi hj

lemma abs_integral_weightedMdDiff_Y_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ q : ℕ) (hq : q ≤ m)
    (Cbase : Finset (Fin n)) (i j : Fin n) :
    |∫ z : Ω × Ω,
        (weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.Y j z.2) -
          weightedMdDiff σ (borelSmoothing p η Bset) (delta A.μ (A.X i) (A.Y i)) ℓ
            (baseSum A.X A.Y Cbase i j z) (A.Y i z.2)) ∂(A.μ.prod A.μ)| ≤
      deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ *
        ((2 / σ) ^ (ℓ + q) / η ^ γ) *
          (betaY A.μ p (A.Y j) q γ + betaY A.μ p (A.Y i) q γ) := by
  by_cases hq0 : q = 0
  · subst q
    simpa using abs_integral_weightedMdDiff_Y_qzero_le A hσ hη (η := η) (γ := γ) Bset ℓ
      Cbase i j
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    exact abs_integral_weightedMdDiff_Y_qpos_le A hσ hη (η := η) (γ := γ) Bset ℓ q hq hqpos
      Cbase i j

lemma sum_Icc_mem_linear_ratio {n : ℕ} (hn : 2 ≤ n) :
    (∑ r ∈ Finset.Icc 1 n, ((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) =
      (n : ℝ) / 2 := by
  have hsum := sum_Icc_mem_choose_ratio hn
  have hcongr : (∑ r ∈ Finset.Icc 2 n,
      (((n - 2).choose (r - 2) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ)) =
      ∑ r ∈ Finset.Icc 2 n, ((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr2, hrn⟩
    exact choose_ratio_mem_Icc hn hr2 hrn
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have h1 : (((1 - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) = 0 := by simp
  rw [h1, zero_add, ← hcongr]
  exact hsum

lemma sum_Icc_notMem_linear_ratio {n : ℕ} (hn : 2 ≤ n) :
    (∑ r ∈ Finset.Icc 1 n, ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) =
      (n : ℝ) / 2 := by
  have hsum := sum_Icc_notMem_choose_ratio hn
  have hcongr : (∑ r ∈ Finset.Icc 1 (n - 1),
      (((n - 2).choose (r - 1) : ℕ) : ℝ) / (((n - 1).choose (r - 1) : ℕ) : ℝ)) =
      ∑ r ∈ Finset.Icc 1 (n - 1), ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
    exact choose_ratio_notMem_Icc hr1 hrn
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnnot : n ∉ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnnot]
  have hn0 : ((n - n : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) = 0 := by simp
  rw [hn0, zero_add, ← hcongr]
  exact hsum

def interpolationXBound {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    (σ η : ℝ) (Bset : Set (Vec d)) (ℓ q : ℕ) (i j : Fin n) : ℝ :=
  deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ *
    ((2 / σ) ^ (ℓ + q) / η ^ γ) *
      (betaX A.μ p (A.X j) q γ + betaX A.μ p (A.X i) q γ)

def interpolationYBound {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    (σ η : ℝ) (Bset : Set (Vec d)) (ℓ q : ℕ) (i j : Fin n) : ℝ :=
  deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ *
    ((2 / σ) ^ (ℓ + q) / η ^ γ) *
      (betaY A.μ p (A.Y j) q γ + betaY A.μ p (A.Y i) q γ)

lemma abs_integral_leaveOut_swap_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ q : ℕ) (hq : q ≤ m)
    (i j : Fin n) (hij : i ≠ j) (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    let μ := A.μ
    let ν := μ.prod μ
    let g := borelSmoothing p η Bset
    let δ := delta μ (A.X i) (A.Y i)
    let e : Fin n ↪ Fin n := (Equiv.swap i j).toEmbedding
    |(1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
        (∫ z : Ω × Ω,
          ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
            (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) ∂ν)| ≤
      ((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) *
          interpolationXBound A σ η Bset ℓ q i j +
        ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) *
          interpolationYBound A σ η Bset ℓ q i j := by
  classical
  dsimp only
  let μ := A.μ
  let ν := μ.prod μ
  haveI : IsProbabilityMeasure μ := A.prob
  haveI : IsProbabilityMeasure ν := inferInstance
  let g := borelSmoothing p η Bset
  let δ := delta μ (A.X i) (A.Y i)
  let e : Fin n ↪ Fin n := (Equiv.swap i j).toEmbedding
  have hn2 : 2 ≤ n := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have hCpos : (0 : ℝ) < (((n - 1).choose (r - 1) : ℕ) : ℝ) := by
    have hnat : 0 < (n - 1).choose (r - 1) := Nat.choose_pos (by omega)
    exact_mod_cast hnat
  by_cases hr_eq : r = 1
  · subst r
    have hint : (∫ z : Ω × Ω,
        ((∑ S ∈ (Finset.univ.erase i).powersetCard 0,
            weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
          (∑ S ∈ (Finset.univ.erase i).powersetCard 0,
            weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) ∂ν) =
        ∫ z : Ω × Ω,
          (weightedMdDiff σ g δ ℓ (baseSum A.X A.Y ∅ i j z) (A.Y j z.2) -
            weightedMdDiff σ g δ ℓ (baseSum A.X A.Y ∅ i j z) (A.Y i z.2)) ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only
        have hz := sum_leaveOut_swap_decomp_zero A.X A.Y hij
          (weightedDerivSum σ g δ ℓ) z
        rw [show ((∑ S ∈ (Finset.univ.erase i).powersetCard 0,
            weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
          (∑ S ∈ (Finset.univ.erase i).powersetCard 0,
            weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) =
          (weightedDerivSum σ g δ ℓ (baseSum A.X A.Y ∅ i j z + A.Y j z.2) -
            weightedDerivSum σ g δ ℓ (baseSum A.X A.Y ∅ i j z + A.Y i z.2)) by
              simpa [e] using hz]
        rw [← weightedMdDiff_sub_eq_weightedDerivSum]
    rw [hint]
    have hY := abs_integral_weightedMdDiff_Y_le A hσ hη Bset ℓ q hq ∅ i j
    have hcoef : ((1 - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) = 0 := by simp
    have hcoef2 : ((n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 :=
      div_self (by exact_mod_cast (show (n - 1) ≠ 0 by omega))
    simpa [δ, interpolationXBound, interpolationYBound, hcoef, hcoef2] using hY
  · have hr2 : 2 ≤ r := by omega
    let PX := (((Finset.univ.erase i).erase j).powersetCard (r - 2))
    let PY := (((Finset.univ.erase i).erase j).powersetCard (r - 1))
    let edgeX : Finset (Fin n) → Ω × Ω → ℝ := fun C z =>
      weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.X j z.1) -
        weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.X i z.1)
    let edgeY : Finset (Fin n) → Ω × Ω → ℝ := fun C z =>
      weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.Y j z.2) -
        weightedDerivSum σ g δ ℓ (baseSum A.X A.Y C i j z + A.Y i z.2)
    have hdecomp := integral_leaveOut_swap_decomp_weighted A hσ hη Bset ℓ r i j hij hr2 hrn
    dsimp only at hdecomp
    let Bx := interpolationXBound A σ η Bset ℓ q i j
    let By := interpolationYBound A σ η Bset ℓ q i j
    have hFx : ∀ C ∈ PX, |∫ z : Ω × Ω, edgeX C z ∂ν| ≤ Bx := by
      intro C hC
      rw [show (∫ z : Ω × Ω, edgeX C z ∂ν) =
          ∫ z : Ω × Ω,
            (weightedMdDiff σ g δ ℓ (baseSum A.X A.Y C i j z) (A.X j z.1) -
              weightedMdDiff σ g δ ℓ (baseSum A.X A.Y C i j z) (A.X i z.1)) ∂ν by
        exact integral_weightedDerivSum_sub_eq_weightedMdDiff (σ := σ) (g := g) (δ := δ) (ℓ := ℓ)]
      have hsub := (Finset.mem_powersetCard.mp hC).1
      have hiC : i ∉ C := by
        intro h
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl
      have hjC : j ∉ C := by
        intro h
        exact (Finset.mem_erase.mp (hsub h)).1 rfl
      exact abs_integral_weightedMdDiff_X_le A hσ hη Bset ℓ q hq C i j hij hiC hjC
    have hFy : ∀ C ∈ PY, |∫ z : Ω × Ω, edgeY C z ∂ν| ≤ By := by
      intro C hC
      rw [show (∫ z : Ω × Ω, edgeY C z ∂ν) =
          ∫ z : Ω × Ω,
            (weightedMdDiff σ g δ ℓ (baseSum A.X A.Y C i j z) (A.Y j z.2) -
              weightedMdDiff σ g δ ℓ (baseSum A.X A.Y C i j z) (A.Y i z.2)) ∂ν by
        exact integral_weightedDerivSum_sub_eq_weightedMdDiff (σ := σ) (g := g) (δ := δ) (ℓ := ℓ)]
      exact abs_integral_weightedMdDiff_Y_le A hσ hη Bset ℓ q hq C i j
    have hSx : |∑ C ∈ PX, ∫ z : Ω × Ω, edgeX C z ∂ν| ≤ (PX.card : ℝ) * Bx := by
      calc
        |∑ C ∈ PX, ∫ z : Ω × Ω, edgeX C z ∂ν|
            ≤ ∑ C ∈ PX, |∫ z : Ω × Ω, edgeX C z ∂ν| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ C ∈ PX, Bx := Finset.sum_le_sum hFx
        _ = (PX.card : ℝ) * Bx := by rw [Finset.sum_const, nsmul_eq_mul]
    have hSy : |∑ C ∈ PY, ∫ z : Ω × Ω, edgeY C z ∂ν| ≤ (PY.card : ℝ) * By := by
      calc
        |∑ C ∈ PY, ∫ z : Ω × Ω, edgeY C z ∂ν|
            ≤ ∑ C ∈ PY, |∫ z : Ω × Ω, edgeY C z ∂ν| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ C ∈ PY, By := Finset.sum_le_sum hFy
        _ = (PY.card : ℝ) * By := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcardPX : (PX.card : ℝ) = (((n - 2).choose (r - 2) : ℕ) : ℝ) := by
      rw [show PX.card = (n - 2).choose (r - 2) from card_powersetCard_erase_erase hij]
    have hcardPY : (PY.card : ℝ) = (((n - 2).choose (r - 1) : ℕ) : ℝ) := by
      rw [show PY.card = (n - 2).choose (r - 1) from card_powersetCard_erase_erase hij]
    have hraw : |(∑ C ∈ PX, ∫ z : Ω × Ω, edgeX C z ∂ν) +
        (∑ C ∈ PY, ∫ z : Ω × Ω, edgeY C z ∂ν)| ≤
        (PX.card : ℝ) * Bx + (PY.card : ℝ) * By := by
      calc
        |(∑ C ∈ PX, ∫ z : Ω × Ω, edgeX C z ∂ν) +
            (∑ C ∈ PY, ∫ z : Ω × Ω, edgeY C z ∂ν)|
            ≤ |∑ C ∈ PX, ∫ z : Ω × Ω, edgeX C z ∂ν| +
              |∑ C ∈ PY, ∫ z : Ω × Ω, edgeY C z ∂ν| := abs_add_le _ _
        _ ≤ (PX.card : ℝ) * Bx + (PY.card : ℝ) * By := add_le_add hSx hSy
    have hint := congrArg (fun x => (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) * x) hdecomp
    dsimp only at hint
    rw [hint]
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hCpos.le)]
    calc
      (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
          |(∑ C ∈ PX, ∫ z : Ω × Ω, edgeX C z ∂ν) +
            (∑ C ∈ PY, ∫ z : Ω × Ω, edgeY C z ∂ν)|
          ≤ (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
              ((PX.card : ℝ) * Bx + (PY.card : ℝ) * By) :=
            mul_le_mul_of_nonneg_left hraw (one_div_nonneg.mpr hCpos.le)
      _ = ((n - 2).choose (r - 2) : ℝ) /
              (((n - 1).choose (r - 1) : ℕ) : ℝ) * Bx +
            ((n - 2).choose (r - 1) : ℝ) /
              (((n - 1).choose (r - 1) : ℕ) : ℝ) * By := by
            rw [hcardPX, hcardPY]
            field_simp [hCpos.ne']
      _ = ((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * Bx +
            ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * By := by
            rw [choose_ratio_mem_Icc hn2 hr2 hrn,
              choose_ratio_notMem_Icc_top hn2 (by omega) hrn]

lemma abs_sum_leaveOut_swap_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ q : ℕ) (hq : q ≤ m)
    (i j : Fin n) (hij : i ≠ j) :
    let μ := A.μ
    let ν := μ.prod μ
    let g := borelSmoothing p η Bset
    let δ := delta μ (A.X i) (A.Y i)
    let e : Fin n ↪ Fin n := (Equiv.swap i j).toEmbedding
    |∑ r ∈ Finset.Icc 1 n,
        (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
          (∫ z : Ω × Ω,
            ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
              (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) ∂ν)| ≤
      (n : ℝ) / 2 *
        (interpolationXBound A σ η Bset ℓ q i j +
          interpolationYBound A σ η Bset ℓ q i j) := by
  classical
  dsimp only
  let μ := A.μ
  let ν := μ.prod μ
  let g := borelSmoothing p η Bset
  let δ := delta μ (A.X i) (A.Y i)
  let e : Fin n ↪ Fin n := (Equiv.swap i j).toEmbedding
  have hn2 : 2 ≤ n := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  let Bx := interpolationXBound A σ η Bset ℓ q i j
  let By := interpolationYBound A σ η Bset ℓ q i j
  have hterm : ∀ r ∈ Finset.Icc 1 n,
      |(1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
          (∫ z : Ω × Ω,
            ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
              (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) ∂ν)| ≤
        ((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * Bx +
          ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * By := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
    have h := abs_integral_leaveOut_swap_le A hσ hη Bset ℓ q hq i j hij r hr1 hrn
    simpa [Bx, By, μ, ν, g, δ, e] using h
  calc
    |∑ r ∈ Finset.Icc 1 n,
        (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
          (∫ z : Ω × Ω,
            ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
              (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) ∂ν)|
        ≤ ∑ r ∈ Finset.Icc 1 n,
            |(1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
              (∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ g δ ℓ (leaveOutSum A.X A.Y (S.map e) j z))) ∂ν)|
          := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 n,
          (((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * Bx +
            ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * By) := Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.Icc 1 n, ((r - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * Bx +
          (∑ r ∈ Finset.Icc 1 n, ((n - r : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * By := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ = (n : ℝ) / 2 * Bx + (n : ℝ) / 2 * By := by
          rw [sum_Icc_mem_linear_ratio hn2, sum_Icc_notMem_linear_ratio hn2]
    _ = (n : ℝ) / 2 * (Bx + By) := by ring

end

end InterpolationEstimate

section InterpolationProof

noncomputable section

lemma integrable_gaussianConv_borelSmoothing_comp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (Bset : Set (Vec d))
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    (B : α → Vec d) (hB : Measurable B) :
    Integrable (fun z => gaussianConv σ (borelSmoothing p η Bset) (B z)) ν := by
  have hg_meas : Measurable (borelSmoothing p η Bset) := measurable_borelSmoothing p η Bset
  have hg_bound : ∀ u, |borelSmoothing p η Bset u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η Bset u],
      borelSmoothing_le_one p η hη Bset u⟩
  refine Integrable.of_bound
    ((measurable_gaussianConv hσ hg_meas hg_bound).comp hB).aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianConv_nonneg p hη Bset (B z))]
  exact gaussianConv_le_one p hη Bset (B z)

lemma abs_sum_deltaBar_mdDeriv_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (x : Vec d) :
    |∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
        (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
          mdDeriv σ (borelSmoothing p η Bset) α x| ≤
      Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) / (n : ℝ) := by
  classical
  let g := borelSmoothing p η Bset
  let δ : (Fin d → ℕ) → ℝ := deltaBar A.μ A.X A.Y
  let s : Finset (Fin d → ℕ) :=
    (Finset.Icc 1 k).biUnion (fun ℓ => Finset.finAntidiagonal d ℓ)
  have hdisj : (↑(Finset.Icc (1 : ℕ) k) : Set ℕ).PairwiseDisjoint
      (fun ℓ => Finset.finAntidiagonal d ℓ) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro α hα₁ hα₂
    have h1 : degree α = ℓ₁ := fi_degree_eq hα₁
    have h2 : degree α = ℓ₂ := fi_degree_eq hα₂
    exact hne (h1.symm.trans h2)
  have hne0 : ∀ α ∈ s, α ≠ 0 := by
    intro α hα hα0
    rcases Finset.mem_biUnion.mp hα with ⟨ℓ, hℓ, hαℓ⟩
    have hdeg : degree α = ℓ := fi_degree_eq hαℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    rw [hα0] at hdeg
    simp [degree] at hdeg
    omega
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_nonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hg_le_one : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hcombined :
      (∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          (δ α / (alphaFactorial α : ℝ)) * mdDeriv σ g α x) =
        ∑ α ∈ s, (δ α / (alphaFactorial α : ℝ)) * mdDeriv σ g α x := by
    rw [Finset.sum_biUnion hdisj]
  rw [hcombined]
  have hbound := abs_sum_mdDeriv_le hσ hg_meas hg_nonneg hg_le_one s hne0
    (fun α => δ α / (alphaFactorial α : ℝ)) x
  refine hbound.trans_eq ?_
  have hsum_eq :
      (∑ α ∈ s, (δ α / (alphaFactorial α : ℝ)) ^ 2 *
          (σ⁻¹) ^ (2 * degree α) * (alphaFactorial α : ℝ)) =
        ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          (δ α) ^ 2 * (1 / σ) ^ (2 * ℓ) / (alphaFactorial α : ℝ) := by
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    apply Finset.sum_congr rfl
    intro α hα
    have hdeg : degree α = ℓ := fi_degree_eq hα
    have hfac : (alphaFactorial α : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (alphaFactorial_pos α))
    rw [hdeg]
    field_simp [hfac]
  rw [hsum_eq]
  unfold Delta
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt A.hn)
  field_simp [hnR]
  ring

lemma abs_integral_deltaBar_mdDeriv_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (i : Fin n) (C : Finset (Fin n)) (hi : i ∉ C) :
    |∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
        (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
          ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y C i z)
              ∂(A.μ.prod A.μ)| ≤
      Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) / (n : ℝ) := by
  classical
  let μ := A.μ
  let ν := μ.prod μ
  let g := borelSmoothing p η Bset
  let W : Ω × Ω → Vec d := leaveOutSum A.X A.Y C i
  haveI : IsProbabilityMeasure μ := A.prob
  haveI : IsProbabilityMeasure ν := inferInstance
  have hW : Measurable W := measurable_leaveOutSum A.measX A.measY C i
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_nonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hg_le_one : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hterm_int : ∀ ℓ ∈ Finset.Icc 1 k, ∀ α ∈ Finset.finAntidiagonal d ℓ,
      Integrable (fun z : Ω × Ω => mdDeriv σ g α (W z)) ν := by
    intro ℓ _ α _
    exact integrable_mdDeriv_comp_prob hσ hg_meas hg_nonneg hg_le_one α hW
  have hinteq :
      (∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
            ∫ z : Ω × Ω, mdDeriv σ g α (W z) ∂ν) =
        ∫ z : Ω × Ω,
          (∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
              mdDeriv σ g α (W z)) ∂ν := by
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro ℓ hℓ
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro α hα
        rw [integral_const_mul]
      · exact fun α hα => (hterm_int ℓ hℓ α hα).const_mul _
    · exact fun ℓ hℓ => integrable_finset_sum _ fun α hα =>
        (hterm_int ℓ hℓ α hα).const_mul _
  rw [hinteq]
  have hnorm := norm_integral_le_integral_norm
    (μ := ν)
    (f := fun z : Ω × Ω =>
      ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
        (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) * mdDeriv σ g α (W z))
  have hsum_int : Integrable (fun z : Ω × Ω =>
      ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
        (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) * mdDeriv σ g α (W z)) ν := by
    exact integrable_finset_sum _ fun ℓ hℓ => integrable_finset_sum _ fun α hα =>
      (hterm_int ℓ hℓ α hα).const_mul _
  calc
    |∫ z : Ω × Ω,
        ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) * mdDeriv σ g α (W z) ∂ν|
        ≤ ∫ z : Ω × Ω, ‖∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) * mdDeriv σ g α (W z)‖ ∂ν := by
          simpa [Real.norm_eq_abs] using hnorm
    _ = ∫ z : Ω × Ω, |∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) * mdDeriv σ g α (W z)| ∂ν := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => Real.norm_eq_abs _
    _ ≤ ∫ _z : Ω × Ω,
          Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) / (n : ℝ) ∂ν := by
          apply integral_mono hsum_int.abs (integrable_const _)
          intro z
          exact abs_sum_deltaBar_mdDeriv_le A hσ hη Bset (W z)
    _ = Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) / (n : ℝ) := by simp

lemma delta_eq_of_degree_le_m {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) {α : Fin d → ℕ}
    (hdeg1 : 1 ≤ degree α) (hdegm : degree α ≤ m) (i j : Fin n) :
    delta A.μ (A.X i) (A.Y i) α = delta A.μ (A.X j) (A.Y j) α := by
  rcases A.matchX with ⟨mX, hmX⟩
  rcases A.matchY with ⟨mY, hmY⟩
  unfold delta
  rw [hmX i α hdeg1 hdegm, hmY i α hdeg1 hdegm,
    hmX j α hdeg1 hdegm, hmY j α hdeg1 hdegm]

lemma pair_sum_eq_zero_of_const {n : ℕ} (δ E : Fin n → ℝ) (c : ℝ)
    (hδ : ∀ i, δ i = c) :
    (∑ i : Fin n, ∑ j : Fin n, δ i * (E i - E j)) = 0 := by
  simp_rw [hδ]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, c * (E i - E j)) = c * ((n : ℝ) * E i - ∑ j : Fin n, E j) := by
    intro i
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have htotal : (∑ i : Fin n, ((n : ℝ) * E i - ∑ j : Fin n, E j)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htotal, mul_zero]

lemma pair_finAntidiagonal_eq_zero_of_degree_le_m {n d k m : ℕ} {γ : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (E : Fin n → (Fin d → ℕ) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ Finset.finAntidiagonal d ℓ,
        delta A.μ (A.X i) (A.Y i) α * (E i α - E j α)) = 0 := by
  classical
  calc
    (∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ Finset.finAntidiagonal d ℓ,
        delta A.μ (A.X i) (A.Y i) α * (E i α - E j α))
        = ∑ j : Fin n, ∑ i : Fin n, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            delta A.μ (A.X i) (A.Y i) α * (E i α - E j α) := by
              rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ α ∈ Finset.finAntidiagonal d ℓ, ∑ i : Fin n,
            delta A.μ (A.X i) (A.Y i) α * (E i α - E j α) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_comm]
    _ = ∑ α ∈ Finset.finAntidiagonal d ℓ, ∑ j : Fin n, ∑ i : Fin n,
            delta A.μ (A.X i) (A.Y i) α * (E i α - E j α) := by
              rw [Finset.sum_comm]
    _ = ∑ α ∈ Finset.finAntidiagonal d ℓ, ∑ i : Fin n, ∑ j : Fin n,
            delta A.μ (A.X i) (A.Y i) α * (E i α - E j α) := by
              apply Finset.sum_congr rfl
              intro α _
              rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro α hα
  have hdeg : degree α = ℓ := fi_degree_eq hα
  have hdeg1 : 1 ≤ degree α := by omega
  have hdegm : degree α ≤ m := by omega
  have hconst : ∀ i : Fin n,
      delta A.μ (A.X i) (A.Y i) α = delta A.μ (A.X ⟨0, A.hn⟩) (A.Y ⟨0, A.hn⟩) α := by
    intro i
    exact delta_eq_of_degree_le_m A hdeg1 hdegm i ⟨0, A.hn⟩
  exact pair_sum_eq_zero_of_const (fun i => delta A.μ (A.X i) (A.Y i) α)
    (fun i => E i α) _ hconst

lemma integral_combSum_insert_sub_eq_taylor {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) :
    let μ := A.μ
    let ν := μ.prod μ
    let g := borelSmoothing p η Bset
    (∫ z, gaussianConv σ g (combSum A.X A.Y (insert i S) z) ∂ν) -
        (∫ z, gaussianConv σ g (combSum A.X A.Y S z) ∂ν) =
      ((∫ z, linMdDeriv σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
          (∫ z, linMdDeriv σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν)) +
        ((∫ z, taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
          (∫ z, taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν)) := by
  classical
  dsimp only
  let μ := A.μ
  let ν := μ.prod μ
  let g := borelSmoothing p η Bset
  let W : Ω × Ω → Vec d := leaveOutSum A.X A.Y S i
  let VX : Ω × Ω → Vec d := fun z => A.X i z.1
  let VY : Ω × Ω → Vec d := fun z => A.Y i z.2
  haveI : IsProbabilityMeasure μ := A.prob
  haveI : IsProbabilityMeasure ν := inferInstance
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_nonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hg_le_one : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hW : Measurable W := measurable_leaveOutSum A.measX A.measY S i
  have hVX : Measurable VX := (A.measX i).comp measurable_fst
  have hVY : Measurable VY := (A.measY i).comp measurable_snd
  have hVXpow : Integrable (fun z : Ω × Ω => norm2 (VX z) ^ (k + γ)) ν :=
    (A.finiteMoments i).1.comp_fst μ
  have hVYpow : Integrable (fun z : Ω × Ω => norm2 (VY z) ^ (k + γ)) ν :=
    (A.finiteMoments i).2.comp_snd μ
  have hGCX : Integrable (fun z : Ω × Ω => gaussianConv σ g (W z + VX z)) ν := by
    have h : (fun z : Ω × Ω => gaussianConv σ g (W z + VX z)) =
        fun z => gaussianConv σ g (combSum A.X A.Y (insert i S) z) := by
      funext z
      rw [combSum_insert_eq_leaveOutSum_add_X A.X A.Y S hi z]
    rw [h]
    exact integrable_gaussianConv_borelSmoothing_comp hσ hη.le Bset
      (combSum A.X A.Y (insert i S)) (by
        unfold combSum
        exact (Finset.measurable_sum _ fun s _ => (A.measX s).comp measurable_fst).add
          (Finset.measurable_sum _ fun s _ => (A.measY s).comp measurable_snd))
  have hGCY : Integrable (fun z : Ω × Ω => gaussianConv σ g (W z + VY z)) ν := by
    have h : (fun z : Ω × Ω => gaussianConv σ g (W z + VY z)) =
        fun z => gaussianConv σ g (combSum A.X A.Y S z) := by
      funext z
      rw [combSum_eq_leaveOutSum_add_Y A.X A.Y S hi z]
    rw [h]
    exact integrable_gaussianConv_borelSmoothing_comp hσ hη.le Bset
      (combSum A.X A.Y S) (by
        unfold combSum
        exact (Finset.measurable_sum _ fun s _ => (A.measX s).comp measurable_fst).add
          (Finset.measurable_sum _ fun s _ => (A.measY s).comp measurable_snd))
  have hGCbase : Integrable (fun z : Ω × Ω => gaussianConv σ g (W z)) ν :=
    integrable_gaussianConv_borelSmoothing_comp hσ hη.le Bset W hW
  have hlinX : Integrable (fun z : Ω × Ω => linMdDeriv σ g k (W z) (VX z)) ν :=
    integrable_linMdDeriv_comp hσ hg_meas hg_nonneg hg_le_one k hW hVX A.hgamma0 hVXpow
  have hlinY : Integrable (fun z : Ω × Ω => linMdDeriv σ g k (W z) (VY z)) ν :=
    integrable_linMdDeriv_comp hσ hg_meas hg_nonneg hg_le_one k hW hVY A.hgamma0 hVYpow
  have hremX : Integrable (fun z : Ω × Ω => taylorRem σ g k (W z) (VX z)) ν :=
    integrable_taylorRem_comp hη A.hgamma0 A.hgamma1 hσ Bset k hW hVX hVXpow
  have hremY : Integrable (fun z : Ω × Ω => taylorRem σ g k (W z) (VY z)) ν :=
    integrable_taylorRem_comp hη A.hgamma0 A.hgamma1 hσ Bset k hW hVY hVYpow
  have hXeq : (∫ z, gaussianConv σ g (W z + VX z) ∂ν) =
      (∫ z, gaussianConv σ g (W z) ∂ν) +
        (∫ z, linMdDeriv σ g k (W z) (VX z) ∂ν) +
          (∫ z, taylorRem σ g k (W z) (VX z) ∂ν) := by
    have hpoint : (fun z : Ω × Ω => gaussianConv σ g (W z + VX z)) =
        fun z => gaussianConv σ g (W z) + linMdDeriv σ g k (W z) (VX z) +
          taylorRem σ g k (W z) (VX z) := by
      funext z
      unfold taylorRem
      ring
    rw [hpoint]
    have hsplit1 : (∫ z : Ω × Ω,
        (gaussianConv σ g (W z) + linMdDeriv σ g k (W z) (VX z)) +
          taylorRem σ g k (W z) (VX z) ∂ν) =
        (∫ z : Ω × Ω,
          gaussianConv σ g (W z) + linMdDeriv σ g k (W z) (VX z) ∂ν) +
          ∫ z : Ω × Ω, taylorRem σ g k (W z) (VX z) ∂ν :=
      integral_add (hGCbase.add hlinX) hremX
    have hsplit2 : (∫ z : Ω × Ω,
        gaussianConv σ g (W z) + linMdDeriv σ g k (W z) (VX z) ∂ν) =
        (∫ z : Ω × Ω, gaussianConv σ g (W z) ∂ν) +
          ∫ z : Ω × Ω, linMdDeriv σ g k (W z) (VX z) ∂ν :=
      integral_add hGCbase hlinX
    rw [hsplit1, hsplit2]
  have hYeq : (∫ z, gaussianConv σ g (W z + VY z) ∂ν) =
      (∫ z, gaussianConv σ g (W z) ∂ν) +
        (∫ z, linMdDeriv σ g k (W z) (VY z) ∂ν) +
          (∫ z, taylorRem σ g k (W z) (VY z) ∂ν) := by
    have hpoint : (fun z : Ω × Ω => gaussianConv σ g (W z + VY z)) =
        fun z => gaussianConv σ g (W z) + linMdDeriv σ g k (W z) (VY z) +
          taylorRem σ g k (W z) (VY z) := by
      funext z
      unfold taylorRem
      ring
    rw [hpoint]
    have hsplit1 : (∫ z : Ω × Ω,
        (gaussianConv σ g (W z) + linMdDeriv σ g k (W z) (VY z)) +
          taylorRem σ g k (W z) (VY z) ∂ν) =
        (∫ z : Ω × Ω,
          gaussianConv σ g (W z) + linMdDeriv σ g k (W z) (VY z) ∂ν) +
          ∫ z : Ω × Ω, taylorRem σ g k (W z) (VY z) ∂ν :=
      integral_add (hGCbase.add hlinY) hremY
    have hsplit2 : (∫ z : Ω × Ω,
        gaussianConv σ g (W z) + linMdDeriv σ g k (W z) (VY z) ∂ν) =
        (∫ z : Ω × Ω, gaussianConv σ g (W z) ∂ν) +
          ∫ z : Ω × Ω, linMdDeriv σ g k (W z) (VY z) ∂ν :=
      integral_add hGCbase hlinY
    rw [hsplit1, hsplit2]
  have hins : (∫ z, gaussianConv σ g (combSum A.X A.Y (insert i S) z) ∂ν) =
      ∫ z, gaussianConv σ g (W z + VX z) ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [combSum_insert_eq_leaveOutSum_add_X A.X A.Y S hi z]
  have hbase : (∫ z, gaussianConv σ g (combSum A.X A.Y S z) ∂ν) =
      ∫ z, gaussianConv σ g (W z + VY z) ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [combSum_eq_leaveOutSum_add_Y A.X A.Y S hi z]
  rw [hins, hbase, hXeq, hYeq]
  ring

lemma integral_leaveOut_swap_sums_eq {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {i j : Fin n} (hij : i ≠ j) (Sset : Finset (Fin n) → Vec d → ℝ) (r : ℕ) :
    (∫ z : Ω × Ω,
        (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1), Sset B (leaveOutSum X Y B j z))
          ∂(μ.prod μ)) =
      ∫ z : Ω × Ω,
        (∑ A ∈ (Finset.univ.erase i).powersetCard (r - 1),
          Sset (A.map (Equiv.swap i j).toEmbedding)
            (leaveOutSum X Y (A.map (Equiv.swap i j).toEmbedding) j z)) ∂(μ.prod μ) := by
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    exact sum_erase_powersetCard_swap hij (fun B => Sset B (leaveOutSum X Y B j z))

lemma integral_weightedDerivSum_eq_sum_integral {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ)
    (i : Fin n) (Sset : Finset (Fin n)) :
    (∫ z : Ω × Ω,
        weightedDerivSum σ (borelSmoothing p η Bset) δ ℓ (leaveOutSum A.X A.Y Sset i z)
          ∂(A.μ.prod A.μ)) =
      ∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) *
          ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y Sset i z)
              ∂(A.μ.prod A.μ) := by
  classical
  let μ := A.μ
  let ν := μ.prod μ
  let g := borelSmoothing p η Bset
  let W : Ω × Ω → Vec d := leaveOutSum A.X A.Y Sset i
  haveI : IsProbabilityMeasure μ := A.prob
  haveI : IsProbabilityMeasure ν := inferInstance
  have hW : Measurable W := measurable_leaveOutSum A.measX A.measY Sset i
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_nonneg : ∀ u, 0 ≤ g u := borelSmoothing_nonneg p η Bset
  have hg_le_one : ∀ u, g u ≤ 1 := borelSmoothing_le_one p η hη.le Bset
  have hterm_int : ∀ α ∈ Finset.finAntidiagonal d ℓ,
      Integrable (fun z : Ω × Ω => mdDeriv σ g α (W z)) ν := by
    intro α _
    exact integrable_mdDeriv_comp_prob hσ hg_meas hg_nonneg hg_le_one α hW
  unfold weightedDerivSum
  rw [integral_finset_sum _ fun α hα => (hterm_int α hα).const_mul _]
  apply Finset.sum_congr rfl
  intro α _
  rw [integral_const_mul]

lemma sum_integral_weightedDerivSum_eq_integral_sum {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ)
    (i : Fin n) (P : Finset (Finset (Fin n))) :
    (∑ S ∈ P,
        ∫ z : Ω × Ω,
          weightedDerivSum σ (borelSmoothing p η Bset) δ ℓ (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)) =
      ∫ z : Ω × Ω,
        (∑ S ∈ P,
          weightedDerivSum σ (borelSmoothing p η Bset) δ ℓ (leaveOutSum A.X A.Y S i z))
          ∂(A.μ.prod A.μ) := by
  classical
  let μ := A.μ
  let ν := μ.prod μ
  haveI : IsProbabilityMeasure μ := A.prob
  haveI : IsProbabilityMeasure ν := inferInstance
  rw [integral_finset_sum]
  intro S _
  exact integrable_weightedDerivSum_comp_prob hσ hη Bset δ ℓ
    (measurable_leaveOutSum A.measX A.measY S i)

lemma abs_averaged_part_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    let μ := A.μ
    let ν := μ.prod μ
    let g := borelSmoothing p η Bset
    let W : ℕ → ℝ := fun r => 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)
    |∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
              ∫ z : Ω × Ω,
                mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν| ≤
      Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) := by
  classical
  dsimp only
  let μ := A.μ
  let ν := μ.prod μ
  let g := borelSmoothing p η Bset
  let W : ℕ → ℝ := fun r => 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)
  let D : ℝ := Delta n d k (deltaBar μ A.X A.Y) (1 / σ)
  have hD0 : 0 ≤ D := by
    dsimp [D, Delta]
    positivity
  have hterm : ∀ r ∈ Finset.Icc 1 n, ∀ i : Fin n,
      |W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
              ∫ z : Ω × Ω,
                mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν| ≤
        D / (n : ℝ) := by
    intro r hr i
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
    have hW0 : 0 ≤ W r := by
      dsimp [W]
      positivity
    have hsum_abs :
        |∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν| ≤
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1), (D / (n : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro S hS
      have hi : i ∉ S := by
        intro hiS
        have hsub := (Finset.mem_powersetCard.mp hS).1
        exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
      exact abs_integral_deltaBar_mdDeriv_le A hσ hη Bset i S hi
    calc
      |W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
              ∫ z : Ω × Ω,
                mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν|
          = W r * |∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
                (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                  ∫ z : Ω × Ω,
                    mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν| := by
            rw [abs_mul, abs_of_nonneg hW0]
      _ ≤ W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1), (D / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_abs hW0
      _ = W r * ((((Finset.univ.erase i).powersetCard (r - 1)).card : ℕ) : ℝ) *
            (D / (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
      _ = D / (n : ℝ) := by
            rw [card_powersetCard_erase i]
            have hchoose_ne : (((n - 1).choose (r - 1) : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : r - 1 ≤ n - 1))
            dsimp [W]
            field_simp [hchoose_ne]
  have houter :
      |∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
          W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν| ≤
        ∑ r ∈ Finset.Icc 1 n, |(1 / (n : ℝ)) * ∑ i : Fin n,
          W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν| :=
    Finset.abs_sum_le_sum_abs _ _
  have hrn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast A.hn
  calc
    |∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
              ∫ z : Ω × Ω,
                mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν|
        ≤ ∑ r ∈ Finset.Icc 1 n, |(1 / (n : ℝ)) * ∑ i : Fin n,
            W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
                (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                  ∫ z : Ω × Ω,
                    mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν| := houter
    _ = ∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) *
          |∑ i : Fin n, W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
                (deltaBar μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                  ∫ z : Ω × Ω,
                    mdDeriv σ g α (leaveOutSum A.X A.Y S i z) ∂ν| := by
          apply Finset.sum_congr rfl
          intro r _
          rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hrn_pos.le)]
    _ ≤ ∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) *
          ∑ i : Fin n, (D / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro r hr
          apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hrn_pos.le)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => hterm r hr i)
    _ = D := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          rw [Nat.card_Icc]
          norm_num
          field_simp [hrn_pos.ne']

lemma abs_remainder_part_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    let μ := A.μ
    let ν := μ.prod μ
    let g := borelSmoothing p η Bset
    let W : ℕ → ℝ := fun r => 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)
    |∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ((∫ z : Ω × Ω,
              taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
            (∫ z : Ω × Ω,
              taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν))| ≤
      (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) := by
  classical
  dsimp only
  let μ := A.μ
  let ν := μ.prod μ
  let g := borelSmoothing p η Bset
  let W : ℕ → ℝ := fun r => 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)
  let B : Fin n → ℝ := fun i =>
    (σ⁻¹) ^ k / η ^ γ * HigherOrderYurinskii.beta μ p (A.X i) (A.Y i) k γ
  have hB_nonneg : ∀ i, 0 ≤ B i := by
    intro i
    have hγ0 : 0 ≤ γ := A.hgamma0.le
    have hb := beta_nonneg μ p (A.X i) (A.Y i) k hγ0
    dsimp [B]
    exact mul_nonneg (by positivity) hb
  have hterm : ∀ r ∈ Finset.Icc 1 n, ∀ i : Fin n,
      |W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ((∫ z : Ω × Ω,
              taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
            (∫ z : Ω × Ω,
              taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν))| ≤ B i := by
    intro r hr i
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
    have hW0 : 0 ≤ W r := by dsimp [W]; positivity
    have hsum_abs :
        |∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ((∫ z : Ω × Ω,
                taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
              (∫ z : Ω × Ω,
                taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν))| ≤
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1), B i := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro S hS
      have hi : i ∉ S := by
        intro hiS
        have hsub := (Finset.mem_powersetCard.mp hS).1
        exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
      have hX := abs_integral_taylorRem_X_leaveOut_le A hσ hη Bset i S hi
      have hY := abs_integral_taylorRem_Y_leaveOut_le A hσ hη Bset i S hi
      calc
        |(∫ z : Ω × Ω,
            taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
          (∫ z : Ω × Ω,
            taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν)|
            ≤ |∫ z : Ω × Ω,
                taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν| +
              |∫ z : Ω × Ω,
                taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν| := abs_sub _ _
        _ ≤ (σ⁻¹) ^ k / η ^ γ * betaX μ p (A.X i) k γ +
              (σ⁻¹) ^ k / η ^ γ * betaY μ p (A.Y i) k γ := add_le_add hX hY
        _ = B i := by
              dsimp [B]
              rw [beta_eq_betaX_add_betaY]
              ring
    calc
      |W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ((∫ z : Ω × Ω,
              taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
            (∫ z : Ω × Ω,
              taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν))|
          = W r * |∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              ((∫ z : Ω × Ω,
                  taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
                (∫ z : Ω × Ω,
                  taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν))| := by
            rw [abs_mul, abs_of_nonneg hW0]
      _ ≤ W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1), B i :=
            mul_le_mul_of_nonneg_left hsum_abs hW0
      _ = B i := by
            rw [Finset.sum_const, nsmul_eq_mul, card_powersetCard_erase i]
            have hch : (((n - 1).choose (r - 1) : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega : r - 1 ≤ n - 1))
            dsimp [W]
            field_simp [hch]
  have hrn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast A.hn
  have hsumB : (∑ i : Fin n, B i) =
      (n : ℝ) * betaBar μ p A.X A.Y k γ / (σ ^ k * η ^ γ) := by
    have hsumBeta : (∑ i : Fin n, HigherOrderYurinskii.beta μ p (A.X i) (A.Y i) k γ) =
        (n : ℝ) * betaBar μ p A.X A.Y k γ := by
      unfold betaBar
      field_simp [hrn_pos.ne']
    have hcoef : (σ⁻¹) ^ k / η ^ γ = 1 / (σ ^ k * η ^ γ) := by
      rw [inv_pow]
      field_simp [hσ.ne', (Real.rpow_pos_of_pos hη γ).ne']
    dsimp [B]
    rw [← Finset.mul_sum, hsumBeta, hcoef]
    field_simp [hσ.ne', (Real.rpow_pos_of_pos hη γ).ne']
  calc
    |∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ((∫ z : Ω × Ω,
              taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
            (∫ z : Ω × Ω,
              taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν))|
        ≤ ∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) *
            |∑ i : Fin n, W r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              ((∫ z : Ω × Ω,
                  taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂ν) -
                (∫ z : Ω × Ω,
                  taylorRem σ g k (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂ν))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          apply Finset.sum_le_sum
          intro r _
          rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hrn_pos.le)]
    _ ≤ ∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n, B i := by
          apply Finset.sum_le_sum
          intro r hr
          apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hrn_pos.le)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm r hr i)
    _ = (1 / (n : ℝ)) * (n : ℝ) * (∑ i : Fin n, B i) := by
          rw [Finset.sum_const, Nat.card_Icc]
          norm_num
          simp only [nsmul_eq_mul, Finset.mul_sum]
          ring
    _ = ∑ i : Fin n, B i := by
          field_simp [hrn_pos.ne']
    _ = (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) := hsumB

lemma interpolationXBound_nonneg {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ q : ℕ) (i j : Fin n) :
    0 ≤ interpolationXBound A σ η Bset ℓ q i j := by
  unfold interpolationXBound
  have h1 : 0 ≤ deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ := deltaL2_nonneg _ _
  have h2 : 0 ≤ (2 / σ) ^ (ℓ + q) / η ^ γ := by positivity
  have h3 : 0 ≤ betaX A.μ p (A.X j) q γ :=
    betaX_nonneg (μ := A.μ) p (A.X j) q (b := γ) A.hgamma0.le
  have h4 : 0 ≤ betaX A.μ p (A.X i) q γ :=
    betaX_nonneg (μ := A.μ) p (A.X i) q (b := γ) A.hgamma0.le
  positivity

lemma interpolationYBound_nonneg {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (Bset : Set (Vec d)) (ℓ q : ℕ) (i j : Fin n) :
    0 ≤ interpolationYBound A σ η Bset ℓ q i j := by
  unfold interpolationYBound
  have h1 : 0 ≤ deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ := deltaL2_nonneg _ _
  have h2 : 0 ≤ (2 / σ) ^ (ℓ + q) / η ^ γ := by positivity
  have h3 : 0 ≤ betaY A.μ p (A.Y j) q γ :=
    betaY_nonneg (μ := A.μ) p (A.Y j) q (b := γ) A.hgamma0.le
  have h4 : 0 ≤ betaY A.μ p (A.Y i) q γ :=
    betaY_nonneg (μ := A.μ) p (A.Y i) q (b := γ) A.hgamma0.le
  positivity

lemma abs_pair_degree_part_le {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc (m + 1) k) :
    let μ := A.μ
    let ν := μ.prod μ
    let g := borelSmoothing p η Bset
    let W : ℕ → ℝ := fun r => 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)
    |(1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
        W r * ∫ z : Ω × Ω,
          ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
            (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
              weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
                (leaveOutSum A.X A.Y B j z))) ∂ν| ≤
      ∑ i : Fin n,
        ((2 / σ) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
          (betaBar μ p A.X A.Y (kell ℓ) γ +
            HigherOrderYurinskii.beta μ p (A.X i) (A.Y i) (kell ℓ) γ) *
          deltaL2 (delta μ (A.X i) (A.Y i)) ℓ := by
  classical
  dsimp only
  let μ := A.μ
  let ν := μ.prod μ
  let g := borelSmoothing p η Bset
  let W : ℕ → ℝ := fun r => 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)
  let D : Fin n → Fin n → ℝ := fun i j =>
    ∑ r ∈ Finset.Icc 1 n,
      W r * ∫ z : Ω × Ω,
        ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
          (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
            weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
              (leaveOutSum A.X A.Y B j z))) ∂ν
  haveI : IsProbabilityMeasure μ := A.prob
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast A.hn
  have hℓm1 : m + 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hℓk : ℓ ≤ k := (Finset.mem_Icc.mp hℓ).2
  have hmℓ : m < ℓ := by omega
  have hq : kell ℓ ≤ m := hkell ℓ hmℓ hℓk
  have hDbound : ∀ i j : Fin n,
      |D i j| ≤ (n : ℝ) / 2 *
        (interpolationXBound A σ η Bset ℓ (kell ℓ) i j +
          interpolationYBound A σ η Bset ℓ (kell ℓ) i j) := by
    intro i j
    by_cases hij : i = j
    · subst j
      have hzero : D i i = 0 := by
        dsimp [D]
        apply Finset.sum_eq_zero
        intro r _
        have hsub : (∫ z : Ω × Ω,
            ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
              (∑ B ∈ (Finset.univ.erase i).powersetCard (r - 1),
                weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
                  (leaveOutSum A.X A.Y B i z))) ∂ν) = 0 := by
          simp
        rw [hsub, mul_zero]
      rw [hzero, abs_zero]
      exact mul_nonneg (by positivity)
        (add_nonneg (interpolationXBound_nonneg A hσ hη Bset ℓ (kell ℓ) i i)
          (interpolationYBound_nonneg A hσ hη Bset ℓ (kell ℓ) i i))
    · have hrewrite : D i j =
          ∑ r ∈ Finset.Icc 1 n,
            (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
                      (leaveOutSum A.X A.Y S i z)) -
                  (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
                      (leaveOutSum A.X A.Y (S.map (Equiv.swap i j).toEmbedding) j z))) ∂ν := by
        dsimp [D, W, ν]
        apply Finset.sum_congr rfl
        intro r _
        have hinter :
            (∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
                    (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
                    (leaveOutSum A.X A.Y B j z))) ∂ν) =
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
                      (leaveOutSum A.X A.Y S i z)) -
                  (∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
                      (leaveOutSum A.X A.Y (S.map (Equiv.swap i j).toEmbedding) j z))) ∂ν := by
          apply integral_congr_ae
          refine ae_of_all _ fun z => ?_
          dsimp only
          rw [sum_erase_powersetCard_swap hij
            (fun B => weightedDerivSum σ g (delta μ (A.X i) (A.Y i)) ℓ
              (leaveOutSum A.X A.Y B j z))]
        rw [hinter]
      rw [hrewrite]
      have hswap := abs_sum_leaveOut_swap_le A hσ hη Bset ℓ (kell ℓ) hq i j hij
      dsimp only at hswap
      simpa [μ, ν, g, W] using hswap
  have hstep1 :
      |(1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, D i j| ≤
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
          ((n : ℝ) / 2 *
            (interpolationXBound A σ η Bset ℓ (kell ℓ) i j +
              interpolationYBound A σ η Bset ℓ (kell ℓ) i j)) := by
    have hnonneg : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
    calc
      |(1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, D i j|
          = (1 / (n : ℝ) ^ 2) * |∑ i : Fin n, ∑ j : Fin n, D i j| := by
              rw [abs_mul, abs_of_nonneg hnonneg]
      _ ≤ (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, |∑ j : Fin n, D i j| := by
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hnonneg
      _ ≤ (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, |D i j| := by
              apply mul_le_mul_of_nonneg_left _ hnonneg
              exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
            ((n : ℝ) / 2 *
              (interpolationXBound A σ η Bset ℓ (kell ℓ) i j +
                interpolationYBound A σ η Bset ℓ (kell ℓ) i j)) := by
              apply mul_le_mul_of_nonneg_left _ hnonneg
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro j _
              exact hDbound i j
  let c : ℝ := (2 / σ) ^ (ℓ + kell ℓ) / η ^ γ
  let δi : Fin n → ℝ := fun i => deltaL2 (delta μ (A.X i) (A.Y i)) ℓ
  let βi : Fin n → ℝ := fun i => HigherOrderYurinskii.beta μ p (A.X i) (A.Y i) (kell ℓ) γ
  have hsumBeta : (∑ j : Fin n, βi j) =
      (n : ℝ) * betaBar μ p A.X A.Y (kell ℓ) γ := by
    dsimp [βi]
    unfold betaBar
    field_simp [hnpos.ne']
  have hBmat : ∀ i : Fin n,
      (∑ j : Fin n,
        ((n : ℝ) / 2 *
          (interpolationXBound A σ η Bset ℓ (kell ℓ) i j +
            interpolationYBound A σ η Bset ℓ (kell ℓ) i j))) =
        (n : ℝ) / 2 * (δi i * c * ((n : ℝ) * betaBar μ p A.X A.Y (kell ℓ) γ +
          (n : ℝ) * βi i)) := by
    intro i
    rw [← Finset.mul_sum]
    congr 1
    have hterm : ∀ j : Fin n,
        interpolationXBound A σ η Bset ℓ (kell ℓ) i j +
          interpolationYBound A σ η Bset ℓ (kell ℓ) i j =
        δi i * c * (βi j + βi i) := by
      intro j
      unfold interpolationXBound interpolationYBound
      have hb1 : HigherOrderYurinskii.beta A.μ p (A.X j) (A.Y j) (kell ℓ) γ =
          betaX A.μ p (A.X j) (kell ℓ) γ + betaY A.μ p (A.Y j) (kell ℓ) γ :=
        beta_eq_betaX_add_betaY A.μ p (A.X j) (A.Y j) (kell ℓ) γ
      have hb2 : HigherOrderYurinskii.beta A.μ p (A.X i) (A.Y i) (kell ℓ) γ =
          betaX A.μ p (A.X i) (kell ℓ) γ + betaY A.μ p (A.Y i) (kell ℓ) γ :=
        beta_eq_betaX_add_betaY A.μ p (A.X i) (A.Y i) (kell ℓ) γ
      dsimp [μ, δi, c, βi]
      rw [hb1, hb2]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    rw [← Finset.mul_sum]
    rw [Finset.sum_add_distrib, hsumBeta, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hfinal :
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
        ((n : ℝ) / 2 *
          (interpolationXBound A σ η Bset ℓ (kell ℓ) i j +
            interpolationYBound A σ η Bset ℓ (kell ℓ) i j)) =
        ∑ i : Fin n,
          ((2 / σ) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
            (betaBar μ p A.X A.Y (kell ℓ) γ + βi i) * δi i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hBmat i]
    dsimp [c]
    field_simp [hnpos.ne']
  exact hstep1.trans_eq hfinal

lemma sum_Icc_split {m k : ℕ} (h : m ≤ k) (f : ℕ → ℝ) :
    (∑ ℓ ∈ Finset.Icc 1 k, f ℓ) =
      (∑ ℓ ∈ Finset.Icc 1 m, f ℓ) + ∑ ℓ ∈ Finset.Icc (m + 1) k, f ℓ := by
  have hset : Finset.Icc 1 k = Finset.Icc 1 m ∪ Finset.Icc (m + 1) k := by
    ext ℓ
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) k) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hset, Finset.sum_union hdisj]

end

end InterpolationProof

end InterpolationSetup


noncomputable section

lemma combSum_univ {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X Y : Fin n → Ω → Vec d) (z : Ω × Ω) :
    combSum X Y Finset.univ z = randomSum X z.1 := by
  unfold combSum randomSum
  simp

lemma combSum_empty {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X Y : Fin n → Ω → Vec d) (z : Ω × Ω) :
    combSum X Y ∅ z = randomSum Y z.2 := by
  unfold combSum randomSum
  simp

lemma gaussianConv_randomSum_integral_X
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∫ z : Ω × Ω,
        gaussianConv σ (borelSmoothing p η Bset) (combSum A.X A.Y Finset.univ z)
          ∂(A.μ.prod A.μ)) =
      ∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.X ω) ∂A.μ := by
  let g := borelSmoothing p η Bset
  haveI : IsProbabilityMeasure A.μ := A.prob
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η Bset u],
      borelSmoothing_le_one p η hη.le Bset u⟩
  have hGC : Measurable (gaussianConv σ g) := measurable_gaussianConv hσ hg_meas hg_bound
  have hXsum : Measurable (randomSum A.X) :=
    Finset.measurable_sum _ fun i _ => A.measX i
  have hpt : (fun z : Ω × Ω => gaussianConv σ g (combSum A.X A.Y Finset.univ z)) =
      fun z => gaussianConv σ g (randomSum A.X z.1) := by
    funext z
    rw [combSum_univ A.X A.Y z]
  rw [hpt]
  exact integral_prod_fst_eq (hGC.comp hXsum).aestronglyMeasurable

lemma gaussianConv_randomSum_integral_Y
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∫ z : Ω × Ω,
        gaussianConv σ (borelSmoothing p η Bset) (combSum A.X A.Y ∅ z)
          ∂(A.μ.prod A.μ)) =
      ∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.Y ω) ∂A.μ := by
  let g := borelSmoothing p η Bset
  haveI : IsProbabilityMeasure A.μ := A.prob
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η Bset u],
      borelSmoothing_le_one p η hη.le Bset u⟩
  have hGC : Measurable (gaussianConv σ g) := measurable_gaussianConv hσ hg_meas hg_bound
  have hYsum : Measurable (randomSum A.Y) :=
    Finset.measurable_sum _ fun i _ => A.measY i
  have hpt : (fun z : Ω × Ω => gaussianConv σ g (combSum A.X A.Y ∅ z)) =
      fun z => gaussianConv σ g (randomSum A.Y z.2) := by
    funext z
    rw [combSum_empty A.X A.Y z]
  rw [hpt]
  exact integral_prod_snd_eq (hGC.comp hYsum).aestronglyMeasurable

lemma integral_combSum_telescoping
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.X ω) ∂A.μ) -
      (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.Y ω) ∂A.μ) =
      ∑ r ∈ Finset.Icc 1 n,
        (1 / (n : ℝ)) * ∑ i : Fin n,
          (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
            ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              ((∫ z : Ω × Ω, gaussianConv σ (borelSmoothing p η Bset)
                  (combSum A.X A.Y (insert i S) z) ∂(A.μ.prod A.μ)) -
                (∫ z : Ω × Ω, gaussianConv σ (borelSmoothing p η Bset)
                  (combSum A.X A.Y S z) ∂(A.μ.prod A.μ))) := by
  let F : Finset (Fin n) → ℝ := fun Aset =>
    ∫ z : Ω × Ω, gaussianConv σ (borelSmoothing p η Bset)
      (combSum A.X A.Y Aset z) ∂(A.μ.prod A.μ)
  have htel := powersetCard_telescoping A.hn F
  have hX := gaussianConv_randomSum_integral_X A hσ hη Bset
  have hY := gaussianConv_randomSum_integral_Y A hσ hη Bset
  dsimp [F] at htel
  rw [hX, hY] at htel
  exact htel

/-- Finite-sum version of the averaged/pair decomposition. -/
lemma paired_sum_decomposition_finset {n : ℕ} (hn : 0 < n) {ι : Type*} (P : Finset ι)
    (δ : Fin n → ι → ℝ) (E : Fin n → ι → ℝ) :
    (∑ i : Fin n, ∑ α ∈ P, δ i α * E i α) =
      (∑ i : Fin n, ∑ α ∈ P, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ P, δ i α * (E i α - E j α) := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hterm : ∀ α ∈ P,
      (∑ i : Fin n, δ i α * E i α) =
        (∑ i : Fin n, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i α * (E i α - E j α) := by
    intro α _
    have h := deltaBar_pair_decomposition hn (fun i => δ i α) (fun i => E i α)
    have hfirst : ((∑ i : Fin n, δ i α) / (n : ℝ)) * (∑ j : Fin n, E j α) =
        ∑ i : Fin n, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α := by
      rw [Finset.mul_sum]
    rw [h, hfirst]
  calc
    (∑ i : Fin n, ∑ α ∈ P, δ i α * E i α)
        = ∑ α ∈ P, ∑ i : Fin n, δ i α * E i α := Finset.sum_comm
    _ = ∑ α ∈ P, ((∑ i : Fin n, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i α * (E i α - E j α)) :=
          Finset.sum_congr rfl fun α hα => hterm α hα
    _ = (∑ α ∈ P, ∑ i : Fin n, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          ∑ α ∈ P, (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i α * (E i α - E j α) :=
          Finset.sum_add_distrib
    _ = (∑ i : Fin n, ∑ α ∈ P, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          (1 / (n : ℝ)) * ∑ α ∈ P, ∑ i : Fin n, ∑ j : Fin n, δ i α * (E i α - E j α) := by
          rw [Finset.sum_comm, Finset.mul_sum]
    _ = (∑ i : Fin n, ∑ α ∈ P, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ P, δ i α * (E i α - E j α) := by
          congr 1
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]

lemma sum_alpha_integral_eq_integral_weightedDerivSum
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) (j : Fin n) (P : Finset (Finset (Fin n))) :
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) *
          ∑ S ∈ P, ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S j z)
              ∂(A.μ.prod A.μ)) =
      ∫ z : Ω × Ω,
        ∑ S ∈ P,
          weightedDerivSum σ (borelSmoothing p η Bset) δ ℓ (leaveOutSum A.X A.Y S j z)
          ∂(A.μ.prod A.μ) := by
  classical
  haveI : IsProbabilityMeasure A.μ := A.prob
  have hswap :
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
          (δ α / (alphaFactorial α : ℝ)) *
            ∑ S ∈ P, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S j z)
                ∂(A.μ.prod A.μ))
        = ∑ S ∈ P, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α / (alphaFactorial α : ℝ)) *
              ∫ z : Ω × Ω,
                mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S j z)
                  ∂(A.μ.prod A.μ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hS : ∀ S ∈ P,
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
          (δ α / (alphaFactorial α : ℝ)) *
            ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S j z)
                ∂(A.μ.prod A.μ)) =
        ∫ z : Ω × Ω,
          weightedDerivSum σ (borelSmoothing p η Bset) δ ℓ (leaveOutSum A.X A.Y S j z)
            ∂(A.μ.prod A.μ) := by
    intro S _
    exact (integral_weightedDerivSum_eq_sum_integral A hσ hη Bset δ ℓ j S).symm
  rw [Finset.sum_congr rfl hS]
  rw [integral_finset_sum]
  intro S _
  exact integrable_weightedDerivSum_comp_prob hσ hη Bset δ ℓ
    (measurable_leaveOutSum A.measX A.measY S j)

lemma pair_alpha_sum_eq_integral
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    (W : ℝ) (ℓ : ℕ) (i j : Fin n)
    (P_i P_j : Finset (Finset (Fin n))) :
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
        delta A.μ (A.X i) (A.Y i) α *
          ((W / (alphaFactorial α : ℝ)) *
              ∑ S ∈ P_i, ∫ z : Ω × Ω,
                mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                  ∂(A.μ.prod A.μ) -
            (W / (alphaFactorial α : ℝ)) *
              ∑ B ∈ P_j, ∫ z : Ω × Ω,
                mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y B j z)
                  ∂(A.μ.prod A.μ))) =
      W * ∫ z : Ω × Ω,
        ((∑ S ∈ P_i,
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
          (∑ B ∈ P_j,
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
        ∂(A.μ.prod A.μ) := by
  classical
  haveI : IsProbabilityMeasure A.μ := A.prob
  let c : (Fin d → ℕ) → ℝ := fun α =>
    delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)
  have hterm : ∀ α ∈ Finset.finAntidiagonal d ℓ,
      delta A.μ (A.X i) (A.Y i) α *
        ((W / (alphaFactorial α : ℝ)) *
            ∑ S ∈ P_i, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                ∂(A.μ.prod A.μ) -
          (W / (alphaFactorial α : ℝ)) *
            ∑ B ∈ P_j, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y B j z)
                ∂(A.μ.prod A.μ))
        = W * (c α * (∑ S ∈ P_i, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                ∂(A.μ.prod A.μ)) -
            c α * (∑ B ∈ P_j, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y B j z)
                ∂(A.μ.prod A.μ))) := by
    intro α _
    dsimp [c]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum]
  have hsign : (∑ α ∈ Finset.finAntidiagonal d ℓ,
      (c α * (∑ S ∈ P_i, ∫ z : Ω × Ω,
          mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)) -
        c α * (∑ B ∈ P_j, ∫ z : Ω × Ω,
          mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y B j z)
            ∂(A.μ.prod A.μ)))) =
      (∫ z : Ω × Ω,
          ∑ S ∈ P_i,
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)) -
        ∫ z : Ω × Ω,
          ∑ B ∈ P_j,
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)
            ∂(A.μ.prod A.μ) := by
    rw [Finset.sum_sub_distrib]
    have h1 := sum_alpha_integral_eq_integral_weightedDerivSum A hσ hη Bset
      (delta A.μ (A.X i) (A.Y i)) ℓ i P_i
    have h2 := sum_alpha_integral_eq_integral_weightedDerivSum A hσ hη Bset
      (delta A.μ (A.X i) (A.Y i)) ℓ j P_j
    dsimp [c] at *
    rw [h1, h2]
  rw [hsign]
  congr 1
  have hint_i : Integrable (fun z : Ω × Ω =>
      ∑ S ∈ P_i,
        weightedDerivSum σ (borelSmoothing p η Bset)
          (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z))
      (A.μ.prod A.μ) :=
    integrable_finset_sum P_i fun S _ =>
      integrable_weightedDerivSum_comp_prob hσ hη Bset
        (delta A.μ (A.X i) (A.Y i)) ℓ (measurable_leaveOutSum A.measX A.measY S i)
  have hint_j : Integrable (fun z : Ω × Ω =>
      ∑ B ∈ P_j,
        weightedDerivSum σ (borelSmoothing p η Bset)
          (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z))
      (A.μ.prod A.μ) :=
    integrable_finset_sum P_j fun B _ =>
      integrable_weightedDerivSum_comp_prob hσ hη Bset
        (delta A.μ (A.X i) (A.Y i)) ℓ (measurable_leaveOutSum A.measX A.measY B j)
  rw [integral_sub hint_i hint_j]

lemma linear_decomp_fixed_r_ell
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    (r ℓ : ℕ) :
    (∑ i : Fin n,
        (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) =
      (∑ i : Fin n,
        (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) +
      (1 / (n : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n,
          (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
            ∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                ∂(A.μ.prod A.μ) := by
  classical
  let W : ℝ := 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)
  let P : Fin n → Finset (Finset (Fin n)) :=
    fun i => (Finset.univ.erase i).powersetCard (r - 1)
  let I : Fin n → Finset (Fin n) → (Fin d → ℕ) → ℝ := fun i S α =>
    ∫ z : Ω × Ω,
      mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
        ∂(A.μ.prod A.μ)
  have hLHS :
      (∑ i : Fin n, W * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) * I i S α) =
      ∑ i : Fin n, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          delta A.μ (A.X i) (A.Y i) α *
            (W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    calc
      (∑ S ∈ P i, W * ∑ α ∈ Finset.finAntidiagonal d ℓ,
          (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) * I i S α)
          = ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              W * ((delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) * I i S α) := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.mul_sum]
      _ = ∑ α ∈ Finset.finAntidiagonal d ℓ, ∑ S ∈ P i,
              W * ((delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) * I i S α) := by
              rw [Finset.sum_comm]
      _ = ∑ α ∈ Finset.finAntidiagonal d ℓ,
              delta A.μ (A.X i) (A.Y i) α *
                (W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α) := by
              apply Finset.sum_congr rfl
              intro α _
              calc
                (∑ S ∈ P i,
                    W * ((delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                      I i S α))
                    = ∑ S ∈ P i,
                        (delta A.μ (A.X i) (A.Y i) α * (W / (alphaFactorial α : ℝ))) *
                          I i S α := by
                        apply Finset.sum_congr rfl
                        intro S _
                        ring
                _ = delta A.μ (A.X i) (A.Y i) α * (W / (alphaFactorial α : ℝ)) *
                      ∑ S ∈ P i, I i S α := by
                        rw [Finset.mul_sum]
                _ = delta A.μ (A.X i) (A.Y i) α *
                      (W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α) := by ring
  rw [hLHS]
  have hdecomp := paired_sum_decomposition_finset A.hn (Finset.finAntidiagonal d ℓ)
    (fun i α => delta A.μ (A.X i) (A.Y i) α)
    (fun i α => W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α)
  rw [hdecomp]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
          ((∑ i' : Fin n, delta A.μ (A.X i') (A.Y i') α) / (n : ℝ)) *
            (W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α))
          = ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                (W * ∑ S ∈ P i, I i S α) := by
              apply Finset.sum_congr rfl
              intro α _
              have hd : deltaBar A.μ A.X A.Y α =
                  (∑ i' : Fin n, delta A.μ (A.X i') (A.Y i') α) / (n : ℝ) := rfl
              rw [hd]
              ring
      _ = ∑ α ∈ Finset.finAntidiagonal d ℓ, ∑ S ∈ P i,
              W * ((deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) * I i S α) := by
              apply Finset.sum_congr rfl
              intro α _
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro S _
              ring
      _ = ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              W * ((deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) * I i S α) := by
              rw [Finset.sum_comm]
      _ = ∑ S ∈ P i, W * ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) * I i S α := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.mul_sum]
      _ = W * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) * I i S α := by
              rw [Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact pair_alpha_sum_eq_integral A hσ hη Bset W ℓ i j (P i) (P j)

def interpW (n r : ℕ) : ℝ := 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)

lemma linearPart_decomp
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) =
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) +
      ∑ ℓ ∈ Finset.Icc 1 k,
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
          interpW n r *
            ∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                ∂(A.μ.prod A.μ) := by
  classical
  have hper_r : ∀ r ∈ Finset.Icc 1 n,
      (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)
      = (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)
        + (1 / (n : ℝ) ^ 2) * ∑ ℓ ∈ Finset.Icc 1 k,
            ∑ i : Fin n, ∑ j : Fin n, interpW n r *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                  ∂(A.μ.prod A.μ) := by
    intro r _
    let P : Fin n → Finset (Finset (Fin n)) :=
      fun i => (Finset.univ.erase i).powersetCard (r - 1)
    let f : Fin n → Finset (Fin n) → ℕ → (Fin d → ℕ) → ℝ := fun i S ℓ α =>
      (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
        ∫ z : Ω × Ω,
          mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)
    let g : Fin n → Finset (Fin n) → ℕ → (Fin d → ℕ) → ℝ := fun i S ℓ α =>
      (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
        ∫ z : Ω × Ω,
          mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)
    have hswapL :
        (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α) =
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
      calc
        (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α)
            = ∑ i : Fin n, ∑ S ∈ P i,
                ∑ ℓ ∈ Finset.Icc 1 k, interpW n r *
                  ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc 1 k, ∑ S ∈ P i,
                interpW n r * ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n, ∑ S ∈ P i,
                interpW n r * ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
              rw [Finset.sum_comm]
        _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
                interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
              apply Finset.sum_congr rfl
              intro ℓ _
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
    have hswapR :
        (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α) =
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
      calc
        (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α)
            = ∑ i : Fin n, ∑ S ∈ P i,
                ∑ ℓ ∈ Finset.Icc 1 k, interpW n r *
                  ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc 1 k, ∑ S ∈ P i,
                interpW n r * ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n, ∑ S ∈ P i,
                interpW n r * ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
              rw [Finset.sum_comm]
        _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
                interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
              apply Finset.sum_congr rfl
              intro ℓ _
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
    change (1 / (n : ℝ)) * _ = (1 / (n : ℝ)) * _ + _
    rw [show (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α) =
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α from hswapL]
    rw [show (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α) =
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α from hswapR]
    have hdecomp_sum :
        (∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α)
        = (∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α) +
          ∑ ℓ ∈ Finset.Icc 1 k,
            (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, interpW n r *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                  ∂(A.μ.prod A.μ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ℓ _
      dsimp [P, f, g]
      exact linear_decomp_fixed_r_ell A hσ hη Bset r ℓ
    rw [hdecomp_sum]
    rw [mul_add]
    have hG : (1 / (n : ℝ)) * (∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
          interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α) =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ P i, ∑ ℓ ∈ Finset.Icc 1 k,
            ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
      rw [hswapR]
    rw [hG]
    congr 1
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl hper_r]
  rw [Finset.sum_add_distrib]
  congr 1
  calc
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ) ^ 2) * ∑ ℓ ∈ Finset.Icc 1 k,
          ∑ i : Fin n, ∑ j : Fin n, interpW n r *
            ∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                ∂(A.μ.prod A.μ))
          = ∑ r ∈ Finset.Icc 1 n, ∑ ℓ ∈ Finset.Icc 1 k,
              (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, interpW n r *
                ∫ z : Ω × Ω,
                  ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                      weightedDerivSum σ (borelSmoothing p η Bset)
                        (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                    (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                      weightedDerivSum σ (borelSmoothing p η Bset)
                        (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                    ∂(A.μ.prod A.μ) := by
              apply Finset.sum_congr rfl
              intro r _
              rw [Finset.mul_sum]
      _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 n,
              (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, interpW n r *
                ∫ z : Ω × Ω,
                  ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                      weightedDerivSum σ (borelSmoothing p η Bset)
                        (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                    (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                      weightedDerivSum σ (borelSmoothing p η Bset)
                        (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                    ∂(A.μ.prod A.μ) := by
              rw [Finset.sum_comm]
      _ = ∑ ℓ ∈ Finset.Icc 1 k, (1 / (n : ℝ) ^ 2) *
            ∑ r ∈ Finset.Icc 1 n, ∑ i : Fin n, ∑ j : Fin n, interpW n r *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                  ∂(A.μ.prod A.μ) := by
              apply Finset.sum_congr rfl
              intro ℓ _
              rw [Finset.mul_sum]
      _ = ∑ ℓ ∈ Finset.Icc 1 k, (1 / (n : ℝ) ^ 2) *
            ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n, interpW n r *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                  ∂(A.μ.prod A.μ) := by
              apply Finset.sum_congr rfl
              intro ℓ _
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]

lemma pairTerm_zero_of_degree_le_m
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
      interpW n r *
        ∫ z : Ω × Ω,
          ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
            (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
            ∂(A.μ.prod A.μ) = 0 := by
  classical
  let f : Fin n → Fin n → ℕ → ℝ := fun i j r =>
    interpW n r *
      ∫ z : Ω × Ω,
        ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
          (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
          ∂(A.μ.prod A.μ)
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n, f i j r) =
        ∑ r ∈ Finset.Icc 1 n, ∑ i : Fin n, ∑ j : Fin n, f i j r := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n, f i j r)
          = ∑ i : Fin n, ∑ r ∈ Finset.Icc 1 n, ∑ j : Fin n, f i j r := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
      _ = ∑ r ∈ Finset.Icc 1 n, ∑ i : Fin n, ∑ j : Fin n, f i j r := by
              rw [Finset.sum_comm]
  have hr : ∀ r ∈ Finset.Icc 1 n, (∑ i : Fin n, ∑ j : Fin n, f i j r) = 0 := by
    intro r _
    have hinner : ∀ i j : Fin n, f i j r =
        ∑ α ∈ Finset.finAntidiagonal d ℓ,
          delta A.μ (A.X i) (A.Y i) α *
            ((interpW n r / (alphaFactorial α : ℝ)) *
                ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  ∫ z : Ω × Ω,
                    mdDeriv σ (borelSmoothing p η Bset) α
                      (leaveOutSum A.X A.Y S i z) ∂(A.μ.prod A.μ) -
              (interpW n r / (alphaFactorial α : ℝ)) *
                ∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  ∫ z : Ω × Ω,
                    mdDeriv σ (borelSmoothing p η Bset) α
                      (leaveOutSum A.X A.Y B j z) ∂(A.μ.prod A.μ)) := by
      intro i j
      dsimp [f]
      exact (pair_alpha_sum_eq_integral A hσ hη Bset (interpW n r) ℓ i j
        ((Finset.univ.erase i).powersetCard (r - 1))
        ((Finset.univ.erase j).powersetCard (r - 1))).symm
    simp_rw [hinner]
    exact pair_finAntidiagonal_eq_zero_of_degree_le_m A hℓ1 hℓm
      (fun i α => (interpW n r / (alphaFactorial α : ℝ)) *
        ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
              ∂(A.μ.prod A.μ))
  have hzero :
      (∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n, f i j r) = 0 := by
    rw [hswap]
    exact Finset.sum_eq_zero hr
  dsimp [f] at hzero
  rw [hzero, mul_zero]

lemma pair_high_degree_bound
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    |∑ ℓ ∈ Finset.Icc (m + 1) k,
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
          interpW n r *
            ∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                ∂(A.μ.prod A.μ)| ≤
      Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by
  classical
  let f : ℕ → ℝ := fun ℓ =>
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
      interpW n r *
        ∫ z : Ω × Ω,
          ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
            (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
            ∂(A.μ.prod A.μ)
  have hterm : ∀ ℓ ∈ Finset.Icc (m + 1) k,
      |f ℓ| ≤ ∑ i : Fin n,
        ((2 / σ) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
          (betaBar A.μ p A.X A.Y (kell ℓ) γ +
            beta A.μ p (A.X i) (A.Y i) (kell ℓ) γ) *
          deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ := by
    intro ℓ hℓ
    have h := abs_pair_degree_part_le A kell hkell hσ hη Bset hℓ
    simpa only [f, interpW, deltaL2] using h
  calc
    |∑ ℓ ∈ Finset.Icc (m + 1) k, f ℓ|
        ≤ ∑ ℓ ∈ Finset.Icc (m + 1) k, |f ℓ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ℓ ∈ Finset.Icc (m + 1) k, ∑ i : Fin n,
          ((2 / σ) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
            (betaBar A.μ p A.X A.Y (kell ℓ) γ +
              beta A.μ p (A.X i) (A.Y i) (kell ℓ) γ) *
            deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ :=
          Finset.sum_le_sum hterm
    _ = ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k,
          ((2 / σ) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
            (betaBar A.μ p A.X A.Y (kell ℓ) γ +
              beta A.μ p (A.X i) (A.Y i) (kell ℓ) γ) *
            deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ := by
          rw [Finset.sum_comm]
    _ = Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by
          unfold Gamma deltaL2
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro ℓ _
          ring

lemma integral_combSum_telescoping_split
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.X ω) ∂A.μ) -
      (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.Y ω) ∂A.μ) =
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ((∫ z : Ω × Ω,
                linMdDeriv σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                linMdDeriv σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) +
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ((∫ z : Ω × Ω,
                taylorRem σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                taylorRem σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) := by
  classical
  rw [integral_combSum_telescoping A hσ hη Bset]
  have hstep1 : ∀ r ∈ Finset.Icc 1 n,
      (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ((∫ z : Ω × Ω,
                gaussianConv σ (borelSmoothing p η Bset) (combSum A.X A.Y (insert i S) z)
                  ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                gaussianConv σ (borelSmoothing p η Bset) (combSum A.X A.Y S z)
                  ∂(A.μ.prod A.μ)))
      = (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            (((∫ z : Ω × Ω,
                linMdDeriv σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                linMdDeriv σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ))) +
              ((∫ z : Ω × Ω,
                taylorRem σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                taylorRem σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) := by
    intro r _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have hi : i ∉ S := by
      have hsub := (Finset.mem_powersetCard.mp hS).1
      intro hiS
      exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
    exact integral_combSum_insert_sub_eq_taylor A hσ hη Bset i S hi
  simp only [interpW] at hstep1 ⊢
  rw [Finset.sum_congr rfl hstep1]
  simp only [Finset.sum_add_distrib, mul_add]

lemma linearPart_deriv_rearrange
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
      interpW n r *
        ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ((∫ z : Ω × Ω,
              linMdDeriv σ (borelSmoothing p η Bset) k
                (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
            (∫ z : Ω × Ω,
              linMdDeriv σ (borelSmoothing p η Bset) k
                (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) =
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hi : i ∉ S := by
    have hsub := (Finset.mem_powersetCard.mp hS).1
    intro hiS
    exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
  exact integral_linMdDeriv_X_sub_Y_leaveOut_eq A hσ hη Bset i S hi

lemma integrationByParts_bound
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    |(∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.X ω) ∂A.μ) -
      (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.Y ω) ∂A.μ)| ≤
      (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) +
        Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) +
        Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by
  classical
  have hsplit := integral_combSum_telescoping_split A hσ hη Bset
  have hlin := linearPart_deriv_rearrange A hσ hη Bset
  have hdecomp := linearPart_decomp A hσ hη Bset
  rw [hsplit, hlin, hdecomp]
  set Averaged : ℝ :=
    (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
      interpW n r *
        ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
              ∫ z : Ω × Ω,
                mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                  ∂(A.μ.prod A.μ)) with hAveraged
  set PairTerm : ℕ → ℝ := fun ℓ =>
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
      interpW n r *
        ∫ z : Ω × Ω,
          ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
            (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
            ∂(A.μ.prod A.μ) with hPairTerm
  set Rem : ℝ :=
    (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
      interpW n r *
        ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ((∫ z : Ω × Ω,
              taylorRem σ (borelSmoothing p η Bset) k
                (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
            (∫ z : Ω × Ω,
              taylorRem σ (borelSmoothing p η Bset) k
                (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) with hRem
  rw [sum_Icc_split A.hm PairTerm]
  have hlow : (∑ ℓ ∈ Finset.Icc 1 m, PairTerm ℓ) = 0 := by
    apply Finset.sum_eq_zero
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓm : ℓ ≤ m := (Finset.mem_Icc.mp hℓ).2
    have h0 := pairTerm_zero_of_degree_le_m A hσ hη Bset hℓ1 hℓm
    dsimp only [PairTerm]
    exact h0
  rw [hlow, zero_add]
  have hA : |Averaged| ≤ Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) := by
    rw [hAveraged]
    simpa only [interpW] using abs_averaged_part_le A hσ hη Bset
  have hP : |∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ| ≤
      Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by
    have h0 := pair_high_degree_bound A kell hkell hσ hη Bset
    rw [hPairTerm]
    exact h0
  have hR : |Rem| ≤ (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) := by
    rw [hRem]
    simpa only [interpW] using abs_remainder_part_le A hσ hη Bset
  calc
    |(Averaged + ∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ) + Rem|
        ≤ |Averaged + ∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ| + |Rem| := abs_add_le _ _
    _ ≤ (|Averaged| + |∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ|) + |Rem| := by
          linarith [abs_add_le Averaged (∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ)]
    _ ≤ Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) +
          Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell +
          (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) := by
          linarith [hA, hP, hR]
    _ = (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) +
          Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) +
          Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by ring

lemma pNorm_eq_rpow_sum {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x : Vec d) :
    pNorm p x = (∑ j : Fin d, |x j| ^ p.toReal) ^ (1 / p.toReal) := by
  have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp_ne_zero : p ≠ 0 := by
    intro hzero
    rw [hzero] at hle1
    simp at hle1
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp
  unfold pNorm
  have h := PiLp.norm_eq_sum (p := p) hr0
    (WithLp.toLp p x : PiLp p (fun _ : Fin d => ℝ))
  simpa [Real.norm_eq_abs] using h

lemma pNorm_le_norm2_of_two_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : (2 : ℝ≥0∞) ≤ p) (x : Vec d) :
    pNorm p x ≤ norm2 x := by
  by_cases hp : p = ⊤
  · subst p
    have hpin : pNorm ⊤ x = ‖x‖ := by
      simp only [pNorm]
      exact PiLp.norm_toLp x
    rw [hpin]
    rw [pi_norm_le_iff_of_nonneg (norm2_nonneg x)]
    intro j
    rw [Real.norm_eq_abs]
    exact abs_coord_le_norm2 x j
  · let r : ℝ := p.toReal
    have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hr2 : 2 ≤ r := by
      dsimp [r]
      have h := ENNReal.toReal_mono (a := (2 : ℝ≥0∞)) (b := p) hp hp2
      simpa using h
    have hr0 : 0 < r := by linarith
    have hform : pNorm p x = (∑ j : Fin d, |x j| ^ r) ^ (1 / r) := by
      simpa [r] using pNorm_eq_rpow_sum hp x
    rw [hform]
    let S : ℝ := norm2 x
    have hS0 : 0 ≤ S := norm2_nonneg x
    by_cases hS : S = 0
    · have hx0 : x = 0 := by
        have : norm2 x = 0 := hS
        exact (pNorm_eq_zero_iff (2 : ℝ≥0∞) x).mp (by simpa [norm2] using this)
      subst hx0
      have hpzero : pNorm p 0 = 0 := (pNorm_eq_zero_iff p (0 : Vec d)).mpr rfl
      have hnzero : norm2 0 = 0 := (pNorm_eq_zero_iff (2 : ℝ≥0∞) (0 : Vec d)).mpr rfl
      rw [← hform, hpzero, hnzero]
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
      have hSsq : S ^ 2 = ∑ j : Fin d, x j ^ 2 := by
        dsimp [S]
        rw [norm2_eq_sqrt_sum_sq]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (x j))]
      have hterm : ∀ j : Fin d, |x j| ^ r ≤ x j ^ 2 * S ^ (r - 2) := by
        intro j
        have hle : |x j| ≤ S := by
          dsimp [S]
          exact abs_coord_le_norm2 x j
        have hsplit : |x j| ^ r = x j ^ 2 * |x j| ^ (r - 2) := by
          have h2 : (2 : ℝ) + (r - 2) = r := by ring
          calc
            |x j| ^ r = |x j| ^ (2 + (r - 2)) := by rw [h2]
            _ = |x j| ^ (2 : ℝ) * |x j| ^ (r - 2) :=
                Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by linarith)
            _ = x j ^ 2 * |x j| ^ (r - 2) := by
                rw [Real.rpow_two, sq_abs]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)) (sq_nonneg _)
      have hsum : (∑ j : Fin d, |x j| ^ r) ≤ S ^ r := by
        calc
          (∑ j : Fin d, |x j| ^ r) ≤ ∑ j : Fin d, x j ^ 2 * S ^ (r - 2) :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = (∑ j : Fin d, x j ^ 2) * S ^ (r - 2) := by
              rw [Finset.sum_mul]
          _ = S ^ 2 * S ^ (r - 2) := by rw [← hSsq]
          _ = S ^ (2 + (r - 2)) := by
              rw [Real.rpow_add_of_nonneg hS0 (by norm_num) (by linarith)]
              rw [Real.rpow_two]
          _ = S ^ r := by
              congr 1
              ring
      have hsum0 : 0 ≤ ∑ j : Fin d, |x j| ^ r :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
      have hpow := Real.rpow_le_rpow hsum0 hsum (one_div_pos.mpr hr0).le
      have hSrt : (S ^ r) ^ (1 / r) = S := by
        rw [← Real.rpow_mul hSpos.le]
        have hrne : r ≠ 0 := ne_of_gt hr0
        have : r * (1 / r) = 1 := by field_simp
        rw [this, Real.rpow_one]
      rwa [hSrt] at hpow

lemma pNorm_le_dim_mul_norm2_of_lt_two {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : p < 2) (x : Vec d) :
    pNorm p x ≤ (d : ℝ) ^ (1 / p.toReal - 1 / 2) * norm2 x := by
  have hp_top : p ≠ ⊤ := by
    intro h
    rw [h] at hp2
    exact (not_lt_of_ge le_top) hp2
  let r : ℝ := p.toReal
  have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hr1 : 1 ≤ r := by
    dsimp [r]
    have h := ENNReal.toReal_mono (a := (1 : ℝ≥0∞)) (b := p) hp_top hle1
    simpa using h
  have hr2 : r < 2 := by
    dsimp [r]
    have h := ENNReal.toReal_strict_mono (a := p) (b := (2 : ℝ≥0∞)) (by norm_num) hp2
    simpa using h
  have hr0 : 0 < r := by linarith
  have hform : pNorm p x = (∑ j : Fin d, |x j| ^ r) ^ (1 / r) := by
    simpa [r] using pNorm_eq_rpow_sum hp_top x
  rw [hform]
  let S : ℝ := norm2 x
  have hS0 : 0 ≤ S := norm2_nonneg x
  by_cases hS : S = 0
  · have hx0 : x = 0 := by
      have : norm2 x = 0 := hS
      exact (pNorm_eq_zero_iff (2 : ℝ≥0∞) x).mp (by simpa [norm2] using this)
    subst hx0
    have hpzero : pNorm p 0 = 0 := (pNorm_eq_zero_iff p (0 : Vec d)).mpr rfl
    have hnzero : norm2 0 = 0 := (pNorm_eq_zero_iff (2 : ℝ≥0∞) (0 : Vec d)).mpr rfl
    rw [← hform, hpzero, hnzero, mul_zero]
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    let ph : ℝ := 2 / r
    let q : ℝ := 2 / (2 - r)
    have hph_gt1 : 1 < ph := by
      dsimp [ph]
      rw [one_lt_div hr0]
      linarith
    have hpq : ph.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hph_gt1, ?_⟩
      dsimp [ph, q]
      have h2r : 2 - r ≠ 0 := by linarith
      field_simp [hr0.ne', h2r]
      ring
    have hhold := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
      (f := fun j : Fin d => |x j| ^ r) (g := fun _ : Fin d => (1 : ℝ)) hpq
    have hL : (∑ j : Fin d, |(|x j| ^ r)| ^ ph) ^ (1 / ph) =
        (∑ j : Fin d, |x j| ^ 2) ^ (r / 2) := by
      have h1ph : 1 / ph = r / 2 := by
        dsimp [ph]
        field_simp [hr0.ne']
      rw [h1ph]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [← Real.rpow_mul (abs_nonneg _)]
      have h2 : r * ph = 2 := by
        dsimp [ph]
        field_simp [hr0.ne']
      rw [h2, Real.rpow_two, sq_abs]
    have hR : (∑ _j : Fin d, |(1 : ℝ)| ^ q) ^ (1 / q) = (d : ℝ) ^ (1 / q) := by
      simp
    rw [hL, hR] at hhold
    have hprod : (∑ j : Fin d, |x j| ^ 2) = S ^ 2 := by
      dsimp [S]
      rw [norm2_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (x j))]
      apply Finset.sum_congr rfl
      intro j _
      rw [sq_abs]
    have hS_r : (S ^ 2) ^ (r / 2) = S ^ r := by
      rw [← Real.rpow_two S, ← Real.rpow_mul hS0]
      congr 1
      ring
    have hsum_le : (∑ j : Fin d, |x j| ^ r) ≤ S ^ r * (d : ℝ) ^ (1 / q) := by
      calc
        (∑ j : Fin d, |x j| ^ r) = ∑ j : Fin d, |x j| ^ r * 1 := by simp
        _ ≤ (∑ j : Fin d, |x j| ^ 2) ^ (r / 2) * (d : ℝ) ^ (1 / q) := hhold
        _ = (S ^ 2) ^ (r / 2) * (d : ℝ) ^ (1 / q) := by rw [hprod]
        _ = S ^ r * (d : ℝ) ^ (1 / q) := by rw [hS_r]
    have hsum0 : 0 ≤ ∑ j : Fin d, |x j| ^ r :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow hsum0 hsum_le (one_div_pos.mpr hr0).le
    have hright : (S ^ r * (d : ℝ) ^ (1 / q)) ^ (1 / r) =
        (d : ℝ) ^ (1 / r - 1 / 2) * S := by
      rw [Real.mul_rpow (Real.rpow_nonneg hS0 _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)]
      rw [← Real.rpow_mul hS0, ← Real.rpow_mul (Nat.cast_nonneg d)]
      have h1 : r * (1 / r) = 1 := by field_simp [hr0.ne']
      have h2 : (1 / q) * (1 / r) = 1 / r - 1 / 2 := by
        dsimp [q]
        have h2r : 2 - r ≠ 0 := by linarith
        field_simp [hr0.ne', h2r]
      rw [h1, h2, Real.rpow_one, mul_comm]
    rw [hright] at hpow
    exact hpow

section GaussianTail

noncomputable section

/-- Cattaneo, Feng, and Titi (2025), Lemma SA.4: the mean of the `ℓ^p` norm of a
standard Gaussian vector is bounded by the corresponding dimension-dependent constant. -/
axiom gaussian_pNorm_mean_bound {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∫ z : Vec d, pNorm p z ∂(stdGaussian d)) ≤
      if p = ⊤ then Real.sqrt (2 * Real.log (2 * (d : ℝ)))
      else Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal)

/-- Gaussian concentration for Lipschitz functions (Boucheron, Lugosi, and Massart 2013,
Theorem 5.6), in the upper-tail form used in the proof of Lemma F.3. -/
axiom gaussian_concentration_ge {d : ℕ} (F : Vec d → ℝ) (L u : ℝ)
    (hL : 0 ≤ L) (hF_cont : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ L * norm2 (x - y))
    (hF_int : Integrable F (stdGaussian d)) (hu : 0 ≤ u) :
    (stdGaussian d).real
      {z : Vec d | (∫ w, F w ∂(stdGaussian d)) + L * u ≤ F z} ≤
        Real.exp (-(u ^ 2) / 2)

def pNormLipschitzConst (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ℝ :=
  if (2 : ℝ≥0∞) ≤ p then 1 else (d : ℝ) ^ (1 / p.toReal - 1 / 2)

lemma pNormLipschitzConst_nonneg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    0 ≤ pNormLipschitzConst d p := by
  unfold pNormLipschitzConst
  split_ifs
  · norm_num
  · exact Real.rpow_nonneg (Nat.cast_nonneg d) _

lemma pNorm_le_const_mul_norm2 {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Vec d) :
    pNorm p x ≤ pNormLipschitzConst d p * norm2 x := by
  unfold pNormLipschitzConst
  by_cases hp2 : (2 : ℝ≥0∞) ≤ p
  · rw [if_pos hp2, one_mul]
    exact pNorm_le_norm2_of_two_le p hp2 x
  · rw [if_neg hp2]
    have hlt : p < 2 := lt_of_not_ge hp2
    exact pNorm_le_dim_mul_norm2_of_lt_two p hlt x

lemma abs_pNorm_sub_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : Vec d) :
    |pNorm p x - pNorm p y| ≤ pNorm p (x - y) := by
  have hxy : pNorm p x - pNorm p y ≤ pNorm p (x - y) := by
    have htri := pNorm_triangle p (x - y) y
    have hsum : (x - y) + y = x := by abel
    rw [hsum] at htri
    linarith
  have hyx : pNorm p y - pNorm p x ≤ pNorm p (x - y) := by
    have htri := pNorm_triangle p (y - x) x
    have hsum : (y - x) + x = y := by abel
    have hneg : y - x = -(x - y) := by abel
    rw [hsum, hneg, pNorm_neg] at htri
    linarith
  exact abs_sub_le_iff.mpr ⟨hxy, hyx⟩

lemma abs_pNorm_sub_le_const_mul_norm2 {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x y : Vec d) :
    |pNorm p x - pNorm p y| ≤ pNormLipschitzConst d p * norm2 (x - y) :=
  (abs_pNorm_sub_le p x y).trans (pNorm_le_const_mul_norm2 p (x - y))

lemma norm2_le_sum_abs {d : ℕ} (x : Vec d) :
    norm2 x ≤ ∑ j : Fin d, |x j| := by
  rw [norm2_eq_sqrt_sum_sq]
  set S : ℝ := ∑ j : Fin d, |x j|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  rw [← Real.sqrt_sq hS0]
  apply Real.sqrt_le_sqrt
  calc
    (∑ j : Fin d, x j ^ 2) = ∑ j : Fin d, |x j| ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sq_abs]
    _ = ∑ i : Fin d, |x i| * |x i| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sq]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |x i| * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum
        (fun j _ => mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
        (Finset.mem_univ i)
    _ = S * S := by
      rw [Finset.sum_mul_sum]
    _ = S ^ 2 := (sq S).symm

lemma multHermite_basis_one {d : ℕ} (j : Fin d) (z : Vec d) :
    multHermite (Function.update (fun _ : Fin d => 0) j 1) z = z j := by
  unfold multHermite
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [Function.update, hermiteReal, Polynomial.hermite_one]
  · intro k _ hkj
    simp [Function.update, hkj, hermiteReal, Polynomial.hermite_zero]

lemma integrable_norm2_stdGaussian {d : ℕ} :
    Integrable (fun z : Vec d => norm2 z) (stdGaussian d) := by
  have hcoord : ∀ j : Fin d, Integrable (fun z : Vec d => |z j|) (stdGaussian d) := by
    intro j
    have hzj : Integrable (fun z : Vec d => z j) (stdGaussian d) := by
      have h := integrable_multHermite_stdGaussian (d := d)
        (Function.update (fun _ : Fin d => 0) j 1)
      simpa [multHermite_basis_one] using h
    exact hzj.norm
  have hsum : Integrable (fun z : Vec d => ∑ j : Fin d, |z j|) (stdGaussian d) :=
    integrable_finset_sum Finset.univ fun j _ => hcoord j
  refine hsum.mono' (continuous_pNorm (d := d) (2 : ℝ≥0∞)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (norm2_nonneg z)]
  exact norm2_le_sum_abs z

lemma integrable_pNorm_stdGaussian {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Integrable (fun z : Vec d => pNorm p z) (stdGaussian d) := by
  have hdom := (integrable_norm2_stdGaussian (d := d)).const_mul (pNormLipschitzConst d p)
  refine hdom.mono' (continuous_pNorm p).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (pNorm_nonneg p z)]
  exact pNorm_le_const_mul_norm2 p z

lemma phi_eq_phi_zero_add {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    phi p d t = phi p d 0 + pNormLipschitzConst d p * t := by
  by_cases htop : p = ⊤
  · subst p
    simp [phi, pNormLipschitzConst]
  · by_cases hlt : p < 2
    · have hnot2 : ¬ (2 : ℝ≥0∞) ≤ p := not_le.mpr hlt
      simp [phi, pNormLipschitzConst, htop, hlt, hnot2]
    · have h2 : (2 : ℝ≥0∞) ≤ p := le_of_not_gt hlt
      simp [phi, pNormLipschitzConst, htop, hlt, h2]

lemma phi_pos {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    0 < phi p d t := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hpTop : p = ⊤
  · rw [phi, if_pos hpTop]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog : 0 < Real.log (2 * (d : ℝ)) := by
      apply Real.log_pos
      nlinarith
    have hsqrt : 0 < Real.sqrt (2 * Real.log (2 * (d : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    linarith
  · by_cases hp2 : p < 2
    · rw [phi, if_neg hpTop, if_pos hp2]
      have hp_ne_zero : p ≠ 0 := by
        intro hzero
        have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
        rw [hzero] at hle1
        simp at hle1
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hpTop
      have hsqrt : 0 < Real.sqrt p.toReal := Real.sqrt_pos.mpr hp0
      have hdpow : 0 < (d : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hdR _
      have hfirst : 0 < Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) :=
        mul_pos hsqrt hdpow
      have hC : 0 < (d : ℝ) ^ (1 / p.toReal - 1 / 2) := Real.rpow_pos_of_pos hdR _
      nlinarith
    · rw [phi, if_neg hpTop, if_neg hp2]
      have hp_ne_zero : p ≠ 0 := by
        intro hzero
        have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
        rw [hzero] at hle1
        simp at hle1
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hpTop
      have hsqrt : 0 < Real.sqrt p.toReal := Real.sqrt_pos.mpr hp0
      have hdpow : 0 < (d : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hdR _
      have hfirst : 0 < Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) :=
        mul_pos hsqrt hdpow
      linarith

lemma gaussian_pNorm_tail_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hd : 0 < d)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian d).real {z : Vec d | phi p d t ≤ pNorm p z} ≤
      Real.exp (-(t ^ 2) / 2) := by
  have hmean := gaussian_pNorm_mean_bound (d := d) p
  have hconc := gaussian_concentration_ge (d := d) (fun z => pNorm p z)
    (pNormLipschitzConst d p) t (pNormLipschitzConst_nonneg p)
    (continuous_pNorm p) (abs_pNorm_sub_le_const_mul_norm2 p)
    (integrable_pNorm_stdGaussian p) ht
  have hphi0 : phi p d 0 =
      if p = ⊤ then Real.sqrt (2 * Real.log (2 * (d : ℝ)))
      else Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) := by
    unfold phi
    split_ifs <;> ring
  have hsubset : {z : Vec d | phi p d t ≤ pNorm p z} ⊆
      {z : Vec d | (∫ w, pNorm p w ∂(stdGaussian d)) +
        pNormLipschitzConst d p * t ≤ pNorm p z} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    have hmean0 : (∫ w, pNorm p w ∂(stdGaussian d)) ≤ phi p d 0 := by
      rw [hphi0]
      exact hmean
    have hphi := phi_eq_phi_zero_add (d := d) p t
    nlinarith
  exact (measureReal_mono hsubset (h₂ := measure_ne_top _ _)).trans hconc

lemma lemma_F3 {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hd : 0 < d)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian d).real {z : Vec d | phi p d t < pNorm p z} ≤
      Real.exp (-(t ^ 2) / 2) := by
  refine (measureReal_mono ?_ (h₂ := measure_ne_top _ _)).trans
    (gaussian_pNorm_tail_le p hd ht)
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  exact le_of_lt hz

end

end GaussianTail

section BorelApproximation

noncomputable section

lemma measurable_randomSum {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) :
    Measurable (randomSum X) := by
  unfold randomSum
  exact Finset.measurable_sum Finset.univ fun i _ => hX i

lemma integral_indicator_comp_eq_map_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (∫ x, s.indicator (fun _ => (1 : ℝ)) (f x) ∂μ) = (μ.map f).real s := by
  calc
    (∫ x, s.indicator (fun _ => (1 : ℝ)) (f x) ∂μ)
        = ∫ x, (f ⁻¹' s).indicator (fun _ => (1 : ℝ)) x ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : f x ∈ s <;> simp [Set.indicator, hx]
    _ = μ.real (f ⁻¹' s) := integral_indicator_one (hf hs)
    _ = (μ.map f).real s := (map_measureReal_apply hf hs).symm

lemma integrable_indicator_one_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ => (1 : ℝ))) μ := by
  refine Integrable.of_bound (measurable_const.indicator hs).aestronglyMeasurable 1 ?_
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [hx]

lemma lemma_F4 {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    {Bset : Set (Vec d)} (hB : MeasurableSet Bset) :
    (A.μ.map (randomSum A.X)).real Bset ≤
      (A.μ.map (randomSum A.Y)).real (thickening p (3 * η) Bset) +
        2 * Real.exp (-(t ^ 2) / 2) +
        (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k / η ^ (k + γ) +
        Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
        Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell := by
  classical
  let μ := A.μ
  haveI : IsProbabilityMeasure μ := A.prob
  let φ : ℝ := phi p d t
  have hφpos : 0 < φ := phi_pos p A.hd ht.le
  let σ : ℝ := η / φ
  have hσpos : 0 < σ := div_pos hη hφpos
  let g : Vec d → ℝ := borelSmoothing p η Bset
  let ε : ℝ := gaussianEps d p η σ
  let SX : Ω → Vec d := randomSum A.X
  let SY : Ω → Vec d := randomSum A.Y
  let indX : Ω → ℝ := fun ω => Bset.indicator (fun _ => (1 : ℝ)) (SX ω)
  let indY : Ω → ℝ := fun ω =>
    (thickening p (3 * η) Bset).indicator (fun _ => (1 : ℝ)) (SY ω)
  let fX : Ω → ℝ := fun ω => gaussianConv σ g (SX ω)
  let fY : Ω → ℝ := fun ω => gaussianConv σ g (SY ω)
  have hSX : Measurable SX := measurable_randomSum A.measX
  have hSY : Measurable SY := measurable_randomSum A.measY
  have hthick : MeasurableSet (thickening p (3 * η) Bset) :=
    (isOpen_thickening p (3 * η) Bset).measurableSet
  have hfX_int : Integrable fX μ :=
    integrable_gaussianConv_borelSmoothing_comp hσpos hη.le Bset SX hSX
  have hfY_int : Integrable fY μ :=
    integrable_gaussianConv_borelSmoothing_comp hσpos hη.le Bset SY hSY
  have hIX_int : Integrable indX μ := by
    have h := integrable_indicator_one_prob (μ := μ) (s := SX ⁻¹' Bset) (hSX hB)
    simpa [indX, Set.indicator] using h
  have hIY_int : Integrable indY μ := by
    have h := integrable_indicator_one_prob (μ := μ)
      (s := SY ⁻¹' thickening p (3 * η) Bset) (hSY hthick)
    simpa [indY, Set.indicator] using h
  have hlow_int : (1 - ε) * (∫ ω, indX ω ∂μ) ≤ ∫ ω, fX ω ∂μ := by
    have h := integral_mono (hIX_int.const_mul (1 - ε)) hfX_int
      (fun ω => (gaussianConv_bounds p hσpos hη Bset (SX ω)).1)
    rw [integral_const_mul] at h
    simpa [ε, indX, fX, g] using h
  have hup_int : (∫ ω, fY ω ∂μ) ≤
      ε + (1 - ε) * (∫ ω, indY ω ∂μ) := by
    have hsum_int : Integrable (fun ω => ε + (1 - ε) * indY ω) μ :=
      (integrable_const ε).add (hIY_int.const_mul (1 - ε))
    have h := integral_mono hfY_int hsum_int
      (fun ω => (gaussianConv_bounds p hσpos hη Bset (SY ω)).2)
    calc
      (∫ ω, fY ω ∂μ) ≤ ∫ ω, (ε + (1 - ε) * indY ω) ∂μ := h
      _ = (∫ ω, ε ∂μ) + ∫ ω, (1 - ε) * indY ω ∂μ := by
            rw [integral_add (integrable_const ε) (hIY_int.const_mul (1 - ε))]
      _ = ε + (1 - ε) * (∫ ω, indY ω ∂μ) := by
            rw [integral_const_mul]
            simp [integral_const, probReal_univ]
  have hIX_eq : (∫ ω, indX ω ∂μ) = (μ.map SX).real Bset := by
    simpa [indX, SX] using integral_indicator_comp_eq_map_real μ hSX hB
  have hIY_eq : (∫ ω, indY ω ∂μ) =
      (μ.map SY).real (thickening p (3 * η) Bset) := by
    simpa [indY, SY] using integral_indicator_comp_eq_map_real μ hSY hthick
  let R : ℝ :=
    (n : ℝ) * betaBar μ p A.X A.Y k γ / (σ ^ k * η ^ γ) +
      Delta n d k (deltaBar μ A.X A.Y) (1 / σ) +
      Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell
  have hF2 : (∫ ω, fX ω ∂μ) - (∫ ω, fY ω ∂μ) ≤ R := by
    have h := integrationByParts_bound A kell hkell hσpos hη Bset
    have hle : (∫ ω, fX ω ∂μ) - (∫ ω, fY ω ∂μ) ≤
        |(∫ ω, fX ω ∂μ) - (∫ ω, fY ω ∂μ)| := le_abs_self _
    exact hle.trans (by simpa [μ, fX, fY, SX, SY, g, R] using h)
  have hε0 : 0 ≤ ε := gaussianEps_nonneg (d := d) p η σ
  have hIX_nonneg : 0 ≤ ∫ ω, indX ω ∂μ :=
    integral_nonneg fun ω => by
      by_cases hω : SX ω ∈ Bset <;> simp [indX, Set.indicator, hω]
  have hIY_nonneg : 0 ≤ ∫ ω, indY ω ∂μ :=
    integral_nonneg fun ω => by
      by_cases hω : SY ω ∈ thickening p (3 * η) Bset <;>
        simp [indY, Set.indicator, hω]
  have hIX_le_one : (∫ ω, indX ω ∂μ) ≤ 1 := by
    rw [hIX_eq]
    exact measureReal_le_one
  have hIX_bound : (∫ ω, indX ω ∂μ) ≤ (∫ ω, fX ω ∂μ) + ε := by
    calc
      (∫ ω, indX ω ∂μ)
          = (1 - ε) * (∫ ω, indX ω ∂μ) + ε * (∫ ω, indX ω ∂μ) := by ring
      _ ≤ (∫ ω, fX ω ∂μ) + ε * 1 :=
            add_le_add hlow_int (mul_le_mul_of_nonneg_left hIX_le_one hε0)
      _ = (∫ ω, fX ω ∂μ) + ε := by ring
  have hIY_drop : (1 - ε) * (∫ ω, indY ω ∂μ) ≤ (∫ ω, indY ω ∂μ) := by
    nlinarith
  have hfY_bound : (∫ ω, fY ω ∂μ) ≤ ε + (∫ ω, indY ω ∂μ) := by
    linarith
  have hfX_bound : (∫ ω, fX ω ∂μ) ≤ (∫ ω, fY ω ∂μ) + R := by
    linarith
  have hbase : (∫ ω, indX ω ∂μ) ≤
      (∫ ω, indY ω ∂μ) + 2 * ε + R := by
    linarith
  have hratio : η / σ = φ := by
    dsimp [σ]
    field_simp [hη.ne', hφpos.ne']
  have hε_le : ε ≤ Real.exp (-(t ^ 2) / 2) := by
    unfold ε gaussianEps
    rw [hratio]
    exact gaussian_pNorm_tail_le p A.hd ht.le
  have htwo_eps : 2 * ε ≤ 2 * Real.exp (-(t ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hε_le (by norm_num)
  have hbase' : (∫ ω, indX ω ∂μ) ≤
      (∫ ω, indY ω ∂μ) + 2 * Real.exp (-(t ^ 2) / 2) + R := by
    linarith
  have hinvσ : 1 / σ = φ / η := by
    dsimp [σ]
    field_simp [hη.ne', hφpos.ne']
  have hden : σ ^ k * η ^ γ = η ^ ((k : ℝ) + γ) / φ ^ k := by
    change (η / φ) ^ k * η ^ γ = η ^ ((k : ℝ) + γ) / φ ^ k
    rw [div_pow, div_mul_eq_mul_div, Real.rpow_add hη (k : ℝ) γ]
    simp only [Real.rpow_natCast]
  have hrpow_ne : η ^ ((k : ℝ) + γ) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  have hφpow_ne : φ ^ k ≠ 0 := pow_ne_zero k hφpos.ne'
  have hterm1 :
      (n : ℝ) * betaBar μ p A.X A.Y k γ / (σ ^ k * η ^ γ) =
        (n : ℝ) * betaBar μ p A.X A.Y k γ * φ ^ k / η ^ (k + γ) := by
    rw [hden]
    field_simp [hφpow_ne, hrpow_ne]
  have hR_eq : R = (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k /
        η ^ (k + γ) +
      Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
      Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell := by
    dsimp [μ] at hterm1 ⊢
    dsimp [R]
    rw [hterm1, hinvσ]
  rw [hIX_eq, hIY_eq, hR_eq] at hbase'
  simpa [SX, SY, μ, φ, add_assoc] using hbase'

end

end BorelApproximation

section StrassenAndTheorem

noncomputable section

/-- Strassen's coupling theorem in the form of Pollard (2002), Section 10.3, Theorem 8:
uniform control by closed `ℓ^p` enlargements yields a coupling whose `ℓ^p` distance is
at most the given enlargement radius with probability at least `1 - ε`. -/
axiom strassen_enlargement_coupling {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (μ ν : Measure (Vec d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set (Vec d), MeasurableSet A →
      μ.real A ≤ ν.real {x : Vec d | ∃ y ∈ A, pNorm p (x - y) ≤ δ} + ε) :
    ∃ κ : Measure (Vec d × Vec d), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = μ ∧ κ.map Prod.snd = ν ∧
      κ.real {z : Vec d × Vec d | δ ≤ pNorm p (z.2 - z.1)} ≤ ε

lemma Delta_nonneg (n d k : ℕ) (δbar : (Fin d → ℕ) → ℝ) (s : ℝ) :
    0 ≤ Delta n d k δbar s := by
  unfold Delta
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by norm_num)) (Real.sqrt_nonneg _)

lemma Gamma_nonneg {n d k m : ℕ} {γ s η : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Fin n → Ω → Vec d) (kell : ℕ → ℕ)
    (hs : 0 ≤ s) (hη : 0 < η) (hγ : 0 ≤ γ) :
    0 ≤ Gamma n d k m γ s η p μ X Y kell := by
  unfold Gamma
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro ℓ _
  have hηγ : 0 < η ^ γ := Real.rpow_pos_of_pos hη γ
  have hden : 0 < 2 * η ^ γ := by positivity
  have hpow : 0 ≤ (2 * s) ^ (ℓ + kell ℓ) :=
    pow_nonneg (by linarith) _
  have hcoef : 0 ≤ (2 * s) ^ (ℓ + kell ℓ) / (2 * η ^ γ) :=
    div_nonneg hpow hden.le
  have hbeta : 0 ≤ betaBar μ p X Y (kell ℓ) γ + beta μ p (X i) (Y i) (kell ℓ) γ :=
    add_nonneg (betaBar_nonneg μ p X Y (kell ℓ) hγ)
      (beta_nonneg μ p (X i) (Y i) (kell ℓ) hγ)
  exact mul_nonneg (mul_nonneg hcoef hbeta) (Real.sqrt_nonneg _)

lemma coupling_bound_nonneg {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    0 ≤ 2 * Real.exp (-(t ^ 2) / 2) +
      (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k / η ^ (k + γ) +
      Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
      Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell := by
  have hφpos : 0 < phi p d t := phi_pos p A.hd ht.le
  have hφ0 : 0 ≤ phi p d t := hφpos.le
  have hηpow : 0 < η ^ (k + γ) := Real.rpow_pos_of_pos hη _
  have hbeta0 : 0 ≤ betaBar A.μ p A.X A.Y k γ :=
    betaBar_nonneg A.μ p A.X A.Y k A.hgamma0.le
  have hterm1 : 0 ≤ (n : ℝ) * betaBar A.μ p A.X A.Y k γ *
      (phi p d t) ^ k / η ^ (k + γ) := by
    have hnum : 0 ≤ (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hbeta0) (pow_nonneg hφ0 k)
    exact div_nonneg hnum hηpow.le
  have hDelta : 0 ≤ Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) :=
    Delta_nonneg n d k _ _
  have hGamma : 0 ≤ Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell :=
    Gamma_nonneg A.μ A.X A.Y kell (div_nonneg hφ0 hη.le) hη A.hgamma0.le
  have hexp : 0 ≤ 2 * Real.exp (-(t ^ 2) / 2) := mul_nonneg (by norm_num) (Real.exp_nonneg _)
  linarith

theorem theorem_2_2 {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    (t η : ℝ) (ht : 0 < t) (hη : 0 < η) :
    ∃ κ : Measure (Vec d × Vec d), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = A.μ.map (randomSum A.X) ∧
      κ.map Prod.snd = A.μ.map (randomSum A.Y) ∧
      κ.real {z : Vec d × Vec d | 3 * η < pNorm p (z.2 - z.1)} ≤
        2 * Real.exp (-(t ^ 2) / 2) +
          (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k / η ^ (k + γ) +
          Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
          Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell := by
  classical
  haveI : IsProbabilityMeasure A.μ := A.prob
  let μX : Measure (Vec d) := A.μ.map (randomSum A.X)
  let μY : Measure (Vec d) := A.μ.map (randomSum A.Y)
  have hSX : Measurable (randomSum A.X) := measurable_randomSum A.measX
  have hSY : Measurable (randomSum A.Y) := measurable_randomSum A.measY
  haveI : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map hSX.aemeasurable
  haveI : IsProbabilityMeasure μY := Measure.isProbabilityMeasure_map hSY.aemeasurable
  let δ : ℝ := 3 * η
  let ε : ℝ := 2 * Real.exp (-(t ^ 2) / 2) +
    (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k / η ^ (k + γ) +
    Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
    Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    linarith
  have hε0 : 0 ≤ ε := coupling_bound_nonneg A kell ht hη
  have hhyp : ∀ B : Set (Vec d), MeasurableSet B →
      μX.real B ≤ μY.real {x : Vec d | ∃ y ∈ B, pNorm p (x - y) ≤ δ} + ε := by
    intro B hB
    have hF4 := lemma_F4 A kell hkell ht hη hB
    have hsubset : thickening p δ B ⊆
        {x : Vec d | ∃ y ∈ B, pNorm p (x - y) ≤ δ} := by
      intro x hx
      rcases hx with ⟨y, hy, hxy⟩
      exact ⟨y, hy, hxy.le⟩
    have hmono : μY.real (thickening p δ B) ≤
        μY.real {x : Vec d | ∃ y ∈ B, pNorm p (x - y) ≤ δ} :=
      measureReal_mono hsubset (h₂ := measure_ne_top _ _)
    have hF4' : μX.real B ≤ μY.real (thickening p δ B) + ε := by
      simpa [μX, μY, δ, ε, add_assoc] using hF4
    linarith
  have hcouple := strassen_enlargement_coupling p hδ0 hε0 μX μY hhyp
  rcases hcouple with ⟨κ, hκprob, hfst, hsnd, hdist⟩
  refine ⟨κ, hκprob, ?_, ?_, ?_⟩
  · simpa [μX] using hfst
  · simpa [μY] using hsnd
  · have hsubset : {z : Vec d × Vec d | 3 * η < pNorm p (z.2 - z.1)} ⊆
        {z : Vec d × Vec d | δ ≤ pNorm p (z.2 - z.1)} := by
      intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      dsimp [δ]
      exact le_of_lt hz
    have hmono := measureReal_mono (μ := κ) hsubset (h₂ := measure_ne_top _ _)
    exact hmono.trans (by simpa [ε] using hdist)

end

end StrassenAndTheorem

end

end HigherOrderYurinskii
