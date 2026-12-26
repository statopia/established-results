import RidgeStieltjes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix Uniformity
open Matrix

namespace RidgeRMT

noncomputable def stieltjesDomain : Set ℂ := {z : ℂ | 0 < z.re}

lemma isOpen_stieltjesDomain : IsOpen stieltjesDomain := by
  simpa [stieltjesDomain] using isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ))
    Complex.continuous_re

lemma convex_stieltjesDomain : Convex ℝ stieltjesDomain := by
  have hlin : IsLinearMap ℝ Complex.re :=
    { map_add := fun x y => rfl
      map_smul := by
        intro c x
        simp [Complex.real_smul, Complex.mul_re] }
  simpa [stieltjesDomain] using
    (convex_halfSpace_gt (f := Complex.re) hlin (0 : ℝ))

noncomputable def complexSampleResolvent {p n : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (cplxMat (sampleCovariance X) + z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹

noncomputable def complexRidgeK {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) : ℂ :=
  (p : ℂ)⁻¹ * (cplxMat S0 * complexSampleResolvent X z).trace

noncomputable def complexRidgeK2 {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) : ℂ :=
  (p : ℂ)⁻¹ *
    (cplxMat S0 * (complexSampleResolvent X z * complexSampleResolvent X z)).trace

lemma complexSampleResolvent_ofReal {p n : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    complexSampleResolvent X (lam : ℂ) = cplxMat (sampleResolvent X lam) := by
  let A : Matrix (Fin p) (Fin p) ℝ := sampleCovariance X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  have hI : (lam • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hlam
  have hD : A.PosDef := Matrix.PosDef.posSemidef_add hC hI
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hD.isUnit
  have hAcast : cplxMat A = cplxMat (sampleCovariance X) +
      (lam : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
    dsimp [A]
    ext i j
    by_cases hij : i = j <;> simp [cplxMat, Matrix.one_apply, hij]
  have hmul : cplxMat A * cplxMat A⁻¹ = 1 := by
    rw [← cplxMat_mul, Matrix.mul_nonsing_inv _ hdet, cplxMat_one]
  have hinv : (cplxMat A)⁻¹ = cplxMat A⁻¹ := Matrix.inv_eq_right_inv hmul
  have h1 : cplxMat (sampleResolvent X lam) = (cplxMat A)⁻¹ := by
    dsimp [sampleResolvent, A]
    exact hinv.symm
  calc
    complexSampleResolvent X (lam : ℂ)
        = (cplxMat (sampleCovariance X) + (lam : ℂ) • 1)⁻¹ := rfl
    _ = (cplxMat A)⁻¹ := by rw [hAcast]
    _ = cplxMat (sampleResolvent X lam) := h1.symm

lemma complexRidgeK_ofReal {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    complexRidgeK S0 X (lam : ℂ) = (ridgeK S0 X lam : ℂ) := by
  unfold complexRidgeK ridgeK
  rw [complexSampleResolvent_ofReal X hlam]
  rw [← cplxMat_mul, cplxMat_trace]
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]

lemma complexRidgeK2_ofReal {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    complexRidgeK2 S0 X (lam : ℂ) = (ridgeK2 S0 X lam : ℂ) := by
  unfold complexRidgeK2 ridgeK2
  rw [complexSampleResolvent_ofReal X hlam]
  rw [← cplxMat_mul, ← cplxMat_mul, cplxMat_trace]
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]

lemma hasDerivAt_complexRidgeK {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w => complexRidgeK S0 X w) (-(complexRidgeK2 S0 X z)) z := by
  have hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  have h := hasDerivAt_trace_resolvent S0 (sampleCovariance X) hC z hz
  have hscaled := h.const_mul ((p : ℂ)⁻¹)
  convert hscaled using 1
  unfold complexRidgeK2 complexSampleResolvent
  ring

lemma differentiableOn_complexRidgeK {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    DifferentiableOn ℂ (complexRidgeK S0 X) stieltjesDomain := by
  intro z hz
  exact (hasDerivAt_complexRidgeK S0 X hz).differentiableAt.differentiableWithinAt

lemma norm_complexRidgeK_le {p n : ℕ} (hp : 0 < p)
    (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {C : ℝ}
    (hC : ∀ i, hS0.1.eigenvalues i ≤ C) {z : ℂ} (hz : 0 < z.re) :
    ‖complexRidgeK S0 X z‖ ≤ C / z.re := by
  have hS : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  have htrace := norm_trace_resolvent_le S0 (sampleCovariance X) hS0 hS z hz
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have htr_div : (p : ℝ)⁻¹ * S0.trace ≤ C :=
    trace_div_le_of_eigenvalue_le hp S0 hS0 hC
  unfold complexRidgeK complexSampleResolvent
  rw [norm_mul]
  have hpinv : ‖(p : ℂ)⁻¹‖ = (p : ℝ)⁻¹ := by
    rw [norm_inv]
    simp
  rw [hpinv]
  calc
    (p : ℝ)⁻¹ * ‖(cplxMat S0 *
        (cplxMat (sampleCovariance X) + z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹).trace‖
        ≤ (p : ℝ)⁻¹ * (S0.trace / z.re) :=
          mul_le_mul_of_nonneg_left htrace (inv_nonneg.mpr hp0.le)
    _ = ((p : ℝ)⁻¹ * S0.trace) / z.re := by ring
    _ ≤ C / z.re := div_le_div_of_nonneg_right htr_div hz.le

noncomputable def complexI (H : ProbabilityMeasure ℝ) (w : ℂ) : ℂ :=
  ∫ t : ℝ, (1 + (t : ℂ) * w)⁻¹ ∂(H : Measure ℝ)

lemma integrable_complexI_of_re_pos (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun t : ℝ => (1 + (t : ℂ) * w)⁻¹) (H : Measure ℝ) := by
  rcases hH with ⟨C, hC, hHae⟩
  refine Integrable.mono' (integrable_const (1 : ℝ) (μ := (H : Measure ℝ))) ?_ ?_
  · have hm : Measurable (fun t : ℝ => (1 + (t : ℂ) * w)⁻¹) := by fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [hHae] with t ht
    rw [norm_inv]
    have hre : (1 + (t : ℂ) * w).re = 1 + t * w.re := by
      simp [Complex.mul_re]
    have hre_ge : 1 ≤ (1 + (t : ℂ) * w).re := by
      have : 0 ≤ t * w.re := mul_nonneg ht.1 hw.le
      linarith
    have hle : (1 : ℝ) ≤ ‖1 + (t : ℂ) * w‖ := by
      calc
        (1 : ℝ) ≤ (1 + (t : ℂ) * w).re := hre_ge
        _ ≤ |(1 + (t : ℂ) * w).re| := le_abs_self _
        _ ≤ ‖1 + (t : ℂ) * w‖ := Complex.abs_re_le_norm _
    have hpos : 0 < ‖1 + (t : ℂ) * w‖ := lt_of_lt_of_le zero_lt_one hle
    rw [inv_le_one₀ hpos]
    exact hle

/-- Existence and analyticity of the companion Stieltjes transform in the right
half-plane, as stated in Marchenko--Pastur (1967), Silverstein (1995), and
Silverstein--Choi (1995); see equations (12)--(13) of the paper. -/
axiom silverstein_complex_root (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ v : ℂ → ℂ,
      DifferentiableOn ℂ v stieltjesDomain ∧
      (∀ z ∈ stieltjesDomain,
        z * v z = (γ : ℂ) * complexI H (v z) - ((γ - 1 : ℝ) : ℂ)) ∧
      (∀ z ∈ stieltjesDomain, 0 < (v z).re) ∧
      (∀ lam : ℝ, 0 < lam → v (lam : ℂ) = (vNeg H γ lam : ℂ))

noncomputable def vComplex (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    (γ : ℝ) (hγ : 0 < γ) : ℂ → ℂ :=
  Classical.choose (silverstein_complex_root H hH hγ)

lemma vComplex_differentiableOn (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {γ : ℝ} (hγ : 0 < γ) :
    DifferentiableOn ℂ (vComplex H hH γ hγ) stieltjesDomain :=
  (Classical.choose_spec (silverstein_complex_root H hH hγ)).1

lemma vComplex_silverstein (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {γ : ℝ} (hγ : 0 < γ)
    {z : ℂ} (hz : z ∈ stieltjesDomain) :
    z * vComplex H hH γ hγ z =
      (γ : ℂ) * complexI H (vComplex H hH γ hγ z) - ((γ - 1 : ℝ) : ℂ) :=
  (Classical.choose_spec (silverstein_complex_root H hH hγ)).2.1 z hz

lemma vComplex_re_pos (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {γ : ℝ} (hγ : 0 < γ)
    {z : ℂ} (hz : z ∈ stieltjesDomain) : 0 < (vComplex H hH γ hγ z).re :=
  (Classical.choose_spec (silverstein_complex_root H hH hγ)).2.2.1 z hz

lemma vComplex_on_pos (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {γ : ℝ} (hγ : 0 < γ)
    {lam : ℝ} (hlam : 0 < lam) :
    vComplex H hH γ hγ (lam : ℂ) = (vNeg H γ lam : ℂ) :=
  (Classical.choose_spec (silverstein_complex_root H hH hγ)).2.2.2 lam hlam

lemma hasDerivAt_vComplex_of_pos (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {γ : ℝ} (hγ : 0 < γ)
    {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (vComplex H hH γ hγ) (-(vPrime H γ lam : ℂ)) (lam : ℂ) := by
  have hmem : (lam : ℂ) ∈ stieltjesDomain := by
    simp [stieltjesDomain, hlam]
  have hdiff : DifferentiableAt ℂ (vComplex H hH γ hγ) (lam : ℂ) :=
    (vComplex_differentiableOn H hH hγ).differentiableAt
      (isOpen_stieltjesDomain.mem_nhds hmem)
  have hcomp : HasDerivAt (fun y : ℝ => vComplex H hH γ hγ (y : ℂ))
      (deriv (vComplex H hH γ hγ) (lam : ℂ)) lam :=
    hdiff.hasDerivAt.comp_ofReal
  have hreal : HasDerivAt (fun y : ℝ => (vNeg H γ y : ℂ))
      (-(vPrime H γ lam : ℂ)) lam := by
    have h := (hasDerivAt_vNeg H hH hγ hlam).ofReal_comp
    simpa using h
  have hev : (fun y : ℝ => vComplex H hH γ hγ (y : ℂ)) =ᶠ[𝓝 lam]
      (fun y : ℝ => (vNeg H γ y : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hlam] with y hy
    exact vComplex_on_pos H hH hγ hy
  have hreal' : HasDerivAt (fun y : ℝ => vComplex H hH γ hγ (y : ℂ))
      (-(vPrime H γ lam : ℂ)) lam :=
    hreal.congr_of_eventuallyEq hev
  have hder_eq : deriv (vComplex H hH γ hγ) (lam : ℂ) = -(vPrime H γ lam : ℂ) :=
    hcomp.unique hreal'
  rw [← hder_eq]
  exact hdiff.hasDerivAt

noncomputable def complexKappa (γ : ℝ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  (γ : ℂ)⁻¹ * ((z * v z)⁻¹ - 1)

lemma differentiableOn_complexKappa {γ : ℝ} {v : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v stieltjesDomain)
    (hv_ne : ∀ z ∈ stieltjesDomain, v z ≠ 0) :
    DifferentiableOn ℂ (complexKappa γ v) stieltjesDomain := by
  have hprod : DifferentiableOn ℂ (fun z => z * v z) stieltjesDomain :=
    differentiableOn_id.mul hv
  have hprod_ne : ∀ z ∈ stieltjesDomain, z * v z ≠ 0 := by
    intro z hz
    have hzne : z ≠ 0 := by
      intro h
      rw [h] at hz
      simp [stieltjesDomain] at hz
    exact mul_ne_zero hzne (hv_ne z hz)
  have hinv : DifferentiableOn ℂ (fun z => (z * v z)⁻¹) stieltjesDomain :=
    hprod.inv hprod_ne
  have hsub : DifferentiableOn ℂ (fun z => (z * v z)⁻¹ - 1) stieltjesDomain :=
    hinv.sub (differentiableOn_const 1)
  exact (differentiableOn_const ((γ : ℂ)⁻¹)).mul hsub

lemma complexKappa_vComplex_ofReal (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {γ : ℝ} (hγ : 0 < γ)
    {lam : ℝ} (hlam : 0 < lam) :
    complexKappa γ (vComplex H hH γ hγ) (lam : ℂ) = (kappa γ (vNeg H γ) lam : ℂ) := by
  unfold complexKappa kappa
  rw [vComplex_on_pos H hH hγ hlam]
  push_cast
  ring

lemma hasDerivAt_complexKappa {γ : ℝ} {v : ℂ → ℂ} {z v' : ℂ}
    (hγ : γ ≠ 0) (hz : z ≠ 0) (hv : v z ≠ 0) (hderiv : HasDerivAt v v' z) :
    HasDerivAt (complexKappa γ v)
      (-(v z + z * v') / ((γ : ℂ) * (z * v z) ^ 2)) z := by
  have hprod : HasDerivAt (fun w : ℂ => w * v w) (v z + z * v') z :=
    by simpa [Pi.mul_apply] using (hasDerivAt_id z).mul hderiv
  have hprod_ne : (fun w : ℂ => w * v w) z ≠ 0 := mul_ne_zero hz hv
  have hinv := hprod.inv hprod_ne
  have hsub := hinv.sub_const 1
  have hmul := hsub.const_mul ((γ : ℂ)⁻¹)
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have hval : (γ : ℂ)⁻¹ * (-(v z + z * v') / (z * v z) ^ 2) =
      (-(v z + z * v') / ((γ : ℂ) * (z * v z) ^ 2)) := by
    field_simp [hγc, hz, hv] <;> ring
  rw [hval] at hmul
  have hfun : (fun y : ℂ => (γ : ℂ)⁻¹ * (((fun w : ℂ => w * v w)⁻¹) y - 1)) =
      complexKappa γ v := by
    funext y
    rfl
  rw [hfun] at hmul
  exact hmul

end RidgeRMT
