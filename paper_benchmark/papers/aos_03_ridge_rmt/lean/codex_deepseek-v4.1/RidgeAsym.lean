import RidgeModel
import RidgeEquicont

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix Uniformity MatrixOrder
open Matrix

namespace RidgeRMT

section LimitsAndAxioms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H : ProbabilityMeasure ℝ} {γ α2 C C12 : ℝ}

noncomputable def complexLimit (M : HighDimModel Ω μ H γ α2 C C12) : ℂ → ℂ :=
  vComplex H M.supportedH γ M.hγ

noncomputable def complexKappaLimit (M : HighDimModel Ω μ H γ α2 C C12) (z : ℂ) : ℂ :=
  complexKappa γ (complexLimit M) z

lemma complexLimit_differentiableOn (M : HighDimModel Ω μ H γ α2 C C12) :
    DifferentiableOn ℂ (complexLimit M) stieltjesDomain :=
  vComplex_differentiableOn H M.supportedH M.hγ

lemma complexLimit_re_pos (M : HighDimModel Ω μ H γ α2 C C12)
    {z : ℂ} (hz : z ∈ stieltjesDomain) : 0 < (complexLimit M z).re :=
  vComplex_re_pos H M.supportedH M.hγ hz

lemma complexLimit_pos_real (M : HighDimModel Ω μ H γ α2 C C12)
    {lam : ℝ} (hlam : 0 < lam) :
    complexLimit M (lam : ℂ) = (vNeg H γ lam : ℂ) :=
  vComplex_on_pos H M.supportedH M.hγ hlam

lemma complexKappaLimit_ofReal (M : HighDimModel Ω μ H γ α2 C C12)
    {lam : ℝ} (hlam : 0 < lam) :
    complexKappaLimit M (lam : ℂ) = (kappa γ (vNeg H γ) lam : ℂ) :=
  complexKappa_vComplex_ofReal H M.supportedH M.hγ hlam

lemma complexKappaLimit_differentiableOn (M : HighDimModel Ω μ H γ α2 C C12) :
    DifferentiableOn ℂ (complexKappaLimit M) stieltjesDomain := by
  refine differentiableOn_complexKappa (complexLimit_differentiableOn M) ?_
  intro z hz hzero
  have hre := complexLimit_re_pos M hz
  rw [hzero] at hre
  simp at hre

/-- Ledoit--Péché (2011), cited in the paper as equation (5): on a single event of
probability one, the normalized complex trace functional converges to the analytic
Silverstein limit throughout the right half-plane. -/
axiom ledoit_peche_complexRidgeK
    (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ᵐ ω ∂μ, ∀ z ∈ stieltjesDomain,
      Tendsto (fun k => complexRidgeK (M.S k) (M.X k ω) z) atTop
        (𝓝 (complexKappaLimit M z))

/-- Vitali's theorem for bounded sequences of analytic functions, as cited in the paper
from Bai and Silverstein (2010), Lemma 2.14 (Lemma 7.8 in the supplement). -/
axiom vitali_derivative_tendsto
    {D : Set ℂ} (hDopen : IsOpen D) (hDconv : Convex ℝ D)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {B : ℝ}
    (hfdiff : ∀ k, DifferentiableOn ℂ (f k) D)
    (hgdiff : DifferentiableOn ℂ g D)
    (hbound : ∀ k z, z ∈ D → ‖f k z‖ ≤ B)
    (hconv : ∀ z ∈ D, Tendsto (fun k => f k z) atTop (𝓝 (g z))) :
    ∀ z ∈ D, Tendsto (fun k => deriv (f k) z) atTop (𝓝 (deriv g z))

lemma isOpen_rightHalfPlane (c : ℝ) : IsOpen {z : ℂ | c < z.re} := by
  simpa using isOpen_lt (continuous_const : Continuous fun _ : ℂ => c) Complex.continuous_re

lemma convex_rightHalfPlane (c : ℝ) : Convex ℝ {z : ℂ | c < z.re} := by
  have hlin : IsLinearMap ℝ Complex.re :=
    { map_add := fun x y => rfl
      map_smul := by
        intro a x
        simp [Complex.real_smul, Complex.mul_re] }
  simpa using (convex_halfSpace_gt (f := Complex.re) hlin c)

lemma rightHalfPlane_subset_stieltjesDomain {c : ℝ} (hc : 0 < c) :
    {z : ℂ | c < z.re} ⊆ stieltjesDomain := by
  intro z hz
  exact lt_trans hc hz

lemma complexKappaLimit_deriv_pos (M : HighDimModel Ω μ H γ α2 C C12)
    {lam : ℝ} (hlam : 0 < lam) :
    deriv (complexKappaLimit M) (lam : ℂ) =
      -(((vNeg H γ lam - lam * vPrime H γ lam) /
        (γ * (lam * vNeg H γ lam) ^ 2) : ℝ) : ℂ) := by
  let z : ℂ := (lam : ℂ)
  have hz_ne : z ≠ 0 := by
    dsimp [z]
    exact_mod_cast hlam.ne'
  have hγ_ne : γ ≠ 0 := M.hγ.ne'
  have hv_ne : complexLimit M z ≠ 0 := by
    have hre : 0 < (complexLimit M z).re := by
      apply complexLimit_re_pos M
      dsimp [z]
      simp [stieltjesDomain, hlam]
    intro hzero
    rw [hzero] at hre
    simp at hre
  have hderiv_v : HasDerivAt (complexLimit M)
      (-(vPrime H γ lam : ℂ)) z := by
    simpa [complexLimit, z] using
      hasDerivAt_vComplex_of_pos H M.supportedH M.hγ hlam
  have hder := hasDerivAt_complexKappa (γ := γ) (v := complexLimit M)
    (z := z) (v' := -(vPrime H γ lam : ℂ)) hγ_ne hz_ne hv_ne hderiv_v
  have hderiv : deriv (complexKappaLimit M) z =
      -(complexLimit M z + z * (-(vPrime H γ lam : ℂ))) /
        ((γ : ℂ) * (z * complexLimit M z) ^ 2) := by
    simpa [complexKappaLimit] using hder.deriv
  have hv : complexLimit M z = (vNeg H γ lam : ℂ) := by
    simpa [z] using complexLimit_pos_real M hlam
  have hz : z = (lam : ℂ) := rfl
  rw [hv] at hderiv
  rw [hderiv]
  rw [hz]
  have hcast :
      -(((vNeg H γ lam - lam * vPrime H γ lam) /
          (γ * (lam * vNeg H γ lam) ^ 2) : ℝ) : ℂ) =
        -((vNeg H γ lam : ℂ) + (lam : ℂ) * (-(vPrime H γ lam : ℂ))) /
          ((γ : ℂ) * (((lam : ℂ) * (vNeg H γ lam : ℂ)) ^ 2)) := by
    push_cast
    ring
  exact hcast.symm

lemma complexRidgeK2_tendsto_ae (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ᵐ ω ∂μ, ∀ lam : ℝ, 0 < lam →
      Tendsto (fun k => ridgeK2 (M.S k) (M.X k ω) lam) atTop
        (𝓝 ((vNeg H γ lam - lam * vPrime H γ lam) /
          (γ * (lam * vNeg H γ lam) ^ 2))) := by
  filter_upwards [ledoit_peche_complexRidgeK M] with ω hω
  intro lam hlam
  let c : ℝ := lam / 2
  have hc : 0 < c := by dsimp [c]; linarith
  let D : Set ℂ := {z : ℂ | c < z.re}
  have hDopen : IsOpen D := isOpen_rightHalfPlane c
  have hDconv : Convex ℝ D := convex_rightHalfPlane c
  have hDsub : D ⊆ stieltjesDomain := rightHalfPlane_subset_stieltjesDomain hc
  have hfdiff : ∀ k, DifferentiableOn ℂ
      (fun z => complexRidgeK (M.S k) (M.X k ω) z) D := by
    intro k
    exact (differentiableOn_complexRidgeK (M.S k) (M.X k ω)).mono hDsub
  have hgdiff : DifferentiableOn ℂ (complexKappaLimit M) D :=
    (complexKappaLimit_differentiableOn M).mono hDsub
  let B : ℝ := C / c
  have hbound : ∀ k z, z ∈ D →
      ‖complexRidgeK (M.S k) (M.X k ω) z‖ ≤ B := by
    intro k z hz
    have hz_st : z ∈ stieltjesDomain := hDsub hz
    have hz_re : 0 < z.re := hz_st
    have hle := norm_complexRidgeK_le (p := M.p k) (M.hp k) (M.S k) (M.hS k)
      (M.X k ω) (C := C) (M.hS_bound k) hz_re
    have hc_le : c ≤ z.re := le_of_lt hz
    have hdiv : C / z.re ≤ C / c :=
      div_le_div_of_nonneg_left M.hC hc hc_le
    exact le_trans hle hdiv
  have hpc : ∀ z ∈ D, Tendsto
      (fun k => complexRidgeK (M.S k) (M.X k ω) z) atTop
      (𝓝 (complexKappaLimit M z)) := by
    intro z hz
    exact hω z (hDsub hz)
  have hderiv_conv := vitali_derivative_tendsto hDopen hDconv hfdiff hgdiff hbound hpc
  have hzmem : (lam : ℂ) ∈ D := by dsimp [D]; simp [c]; linarith
  have hd : Tendsto (fun k => deriv (fun z => complexRidgeK (M.S k) (M.X k ω) z)
      (lam : ℂ)) atTop (𝓝 (deriv (complexKappaLimit M) (lam : ℂ))) :=
    hderiv_conv (lam : ℂ) hzmem
  have hdneg := hd.neg
  have hcomplex : Tendsto (fun k => complexRidgeK2 (M.S k) (M.X k ω) (lam : ℂ))
      atTop (𝓝 (-deriv (complexKappaLimit M) (lam : ℂ))) := by
    have hfun : (fun k => complexRidgeK2 (M.S k) (M.X k ω) (lam : ℂ)) =
        fun k => -deriv (fun z => complexRidgeK (M.S k) (M.X k ω) z) (lam : ℂ) := by
      funext k
      have hk := hasDerivAt_complexRidgeK (p := M.p k) (n := M.n k)
        (M.S k) (M.X k ω) (z := (lam : ℂ)) (by simp [hlam])
      have hder : deriv (fun z => complexRidgeK (M.S k) (M.X k ω) z) (lam : ℂ) =
          -(complexRidgeK2 (M.S k) (M.X k ω) (lam : ℂ)) := hk.deriv
      rw [hder, neg_neg]
    rw [hfun]
    exact hdneg
  have hreal := Complex.continuous_re.tendsto
    (-deriv (complexKappaLimit M) (lam : ℂ)) |>.comp hcomplex
  have hval : (-deriv (complexKappaLimit M) (lam : ℂ)).re =
      (vNeg H γ lam - lam * vPrime H γ lam) /
        (γ * (lam * vNeg H γ lam) ^ 2) := by
    rw [complexKappaLimit_deriv_pos M hlam]
    simp only [Complex.ofReal_re, neg_neg]
  rw [hval] at hreal
  have hseq : (fun k => ridgeK2 (M.S k) (M.X k ω) lam) =
      fun k => (complexRidgeK2 (M.S k) (M.X k ω) (lam : ℂ)).re := by
    funext k
    rw [complexRidgeK2_ofReal (M.S k) (M.X k ω) hlam]
    simp
  rw [hseq]
  exact hreal

lemma ridgeK_tendsto_ae (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ᵐ ω ∂μ, ∀ lam : ℝ, 0 < lam →
      Tendsto (fun k => ridgeK (M.S k) (M.X k ω) lam) atTop
        (𝓝 (kappa γ (vNeg H γ) lam)) := by
  filter_upwards [ledoit_peche_complexRidgeK M] with ω hω
  intro lam hlam
  have hz : (lam : ℂ) ∈ stieltjesDomain := by simp [stieltjesDomain, hlam]
  have hcomplex := hω (lam : ℂ) hz
  have hreal := Complex.continuous_re.tendsto
    (complexKappaLimit M (lam : ℂ)) |>.comp hcomplex
  have hval : (complexKappaLimit M (lam : ℂ)).re = kappa γ (vNeg H γ) lam := by
    rw [complexKappaLimit_ofReal M hlam]
    simp
  rw [hval] at hreal
  have hseq : (fun k => ridgeK (M.S k) (M.X k ω) lam) =
      fun k => (complexRidgeK (M.S k) (M.X k ω) (lam : ℂ)).re := by
    funext k
    rw [complexRidgeK_ofReal (M.S k) (M.X k ω) hlam]
    simp
  rw [hseq]
  exact hreal

lemma ridgeRiskDesign_tendsto_ae (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ᵐ ω ∂μ, ∀ lam : ℝ, 0 < lam →
      Tendsto (fun k => ridgeRiskDesign (M.S k) (M.X k ω) α2 lam) atTop
        (𝓝 (Rlim H γ α2 lam)) := by
  have hK := ridgeK_tendsto_ae M
  have hK2 := complexRidgeK2_tendsto_ae M
  filter_upwards [hK, hK2] with ω hKω hK2ω
  intro lam hlam
  let γp : ℕ → ℝ := fun k => (M.p k : ℝ) / (M.n k : ℝ)
  have hγp : Tendsto γp atTop (𝓝 γ) := M.hγp
  have hk := hKω lam hlam
  have hk2 := hK2ω lam hlam
  have hfirst : Tendsto (fun k => γp k * ridgeK (M.S k) (M.X k ω) lam)
      atTop (𝓝 (γ * kappa γ (vNeg H γ) lam)) := hγp.mul hk
  have hcoef : Tendsto (fun k => lam * (lam * α2 - γp k)) atTop
      (𝓝 (lam * (lam * α2 - γ))) := by
    have hsub : Tendsto (fun k => lam * α2 - γp k) atTop (𝓝 (lam * α2 - γ)) :=
      tendsto_const_nhds.sub hγp
    exact tendsto_const_nhds.mul hsub
  have hsecond : Tendsto
      (fun k => lam * (lam * α2 - γp k) * ridgeK2 (M.S k) (M.X k ω) lam)
      atTop (𝓝 (lam * (lam * α2 - γ) *
        ((vNeg H γ lam - lam * vPrime H γ lam) / (γ * (lam * vNeg H γ lam) ^ 2)))) :=
    hcoef.mul hk2
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds
  have hsum : Tendsto
      (fun k => 1 + γp k * ridgeK (M.S k) (M.X k ω) lam +
        lam * (lam * α2 - γp k) * ridgeK2 (M.S k) (M.X k ω) lam)
      atTop (𝓝 (1 + γ * kappa γ (vNeg H γ) lam +
        lam * (lam * α2 - γ) *
          ((vNeg H γ lam - lam * vPrime H γ lam) / (γ * (lam * vNeg H γ lam) ^ 2)))) :=
    (hconst.add hfirst).add hsecond
  have hfun : (fun k => ridgeRiskDesign (M.S k) (M.X k ω) α2 lam) =
      fun k => 1 + γp k * ridgeK (M.S k) (M.X k ω) lam +
        lam * (lam * α2 - γp k) * ridgeK2 (M.S k) (M.X k ω) lam := by
    funext k
    rfl
  rw [hfun]
  convert hsum using 1
  rw [Rlim_eq_risk_limit H M.supportedH M.hγ hlam]

lemma conditionalRisk_tendsto_ae (M : HighDimModel Ω μ H γ α2 C C12)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => M.conditionalRisk k lam ω) atTop
      (𝓝 (Rlim H γ α2 lam)) := by
  have hEq : ∀ᵐ ω ∂μ, ∀ k,
      M.conditionalRisk k lam ω = ridgeRiskDesign (M.S k) (M.X k ω) α2 lam :=
    ae_all_iff.mpr (fun k => M.conditionalRisk_eq_ridgeRiskDesign k hlam)
  have hRisk := ridgeRiskDesign_tendsto_ae M
  filter_upwards [hEq, hRisk] with ω hEqω hRiskω
  have hlim := hRiskω lam hlam
  have hseq : (fun k => M.conditionalRisk k lam ω) =
      fun k => ridgeRiskDesign (M.S k) (M.X k ω) α2 lam :=
    funext hEqω
  rw [hseq]
  exact hlim

end LimitsAndAxioms

end RidgeRMT
