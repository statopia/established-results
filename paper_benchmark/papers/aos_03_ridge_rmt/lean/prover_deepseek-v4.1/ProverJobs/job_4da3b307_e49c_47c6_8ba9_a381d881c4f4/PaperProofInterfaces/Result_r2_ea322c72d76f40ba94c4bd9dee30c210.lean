import Lean
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Vocabulary
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.ProvedNodes
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Base

namespace PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_2_1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    (h_n_pos : ∀ k, 0 < n k)
    (h_p_pos : ∀ k, 0 < p k)
    (h_n_top : Tendsto n atTop atTop)
    (h_p_top : Tendsto p atTop atTop)
    (gamma : ℝ)
    (h_aspect : Tendsto (fun k => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (h_gamma : 0 < gamma)
    (alphaSq : ℝ) (h_alphaSq : 0 < alphaSq)
    (C : ℝ) (h_C : 0 < C)
    (SigmaMat : (k : ℕ) → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hSigma_psd : ∀ k, (SigmaMat k).PosSemidef)
    (hSigma_bound : ∀ k i, (hSigma_psd k).isHermitian.eigenvalues i ≤ C)
    (H : ProbabilityMeasure ℝ)
    (hH_support : ∀ᵐ x ∂(H : Measure ℝ), 0 ≤ x)
    (hH_weak : Tendsto
      (fun k => Statlib.RandomMatrix.Vocabulary.empiricalSpectralMeasure
        (SigmaMat k) (hSigma_psd k).isHermitian)
      atTop (𝓝 H))
    (Z : (k : ℕ) → Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (hZ_meas : ∀ k i j, Measurable (fun ω => Z k ω i j))
    (hZ_indep : ∀ k,
      iIndepFun (fun (ij : Fin (n k) × Fin (p k)) ω => Z k ω ij.1 ij.2) μ)
    (hZ_ident : ∀ k (ij ij' : Fin (n k) × Fin (p k)),
      IdentDistrib (fun ω => Z k ω ij.1 ij.2)
        (fun ω => Z k ω ij'.1 ij'.2) μ μ)
    (hZ_mean : ∀ k i j, ∫ ω, Z k ω i j ∂μ = 0)
    (hZ_var : ∀ k i j, ∫ ω, (Z k ω i j) ^ (2 : ℕ) ∂μ = 1)
    (hZ_moment : ∀ k i j,
      Integrable (fun ω => (Z k ω i j) ^ (12 : ℕ)) μ ∧
        ∫ ω, (Z k ω i j) ^ (12 : ℕ) ∂μ < C)
    (X : (k : ℕ) → Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (hX_eq : ∀ k ω, X k ω = Z k ω * Matrix.PosSemidef.sqrt (hSigma_psd k))
    (w : (k : ℕ) → Ω → Fin (p k) → ℝ)
    (hw_meas : ∀ k i, Measurable (fun ω => w k ω i))
    (hw_L2 : ∀ k, MemLp (w k) 2 μ)
    (hw_mean : ∀ k i, ∫ ω, w k ω i ∂μ = 0)
    (hw_cov : ∀ k i j,
      ∫ ω, w k ω i * w k ω j ∂μ =
        if i = j then alphaSq / (p k : ℝ) else 0)
    (hw_signal : ∀ k, alphaSq = ∫ ω, ∑ i : Fin (p k), (w k ω i) ^ (2 : ℕ) ∂μ)
    (eps : (k : ℕ) → Ω → Fin (n k) → ℝ)
    (heps_meas : ∀ k i, Measurable (fun ω => eps k ω i))
    (heps_L2 : ∀ k, MemLp (eps k) 2 μ)
    (heps_indep : ∀ k, iIndepFun (fun (i : Fin (n k)) ω => eps k ω i) μ)
    (heps_mean : ∀ k i, ∫ ω, eps k ω i ∂μ = 0)
    (heps_cov : ∀ k i j,
      ∫ ω, eps k ω i * eps k ω j ∂μ = if i = j then 1 else 0)
    (hw_indep_Z : ∀ k, IndepFun (w k) (Z k) μ)
    (heps_indep_other : ∀ k,
      IndepFun (eps k) (fun ω => (Z k ω, w k ω)) μ)
    (Y : (k : ℕ) → Ω → Fin (n k) → ℝ)
    (hY_eq : ∀ k ω,
      Y k ω = Matrix.mulVec (X k ω) (w k ω) + eps k ω)
    (xTest : (k : ℕ) → Ω → Fin (p k) → ℝ)
    (epsTest : (k : ℕ) → Ω → ℝ)
    (hxTest_meas : ∀ k, Measurable (xTest k))
    (hepsTest_meas : ∀ k, Measurable (epsTest k))
    (hxTest_ident : ∀ k,
      IdentDistrib (xTest k) (fun ω => X k ω ⟨0, h_n_pos k⟩) μ μ)
    (hepsTest_ident : ∀ k,
      IdentDistrib (epsTest k) (fun ω => eps k ω ⟨0, h_n_pos k⟩) μ μ)
    (htest_indep_train : ∀ k,
      IndepFun (fun ω => (xTest k ω, epsTest k ω))
        (fun ω => ((X k ω, w k ω), eps k ω)) μ)
    (htest_noise_indep_x : ∀ k, IndepFun (epsTest k) (xTest k) μ)
    (F Fcomp : ProbabilityMeasure ℝ)
    (hF_support : ∀ᵐ x ∂(F : Measure ℝ), 0 ≤ x)
    (hFcomp_support : ∀ᵐ x ∂(Fcomp : Measure ℝ), 0 ≤ x)
    (m v : ℂ → ℂ)
    (hm_measure : ∀ z, stieltjesDomain z → m z = stieltjesTransformComplex F z)
    (hv_measure : ∀ z, stieltjesDomain z → v z = stieltjesTransformComplex Fcomp z)
    (hm_trace_ae : ∀ z, stieltjesDomain z → ∀ᵐ ω ∂μ,
      Tendsto (fun k => matrixStieltjesTrace
        (sampleCovarianceMatrix (X k ω)) z) atTop (𝓝 (m z)))
    (hm_trace_integrable : ∀ z, stieltjesDomain z → ∀ k,
      Integrable (fun ω => matrixStieltjesTrace
        (sampleCovarianceMatrix (X k ω)) z) μ)
    (hm_trace_expect : ∀ z, stieltjesDomain z →
      Tendsto (fun k => ∫ ω, matrixStieltjesTrace
        (sampleCovarianceMatrix (X k ω)) z ∂μ) atTop (𝓝 (m z)))
    (hv_trace_ae : ∀ z, stieltjesDomain z → ∀ᵐ ω ∂μ,
      Tendsto (fun k => matrixStieltjesTrace
        (companionSampleCovarianceMatrix (X k ω)) z) atTop (𝓝 (v z)))
    (hm_deriv_formula : ∀ z, stieltjesDomain z →
      DifferentiableAt ℂ m z ∧ deriv m z = stieltjesDerivativeComplex F z)
    (hdual : ∀ z, stieltjesDomain z →
      (gamma : ℂ) * (m z + z⁻¹) = v z + z⁻¹)
    (hv_deriv_formula : ∀ z, stieltjesDomain z →
      DifferentiableAt ℂ v z ∧
        deriv v z = (gamma : ℂ) * (deriv m z - (z ^ (2 : ℕ))⁻¹) +
          (z ^ (2 : ℕ))⁻¹)
    (h_trace_sq_ae : ∀ lam : ℝ, 0 < lam → ∀ᵐ ω ∂μ,
      Tendsto (fun k =>
        (1 / (p k : ℝ)) * Matrix.trace
          ((shiftedSampleCovariance (X k ω) lam)⁻¹ *
            (shiftedSampleCovariance (X k ω) lam)⁻¹))
        atTop (𝓝 ((deriv m (-(lam : ℂ))).re)))
    (h_ledoit_peche_ae : ∀ lam : ℝ, 0 < lam → ∀ᵐ ω ∂μ,
      Tendsto (fun k =>
        (1 / (p k : ℝ)) * Matrix.trace
          (SigmaMat k * (shiftedSampleCovariance (X k ω) lam)⁻¹))
        atTop (𝓝 ((1 / gamma) *
          (1 / (lam * (v (-(lam : ℂ))).re) - 1))))
    : (∀ k,
        ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k)
            (((p k : ℝ) / (n k : ℝ)) / alphaSq) =ᵐ[μ]
          (fun ω => 1 + (((p k : ℝ) / (n k : ℝ)) / (p k : ℝ)) *
            Matrix.trace (SigmaMat k *
              (shiftedSampleCovariance (X k ω)
                (((p k : ℝ) / (n k : ℝ)) / alphaSq))⁻¹))) ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun k => ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k)
          (((p k : ℝ) / (n k : ℝ)) / alphaSq) ω)
        atTop (𝓝 (optimalRisk v alphaSq gamma))) ∧
      (∀ lam : ℝ, 0 < lam → ∀ᵐ ω ∂μ, Tendsto
        (fun k => ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k) lam ω)
        atTop (𝓝 (limitingRisk v alphaSq gamma lam))) ∧
      (∀ lam : ℝ, 0 < lam →
        limitingRisk v alphaSq gamma (gamma / alphaSq) ≤
          limitingRisk v alphaSq gamma lam)
:= by
  /- @proof-region region.root.3db1400a383d begin -/
  have hgammaP_pos : ∀ k : ℕ, 0 < (p k : ℝ) / (n k : ℝ) := by
    intro k
    exact div_pos (Nat.cast_pos.mpr (h_p_pos k)) (Nat.cast_pos.mpr (h_n_pos k))
  have hlamStar_pos : 0 < gamma / alphaSq := div_pos h_gamma h_alphaSq
  have hlamStarP_pos : ∀ k : ℕ, 0 < ((p k : ℝ) / (n k : ℝ)) / alphaSq := by
    intro k
    exact div_pos (hgammaP_pos k) h_alphaSq
  have hlamStarP_tendsto :
      Tendsto (fun k : ℕ => ((p k : ℝ) / (n k : ℝ)) / alphaSq)
        atTop (𝓝 (gamma / alphaSq)) :=
    h_aspect.div_const alphaSq
  have hneg_domain : ∀ t : ℝ, 0 < t → stieltjesDomain (-(t : ℂ)) := by
    intro t ht
    right
    simp
    linarith
  have hstieltjes_real :
      ∀ (P : ProbabilityMeasure ℝ),
        (∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) →
        ∀ t : ℝ, 0 < t →
          stieltjesTransformComplex P (-(t : ℂ)) =
            ((∫ l, (l + t)⁻¹ ∂(P : Measure ℝ) : ℝ) : ℂ) := by
    intro P hP t ht
    unfold stieltjesTransformComplex
    have hae : (fun l : ℝ => ((l : ℂ) - (-(t : ℂ)))⁻¹) =ᵐ[(P : Measure ℝ)]
        fun l : ℝ => (((l + t)⁻¹ : ℝ) : ℂ) := by
      filter_upwards [hP] with l hl
      have hden : (l : ℂ) - (-(t : ℂ)) = ((l + t : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hden]
      norm_cast
    rw [integral_congr_ae hae]
    exact integral_complex_ofReal
  have hstieltjes_deriv_real :
      ∀ (P : ProbabilityMeasure ℝ),
        (∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) →
        ∀ t : ℝ, 0 < t →
          stieltjesDerivativeComplex P (-(t : ℂ)) =
            ((∫ l, ((l + t) ^ (2 : ℕ))⁻¹ ∂(P : Measure ℝ) : ℝ) : ℂ) := by
    intro P hP t ht
    unfold stieltjesDerivativeComplex
    have hae : (fun l : ℝ => (((l : ℂ) - (-(t : ℂ))) ^ (2 : ℕ))⁻¹) =ᵐ[(P : Measure ℝ)]
        fun l : ℝ => ((((l + t) ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) := by
      filter_upwards [hP] with l hl
      have hden : (l : ℂ) - (-(t : ℂ)) = ((l + t : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hden]
      norm_cast
    rw [integral_congr_ae hae]
    exact integral_complex_ofReal
  have hv_real :
      ∀ t : ℝ, 0 < t →
        v (-(t : ℂ)) =
          ((∫ l, (l + t)⁻¹ ∂(Fcomp : Measure ℝ) : ℝ) : ℂ) := by
    intro t ht
    rw [hv_measure (-(t : ℂ)) (hneg_domain t ht)]
    exact hstieltjes_real Fcomp hFcomp_support t ht
  have hderiv_v_real :
      ∀ t : ℝ, 0 < t →
        deriv v (-(t : ℂ)) =
          (((gamma * ((∫ l, ((l + t) ^ (2 : ℕ))⁻¹ ∂(F : Measure ℝ)) -
            (t ^ (2 : ℕ))⁻¹) + (t ^ (2 : ℕ))⁻¹) : ℝ) : ℂ) := by
    intro t ht
    have hz := (hv_deriv_formula (-(t : ℂ)) (hneg_domain t ht)).2
    have hmz := (hm_deriv_formula (-(t : ℂ)) (hneg_domain t ht)).2
    rw [hmz] at hz
    rw [hstieltjes_deriv_real F hF_support t ht] at hz
    have hzsq : (((-(t : ℂ)) ^ (2 : ℕ))⁻¹) =
        (((t ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) := by
      have hsq : (-(t : ℂ)) ^ (2 : ℕ) = ((t ^ (2 : ℕ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hsq]
      norm_cast
    rw [hzsq] at hz
    rw [hz]
    push_cast
    ring
  have hFcomp_inv_pos :
      ∀ t : ℝ, 0 < t → 0 < ∫ l, (l + t)⁻¹ ∂(Fcomp : Measure ℝ) := by
    intro t ht
    let μP : Measure ℝ := (Fcomp : Measure ℝ)
    let f : ℝ → ℝ := fun l => (l + t)⁻¹
    have hnonneg : 0 ≤ᶠ[ae μP] f := by
      filter_upwards [hFcomp_support] with l hl
      exact inv_nonneg.mpr (by linarith)
    have hmeasf : Measurable f := by
      exact (measurable_id.add measurable_const).inv
    have hint : Integrable f μP := by
      refine (integrable_const (t⁻¹)).mono' hmeasf.aestronglyMeasurable ?_
      filter_upwards [hFcomp_support] with l hl
      have hposlt : 0 < l + t := by linarith
      have hle : (l + t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith)
      have hnn : 0 ≤ (l + t)⁻¹ := inv_nonneg.mpr (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hint]
    have hmeasA : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_Ici
    have hnull : μP {x : ℝ | ¬ 0 ≤ x} = 0 :=
      MeasureTheory.ae_iff.mp hFcomp_support
    have hAeq : μP {x : ℝ | 0 ≤ x} = 1 := by
      have hsum := measure_add_measure_compl (μ := μP) hmeasA
      have huniv : μP Set.univ = 1 := by simp [μP]
      have hcompzero : μP ({x : ℝ | 0 ≤ x}ᶜ) = 0 := by
        simpa only [Set.compl_setOf, not_le] using hnull
      calc
        μP {x : ℝ | 0 ≤ x} = μP {x : ℝ | 0 ≤ x} + 0 := by simp
        _ = μP {x : ℝ | 0 ≤ x} + μP ({x : ℝ | 0 ≤ x}ᶜ) := by rw [hcompzero]
        _ = μP Set.univ := hsum
        _ = 1 := huniv
    have hsub : {x : ℝ | 0 ≤ x} ⊆ Function.support f := by
      intro x hx
      have hx0 : 0 ≤ x := hx
      have hposlt : 0 < x + t := by linarith
      exact inv_ne_zero (ne_of_gt hposlt)
    have hle_support : μP {x : ℝ | 0 ≤ x} ≤ μP (Function.support f) :=
      measure_mono (μ := μP) hsub
    have hApos : (0 : ENNReal) < μP {x : ℝ | 0 ≤ x} := by
      simp [hAeq]
    exact lt_of_lt_of_le hApos hle_support
  have hreal_deriv :
      ∀ t : ℝ, 0 < t →
        HasDerivAt (fun s : ℝ => (v (-(s : ℂ))).re)
          (-(deriv v (-(t : ℂ))).re) t := by
    intro t ht
    have hv_differentiable : DifferentiableAt ℂ v (-(t : ℂ)) :=
      (hv_deriv_formula (-(t : ℂ)) (hneg_domain t ht)).1
    have hv_within :
        HasDerivWithinAt v (deriv v (-(t : ℂ))) Set.univ (-(t : ℂ)) :=
      hv_differentiable.hasDerivAt.hasDerivWithinAt
    have hpath : HasDerivAt (fun s : ℝ => -(s : ℂ)) (-1 : ℂ) t := by
      let L : ℝ →L[ℝ] ℂ := -Complex.ofRealCLM
      have h := L.hasFDerivAt.hasDerivAt (x := t)
      simpa [L] using h
    have hcomp := hv_within.comp_hasDerivAt t hpath
      (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    have hmul : deriv v (-(t : ℂ)) * (-1 : ℂ) = -(deriv v (-(t : ℂ))) := by
      ring
    have hcomp' :
        HasDerivAt (fun s : ℝ => v (-(s : ℂ)))
          (-(deriv v (-(t : ℂ)))) t := by
      simpa [Function.comp_def, hmul] using hcomp
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp'
    simpa [Function.comp_def] using hre
  have hv_re_pos : ∀ t : ℝ, 0 < t → 0 < (v (-(t : ℂ))).re := by
    intro t ht
    rw [hv_real t ht]
    simpa using hFcomp_inv_pos t ht
  let kap : ℝ → ℝ := fun t : ℝ =>
    gamma⁻¹ * ((t * (v (-(t : ℂ))).re)⁻¹ - 1)
  have hkap_has :
      ∀ t : ℝ, 0 < t →
        HasDerivAt kap
          (-(((v (-(t : ℂ))).re - t * (deriv v (-(t : ℂ))).re) /
            (gamma * (t * (v (-(t : ℂ))).re) ^ (2 : ℕ)))) t := by
    intro t ht
    let r : ℝ := (v (-(t : ℂ))).re
    let d : ℝ := (deriv v (-(t : ℂ))).re
    have hrpos : 0 < r := by
      simpa [r] using hv_re_pos t ht
    have hqpos : 0 < t * r := mul_pos ht hrpos
    have hqne : t * r ≠ 0 := ne_of_gt hqpos
    have hr_deriv : HasDerivAt (fun s : ℝ => (v (-(s : ℂ))).re) (-d) t := by
      simpa [d] using hreal_deriv t ht
    have hq_deriv :
        HasDerivAt (fun s : ℝ => s * (v (-(s : ℂ))).re)
          (1 * r + t * (-d)) t := by
      have h := (hasDerivAt_id t).mul hr_deriv
      simpa [r, d] using h
    have hq_deriv' :
        HasDerivAt (fun s : ℝ => s * (v (-(s : ℂ))).re)
          (r - t * d) t := by
      simpa [sub_eq_add_neg, one_mul, mul_neg] using hq_deriv
    have hinv := hq_deriv'.inv hqne
    have hsub := hinv.sub_const 1
    have hscaled := hsub.const_mul gamma⁻¹
    change HasDerivAt
      (fun s : ℝ => gamma⁻¹ * ((s * (v (-(s : ℂ))).re)⁻¹ - 1))
      (-(((v (-(t : ℂ))).re - t * (deriv v (-(t : ℂ))).re) /
        (gamma * (t * (v (-(t : ℂ))).re) ^ (2 : ℕ)))) t
    have hderiv_eq2 :
        gamma⁻¹ * ((t * d - r) / (t * r) ^ (2 : ℕ)) =
          -((r - t * d) / (gamma * (t * r) ^ (2 : ℕ))) := by
      field_simp [ne_of_gt h_gamma]
      try ring
    have hscaled' :
        HasDerivAt (fun s : ℝ => gamma⁻¹ * ((s * (v (-(s : ℂ))).re)⁻¹ - 1))
          (gamma⁻¹ * (-(r - t * d) / (t * r) ^ (2 : ℕ))) t := by
      simpa [sub_eq_add_neg, mul_neg] using hscaled
    simpa [r, d, hderiv_eq2] using hscaled'
  have hkap_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ kap t := by
    intro t ht
    exact (hkap_has t ht).differentiableAt
  have hRisk_formula :
      ∀ t : ℝ, 0 < t →
        1 + gamma * kap t + t * (t * alphaSq - gamma) * (-(deriv kap t)) =
          limitingRisk v alphaSq gamma t := by
    intro t ht
    let R : ℝ := ∫ l, (l + t)⁻¹ ∂(Fcomp : Measure ℝ)
    let D : ℝ := gamma * ((∫ l, ((l + t) ^ (2 : ℕ))⁻¹ ∂(F : Measure ℝ)) -
      (t ^ (2 : ℕ))⁻¹) + (t ^ (2 : ℕ))⁻¹
    have hvR : v (-(t : ℂ)) = (R : ℂ) := by
      simpa [R] using hv_real t ht
    have hdD : deriv v (-(t : ℂ)) = (D : ℂ) := by
      simpa [D] using hderiv_v_real t ht
    have hRpos' : 0 < R := by
      have h := hv_re_pos t ht
      rw [hvR] at h
      simpa using h
    have hRne : R ≠ 0 := ne_of_gt hRpos'
    have htne : t ≠ 0 := ne_of_gt ht
    have hgamne : gamma ≠ 0 := ne_of_gt h_gamma
    have hlim :
        limitingRisk v alphaSq gamma t =
          (1 / (t * R)) *
            (1 + (t * alphaSq / gamma - 1) * (1 - t * D / R)) := by
      dsimp [limitingRisk]
      rw [hvR, hdD]
      simp
    have hRre : (v (-(t : ℂ))).re = R := by
      rw [hvR]
      simp
    have hDre : (deriv v (-(t : ℂ))).re = D := by
      rw [hdD]
      simp
    have hk : deriv kap t =
        -(((v (-(t : ℂ))).re - t * (deriv v (-(t : ℂ))).re) /
          (gamma * (t * (v (-(t : ℂ))).re) ^ (2 : ℕ))) :=
      (hkap_has t ht).deriv
    rw [hlim, hk, hRre, hDre]
    simp only [kap, neg_neg]
    rw [hRre]
    have halg : ∀ (tt RR DD gg aa : ℝ),
        tt ≠ 0 → RR ≠ 0 → gg ≠ 0 →
        1 + gg * (gg⁻¹ * ((tt * RR)⁻¹ - 1)) +
            tt * (tt * aa - gg) * ((RR - tt * DD) / (gg * (tt * RR) ^ (2 : ℕ))) =
          (1 / (tt * RR)) *
            (1 + (tt * aa / gg - 1) * (1 - tt * DD / RR)) := by
      intro tt RR DD gg aa h1 h2 h3
      field_simp [h1, h2, h3]
      ring
    exact halg t R D gamma alphaSq htne hRne hgamne
  have hsq_le_one_add_pow12 : ∀ x : ℝ, x ^ (2 : ℕ) ≤ 1 + x ^ (12 : ℕ) := by
    intro x
    by_cases hx : |x| ≤ 1
    · have hx2 : x ^ (2 : ℕ) ≤ 1 := by
        nlinarith [sq_abs x, abs_nonneg x, sq_nonneg x]
      have hx12 : 0 ≤ x ^ (12 : ℕ) := by positivity
      linarith
    · have hxabs : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
      have hx2 : 1 ≤ x ^ (2 : ℕ) := by
        nlinarith [sq_abs x, abs_nonneg x, hxabs]
      have hpow : (x ^ (2 : ℕ)) ^ (1 : ℕ) ≤ (x ^ (2 : ℕ)) ^ (6 : ℕ) :=
        pow_le_pow_right₀ hx2 (by norm_num)
      have hle : x ^ (2 : ℕ) ≤ x ^ (12 : ℕ) := by
        calc
          x ^ (2 : ℕ) = (x ^ (2 : ℕ)) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (x ^ (2 : ℕ)) ^ (6 : ℕ) := hpow
          _ = x ^ (12 : ℕ) := by ring
      linarith
  have hZ_sq_integrable :
      ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
        Integrable (fun ω => (Z k ω i j) ^ (2 : ℕ)) μ := by
    intro k i j
    have h12 : Integrable (fun ω => (Z k ω i j) ^ (12 : ℕ)) μ :=
      (hZ_moment k i j).1
    have hg : Integrable (fun ω => (1 : ℝ) + (Z k ω i j) ^ (12 : ℕ)) μ :=
      (integrable_const (1 : ℝ)).add h12
    have hmeas_sq : Measurable (fun ω => (Z k ω i j) ^ (2 : ℕ)) := by
      simpa [pow_two] using (hZ_meas k i j).mul (hZ_meas k i j)
    refine hg.mono' hmeas_sq.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq_le_one_add_pow12 (Z k ω i j)
  have hZ_L2 :
      ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
        MemLp (fun ω => Z k ω i j) 2 μ := by
    intro k i j
    exact (memLp_two_iff_integrable_sq (hZ_meas k i j).aestronglyMeasurable).2
      (hZ_sq_integrable k i j)
  have hw_coord : ∀ (k : ℕ) (i : Fin (p k)), MemLp (fun ω => w k ω i) 2 μ := by
    intro k i
    let L : (Fin (p k) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p k) => ℝ) i
    simpa [L] using (hw_L2 k).continuousLinearMap_comp L
  have heps_coord : ∀ (k : ℕ) (i : Fin (n k)), MemLp (fun ω => eps k ω i) 2 μ := by
    intro k i
    let L : (Fin (n k) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n k) => ℝ) i
    simpa [L] using (heps_L2 k).continuousLinearMap_comp L
  have hX_meas_entry :
      ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
        Measurable (fun ω => X k ω i j) := by
    intro k i j
    have hEq : (fun ω => X k ω i j) =
        fun ω => ∑ l : Fin (p k),
          Z k ω i l * (Matrix.PosSemidef.sqrt (hSigma_psd k)) l j := by
      funext ω
      rw [hX_eq k ω, Matrix.mul_apply]
    rw [hEq]
    exact Finset.measurable_sum _ (fun l _ =>
      (hZ_meas k i l).mul measurable_const)
  have hX_L2 :
      ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
        MemLp (fun ω => X k ω i j) 2 μ := by
    intro k i j
    have hEq : (fun ω => X k ω i j) =
        fun ω => ∑ l : Fin (p k),
          Z k ω i l * (Matrix.PosSemidef.sqrt (hSigma_psd k)) l j := by
      funext ω
      rw [hX_eq k ω, Matrix.mul_apply]
    rw [hEq]
    apply memLp_finset_sum Finset.univ
    intro l _
    have h := (hZ_L2 k i l).const_mul
      ((Matrix.PosSemidef.sqrt (hSigma_psd k)) l j)
    simpa [mul_comm] using h
  have hY_meas_entry :
      ∀ (k : ℕ) (i : Fin (n k)), Measurable (fun ω => Y k ω i) := by
    intro k i
    have hEq : (fun ω => Y k ω i) =
        fun ω => (∑ j : Fin (p k), X k ω i j * w k ω j) + eps k ω i := by
      funext ω
      rw [hY_eq k ω]
      simp [Matrix.mulVec, dotProduct]
    rw [hEq]
    exact (Finset.measurable_sum _ (fun j _ =>
      (hX_meas_entry k i j).mul (hw_meas k j))).add (heps_meas k i)
  have hX_meas_all : ∀ k : ℕ, Measurable (X k) := by
    intro k
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact hX_meas_entry k i j
  have hX_of_Z_meas : ∀ k : ℕ,
      Measurable (fun M : Matrix (Fin (n k)) (Fin (p k)) ℝ =>
        M * Matrix.PosSemidef.sqrt (hSigma_psd k)) := by
    intro k
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    have hEq : (fun M : Matrix (Fin (n k)) (Fin (p k)) ℝ =>
        (M * Matrix.PosSemidef.sqrt (hSigma_psd k)) i j) =
        fun M => ∑ l : Fin (p k),
          M i l * (Matrix.PosSemidef.sqrt (hSigma_psd k)) l j := by
      funext M
      rw [Matrix.mul_apply]
    rw [hEq]
    exact Finset.measurable_sum _ (fun l _ => by
      have hproj : Measurable
          (fun M : Matrix (Fin (n k)) (Fin (p k)) ℝ => M i l) :=
        (Continuous.comp
          (continuous_apply (A := fun _ : Fin (p k) => ℝ) l)
          (continuous_apply (A := fun _ : Fin (n k) => Fin (p k) → ℝ) i)).measurable
      exact hproj.mul measurable_const)
  have hw_indep_X : ∀ k : ℕ, IndepFun (w k) (X k) μ := by
    intro k
    have hcomp := (hw_indep_Z k).comp measurable_id (hX_of_Z_meas k)
    have hcomp' : IndepFun (w k)
        (((fun M : Matrix (Fin (n k)) (Fin (p k)) ℝ =>
          M * Matrix.PosSemidef.sqrt (hSigma_psd k)) ∘ Z k)) μ := by
      simpa [Function.comp_def] using hcomp
    have hXfun : (((fun M : Matrix (Fin (n k)) (Fin (p k)) ℝ =>
          M * Matrix.PosSemidef.sqrt (hSigma_psd k)) ∘ Z k)) = X k := by
      funext ω
      simpa [Function.comp_def, hX_eq k]
    rwa [hXfun] at hcomp'
  have hxTest_coord_L2 :
      ∀ (k : ℕ) (i : Fin (p k)), MemLp (fun ω => xTest k ω i) 2 μ := by
    intro k i
    have hcomp := (hxTest_ident k).comp (continuous_apply i).measurable
    exact hcomp.memLp_iff.mpr (by
      simpa [Function.comp_def] using
        (hX_L2 k ⟨0, h_n_pos k⟩ i))
  have hepsTest_L2 : ∀ k : ℕ, MemLp (epsTest k) 2 μ := by
    intro k
    exact (hepsTest_ident k).memLp_iff.mpr
      (heps_coord k ⟨0, h_n_pos k⟩)
  have hepsTest_mean : ∀ k : ℕ, ∫ ω, epsTest k ω ∂μ = 0 := by
    intro k
    rw [(hepsTest_ident k).integral_eq]
    exact heps_mean k ⟨0, h_n_pos k⟩
  have hepsTest_var : ∀ k : ℕ, ∫ ω, (epsTest k ω) ^ (2 : ℕ) ∂μ = 1 := by
    intro k
    have hsq_meas : Measurable (fun x : ℝ => x ^ (2 : ℕ)) := by
      simpa [pow_two] using (measurable_id.mul measurable_id)
    have hcomp := (hepsTest_ident k).comp hsq_meas
    have hint := hcomp.integral_eq
    rw [show (fun ω => (epsTest k ω) ^ (2 : ℕ)) =
        (fun x : ℝ => x ^ (2 : ℕ)) ∘ epsTest k from rfl]
    rw [hint]
    have hrow : ∫ ω, ((fun x : ℝ => x ^ (2 : ℕ)) ∘
        (fun ω => eps k ω ⟨0, h_n_pos k⟩)) ω ∂μ = 1 := by
      have hcov := heps_cov k ⟨0, h_n_pos k⟩ ⟨0, h_n_pos k⟩
      simpa [Function.comp_def, pow_two, if_pos rfl] using hcov
    exact hrow
  have hZ_integrable :
      ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
        Integrable (fun ω => Z k ω i j) μ := by
    intro k i j
    have hg : Integrable (fun ω => (1 : ℝ) + (Z k ω i j) ^ (2 : ℕ)) μ :=
      (integrable_const (1 : ℝ)).add (hZ_sq_integrable k i j)
    refine hg.mono' (hZ_meas k i j).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (Z k ω i j), abs_nonneg (Z k ω i j),
      sq_nonneg (|Z k ω i j| - 1)]
  have hX_mean_row :
      ∀ (k : ℕ) (j : Fin (p k)),
        ∫ ω, X k ω ⟨0, h_n_pos k⟩ j ∂μ = 0 := by
    intro k j
    let R : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
      Matrix.PosSemidef.sqrt (hSigma_psd k)
    have hfun : (fun ω => X k ω ⟨0, h_n_pos k⟩ j) =
        fun ω => ∑ l : Fin (p k), R l j * Z k ω ⟨0, h_n_pos k⟩ l := by
      funext ω
      rw [hX_eq k ω, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hfun]
    have hint : ∀ l ∈ (Finset.univ : Finset (Fin (p k))),
        Integrable (fun ω => R l j * Z k ω ⟨0, h_n_pos k⟩ l) μ := by
      intro l _
      exact (hZ_integrable k ⟨0, h_n_pos k⟩ l).const_mul (R l j)
    rw [integral_finset_sum _ hint]
    apply Finset.sum_eq_zero
    intro l _
    rw [integral_const_mul, hZ_mean k ⟨0, h_n_pos k⟩ l]
    ring
  have heps_indep_Xw :
      ∀ k : ℕ, IndepFun (eps k) (fun ω => (X k ω, w k ω)) μ := by
    intro k
    let R : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
      Matrix.PosSemidef.sqrt (hSigma_psd k)
    let ψ : Matrix (Fin (n k)) (Fin (p k)) ℝ × (Fin (p k) → ℝ) →
        Matrix (Fin (n k)) (Fin (p k)) ℝ × (Fin (p k) → ℝ) :=
      fun q => (q.1 * R, q.2)
    have hψ : Measurable ψ := by
      refine Measurable.prod ?_ ?_
      · simpa [ψ, R] using (hX_of_Z_meas k).comp measurable_fst
      · simpa [ψ] using (measurable_snd :
          Measurable (fun q : Matrix (Fin (n k)) (Fin (p k)) ℝ ×
            (Fin (p k) → ℝ) => q.2))
    have hcomp := (heps_indep_other k).comp measurable_id hψ
    have hcomp' : IndepFun (eps k)
        (ψ ∘ fun ω => (Z k ω, w k ω)) μ := by
      simpa [Function.comp_def] using hcomp
    have hψfun : (ψ ∘ fun ω => (Z k ω, w k ω)) =
        fun ω => (X k ω, w k ω) := by
      funext ω
      simp only [Function.comp_def, ψ]
      have hx := hX_eq k ω
      simp [R, hx]
    rwa [hψfun] at hcomp'
  have hS_meas :
      ∀ (k : ℕ) (i j : Fin (p k)),
        Measurable (fun ω => sampleCovarianceMatrix (X k ω) i j) := by
    intro k i j
    have hEq : (fun ω => sampleCovarianceMatrix (X k ω) i j) =
        fun ω => (n k : ℝ)⁻¹ *
          ∑ l : Fin (n k), X k ω l i * X k ω l j := by
      funext ω
      simp [sampleCovarianceMatrix, Matrix.mul_apply, Matrix.smul_apply]
    rw [hEq]
    exact measurable_const.mul (Finset.measurable_sum _ (fun l _ =>
      (hX_meas_entry k l i).mul (hX_meas_entry k l j)))
  have hS_psd :
      ∀ (k : ℕ) (ω : Ω), (sampleCovarianceMatrix (X k ω)).PosSemidef := by
    intro k ω
    have hbase : ((X k ω).transpose * X k ω).PosSemidef := by
      have hc := Matrix.posSemidef_conjTranspose_mul_self (X k ω)
      simpa [Matrix.conjTranspose, Matrix.transpose] using hc
    have hscalar : 0 ≤ (n k : ℝ)⁻¹ := by positivity
    have hsm := hbase.smul hscalar
    simpa [sampleCovarianceMatrix] using hsm
  have hR_herm :
      ∀ k : ℕ, (Matrix.PosSemidef.sqrt (hSigma_psd k)).IsHermitian := by
    intro k
    unfold Matrix.PosSemidef.sqrt
    let U : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
      ↑(hSigma_psd k).isHermitian.eigenvectorUnitary
    let D : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
      Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => √x) ∘
        (hSigma_psd k).isHermitian.eigenvalues)
    change (U * D * star U).IsHermitian
    change (U * D * star U).conjTranspose = U * D * star U
    have hD : D.conjTranspose = D := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [D, Matrix.diagonal, Matrix.conjTranspose_apply]
      · have hji : j ≠ i := Ne.symm hij
        simp [D, Matrix.diagonal, Matrix.conjTranspose_apply, hij, hji]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD]
    rw [show (star U).conjTranspose = U by rfl]
    rw [Matrix.mul_assoc U D (star U)]
    rfl
  have hZ_prod_integrable :
      ∀ (k : ℕ) (i : Fin (n k)) (a b : Fin (p k)),
        Integrable (fun ω => Z k ω i a * Z k ω i b) μ := by
    intro k i a b
    exact (hZ_L2 k i a).integrable_mul (hZ_L2 k i b)
  have hzz_int :
      ∀ (k : ℕ) (i : Fin (n k)) (a b : Fin (p k)),
        ∫ ω, Z k ω i a * Z k ω i b ∂μ =
          if a = b then (1 : ℝ) else 0 := by
    intro k i a b
    by_cases h : a = b
    · subst b
      simpa [pow_two] using hZ_var k i a
    · have hpne : ((i, a) : Fin (n k) × Fin (p k)) ≠ (i, b) := by
        intro hab
        exact h (congrArg Prod.snd hab)
      have hind := (hZ_indep k).indepFun hpne
      have hint : ∫ ω, Z k ω i a * Z k ω i b ∂μ = 0 := by
        have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind
          (hZ_meas k i a).aestronglyMeasurable
          (hZ_meas k i b).aestronglyMeasurable
        have hmul' : ∫ ω, Z k ω i a * Z k ω i b ∂μ =
            (∫ ω, Z k ω i a ∂μ) * (∫ ω, Z k ω i b ∂μ) := by
          simpa [Pi.mul_apply] using hmul
        rw [hmul', hZ_mean k i a, hZ_mean k i b]
        ring
      simpa [h] using hint
  have hX_cov_row :
      ∀ (k : ℕ) (j l : Fin (p k)),
        ∫ ω, X k ω ⟨0, h_n_pos k⟩ j * X k ω ⟨0, h_n_pos k⟩ l ∂μ =
          SigmaMat k j l := by
    intro k j l
    let i0 : Fin (n k) := ⟨0, h_n_pos k⟩
    let R : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
      Matrix.PosSemidef.sqrt (hSigma_psd k)
    have hfun : (fun ω => X k ω i0 j * X k ω i0 l) =
        fun ω => ∑ a : Fin (p k), ∑ b : Fin (p k),
          (R a j * R b l) * (Z k ω i0 a * Z k ω i0 b) := by
      funext ω
      simp only [hX_eq k ω, Matrix.mul_apply]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hinner_int : ∀ a : Fin (p k),
        Integrable (fun ω => ∑ b : Fin (p k),
          (R a j * R b l) * (Z k ω i0 a * Z k ω i0 b)) μ := by
      intro a
      exact integrable_finset_sum Finset.univ (fun b _ =>
        (hZ_prod_integrable k i0 a b).const_mul (R a j * R b l))
    have hinner_eval : ∀ a : Fin (p k),
        ∫ ω, (∑ b : Fin (p k),
          (R a j * R b l) * (Z k ω i0 a * Z k ω i0 b)) ∂μ =
          R a j * R a l := by
      intro a
      have hterm_int : ∀ b ∈ (Finset.univ : Finset (Fin (p k))),
          Integrable (fun ω =>
            (R a j * R b l) * (Z k ω i0 a * Z k ω i0 b)) μ := by
        intro b _
        exact (hZ_prod_integrable k i0 a b).const_mul (R a j * R b l)
      rw [integral_finset_sum _ hterm_int]
      have hstep : (∑ b : Fin (p k),
          ∫ ω, (R a j * R b l) * (Z k ω i0 a * Z k ω i0 b) ∂μ) =
          ∑ b : Fin (p k),
            (R a j * R b l) *
              (∫ ω, Z k ω i0 a * Z k ω i0 b ∂μ) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [integral_const_mul]
      rw [hstep]
      rw [Finset.sum_eq_single a]
      · simp [hzz_int k i0 a a]
      · intro b _ hba
        have hab : a ≠ b := Ne.symm hba
        simp [hzz_int k i0 a b, hab]
      · intro ha
        simp at ha
    rw [hfun]
    rw [integral_finset_sum _ (fun a _ => hinner_int a)]
    simp_rw [hinner_eval]
    have hmat : (∑ a : Fin (p k), R a j * R a l) =
        (R.transpose * R) j l := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmat]
    have hRtrans : R.transpose = R := by
      have hh := (hR_herm k).eq
      simpa [Matrix.conjTranspose, Matrix.transpose] using hh
    rw [hRtrans]
    have hRsq : R * R = SigmaMat k := by
      let e : (SigmaMat k).IsHermitian := (hSigma_psd k).isHermitian
      let U : Matrix (Fin (p k)) (Fin (p k)) ℝ := ↑e.eigenvectorUnitary
      let f : Fin (p k) → ℝ :=
        RCLike.ofReal ∘ (fun x : ℝ => √x) ∘ e.eigenvalues
      let D : Matrix (Fin (p k)) (Fin (p k)) ℝ := Matrix.diagonal f
      have hR : R = U * D * star U := by
        unfold R Matrix.PosSemidef.sqrt
        rfl
      have hU_left : star U * U = 1 := by
        simpa [U, e] using
          Matrix.UnitaryGroup.star_mul_self e.eigenvectorUnitary
      have hU_right : U * star U = 1 := by
        simpa [U, e] using
          Matrix.UnitaryGroup.star_mul_self (star e.eigenvectorUnitary)
      have hDmul : D * D = Matrix.diagonal (RCLike.ofReal ∘ e.eigenvalues) := by
        change Matrix.diagonal f * Matrix.diagonal f =
          Matrix.diagonal (RCLike.ofReal ∘ e.eigenvalues)
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        have hnn : 0 ≤ e.eigenvalues i := by
          simpa [e] using Matrix.PosSemidef.eigenvalues_nonneg (hSigma_psd k) i
        simp [f, Real.mul_self_sqrt hnn]
      have hspec : SigmaMat k =
          U * Matrix.diagonal (RCLike.ofReal ∘ e.eigenvalues) * star U := by
        have hs := Matrix.IsHermitian.spectral_theorem e
        rw [Unitary.conjStarAlgAut_apply] at hs
        simpa [U, e] using hs
      calc
        R * R = (U * D * star U) * (U * D * star U) := by rw [hR]
        _ = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
        _ = U * D * 1 * D * star U := by rw [hU_left]
        _ = U * (D * D) * star U := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (RCLike.ofReal ∘ e.eigenvalues) * star U := by
          rw [hDmul]
        _ = SigmaMat k := hspec.symm
    rw [hRsq]
  have hxTest_mean :
      ∀ (k : ℕ) (i : Fin (p k)), ∫ ω, xTest k ω i ∂μ = 0 := by
    intro k i
    have hcomp := (hxTest_ident k).comp (continuous_apply i).measurable
    have hint : ∫ ω, xTest k ω i ∂μ =
        ∫ ω, X k ω ⟨0, h_n_pos k⟩ i ∂μ := by
      simpa [Function.comp_def] using hcomp.integral_eq
    rw [hint]
    exact hX_mean_row k i
  have hxTest_cov :
      ∀ (k : ℕ) (i j : Fin (p k)),
        ∫ ω, xTest k ω i * xTest k ω j ∂μ = SigmaMat k i j := by
    intro k i j
    let u : (Fin (p k) → ℝ) → ℝ := fun v => v i * v j
    have hu : Measurable u :=
      (continuous_apply i).measurable.mul (continuous_apply j).measurable
    have hcomp := (hxTest_ident k).comp hu
    have hint : ∫ ω, xTest k ω i * xTest k ω j ∂μ =
        ∫ ω, X k ω ⟨0, h_n_pos k⟩ i * X k ω ⟨0, h_n_pos k⟩ j ∂μ := by
      simpa [u, Function.comp_def] using hcomp.integral_eq
    rw [hint]
    exact hX_cov_row k i j
  have hId :
      ∀ (k : ℕ) (lam : ℝ), 0 < lam → ∀ᵐ ω ∂μ,
        ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k) lam ω =
          1 + ((p k : ℝ) / (n k : ℝ)) *
                (((p k : ℝ)⁻¹) * Matrix.trace
                  (SigmaMat k * (shiftedSampleCovariance (X k ω) lam)⁻¹)) +
              lam * (lam * alphaSq - (p k : ℝ) / (n k : ℝ)) *
                (((p k : ℝ)⁻¹) * Matrix.trace
                  (SigmaMat k * ((shiftedSampleCovariance (X k ω) lam)⁻¹ *
                    (shiftedSampleCovariance (X k ω) lam)⁻¹))) := by
    intro k lam hlam
    exact finite_sample_ridge_risk_identity_e3556583
      μ (n k) (p k) (h_n_pos k) (h_p_pos k)
      alphaSq h_alphaSq (SigmaMat k) (hSigma_psd k)
      (X k) (w k) (eps k) (Y k) (xTest k) (epsTest k)
      (hX_meas_entry k) (hw_meas k) (heps_meas k) (hY_meas_entry k)
      (fun i => (measurable_pi_iff.mp (hxTest_meas k)) i)
      (hepsTest_meas k) (hX_L2 k) (hw_coord k) (heps_coord k)
      (hxTest_coord_L2 k) (hepsTest_L2 k) (hY_eq k)
      (hw_mean k) (hw_cov k) (heps_mean k) (heps_cov k)
      (hw_indep_X k) (heps_indep_Xw k)
      (hxTest_mean k) (hxTest_cov k)
      (htest_indep_train k) (hepsTest_mean k) (hepsTest_var k)
      (htest_noise_indep_x k) lam hlam
  have hA_lim :
      ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂μ, Tendsto
        (fun k => (1 / (p k : ℝ)) * Matrix.trace
          (SigmaMat k * (shiftedSampleCovariance (X k ω) t)⁻¹))
        atTop (𝓝 (kap t)) := by
    intro t ht
    filter_upwards [h_ledoit_peche_ae t ht] with ω hω
    have hK : kap t =
        (1 / gamma) * (1 / (t * (v (-(t : ℂ))).re) - 1) := by
      simp [kap, one_div]
    simpa [hK] using hω
  have hB_lim :
      ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂μ, Tendsto
        (fun k => (1 / (p k : ℝ)) * Matrix.trace
          (SigmaMat k * ((shiftedSampleCovariance (X k ω) t)⁻¹ *
            (shiftedSampleCovariance (X k ω) t)⁻¹)))
        atTop (𝓝 (-(deriv kap t))) := by
    intro t ht
    have h := weighted_squared_resolvent_limit_5cedd9c2
      μ p h_p_pos C h_C t ht
      (fun k ω => sampleCovarianceMatrix (X k ω)) (fun k _ => SigmaMat k)
      hS_meas (fun k i j => measurable_const) hS_psd
      (fun k ω => hSigma_psd k)
      (fun k ω i => by simpa using hSigma_bound k i)
      kap (hkap_diff t ht) (Set.Ioi (0 : ℝ)) isOpen_Ioi Set.ordConnected_Ioi
      (fun s hs => hs) ht
      (fun s hs => by simpa [shiftedSampleCovariance] using hA_lim s hs)
    simpa [shiftedSampleCovariance] using h
  have hRisk_lim :
      ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂μ, Tendsto
        (fun k => ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k) t ω)
        atTop (𝓝 (limitingRisk v alphaSq gamma t)) := by
    intro t ht
    filter_upwards [hA_lim t ht, hB_lim t ht,
      MeasureTheory.ae_all_iff.mpr (fun k => hId k t ht)] with ω hA hB hIdAll
    let Aseq : ℕ → ℝ := fun k =>
      (1 / (p k : ℝ)) * Matrix.trace
        (SigmaMat k * (shiftedSampleCovariance (X k ω) t)⁻¹)
    let Bseq : ℕ → ℝ := fun k =>
      (1 / (p k : ℝ)) * Matrix.trace
        (SigmaMat k * ((shiftedSampleCovariance (X k ω) t)⁻¹ *
          (shiftedSampleCovariance (X k ω) t)⁻¹))
    have hA' : Tendsto Aseq atTop (𝓝 (kap t)) := by simpa [Aseq] using hA
    have hB' : Tendsto Bseq atTop (𝓝 (-(deriv kap t))) := by simpa [Bseq] using hB
    have hsub : Tendsto
        (fun k => (p k : ℝ) / (n k : ℝ))
        atTop (𝓝 gamma) := h_aspect
    have h2 : Tendsto
        (fun k => t * (t * alphaSq - (p k : ℝ) / (n k : ℝ)) * Bseq k)
        atTop (𝓝 (t * (t * alphaSq - gamma) * (-(deriv kap t)))) := by
      have h := ((tendsto_const_nhds (x := t * alphaSq)).sub hsub).mul hB'
      simpa [mul_assoc] using h.const_mul t
    have hcomb :
        Tendsto (fun k =>
          1 + ((p k : ℝ) / (n k : ℝ)) * Aseq k +
            t * (t * alphaSq - (p k : ℝ) / (n k : ℝ)) * Bseq k)
          atTop
          (𝓝 (1 + gamma * kap t +
            t * (t * alphaSq - gamma) * (-(deriv kap t)))) := by
      exact (tendsto_const_nhds.add (hsub.mul hA')).add h2
    have hcomb' :
        Tendsto (fun k =>
          1 + ((p k : ℝ) / (n k : ℝ)) * Aseq k +
            t * (t * alphaSq - (p k : ℝ) / (n k : ℝ)) * Bseq k)
          atTop (𝓝 (limitingRisk v alphaSq gamma t)) := by
      rw [hRisk_formula t ht] at hcomb
      exact hcomb
    have hfun : (fun k =>
        ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k) t ω) =
        fun k => 1 + ((p k : ℝ) / (n k : ℝ)) * Aseq k +
          t * (t * alphaSq - (p k : ℝ) / (n k : ℝ)) * Bseq k := by
      funext k
      simpa [Aseq, Bseq, mul_assoc] using hIdAll k
    rw [hfun]
    exact hcomb'
  have hALimMove : ∀ᵐ ω ∂μ, Tendsto
      (fun k => (1 / (p k : ℝ)) * Matrix.trace
        (SigmaMat k * (shiftedSampleCovariance (X k ω)
          (((p k : ℝ) / (n k : ℝ)) / alphaSq))⁻¹))
      atTop (𝓝 (kap (gamma / alphaSq))) := by
    refine moving_resolvent_trace_limit_6ef0215e μ p h_p_pos
      (gamma / alphaSq) C hlamStar_pos h_C (kap (gamma / alphaSq))
      (fun k => ((p k : ℝ) / (n k : ℝ)) / alphaSq)
      (fun k => hlamStarP_pos k) hlamStarP_tendsto
      (fun k ω => sampleCovarianceMatrix (X k ω))
      hS_meas hS_psd
      (fun k _ => SigmaMat k)
      (fun k i j => measurable_const)
      (fun k ω => hSigma_psd k)
      (fun k ω i => by simpa using hSigma_bound k i)
      ?_
    filter_upwards [hA_lim (gamma / alphaSq) hlamStar_pos] with ω hω
    simpa [shiftedSampleCovariance] using hω
  have hlim_opt :
      limitingRisk v alphaSq gamma (gamma / alphaSq) =
        optimalRisk v alphaSq gamma := by
    have ht0c : (((gamma / alphaSq : ℝ) : ℂ)) =
        (gamma : ℂ) / (alphaSq : ℂ) := by simp
    have hαC : (alphaSq : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt h_alphaSq
    have hγC : (gamma : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt h_gamma
    have hvne : v (-((gamma : ℂ) / (alphaSq : ℂ))) ≠ 0 := by
      have hpos := hv_re_pos (gamma / alphaSq) hlamStar_pos
      have harg : -((gamma : ℂ) / (alphaSq : ℂ)) =
          -((gamma / alphaSq : ℝ) : ℂ) := by rw [ht0c]
      rw [harg]
      intro hzero
      rw [hzero] at hpos
      simp at hpos
    unfold limitingRisk optimalRisk
    apply congrArg Complex.re
    simp only [ht0c]
    field_simp [hαC, hγC, hvne]
    ring
  have hOpt_lim : ∀ᵐ ω ∂μ, Tendsto
      (fun k => ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k)
        (((p k : ℝ) / (n k : ℝ)) / alphaSq) ω)
      atTop (𝓝 (optimalRisk v alphaSq gamma)) := by
    filter_upwards [hALimMove,
      MeasureTheory.ae_all_iff.mpr (fun k =>
        hId k (((p k : ℝ) / (n k : ℝ)) / alphaSq) (hlamStarP_pos k))]
      with ω hA hIdAll
    let Aseq : ℕ → ℝ := fun k =>
      (1 / (p k : ℝ)) * Matrix.trace
        (SigmaMat k * (shiftedSampleCovariance (X k ω)
          (((p k : ℝ) / (n k : ℝ)) / alphaSq))⁻¹)
    have hA' : Tendsto Aseq atTop (𝓝 (kap (gamma / alphaSq))) := by
      simpa [Aseq] using hA
    have hlim1 : Tendsto
        (fun k => 1 + ((p k : ℝ) / (n k : ℝ)) * Aseq k)
        atTop (𝓝 (1 + gamma * kap (gamma / alphaSq))) := by
      exact tendsto_const_nhds.add (h_aspect.mul hA')
    have hzero : (gamma / alphaSq) *
        ((gamma / alphaSq) * alphaSq - gamma) = 0 := by
      field_simp [ne_of_gt h_alphaSq]
      ring
    have hval : 1 + gamma * kap (gamma / alphaSq) =
        optimalRisk v alphaSq gamma := by
      have h := hRisk_formula (gamma / alphaSq) hlamStar_pos
      rw [hzero, zero_mul, add_zero] at h
      rw [h, hlim_opt]
    have hcoefP : ∀ k, (((p k : ℝ) / (n k : ℝ)) / alphaSq) *
        ((((p k : ℝ) / (n k : ℝ)) / alphaSq) * alphaSq -
          ((p k : ℝ) / (n k : ℝ))) = 0 := by
      intro k
      field_simp [ne_of_gt h_alphaSq]
      ring
    have hfun : (fun k => ridgeRiskAt μ (X k) (Y k) (w k)
        (xTest k) (epsTest k) (((p k : ℝ) / (n k : ℝ)) / alphaSq) ω) =
        fun k => 1 + ((p k : ℝ) / (n k : ℝ)) * Aseq k := by
      funext k
      have hk := hIdAll k
      simpa [Aseq, hcoefP k, mul_zero, add_zero] using hk
    rw [hfun]
    simpa [hval] using hlim1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    filter_upwards [hId k (((p k : ℝ) / (n k : ℝ)) / alphaSq)
      (hlamStarP_pos k)] with ω hω
    rw [hω]
    have hcoef : (((p k : ℝ) / (n k : ℝ)) / alphaSq) *
        ((((p k : ℝ) / (n k : ℝ)) / alphaSq) * alphaSq -
          ((p k : ℝ) / (n k : ℝ))) = 0 := by
      field_simp [ne_of_gt h_alphaSq]
      ring
    rw [hcoef, zero_mul, add_zero]
    rw [show ((p k : ℝ) / (n k : ℝ)) / (p k : ℝ) =
      ((p k : ℝ) / (n k : ℝ)) * (p k : ℝ)⁻¹ by rw [div_eq_mul_inv]]
    ring
  · exact hOpt_lim
  · intro t ht
    exact hRisk_lim t ht
  · intro t ht
    have hineq_k : ∀ k : ℕ, ∀ᵐ ω ∂μ,
        ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k)
          (((p k : ℝ) / (n k : ℝ)) / alphaSq) ω ≤
        ridgeRiskAt μ (X k) (Y k) (w k) (xTest k) (epsTest k) t ω := by
      intro k
      filter_upwards [
        hId k (((p k : ℝ) / (n k : ℝ)) / alphaSq) (hlamStarP_pos k),
        hId k t ht] with ω h1 h2
      rw [h1, h2]
      simpa [shiftedSampleCovariance] using
        finite_sample_risk_minimizer_fdff5bf9 (p k) (h_p_pos k)
          alphaSq h_alphaSq ((p k : ℝ) / (n k : ℝ)) (hgammaP_pos k)
          (sampleCovarianceMatrix (X k ω)) (SigmaMat k)
          (hS_psd k ω) (hSigma_psd k) t ht
    have hEvent : ∀ᵐ ω ∂μ,
        limitingRisk v alphaSq gamma (gamma / alphaSq) ≤
          limitingRisk v alphaSq gamma t := by
      filter_upwards [hOpt_lim, hRisk_lim t ht,
        MeasureTheory.ae_all_iff.mpr (fun k => hineq_k k)] with ω hopt hrisk hineq
      rw [hlim_opt]
      exact le_of_tendsto_of_tendsto hopt hrisk (Eventually.of_forall hineq)
    obtain ⟨ω, hω⟩ := hEvent.exists
    exact hω
  /- @proof-region region.root.3db1400a383d end -/

end Statlib.Imported

-- Paper root revision 3af8bcdd-3324-4d30-8c9e-8342a340899d

