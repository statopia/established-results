import Lean
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Base

namespace PaperProofTasks.job_paper_7bcf31a902b74a24a90ce3ff5051125f

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open Filter Topology MeasureTheory ProbabilityTheory in (open Statlib.Imported in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    (h_n_pos : ∀ k, 0 < n k)
    (h_n_even : ∀ k, Even (n k))
    (h_p_pos : ∀ k, 0 < p k)
    (h_n_top : Tendsto n atTop atTop)
    (h_p_top : Tendsto p atTop atTop)
    (gamma : ℝ)
    (h_aspect : Tendsto (fun k => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (h_gamma : 0 < gamma)
    (B : ℝ) (h_B : 0 < B)
    (Sigma : (k : ℕ) → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hSigma_psd : ∀ k, (Sigma k).PosSemidef)
    (hSigma_bound : ∀ k i, (hSigma_psd k).isHermitian.eigenvalues i ≤ B)
    (H : ProbabilityMeasure ℝ)
    (hH_support : ∀ᵐ x ∂(H : Measure ℝ), 0 ≤ x)
    (hH_weak : Tendsto
      (fun k => Statlib.RandomMatrix.Vocabulary.empiricalSpectralMeasure
        (Sigma k) (hSigma_psd k).isHermitian)
      atTop (𝓝 H))
    (M : ℝ) (h_M : 0 < M)
    (Z : (k : ℕ) → Ω → Matrix (Fin 2 × Fin (n k / 2)) (Fin (p k)) ℝ)
    (hZ_meas : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      Measurable (fun ω => Z k ω (g, i) j))
    (hZ_indep : ∀ k : ℕ,
      iIndepFun (fun (ij : (Fin 2 × Fin (n k / 2)) × Fin (p k)) ω =>
        Z k ω ij.1 ij.2) μ)
    (hZ_mean : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      ∫ ω, Z k ω (g, i) j ∂μ = 0)
    (hZ_var : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      ∫ ω, (Z k ω (g, i) j) ^ (2 : ℕ) ∂μ = 1)
    (hZ_moment : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      ∫ ω, |Z k ω (g, i) j| ^ (12 : ℕ) ∂μ ≤ M)
    (X : (k : ℕ) → Ω → Matrix (Fin 2 × Fin (n k / 2)) (Fin (p k)) ℝ)
    (hX_eq : ∀ k ω, X k ω = Z k ω * Matrix.PosSemidef.sqrt (hSigma_psd k))
    (F Fcomp : ProbabilityMeasure ℝ)
    (hF_support : ∀ᵐ x ∂(F : Measure ℝ), 0 ≤ x)
    (hFcomp_support : ∀ᵐ x ∂(Fcomp : Measure ℝ), 0 ≤ x)
    (m v : ℂ → ℂ)
    (hm_measure : ∀ z, stieltjesDomain z →
      m z = stieltjesTransformComplex F z)
    (hv_measure : ∀ z, stieltjesDomain z →
      v z = stieltjesTransformComplex Fcomp z)
    (hm_deriv_formula : ∀ z, stieltjesDomain z →
      DifferentiableAt ℂ m z ∧ deriv m z = stieltjesDerivativeComplex F z)
    (hv_deriv_formula : ∀ z, stieltjesDomain z →
      DifferentiableAt ℂ v z ∧
        deriv v z = (gamma : ℂ) * (deriv m z - (z ^ (2 : ℕ))⁻¹) +
          (z ^ (2 : ℕ))⁻¹)
    (hdual : ∀ z, stieltjesDomain z →
      (gamma : ℂ) * (m z + z⁻¹) = v z + z⁻¹), ∃ Ω0 : Set Ω, μ Ω0 = 1 ∧ ∀ ω ∈ Ω0,
      (∀ z : ℂ, stieltjesDomain z →
          Tendsto (fun k => (p k : ℂ)⁻¹ * Matrix.trace
              ((Sigma k).map (fun x : ℝ => (x : ℂ)) *
                ((centeredSampleCovarianceMatrix (n k) (X k ω)).map (fun x : ℝ => (x : ℂ)) +
                  z • 1)⁻¹))
            atTop (𝓝 ((gamma : ℂ)⁻¹ * ((z * v (-z))⁻¹ - 1)))) ∧
      (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, stieltjesDomain z) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z ∈ K,
            ‖(p k : ℂ)⁻¹ * Matrix.trace
                  ((Sigma k).map (fun x : ℝ => (x : ℂ)) *
                    ((centeredSampleCovarianceMatrix (n k) (X k ω)).map (fun x : ℝ => (x : ℂ)) +
                      z • 1)⁻¹) -
              (gamma : ℂ)⁻¹ * ((z * v (-z))⁻¹ - 1)‖ < ε) ∧
      (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, stieltjesDomain z) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z ∈ K,
            ‖(p k : ℂ)⁻¹ * Matrix.trace
                  ((Sigma k).map (fun x : ℝ => (x : ℂ)) *
                    ((centeredSampleCovarianceMatrix (n k) (X k ω)).map (fun x : ℝ => (x : ℂ)) +
                        z • 1)⁻¹ *
                      ((centeredSampleCovarianceMatrix (n k) (X k ω)).map (fun x : ℝ => (x : ℂ)) +
                        z • 1)⁻¹) -
              -((v (-z) - z * deriv v (-z)) /
                  ((gamma : ℂ) * (z * v (-z)) ^ (2 : ℕ)))‖ < ε) ∧
      (∀ lam : ℝ, 0 < lam →
            Tendsto (fun k => -((p k : ℝ)⁻¹ * Matrix.trace
                ((Sigma k) *
                  (centeredSampleCovarianceMatrix (n k) (X k ω) +
                    lam • 1)⁻¹ *
                  (centeredSampleCovarianceMatrix (n k) (X k ω) +
                    lam • 1)⁻¹)))
              atTop (𝓝 (((v (-(lam : ℂ)) - (lam : ℂ) * deriv v (-(lam : ℂ))) /
                ((gamma : ℂ) * ((lam : ℂ) * v (-(lam : ℂ))) ^ (2 : ℕ))).re))))))
axiom ext_ledoit_peche_trace_functional_limit_for_sigma_db4d645b : (open Filter Topology MeasureTheory ProbabilityTheory in (open Statlib.Imported in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    (h_n_pos : ∀ k, 0 < n k)
    (h_n_even : ∀ k, Even (n k))
    (h_p_pos : ∀ k, 0 < p k)
    (h_n_top : Tendsto n atTop atTop)
    (h_p_top : Tendsto p atTop atTop)
    (gamma : ℝ)
    (h_aspect : Tendsto (fun k => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (h_gamma : 0 < gamma)
    (B : ℝ) (h_B : 0 < B)
    (Sigma : (k : ℕ) → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hSigma_psd : ∀ k, (Sigma k).PosSemidef)
    (hSigma_bound : ∀ k i, (hSigma_psd k).isHermitian.eigenvalues i ≤ B)
    (H : ProbabilityMeasure ℝ)
    (hH_support : ∀ᵐ x ∂(H : Measure ℝ), 0 ≤ x)
    (hH_weak : Tendsto
      (fun k => Statlib.RandomMatrix.Vocabulary.empiricalSpectralMeasure
        (Sigma k) (hSigma_psd k).isHermitian)
      atTop (𝓝 H))
    (M : ℝ) (h_M : 0 < M)
    (Z : (k : ℕ) → Ω → Matrix (Fin 2 × Fin (n k / 2)) (Fin (p k)) ℝ)
    (hZ_meas : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      Measurable (fun ω => Z k ω (g, i) j))
    (hZ_indep : ∀ k : ℕ,
      iIndepFun (fun (ij : (Fin 2 × Fin (n k / 2)) × Fin (p k)) ω =>
        Z k ω ij.1 ij.2) μ)
    (hZ_mean : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      ∫ ω, Z k ω (g, i) j ∂μ = 0)
    (hZ_var : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      ∫ ω, (Z k ω (g, i) j) ^ (2 : ℕ) ∂μ = 1)
    (hZ_moment : ∀ k (g : Fin 2) (i : Fin (n k / 2)) (j : Fin (p k)),
      ∫ ω, |Z k ω (g, i) j| ^ (12 : ℕ) ∂μ ≤ M)
    (X : (k : ℕ) → Ω → Matrix (Fin 2 × Fin (n k / 2)) (Fin (p k)) ℝ)
    (hX_eq : ∀ k ω, X k ω = Z k ω * Matrix.PosSemidef.sqrt (hSigma_psd k))
    (F Fcomp : ProbabilityMeasure ℝ)
    (hF_support : ∀ᵐ x ∂(F : Measure ℝ), 0 ≤ x)
    (hFcomp_support : ∀ᵐ x ∂(Fcomp : Measure ℝ), 0 ≤ x)
    (m v : ℂ → ℂ)
    (hm_measure : ∀ z, stieltjesDomain z →
      m z = stieltjesTransformComplex F z)
    (hv_measure : ∀ z, stieltjesDomain z →
      v z = stieltjesTransformComplex Fcomp z)
    (hm_deriv_formula : ∀ z, stieltjesDomain z →
      DifferentiableAt ℂ m z ∧ deriv m z = stieltjesDerivativeComplex F z)
    (hv_deriv_formula : ∀ z, stieltjesDomain z →
      DifferentiableAt ℂ v z ∧
        deriv v z = (gamma : ℂ) * (deriv m z - (z ^ (2 : ℕ))⁻¹) +
          (z ^ (2 : ℕ))⁻¹)
    (hdual : ∀ z, stieltjesDomain z →
      (gamma : ℂ) * (m z + z⁻¹) = v z + z⁻¹), ∃ Ω0 : Set Ω, μ Ω0 = 1 ∧ ∀ ω ∈ Ω0,
      (∀ z : ℂ, stieltjesDomain z →
          Tendsto (fun k => (p k : ℂ)⁻¹ * Matrix.trace
              ((Sigma k).map (fun x : ℝ => (x : ℂ)) *
                ((centeredSampleCovarianceMatrix (n k) (X k ω)).map (fun x : ℝ => (x : ℂ)) +
                  z • 1)⁻¹))
            atTop (𝓝 ((gamma : ℂ)⁻¹ * ((z * v (-z))⁻¹ - 1)))) ∧
      (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, stieltjesDomain z) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z ∈ K,
            ‖(p k : ℂ)⁻¹ * Matrix.trace
                  ((Sigma k).map (fun x : ℝ => (x : ℂ)) *
                    ((centeredSampleCovarianceMatrix (n k) (X k ω)).map (fun x : ℝ => (x : ℂ)) +
                      z • 1)⁻¹) -
              (gamma : ℂ)⁻¹ * ((z * v (-z))⁻¹ - 1)‖ < ε) ∧
      (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, stieltjesDomain z) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z ∈ K,
            ‖(p k : ℂ)⁻¹ * Matrix.trace
                  ((Sigma k).map (fun x : ℝ => (x : ℂ)) *
                    ((centeredSampleCovarianceMatrix (n k) (X k ω)).map (fun x : ℝ => (x : ℂ)) +
                        z • 1)⁻¹ *
                      ((centeredSampleCovarianceMatrix (n k) (X k ω)).map (fun x : ℝ => (x : ℂ)) +
                        z • 1)⁻¹) -
              -((v (-z) - z * deriv v (-z)) /
                  ((gamma : ℂ) * (z * v (-z)) ^ (2 : ℕ)))‖ < ε) ∧
      (∀ lam : ℝ, 0 < lam →
            Tendsto (fun k => -((p k : ℝ)⁻¹ * Matrix.trace
                ((Sigma k) *
                  (centeredSampleCovarianceMatrix (n k) (X k ω) +
                    lam • 1)⁻¹ *
                  (centeredSampleCovarianceMatrix (n k) (X k ω) +
                    lam • 1)⁻¹)))
              atTop (𝓝 (((v (-(lam : ℂ)) - (lam : ℂ) * deriv v (-(lam : ℂ))) /
                ((gamma : ℂ) * ((lam : ℂ) * v (-(lam : ℂ))) ^ (2 : ℕ))).re))))))

