import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

-- External DAG node: ext_model_2 (AXIOM)
-- Tropp (2012), Theorem 6.2, after single-summand Orlicz-to-moment interpolation.
-- This derived external interface retains each summand's variance and tail scales;
-- the interpolation and its reduction to Tropp remain inside the citation assumption.
-- The logarithm uses the unweighted single-summand scales K and sigma, not total v.
example : Prop := (open MeasureTheory ProbabilityTheory Filter in (open scoped ENNReal BigOperators in (open Statlib.Imported in (∃ C1 C : ℝ, 0 < C1 ∧ 0 < C ∧
      (∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hm : 0 < m)
          (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Fin m → Ω → Fin (d1 + d2) → Fin (d1 + d2) → ℝ)
          (hXmeas : ∀ i, Measurable (X i))
          (hXindep : iIndepFun (fun i => X i) μ)
          (hX2 : ∀ i, MemLp (X i) 2 μ)
          (hXself : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b = X i ω b a)
          (hXcenter : ∀ i, ∫ ω, X i ω ∂μ = 0)
          (hXsq : ∀ i, Integrable (fun ω a b => ∑ k, X i ω a k * X i ω k b) μ)
          (c : Fin m → ℝ) (K sigma : ℝ) (hK : 0 < K) (hsigma : 0 < sigma)
          (hvar : ∀ i, wobMatOpNorm
              (fun a b => ∫ ω, ∑ k, X i ω a k * X i ω k b ∂μ) ≤ sigma ^ 2 * (c i) ^ 2)
          (hpsi : ∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (X i ω)) μ
              ≤ ENNReal.ofReal (K * |c i|)),
          ∀ (x θ : ℝ), 0 < x → 0 < θ →
            θ ≤ 1 / (C * K * wobEll C1 K sigma * wobCoeffLinf c) →
            μ {ω | x < ⨆ (w : Fin (d1 + d2) → ℝ),
                    if (∑ a, w a ^ 2) = 1
                      then ∑ a, ∑ b, w a * (∑ i, X i ω a b) * w b else 0}
              ≤ ENNReal.ofReal (((d1 : ℝ) + (d2 : ℝ)) *
                  Real.exp (-(θ * x) + C * θ ^ 2 * (sigma * wobCoeffL2 c) ^ 2)))))))
axiom ext_model_2 : (open MeasureTheory ProbabilityTheory Filter in (open scoped ENNReal BigOperators in (open Statlib.Imported in (∃ C1 C : ℝ, 0 < C1 ∧ 0 < C ∧
      (∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hm : 0 < m)
          (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Fin m → Ω → Fin (d1 + d2) → Fin (d1 + d2) → ℝ)
          (hXmeas : ∀ i, Measurable (X i))
          (hXindep : iIndepFun (fun i => X i) μ)
          (hX2 : ∀ i, MemLp (X i) 2 μ)
          (hXself : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b = X i ω b a)
          (hXcenter : ∀ i, ∫ ω, X i ω ∂μ = 0)
          (hXsq : ∀ i, Integrable (fun ω a b => ∑ k, X i ω a k * X i ω k b) μ)
          (c : Fin m → ℝ) (K sigma : ℝ) (hK : 0 < K) (hsigma : 0 < sigma)
          (hvar : ∀ i, wobMatOpNorm
              (fun a b => ∫ ω, ∑ k, X i ω a k * X i ω k b ∂μ) ≤ sigma ^ 2 * (c i) ^ 2)
          (hpsi : ∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (X i ω)) μ
              ≤ ENNReal.ofReal (K * |c i|)),
          ∀ (x θ : ℝ), 0 < x → 0 < θ →
            θ ≤ 1 / (C * K * wobEll C1 K sigma * wobCoeffLinf c) →
            μ {ω | x < ⨆ (w : Fin (d1 + d2) → ℝ),
                    if (∑ a, w a ^ 2) = 1
                      then ∑ a, ∑ b, w a * (∑ i, X i ω a b) * w b else 0}
              ≤ ENNReal.ofReal (((d1 : ℝ) + (d2 : ℝ)) *
                  Real.exp (-(θ * x) + C * θ ^ 2 * (sigma * wobCoeffL2 c) ^ 2)))))))

