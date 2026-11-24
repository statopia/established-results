import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

-- External DAG node: ext_model_2 (AXIOM)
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
          (v U : ℝ) (hv : 0 < v) (hU : 0 < U)
          (hvar : wobMatOpNorm
              (fun a b => ∑ i, ∫ ω, ∑ k, X i ω a k * X i ω k b ∂μ) ≤ v ^ 2)
          (hpsi : ∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (X i ω)) μ ≤ ENNReal.ofReal U),
          ∀ (x θ : ℝ), 0 < x → 0 < θ →
            θ ≤ 1 / (C * U * wobEll C1 U v) →
            μ {ω | x < ⨆ (w : Fin (d1 + d2) → ℝ),
                    if (∑ a, w a ^ 2) = 1
                      then ∑ a, ∑ b, w a * (∑ i, X i ω a b) * w b else 0}
              ≤ ENNReal.ofReal (((d1 : ℝ) + (d2 : ℝ)) *
                  Real.exp (-(θ * x) + C * θ ^ 2 * v ^ 2)))))))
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
          (v U : ℝ) (hv : 0 < v) (hU : 0 < U)
          (hvar : wobMatOpNorm
              (fun a b => ∑ i, ∫ ω, ∑ k, X i ω a k * X i ω k b ∂μ) ≤ v ^ 2)
          (hpsi : ∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (X i ω)) μ ≤ ENNReal.ofReal U),
          ∀ (x θ : ℝ), 0 < x → 0 < θ →
            θ ≤ 1 / (C * U * wobEll C1 U v) →
            μ {ω | x < ⨆ (w : Fin (d1 + d2) → ℝ),
                    if (∑ a, w a ^ 2) = 1
                      then ∑ a, ∑ b, w a * (∑ i, X i ω a b) * w b else 0}
              ≤ ENNReal.ofReal (((d1 : ℝ) + (d2 : ℝ)) *
                  Real.exp (-(θ * x) + C * θ ^ 2 * v ^ 2)))))))

