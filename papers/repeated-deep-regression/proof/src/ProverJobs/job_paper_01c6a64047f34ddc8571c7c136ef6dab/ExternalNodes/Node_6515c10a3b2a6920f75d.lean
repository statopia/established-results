import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (∀ {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 1 ≤ n) (b103 : ℝ) (hb103 : 0 ≤ b103)
    (Φ : Fin n → ℝ → ℝ)
    (hLip : ∀ i s t, |Φ i s - Φ i t| ≤ b103 * |s - t|)
    (hzero : ∀ i, Φ i 0 = 0)
    (σ : Ωp → Fin n → ℝ)
    (hmeas : ∀ i, Measurable (fun ω => σ ω i))
    (hval : ∀ i, ∀ᵐ ω ∂μ, σ ω i = 1 ∨ σ ω i = -1)
    (hprob : ∀ i, μ.real {ω | σ ω i = 1} = 1 / 2)
    (hindep : iIndepFun (fun i : Fin n => fun ω => σ ω i) μ)
    (Ω' : Set (Fin n → ℝ))
    (hΩ' : Bornology.IsBounded Ω')
    (hint : Integrable (fun ω => ⨆ t ∈ Ω', |(n : ℝ)⁻¹ * ∑ i : Fin n, σ ω i * Φ i (t i)|) μ)
    (hint' : Integrable (fun ω => ⨆ t ∈ Ω', |(n : ℝ)⁻¹ * ∑ i : Fin n, σ ω i * t i|) μ),
    (∫ ω, ⨆ t ∈ Ω', |(n : ℝ)⁻¹ * ∑ i : Fin n, σ ω i * Φ i (t i)| ∂μ)
      ≤ 2 * b103 * (∫ ω, ⨆ t ∈ Ω', |(n : ℝ)⁻¹ * ∑ i : Fin n, σ ω i * t i| ∂μ))))
axiom ext_model_1 : (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (∀ {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 1 ≤ n) (b103 : ℝ) (hb103 : 0 ≤ b103)
    (Φ : Fin n → ℝ → ℝ)
    (hLip : ∀ i s t, |Φ i s - Φ i t| ≤ b103 * |s - t|)
    (hzero : ∀ i, Φ i 0 = 0)
    (σ : Ωp → Fin n → ℝ)
    (hmeas : ∀ i, Measurable (fun ω => σ ω i))
    (hval : ∀ i, ∀ᵐ ω ∂μ, σ ω i = 1 ∨ σ ω i = -1)
    (hprob : ∀ i, μ.real {ω | σ ω i = 1} = 1 / 2)
    (hindep : iIndepFun (fun i : Fin n => fun ω => σ ω i) μ)
    (Ω' : Set (Fin n → ℝ))
    (hΩ' : Bornology.IsBounded Ω')
    (hint : Integrable (fun ω => ⨆ t ∈ Ω', |(n : ℝ)⁻¹ * ∑ i : Fin n, σ ω i * Φ i (t i)|) μ)
    (hint' : Integrable (fun ω => ⨆ t ∈ Ω', |(n : ℝ)⁻¹ * ∑ i : Fin n, σ ω i * t i|) μ),
    (∫ ω, ⨆ t ∈ Ω', |(n : ℝ)⁻¹ * ∑ i : Fin n, σ ω i * Φ i (t i)| ∂μ)
      ≤ 2 * b103 * (∫ ω, ⨆ t ∈ Ω', |(n : ℝ)⁻¹ * ∑ i : Fin n, σ ω i * t i| ∂μ))))

