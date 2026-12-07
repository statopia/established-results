import Lean
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

-- External DAG node: ext_model_4 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (open Statlib.Nonparametric.Vocabulary in (∀ (n : ℕ) (hn : 1 ≤ n)
    
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    
    (𝒳 : Type*) [MeasurableSpace 𝒳] (𝓕 : Set (𝒳 → ℝ)) (h𝓕_countable : 𝓕.Countable)
    
    (W : Ωp → Fin n → {f : 𝒳 → ℝ // f ∈ 𝓕} → ℝ)
    
    (B101 B102 : ℝ) (hB101 : 0 ≤ B101) (hB102 : 0 ≤ B102)
    
    (hW_meas : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}), Measurable (fun ω => W ω i f))
    
    (hW_indep : iIndepFun (fun i (ω : Ωp) => (fun f : {f : 𝒳 → ℝ // f ∈ 𝓕} => W ω i f)) μ)
    
    (hW_bound : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}), ∀ᵐ ω ∂μ, |W ω i f| ≤ B101)
    
    (hW_integrable : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}),
      Integrable (fun ω => W ω i f) μ)
    (hW_mean : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}), ∫ ω, W ω i f ∂μ = 0)
    
    (hW_sq_integrable : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}),
      Integrable (fun ω => (W ω i f) ^ 2) μ)
    (hW_sq : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}), ∫ ω, (W ω i f) ^ 2 ∂μ ≤ B102)
    
    
    (h_sup_meas : Measurable (fun ω => ⨆ f : {f : 𝒳 → ℝ // f ∈ 𝓕},
      |(n : ℝ)⁻¹ * ∑ k : Fin n, W ω k f|))
    (h_sup_int : Integrable (fun ω => ⨆ f : {f : 𝒳 → ℝ // f ∈ 𝓕},
      |(n : ℝ)⁻¹ * ∑ k : Fin n, W ω k f|) μ)
    
    (t : ℝ) (ht : 0 ≤ t), 1 - Real.exp (-t) ≤
        μ.real {ω | (⨆ f : {f : 𝒳 → ℝ // f ∈ 𝓕},
              |(n : ℝ)⁻¹ * ∑ k : Fin n, W ω k f|)
            ≤ 2 * (∫ ω, (⨆ f : {f : 𝒳 → ℝ // f ∈ 𝓕},
                  |(n : ℝ)⁻¹ * ∑ k : Fin n, W ω k f|) ∂μ)
              + Real.sqrt (8 * B102 * t / (n : ℝ))
              + 35 * B101 * t / (n : ℝ)}))))
axiom ext_model_4 : (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (open Statlib.Nonparametric.Vocabulary in (∀ (n : ℕ) (hn : 1 ≤ n)
    
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    
    (𝒳 : Type*) [MeasurableSpace 𝒳] (𝓕 : Set (𝒳 → ℝ)) (h𝓕_countable : 𝓕.Countable)
    
    (W : Ωp → Fin n → {f : 𝒳 → ℝ // f ∈ 𝓕} → ℝ)
    
    (B101 B102 : ℝ) (hB101 : 0 ≤ B101) (hB102 : 0 ≤ B102)
    
    (hW_meas : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}), Measurable (fun ω => W ω i f))
    
    (hW_indep : iIndepFun (fun i (ω : Ωp) => (fun f : {f : 𝒳 → ℝ // f ∈ 𝓕} => W ω i f)) μ)
    
    (hW_bound : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}), ∀ᵐ ω ∂μ, |W ω i f| ≤ B101)
    
    (hW_integrable : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}),
      Integrable (fun ω => W ω i f) μ)
    (hW_mean : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}), ∫ ω, W ω i f ∂μ = 0)
    
    (hW_sq_integrable : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}),
      Integrable (fun ω => (W ω i f) ^ 2) μ)
    (hW_sq : ∀ (i : Fin n) (f : {f : 𝒳 → ℝ // f ∈ 𝓕}), ∫ ω, (W ω i f) ^ 2 ∂μ ≤ B102)
    
    
    (h_sup_meas : Measurable (fun ω => ⨆ f : {f : 𝒳 → ℝ // f ∈ 𝓕},
      |(n : ℝ)⁻¹ * ∑ k : Fin n, W ω k f|))
    (h_sup_int : Integrable (fun ω => ⨆ f : {f : 𝒳 → ℝ // f ∈ 𝓕},
      |(n : ℝ)⁻¹ * ∑ k : Fin n, W ω k f|) μ)
    
    (t : ℝ) (ht : 0 ≤ t), 1 - Real.exp (-t) ≤
        μ.real {ω | (⨆ f : {f : 𝒳 → ℝ // f ∈ 𝓕},
              |(n : ℝ)⁻¹ * ∑ k : Fin n, W ω k f|)
            ≤ 2 * (∫ ω, (⨆ f : {f : 𝒳 → ℝ // f ∈ 𝓕},
                  |(n : ℝ)⁻¹ * ∑ k : Fin n, W ω k f|) ∂μ)
              + Real.sqrt (8 * B102 * t / (n : ℝ))
              + 35 * B101 * t / (n : ℝ)}))))

