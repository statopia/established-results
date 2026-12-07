import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

-- External DAG node: ext_model_2 (AXIOM)
-- Talagrand concentration is used only for countable classes, with nonnegative
-- envelope and variance bounds; the finite-subclass expectation convention
-- alone does not justify a probability statement for an arbitrary class.
example : Prop := (∀ (n : ℕ), 1 ≤ n →
      ∀ (𝒳 : Type*) (𝓕 : Set (𝒳 → ℝ)), 𝓕.Countable →
        ∀ (Ωp : Type*) [MeasurableSpace Ωp] (μ : MeasureTheory.Measure Ωp),
          MeasureTheory.IsProbabilityMeasure μ →
          ∀ (W : Ωp → Fin n → (𝒳 → ℝ) → ℝ) (b101 b102 : ℝ),
            0 ≤ b101 → 0 ≤ b102 →
            
            (∀ i f, f ∈ 𝓕 → Measurable (fun ω => W ω i f)) →
            
            ProbabilityTheory.iIndepFun (fun i : Fin n => fun ω => fun f : {g : 𝒳 → ℝ // g ∈ 𝓕} => W ω i f.1) μ →
            
            (∀ i f, f ∈ 𝓕 → ∀ ω, |W ω i f| ≤ b101) →
            
            (∀ i f, f ∈ 𝓕 → MeasureTheory.Integrable (fun ω => W ω i f) μ) →
            (∀ i f, f ∈ 𝓕 → ∫ ω, W ω i f ∂μ = 0) →
            
            (∀ i f, f ∈ 𝓕 → MeasureTheory.Integrable (fun ω => W ω i f ^ 2) μ) →
            (∀ i f, f ∈ 𝓕 → ∫ ω, W ω i f ^ 2 ∂μ ≤ b102) →
            
            
            
            ∀ (t : ℝ), 0 ≤ t →
              1 - Real.exp (-t) ≤
                μ.real {ω |
                  (⨆ (Fs : {Fs : Finset (𝒳 → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕}),
                    if h : Fs.1.Nonempty then
                      Fs.1.sup' h (fun f => |(n : ℝ)⁻¹ * ∑ i : Fin n, W ω i f|)
                    else 0)
                  ≤ 2 * (⨆ (Fs : {Fs : Finset (𝒳 → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕}),
                      ∫ ω', (if h : Fs.1.Nonempty then
                        Fs.1.sup' h (fun f => |(n : ℝ)⁻¹ * ∑ i : Fin n, W ω' i f|)
                        else 0) ∂μ)
                    + Real.sqrt (8 * b102 * t / (n : ℝ))
                    + 35 * b101 * t / (n : ℝ)})
axiom ext_model_2 : (∀ (n : ℕ), 1 ≤ n →
      ∀ (𝒳 : Type*) (𝓕 : Set (𝒳 → ℝ)), 𝓕.Countable →
        ∀ (Ωp : Type*) [MeasurableSpace Ωp] (μ : MeasureTheory.Measure Ωp),
          MeasureTheory.IsProbabilityMeasure μ →
          ∀ (W : Ωp → Fin n → (𝒳 → ℝ) → ℝ) (b101 b102 : ℝ),
            0 ≤ b101 → 0 ≤ b102 →
            
            (∀ i f, f ∈ 𝓕 → Measurable (fun ω => W ω i f)) →
            
            ProbabilityTheory.iIndepFun (fun i : Fin n => fun ω => fun f : {g : 𝒳 → ℝ // g ∈ 𝓕} => W ω i f.1) μ →
            
            (∀ i f, f ∈ 𝓕 → ∀ ω, |W ω i f| ≤ b101) →
            
            (∀ i f, f ∈ 𝓕 → MeasureTheory.Integrable (fun ω => W ω i f) μ) →
            (∀ i f, f ∈ 𝓕 → ∫ ω, W ω i f ∂μ = 0) →
            
            (∀ i f, f ∈ 𝓕 → MeasureTheory.Integrable (fun ω => W ω i f ^ 2) μ) →
            (∀ i f, f ∈ 𝓕 → ∫ ω, W ω i f ^ 2 ∂μ ≤ b102) →
            
            
            
            ∀ (t : ℝ), 0 ≤ t →
              1 - Real.exp (-t) ≤
                μ.real {ω |
                  (⨆ (Fs : {Fs : Finset (𝒳 → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕}),
                    if h : Fs.1.Nonempty then
                      Fs.1.sup' h (fun f => |(n : ℝ)⁻¹ * ∑ i : Fin n, W ω i f|)
                    else 0)
                  ≤ 2 * (⨆ (Fs : {Fs : Finset (𝒳 → ℝ) // ∀ f ∈ Fs, f ∈ 𝓕}),
                      ∫ ω', (if h : Fs.1.Nonempty then
                        Fs.1.sup' h (fun f => |(n : ℝ)⁻¹ * ∑ i : Fin n, W ω' i f|)
                        else 0) ∂μ)
                    + Real.sqrt (8 * b102 * t / (n : ℝ))
                    + 35 * b101 * t / (n : ℝ)})

