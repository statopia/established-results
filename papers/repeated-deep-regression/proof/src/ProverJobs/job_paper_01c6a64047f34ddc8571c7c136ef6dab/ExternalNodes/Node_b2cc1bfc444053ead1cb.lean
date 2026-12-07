import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

-- External DAG node: ext_model_2 (AXIOM)
-- Talagrand concentration for a countably determined process. The separability
-- premise connects the pointwise class supremum to finite-subclass expectations.
example : Prop := (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (∀ {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 1 ≤ n) (𝓕 : Type*)
    (W : Ωp → Fin n → 𝓕 → ℝ)
    (h_separable : ∃ S : Set 𝓕, S.Countable ∧
      ∀ f : 𝓕, ∃ u : ℕ → 𝓕, (∀ k, u k ∈ S) ∧
        ∀ (ω : Ωp) (i : Fin n),
          Filter.Tendsto (fun k => W ω i (u k)) Filter.atTop (nhds (W ω i f)))
    (B101 B102 : ℝ)
    (hB101 : 0 ≤ B101) (hB102 : 0 ≤ B102)
    (h_indep : iIndepFun (fun i : Fin n => fun ω => fun f : 𝓕 => W ω i f) μ)
    (h_bound : ∀ (i : Fin n) (f : 𝓕), ∀ᵐ ω ∂μ, |W ω i f| ≤ B101)
    (h_meas : ∀ (i : Fin n) (f : 𝓕), Measurable (fun ω => W ω i f))
    (h_mean : ∀ (i : Fin n) (f : 𝓕), ∫ ω, W ω i f ∂μ = 0)
    (h_mom : ∀ (i : Fin n) (f : 𝓕), ∫ ω, (W ω i f) ^ 2 ∂μ ≤ B102)
            (t : ℝ) (ht : 0 ≤ t),
            μ.real {ω | (⨆ f : 𝓕, |(n : ℝ)⁻¹ * ∑ i : Fin n, W ω i f|) ≤
                2 * (sSup {y : ℝ | ∃ S : Finset 𝓕, ∃ hS : S.Nonempty,
                      y = ∫ ω', S.sup' hS (fun f => |(n : ℝ)⁻¹ * ∑ i : Fin n, W ω' i f|) ∂μ})
                  + Real.sqrt (8 * B102 * t / (n : ℝ)) + 35 * B101 * t / (n : ℝ)} ≥
              1 - Real.exp (-t))))
axiom ExternalRevision_c4dc75bc954da59b692294af14480d897fd899669225620c9ca307a80cdcacba.citation : (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (∀ {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 1 ≤ n) (𝓕 : Type*)
    (W : Ωp → Fin n → 𝓕 → ℝ)
    (h_separable : ∃ S : Set 𝓕, S.Countable ∧
      ∀ f : 𝓕, ∃ u : ℕ → 𝓕, (∀ k, u k ∈ S) ∧
        ∀ (ω : Ωp) (i : Fin n),
          Filter.Tendsto (fun k => W ω i (u k)) Filter.atTop (nhds (W ω i f)))
    (B101 B102 : ℝ)
    (hB101 : 0 ≤ B101) (hB102 : 0 ≤ B102)
    (h_indep : iIndepFun (fun i : Fin n => fun ω => fun f : 𝓕 => W ω i f) μ)
    (h_bound : ∀ (i : Fin n) (f : 𝓕), ∀ᵐ ω ∂μ, |W ω i f| ≤ B101)
    (h_meas : ∀ (i : Fin n) (f : 𝓕), Measurable (fun ω => W ω i f))
    (h_mean : ∀ (i : Fin n) (f : 𝓕), ∫ ω, W ω i f ∂μ = 0)
    (h_mom : ∀ (i : Fin n) (f : 𝓕), ∫ ω, (W ω i f) ^ 2 ∂μ ≤ B102)
            (t : ℝ) (ht : 0 ≤ t),
            μ.real {ω | (⨆ f : 𝓕, |(n : ℝ)⁻¹ * ∑ i : Fin n, W ω i f|) ≤
                2 * (sSup {y : ℝ | ∃ S : Finset 𝓕, ∃ hS : S.Nonempty,
                      y = ∫ ω', S.sup' hS (fun f => |(n : ℝ)⁻¹ * ∑ i : Fin n, W ω' i f|) ∂μ})
                  + Real.sqrt (8 * B102 * t / (n : ℝ)) + 35 * B101 * t / (n : ℝ)} ≥
              1 - Real.exp (-t))))

