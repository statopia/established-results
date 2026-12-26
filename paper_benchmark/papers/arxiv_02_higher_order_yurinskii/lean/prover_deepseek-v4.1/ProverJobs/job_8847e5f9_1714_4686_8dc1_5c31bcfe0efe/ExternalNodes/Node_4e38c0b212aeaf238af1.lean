import Lean
import ProverJobs.job_8847e5f9_1714_4686_8dc1_5c31bcfe0efe.Base

namespace PaperProofTasks.job_8847e5f9_1714_4686_8dc1_5c31bcfe0efe

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Filter Topology ENNReal in (∀ {𝒳 : Type*} [MetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace.SeparableSpace 𝒳]
    (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ δ : ℝ, 0 < δ → ∃ K : Set 𝒳, IsCompact K ∧ (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ P K)
    (hQ : ∀ δ : ℝ, 0 < δ → ∃ K : Set 𝒳, IsCompact K ∧ (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ Q K)
    (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 < ε'),
    (∃ (Ω : Type*) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
      letI : MeasurableSpace Ω := m
      IsProbabilityMeasure μ ∧
      ∃ (X Y : Ω → 𝒳),
        Measurable X ∧ Measurable Y ∧
        Measure.map X μ = P ∧ Measure.map Y μ = Q ∧
        μ {ω : Ω | ε < dist (X ω) (Y ω)} ≤ ENNReal.ofReal ε'
        ) ↔
    (∀ B : Set 𝒳, MeasurableSet B →
      P B ≤ Q {y : 𝒳 | Metric.infDist y B ≤ ε} + ENNReal.ofReal ε')))
axiom ext_section_10_3_theorem_8_strassen_s_theorem_4e38c0b2 : (open MeasureTheory ProbabilityTheory Filter Topology ENNReal in (∀ {𝒳 : Type*} [MetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace.SeparableSpace 𝒳]
    (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ δ : ℝ, 0 < δ → ∃ K : Set 𝒳, IsCompact K ∧ (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ P K)
    (hQ : ∀ δ : ℝ, 0 < δ → ∃ K : Set 𝒳, IsCompact K ∧ (1 : ℝ≥0∞) - ENNReal.ofReal δ ≤ Q K)
    (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 < ε'),
    (∃ (Ω : Type*) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
      letI : MeasurableSpace Ω := m
      IsProbabilityMeasure μ ∧
      ∃ (X Y : Ω → 𝒳),
        Measurable X ∧ Measurable Y ∧
        Measure.map X μ = P ∧ Measure.map Y μ = Q ∧
        μ {ω : Ω | ε < dist (X ω) (Y ω)} ≤ ENNReal.ofReal ε'
        ) ↔
    (∀ B : Set 𝒳, MeasurableSet B →
      P B ≤ Q {y : 𝒳 | Metric.infDist y B ≤ ε} + ENNReal.ofReal ε')))

