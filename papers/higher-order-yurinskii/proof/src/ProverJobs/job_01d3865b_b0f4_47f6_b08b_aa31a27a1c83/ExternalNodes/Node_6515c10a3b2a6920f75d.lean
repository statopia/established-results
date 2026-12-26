import Lean
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Base

namespace PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (∀ {E : Type*} [MetricSpace E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (mu nu : MeasureTheory.Measure E)
    [MeasureTheory.IsProbabilityMeasure mu] [MeasureTheory.IsProbabilityMeasure nu]
    (r eps : ℝ) (hr : 0 ≤ r) (heps : 0 ≤ eps)
    (h : ∀ A : Set E, MeasurableSet A →
      mu A ≤ nu {y : E | Metric.infEDist y A ≤ ENNReal.ofReal r} + ENNReal.ofReal eps),
    ∃ pi : MeasureTheory.Measure (E × E),
      MeasureTheory.IsProbabilityMeasure pi ∧
      MeasureTheory.Measure.map Prod.fst pi = mu ∧
      MeasureTheory.Measure.map Prod.snd pi = nu ∧
      pi {z : E × E | r < dist z.1 z.2} ≤ ENNReal.ofReal eps)
axiom ext_strassen_s_theorem_pollard_2002_section_10_3_6515c10a : (∀ {E : Type*} [MetricSpace E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (mu nu : MeasureTheory.Measure E)
    [MeasureTheory.IsProbabilityMeasure mu] [MeasureTheory.IsProbabilityMeasure nu]
    (r eps : ℝ) (hr : 0 ≤ r) (heps : 0 ≤ eps)
    (h : ∀ A : Set E, MeasurableSet A →
      mu A ≤ nu {y : E | Metric.infEDist y A ≤ ENNReal.ofReal r} + ENNReal.ofReal eps),
    ∃ pi : MeasureTheory.Measure (E × E),
      MeasureTheory.IsProbabilityMeasure pi ∧
      MeasureTheory.Measure.map Prod.fst pi = mu ∧
      MeasureTheory.Measure.map Prod.snd pi = nu ∧
      pi {z : E × E | r < dist z.1 z.2} ≤ ENNReal.ofReal eps)

