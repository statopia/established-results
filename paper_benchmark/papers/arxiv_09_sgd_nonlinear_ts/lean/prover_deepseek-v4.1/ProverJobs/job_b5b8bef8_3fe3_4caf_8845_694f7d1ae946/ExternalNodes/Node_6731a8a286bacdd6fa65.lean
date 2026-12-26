import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

-- External DAG node: ext_model_6 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Filter Topology in (open scoped ENNReal NNReal in (∀ (d : ℕ) (hd : 0 < d)
    (Ω : Type*) [mF : MeasurableSpace Ω] [mG : MeasurableSpace Ω]
    (hmG : mG ≤ mF)
    (P : @MeasureTheory.Measure Ω mF)
    (hP : @MeasureTheory.IsProbabilityMeasure Ω mF P)
    (p : ℝ) (hp : 2 ≤ p)
    (A B : Ω → EuclideanSpace ℝ (Fin d))
    (hA_meas : @Measurable Ω (EuclideanSpace ℝ (Fin d)) mG _ A)
    (hB_meas : @Measurable Ω (EuclideanSpace ℝ (Fin d)) mF _ B)
    (hA_mem : MemLp A (ENNReal.ofReal p) P)
    (hB_mem : MemLp B (ENNReal.ofReal p) P)
    (hB_cond : P[B|mG] =ᵐ[P] 0),
        (∫ x, ‖A x + B x‖ ^ p ∂P) ^ ((2 : ℝ) / p)
          ≤ (∫ x, ‖A x‖ ^ p ∂P) ^ ((2 : ℝ) / p)
            + (p - 1) * (∫ x, ‖B x‖ ^ p ∂P) ^ ((2 : ℝ) / p))))
axiom ExternalRevision_eda2d2c9c6d67746b350100524d19e05124702bef99f67dd476e66f0db63f46b.citation : (open MeasureTheory ProbabilityTheory Filter Topology in (open scoped ENNReal NNReal in (∀ (d : ℕ) (hd : 0 < d)
    (Ω : Type*) [mF : MeasurableSpace Ω] [mG : MeasurableSpace Ω]
    (hmG : mG ≤ mF)
    (P : @MeasureTheory.Measure Ω mF)
    (hP : @MeasureTheory.IsProbabilityMeasure Ω mF P)
    (p : ℝ) (hp : 2 ≤ p)
    (A B : Ω → EuclideanSpace ℝ (Fin d))
    (hA_meas : @Measurable Ω (EuclideanSpace ℝ (Fin d)) mG _ A)
    (hB_meas : @Measurable Ω (EuclideanSpace ℝ (Fin d)) mF _ B)
    (hA_mem : MemLp A (ENNReal.ofReal p) P)
    (hB_mem : MemLp B (ENNReal.ofReal p) P)
    (hB_cond : P[B|mG] =ᵐ[P] 0),
        (∫ x, ‖A x + B x‖ ^ p ∂P) ^ ((2 : ℝ) / p)
          ≤ (∫ x, ‖A x‖ ^ p ∂P) ^ ((2 : ℝ) / p)
            + (p - 1) * (∫ x, ‖B x‖ ^ p ∂P) ^ ((2 : ℝ) / p))))

