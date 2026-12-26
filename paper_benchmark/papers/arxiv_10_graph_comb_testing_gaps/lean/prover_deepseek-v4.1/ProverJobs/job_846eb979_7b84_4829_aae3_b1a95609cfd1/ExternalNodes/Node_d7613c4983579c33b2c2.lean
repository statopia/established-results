import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

-- External DAG node: ext_model_6 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory in (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hX_int : Integrable X P)
    (hmu_pos : 0 < ∫ ω, X ω ∂P)
    (hmgf : ∀ t : ℝ, 0 < t →
      ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp ((∫ ω, X ω ∂P) * (Real.exp t - 1)))
    (r : ℝ) (hr : 0 < r),
    (∫ ω, (X ω / (∫ ω', X ω' ∂P)) ^ r ∂P
        ≤ ((r / (∫ ω, X ω ∂P)) / Real.log (1 + r / (∫ ω, X ω ∂P))) ^ r) ∧
      (((r / (∫ ω, X ω ∂P)) / Real.log (1 + r / (∫ ω, X ω ∂P))) ^ r
        ≤ (1 + r / (2 * (∫ ω, X ω ∂P))) ^ r) ∧
      ((1 + r / (2 * (∫ ω, X ω ∂P))) ^ r
        ≤ Real.exp (r ^ 2 / (2 * (∫ ω, X ω ∂P))))))
axiom ext_moment_bound_of_ahle_2022_d7613c49 : (open MeasureTheory ProbabilityTheory in (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hX_int : Integrable X P)
    (hmu_pos : 0 < ∫ ω, X ω ∂P)
    (hmgf : ∀ t : ℝ, 0 < t →
      ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp ((∫ ω, X ω ∂P) * (Real.exp t - 1)))
    (r : ℝ) (hr : 0 < r),
    (∫ ω, (X ω / (∫ ω', X ω' ∂P)) ^ r ∂P
        ≤ ((r / (∫ ω, X ω ∂P)) / Real.log (1 + r / (∫ ω, X ω ∂P))) ^ r) ∧
      (((r / (∫ ω, X ω ∂P)) / Real.log (1 + r / (∫ ω, X ω ∂P))) ^ r
        ≤ (1 + r / (2 * (∫ ω, X ω ∂P))) ^ r) ∧
      ((1 + r / (2 * (∫ ω, X ω ∂P))) ^ r
        ≤ Real.exp (r ^ 2 / (2 * (∫ ω, X ω ∂P))))))

