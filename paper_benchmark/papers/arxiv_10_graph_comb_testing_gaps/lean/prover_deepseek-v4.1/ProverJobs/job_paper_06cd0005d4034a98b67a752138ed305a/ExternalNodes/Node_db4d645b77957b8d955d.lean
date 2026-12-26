import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Filter Topology in (∀ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (μ : ℝ),
      0 < μ →
      (∀ ω, 0 ≤ X ω) →
      (∀ t : ℝ, 0 ≤ t → Integrable (fun ω => Real.exp (t * X ω)) P) →
      (∫ ω, X ω ∂P) = μ →
      (∀ t : ℝ, 0 < t → ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (μ * (Real.exp t - 1))) →
      ∀ k : ℝ, 0 < k →
        ∫ ω, (X ω / μ) ^ k ∂P
          ≤ (k / μ / Real.log (1 + k / μ)) ^ k))
axiom ext_ahle_2022_corollary_1_db4d645b : (open MeasureTheory ProbabilityTheory Filter Topology in (∀ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (μ : ℝ),
      0 < μ →
      (∀ ω, 0 ≤ X ω) →
      (∀ t : ℝ, 0 ≤ t → Integrable (fun ω => Real.exp (t * X ω)) P) →
      (∫ ω, X ω ∂P) = μ →
      (∀ t : ℝ, 0 < t → ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (μ * (Real.exp t - 1))) →
      ∀ k : ℝ, 0 < k →
        ∫ ω, (X ω / μ) ^ k ∂P
          ≤ (k / μ / Real.log (1 + k / μ)) ^ k))

