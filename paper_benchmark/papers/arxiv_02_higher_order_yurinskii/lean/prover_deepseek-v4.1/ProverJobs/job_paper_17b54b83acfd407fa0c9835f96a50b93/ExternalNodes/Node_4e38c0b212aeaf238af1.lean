import Lean
import ProverJobs.job_paper_17b54b83acfd407fa0c9835f96a50b93.Base

namespace PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Filter Topology ENNReal in (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (L : NNReal) (hL : 0 < L)
    (hf : LipschitzWith L f)
    (t : ℝ) (ht : 0 ≤ t),
    (Measure.map (⇑(PiLp.uniformEquiv 2 fun _ : Fin d => ℝ).symm)
        (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)).real
        {x : EuclideanSpace ℝ (Fin d) |
          f x ≥ ∫ y, f y ∂(Measure.map (⇑(PiLp.uniformEquiv 2 fun _ : Fin d => ℝ).symm)
            (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)) + t}
      ≤ Real.exp (- (t ^ 2) / (2 * (L : ℝ) ^ 2))))
axiom ext_gaussian_concentration_inequality_for_lipschitz_4e38c0b2 : (open MeasureTheory ProbabilityTheory Filter Topology ENNReal in (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (L : NNReal) (hL : 0 < L)
    (hf : LipschitzWith L f)
    (t : ℝ) (ht : 0 ≤ t),
    (Measure.map (⇑(PiLp.uniformEquiv 2 fun _ : Fin d => ℝ).symm)
        (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)).real
        {x : EuclideanSpace ℝ (Fin d) |
          f x ≥ ∫ y, f y ∂(Measure.map (⇑(PiLp.uniformEquiv 2 fun _ : Fin d => ℝ).symm)
            (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)) + t}
      ≤ Real.exp (- (t ^ 2) / (2 * (L : ℝ) ^ 2))))

