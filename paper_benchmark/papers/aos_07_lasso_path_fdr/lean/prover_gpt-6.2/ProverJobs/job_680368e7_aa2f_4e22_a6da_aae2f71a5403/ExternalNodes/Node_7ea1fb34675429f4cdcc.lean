import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

-- External DAG node: ext_model_14 (AXIOM)
example : Prop := (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped NNReal in (∀ (delta : ℝ) (hDelta : 0 < delta)
    (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    {Ω : ℕ → Type*} [∀ m : ℕ, MeasurableSpace (Ω m)]
    (μ : ∀ m : ℕ, Measure (Ω m)) [∀ m : ℕ, IsProbabilityMeasure (μ m)]
    (X : ∀ m : ℕ, Ω m → LassoDesign (n m) (p m))
    (hX : ∀ m : ℕ, Measurable (X m))
    (hLaw : ∀ m : ℕ, (μ m).map (X m) =
      Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))),
    ∀ r : ℝ, 0 < r →
      Tendsto (fun m : ℕ => (μ m).real {ω : Ω m |
        r < |‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X m ω))‖ -
          (1 + (Real.sqrt delta)⁻¹)|}) atTop (𝓝 (0 : ℝ)))))
axiom ext_gaussian_largest_singular_value_limit_7ea1fb34 : (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped NNReal in (∀ (delta : ℝ) (hDelta : 0 < delta)
    (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    {Ω : ℕ → Type*} [∀ m : ℕ, MeasurableSpace (Ω m)]
    (μ : ∀ m : ℕ, Measure (Ω m)) [∀ m : ℕ, IsProbabilityMeasure (μ m)]
    (X : ∀ m : ℕ, Ω m → LassoDesign (n m) (p m))
    (hX : ∀ m : ℕ, Measurable (X m))
    (hLaw : ∀ m : ℕ, (μ m).map (X m) =
      Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))),
    ∀ r : ℝ, 0 < r →
      Tendsto (fun m : ℕ => (μ m).real {ω : Ω m |
        r < |‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X m ω))‖ -
          (1 + (Real.sqrt delta)⁻¹)|}) atTop (𝓝 (0 : ℝ)))))

