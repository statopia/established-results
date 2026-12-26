import Lean
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Base

namespace PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open Filter Topology MeasureTheory ProbabilityTheory in (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_mean : (∫ x : ℝ, x ∂ν) = 0)
    (hν_var : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hν_moments : ∀ q : ℝ, 0 < q → Integrable (fun x : ℝ => |x| ^ q) ν)
    (η : ℕ → ℕ → Ω → ℝ)
    (hη_meas : ∀ p : Statlib.Imported.UpperTriIndex,
      Measurable (Statlib.Imported.upperTriX η p))
    (hη_indep : iIndepFun
      (fun p : Statlib.Imported.UpperTriIndex => Statlib.Imported.upperTriX η p) μ)
    (hη_law : ∀ p : Statlib.Imported.UpperTriIndex,
      Measure.map (Statlib.Imported.upperTriX η p) μ = ν),
    ∀ᵐ ω ∂μ,
      Statlib.StatFoundation.Convergence.WeakConvergence
        (fun n : ℕ => Statlib.Imported.wignerESM η n ω)
        Statlib.Imported.semicircleProbMeasure))
axiom ext_bai_and_silverstein_2010_theorem_2_5_4e38c0b2 : (open Filter Topology MeasureTheory ProbabilityTheory in (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_mean : (∫ x : ℝ, x ∂ν) = 0)
    (hν_var : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hν_moments : ∀ q : ℝ, 0 < q → Integrable (fun x : ℝ => |x| ^ q) ν)
    (η : ℕ → ℕ → Ω → ℝ)
    (hη_meas : ∀ p : Statlib.Imported.UpperTriIndex,
      Measurable (Statlib.Imported.upperTriX η p))
    (hη_indep : iIndepFun
      (fun p : Statlib.Imported.UpperTriIndex => Statlib.Imported.upperTriX η p) μ)
    (hη_law : ∀ p : Statlib.Imported.UpperTriIndex,
      Measure.map (Statlib.Imported.upperTriX η p) μ = ν),
    ∀ᵐ ω ∂μ,
      Statlib.StatFoundation.Convergence.WeakConvergence
        (fun n : ℕ => Statlib.Imported.wignerESM η n ω)
        Statlib.Imported.semicircleProbMeasure))

