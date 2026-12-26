import Lean
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Base

namespace PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open Filter Topology MeasureTheory ProbabilityTheory in (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_mean : (∫ x : ℝ, x ∂ν) = 0)
    (hν_var : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hν_moments : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : Statlib.Imported.UpperTriIndex, Measurable (Statlib.Imported.upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : Statlib.Imported.UpperTriIndex => Statlib.Imported.upperTriX ε p) μ)
    (hε_law : ∀ p : Statlib.Imported.UpperTriIndex,
      Measure.map (Statlib.Imported.upperTriX ε p) μ = ν),
    (∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => Statlib.Imported.noiseEigenvalueProcess ε n 1 ω) atTop (𝓝 (2 : ℝ))
      ∧ Tendsto (fun n : ℕ => Statlib.Imported.noiseEigenvalueProcess ε n n ω) atTop (𝓝 (-2 : ℝ))) ∧
    (∀ η : ℝ, 0 < η →
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
        Statlib.Imported.noiseEigenvalueProcess ε n 1 ω ≤ 2 + η ∧
        -2 - η ≤ Statlib.Imported.noiseEigenvalueProcess ε n n ω)))
axiom ext_bai_and_silverstein_2010_theorem_5_2_db4d645b : (open Filter Topology MeasureTheory ProbabilityTheory in (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_mean : (∫ x : ℝ, x ∂ν) = 0)
    (hν_var : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hν_moments : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : Statlib.Imported.UpperTriIndex, Measurable (Statlib.Imported.upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : Statlib.Imported.UpperTriIndex => Statlib.Imported.upperTriX ε p) μ)
    (hε_law : ∀ p : Statlib.Imported.UpperTriIndex,
      Measure.map (Statlib.Imported.upperTriX ε p) μ = ν),
    (∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => Statlib.Imported.noiseEigenvalueProcess ε n 1 ω) atTop (𝓝 (2 : ℝ))
      ∧ Tendsto (fun n : ℕ => Statlib.Imported.noiseEigenvalueProcess ε n n ω) atTop (𝓝 (-2 : ℝ))) ∧
    (∀ η : ℝ, 0 < η →
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
        Statlib.Imported.noiseEigenvalueProcess ε n 1 ω ≤ 2 + η ∧
        -2 - η ≤ Statlib.Imported.noiseEigenvalueProcess ε n n ω)))

