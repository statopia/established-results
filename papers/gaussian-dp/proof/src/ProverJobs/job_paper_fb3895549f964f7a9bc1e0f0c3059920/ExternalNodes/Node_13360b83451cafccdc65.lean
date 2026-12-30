import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open MeasureTheory in (open ProbabilityTheory in (open Filter Topology in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ)
    (mu : Fin n → ℝ)
    (hmu : ∀ i, ∫ ω, X i ω ∂μ = mu i)
    (sigma2 : Fin n → ℝ)
    (hsigma2 : ∀ i, 0 ≤ sigma2 i)
    (hvar : ∀ i, ∫ ω, (X i ω - mu i) ^ 2 ∂μ = sigma2 i)
    (hL1 : ∀ i, Integrable (fun ω => X i ω) μ)
    (hL2 : ∀ i, Integrable (fun ω => (X i ω - mu i) ^ 2) μ)
    (hL3 : ∀ i, Integrable (fun ω => |X i ω - mu i| ^ 3) μ)
    (rho3 : Fin n → ℝ)
    (hrho3 : ∀ i, ∫ ω, |X i ω - mu i| ^ 3 ∂μ = rho3 i)
    (hsigma2Pos : 0 < ∑ i, sigma2 i),
    ∀ x : ℝ,
      |μ.real {ω | (∑ i, X i ω - ∑ i, mu i) / Real.sqrt (∑ i, sigma2 i) ≤ x}
        - (ProbabilityTheory.gaussianReal (0 : ℝ) 1).real (Set.Iic x)|
        ≤ (0.56 : ℝ) * (∑ i, rho3 i) / (∑ i, sigma2 i) ^ ((3 : ℝ) / 2)))))
axiom ExternalRevision_eed91f06546a497083732f4e63311c80e29418f32a2f28c15d1d42ea03f12910.citation : (open MeasureTheory in (open ProbabilityTheory in (open Filter Topology in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X μ)
    (mu : Fin n → ℝ)
    (hmu : ∀ i, ∫ ω, X i ω ∂μ = mu i)
    (sigma2 : Fin n → ℝ)
    (hsigma2 : ∀ i, 0 ≤ sigma2 i)
    (hvar : ∀ i, ∫ ω, (X i ω - mu i) ^ 2 ∂μ = sigma2 i)
    (hL1 : ∀ i, Integrable (fun ω => X i ω) μ)
    (hL2 : ∀ i, Integrable (fun ω => (X i ω - mu i) ^ 2) μ)
    (hL3 : ∀ i, Integrable (fun ω => |X i ω - mu i| ^ 3) μ)
    (rho3 : Fin n → ℝ)
    (hrho3 : ∀ i, ∫ ω, |X i ω - mu i| ^ 3 ∂μ = rho3 i)
    (hsigma2Pos : 0 < ∑ i, sigma2 i),
    ∀ x : ℝ,
      |μ.real {ω | (∑ i, X i ω - ∑ i, mu i) / Real.sqrt (∑ i, sigma2 i) ≤ x}
        - (ProbabilityTheory.gaussianReal (0 : ℝ) 1).real (Set.Iic x)|
        ≤ (0.56 : ℝ) * (∑ i, rho3 i) / (∑ i, sigma2 i) ^ ((3 : ℝ) / 2)))))

