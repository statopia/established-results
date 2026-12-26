import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

-- External DAG node: ext_model_5 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory Topology in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℂ)
    (hConj : ∀ (i j : ℕ) (ω : Ω), X j i ω = star (X i j ω))
    (hMeas : ∀ (i j : ℕ), Measurable (X i j))
    (hIndep : iIndepFun
      (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => X p.val.1 p.val.2) μ)
    (hDiagIID : ∀ i : ℕ, IdentDistrib (X i i) (X 0 0) μ μ)
    (hUpperIID : ∀ (i j : ℕ), i < j → IdentDistrib (X i j) (X 0 1) μ μ)
    (W : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hScale : ∀ (n : ℕ) (ω : Ω) (i j : Fin (n + 1)),
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * W n ω i j = X i.val j.val ω)
    (hHerm : ∀ (n : ℕ) (ω : Ω), (W n ω).IsHermitian)
    (c1 c2 : ℝ),
    (∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ⨆ i : Fin (n + 1), (hHerm n ω).eigenvalues i)
        atTop (𝓝 c1) ∧
      Tendsto (fun n : ℕ => ⨅ i : Fin (n + 1), (hHerm n ω).eigenvalues i)
        atTop (𝓝 c2)) ↔
    Integrable (fun ω : Ω => (X 0 0 ω).re ^ (2 : ℕ)) μ ∧
    (∫ ω, X 0 1 ω ∂μ) = 0 ∧
    (∃ sigma : ℝ, 0 ≤ sigma ∧
      (∫ ω, ‖X 0 1 ω‖ ^ (2 : ℕ) ∂μ) = sigma ^ (2 : ℕ) ∧
      Integrable (fun ω : Ω => ‖X 0 1 ω‖ ^ (4 : ℕ)) μ ∧
      c1 = 2 * sigma ∧ c2 = -2 * sigma)))
axiom ext_bai_and_silverstein_2010_theorem_5_2_f9016d08 : (open Filter MeasureTheory ProbabilityTheory Topology in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℂ)
    (hConj : ∀ (i j : ℕ) (ω : Ω), X j i ω = star (X i j ω))
    (hMeas : ∀ (i j : ℕ), Measurable (X i j))
    (hIndep : iIndepFun
      (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => X p.val.1 p.val.2) μ)
    (hDiagIID : ∀ i : ℕ, IdentDistrib (X i i) (X 0 0) μ μ)
    (hUpperIID : ∀ (i j : ℕ), i < j → IdentDistrib (X i j) (X 0 1) μ μ)
    (W : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hScale : ∀ (n : ℕ) (ω : Ω) (i j : Fin (n + 1)),
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * W n ω i j = X i.val j.val ω)
    (hHerm : ∀ (n : ℕ) (ω : Ω), (W n ω).IsHermitian)
    (c1 c2 : ℝ),
    (∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ⨆ i : Fin (n + 1), (hHerm n ω).eigenvalues i)
        atTop (𝓝 c1) ∧
      Tendsto (fun n : ℕ => ⨅ i : Fin (n + 1), (hHerm n ω).eigenvalues i)
        atTop (𝓝 c2)) ↔
    Integrable (fun ω : Ω => (X 0 0 ω).re ^ (2 : ℕ)) μ ∧
    (∫ ω, X 0 1 ω ∂μ) = 0 ∧
    (∃ sigma : ℝ, 0 ≤ sigma ∧
      (∫ ω, ‖X 0 1 ω‖ ^ (2 : ℕ) ∂μ) = sigma ^ (2 : ℕ) ∧
      Integrable (fun ω : Ω => ‖X 0 1 ω‖ ^ (4 : ℕ)) μ ∧
      c1 = 2 * sigma ∧ c2 = -2 * sigma)))

