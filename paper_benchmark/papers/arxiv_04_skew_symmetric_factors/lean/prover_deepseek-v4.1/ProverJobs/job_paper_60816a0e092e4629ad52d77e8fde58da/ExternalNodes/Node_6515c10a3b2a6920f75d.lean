import Lean
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Base

namespace PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (tau : ℝ) (htau : 0 < tau)
    (X : ℕ → ℕ → Ω → ℂ)
    (hX_meas : ∀ k l : ℕ, Measurable (X k l))
    (hX_indep : iIndepFun (fun p : UpperTriIndex => X p.1.1 p.1.2) μ)
    (hX_ident : ∀ p q : UpperTriIndex,
      IdentDistrib (X p.1.1 p.1.2) (X q.1.1 q.1.2) μ μ)
    (hX_mean : ∀ p : UpperTriIndex, ∫ ω, X p.1.1 p.1.2 ω ∂μ = 0)
    (hX_second : ∀ p : UpperTriIndex,
      ∫ ω, ‖X p.1.1 p.1.2 ω‖ ^ 2 ∂μ = tau ^ 2)
    (hX_fourth : ∀ p : UpperTriIndex,
      Integrable (fun ω => ‖X p.1.1 p.1.2 ω‖ ^ 4) μ)
    (W : ∀ (n : ℕ) (ω : Ω), Matrix (Fin n) (Fin n) ℂ)
    (hW_entry : ∀ (n : ℕ) (ω : Ω) (i j : Fin n), (i : ℕ) < (j : ℕ) →
      W n ω i j = X i.val j.val ω / (Real.sqrt (n : ℝ) : ℂ))
    (hW_conj : ∀ (n : ℕ) (ω : Ω) (i j : Fin n),
      W n ω j i = star (W n ω i j))
    (hW_diag : ∀ (n : ℕ) (ω : Ω) (i : Fin n), W n ω i i = 0),
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ =>
        sSup {lam : ℝ | ∃ z : Fin n → ℂ, (∑ i : Fin n, ‖z i‖ ^ 2) = 1 ∧
          lam = (∑ i : Fin n, (star (z i) * ∑ j : Fin n, W n ω i j * z j)).re})
      atTop (nhds (2 * tau))))
axiom ext_z_d_bai_methodologies_in_spectral_analysis_of_6515c10a : (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (tau : ℝ) (htau : 0 < tau)
    (X : ℕ → ℕ → Ω → ℂ)
    (hX_meas : ∀ k l : ℕ, Measurable (X k l))
    (hX_indep : iIndepFun (fun p : UpperTriIndex => X p.1.1 p.1.2) μ)
    (hX_ident : ∀ p q : UpperTriIndex,
      IdentDistrib (X p.1.1 p.1.2) (X q.1.1 q.1.2) μ μ)
    (hX_mean : ∀ p : UpperTriIndex, ∫ ω, X p.1.1 p.1.2 ω ∂μ = 0)
    (hX_second : ∀ p : UpperTriIndex,
      ∫ ω, ‖X p.1.1 p.1.2 ω‖ ^ 2 ∂μ = tau ^ 2)
    (hX_fourth : ∀ p : UpperTriIndex,
      Integrable (fun ω => ‖X p.1.1 p.1.2 ω‖ ^ 4) μ)
    (W : ∀ (n : ℕ) (ω : Ω), Matrix (Fin n) (Fin n) ℂ)
    (hW_entry : ∀ (n : ℕ) (ω : Ω) (i j : Fin n), (i : ℕ) < (j : ℕ) →
      W n ω i j = X i.val j.val ω / (Real.sqrt (n : ℝ) : ℂ))
    (hW_conj : ∀ (n : ℕ) (ω : Ω) (i j : Fin n),
      W n ω j i = star (W n ω i j))
    (hW_diag : ∀ (n : ℕ) (ω : Ω) (i : Fin n), W n ω i i = 0),
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ =>
        sSup {lam : ℝ | ∃ z : Fin n → ℂ, (∑ i : Fin n, ‖z i‖ ^ 2) = 1 ∧
          lam = (∑ i : Fin n, (star (z i) * ∑ j : Fin n, W n ω i j * z j)).re})
      atTop (nhds (2 * tau))))

