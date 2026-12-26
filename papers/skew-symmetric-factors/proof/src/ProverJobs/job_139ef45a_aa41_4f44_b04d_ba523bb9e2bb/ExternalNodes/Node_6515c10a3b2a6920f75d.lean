import Statlib.RandomMatrix.Vocabulary.Distributions
import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory Topology Statlib.Imported in (open scoped BigOperators in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (entries : SkewSpikeNoiseIndex → Ω → ℂ)
    (hMeas : ∀ p : SkewSpikeNoiseIndex, Measurable (entries p))
    (hIndep : iIndepFun entries μ)
    (hIdent : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (entries p) (entries q) μ μ)
    (hIntegrable : ∀ p : SkewSpikeNoiseIndex, Integrable (entries p) μ)
    (hCentered : ∀ p : SkewSpikeNoiseIndex, (∫ ω, entries p ω ∂μ) = 0)
    (hSecondIntegrable : ∀ p : SkewSpikeNoiseIndex,
      Integrable (fun ω : Ω => ‖entries p ω‖ ^ (2 : ℕ)) μ)
    (hSecond : ∀ p : SkewSpikeNoiseIndex,
      (∫ ω, ‖entries p ω‖ ^ (2 : ℕ) ∂μ) = 1)
    (T : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hHermitian : ∀ (n : ℕ) (ω : Ω), (T n ω).IsHermitian)
    (hDiag : ∀ (n : ℕ) (ω : Ω) (a : Fin n), T n ω a a = 0)
    (hUpper : ∀ (n : ℕ) (ω : Ω) (a b : Fin n) (hab : a.val < b.val),
      T n ω a b = entries ⟨(a.val, b.val), hab⟩ ω),
    ∀ᵐ ω ∂μ, ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ j : Fin n, f ((hHermitian n ω).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm j) / Real.sqrt (n : ℝ)))
        atTop (𝓝 (∫ x, f x ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure)))))
axiom ext_semicircle_law_bai_and_silverstein_2010_theorem_6515c10a : (open Filter MeasureTheory ProbabilityTheory Topology Statlib.Imported in (open scoped BigOperators in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (entries : SkewSpikeNoiseIndex → Ω → ℂ)
    (hMeas : ∀ p : SkewSpikeNoiseIndex, Measurable (entries p))
    (hIndep : iIndepFun entries μ)
    (hIdent : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (entries p) (entries q) μ μ)
    (hIntegrable : ∀ p : SkewSpikeNoiseIndex, Integrable (entries p) μ)
    (hCentered : ∀ p : SkewSpikeNoiseIndex, (∫ ω, entries p ω ∂μ) = 0)
    (hSecondIntegrable : ∀ p : SkewSpikeNoiseIndex,
      Integrable (fun ω : Ω => ‖entries p ω‖ ^ (2 : ℕ)) μ)
    (hSecond : ∀ p : SkewSpikeNoiseIndex,
      (∫ ω, ‖entries p ω‖ ^ (2 : ℕ) ∂μ) = 1)
    (T : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hHermitian : ∀ (n : ℕ) (ω : Ω), (T n ω).IsHermitian)
    (hDiag : ∀ (n : ℕ) (ω : Ω) (a : Fin n), T n ω a a = 0)
    (hUpper : ∀ (n : ℕ) (ω : Ω) (a b : Fin n) (hab : a.val < b.val),
      T n ω a b = entries ⟨(a.val, b.val), hab⟩ ω),
    ∀ᵐ ω ∂μ, ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        ∑ j : Fin n, f ((hHermitian n ω).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm j) / Real.sqrt (n : ℝ)))
        atTop (𝓝 (∫ x, f x ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure)))))

