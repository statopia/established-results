import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory Topology Statlib.Imported in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : ℝ) (ht : 0 < t)
    (eps : SkewSpikeNoiseIndex → Ω → ℂ)
    (hMeasurable : ∀ p : SkewSpikeNoiseIndex, Measurable (eps p))
    (hIndependent : iIndepFun eps μ)
    (hIdentical : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (eps p) (eps q) μ μ)
    (hIntegrable : ∀ p : SkewSpikeNoiseIndex, Integrable (eps p) μ)
    (hMean : ∀ p : SkewSpikeNoiseIndex, (∫ ω, eps p ω ∂μ) = 0)
    (hSecondIntegrable : ∀ p : SkewSpikeNoiseIndex,
      Integrable (fun ω : Ω => ‖eps p ω‖ ^ (2 : ℕ)) μ)
    (hSecond : ∀ p : SkewSpikeNoiseIndex, (∫ ω, ‖eps p ω‖ ^ (2 : ℕ) ∂μ) = t ^ (2 : ℕ))
    (hFourth : ∀ p : SkewSpikeNoiseIndex,
      Integrable (fun ω : Ω => ‖eps p ω‖ ^ (4 : ℕ)) μ)
    (T : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hEntries : ∀ (n : ℕ) (ω : Ω) (a b : Fin n),
      T n ω a b = if hab : a.val < b.val then eps ⟨(a.val, b.val), hab⟩ ω
        else if hba : b.val < a.val then star (eps ⟨(b.val, a.val), hba⟩ ω) else 0)
    (hHermitian : ∀ (n : ℕ) (ω : Ω),
      (((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) • T (n + 1) ω).IsHermitian),
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (hHermitian n ω).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos n⟩) atTop (𝓝 (2 * t))))
axiom ext_bai_yin_largest_eigenvalue_theorem_bai_1999_4e38c0b2 : (open Filter MeasureTheory ProbabilityTheory Topology Statlib.Imported in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : ℝ) (ht : 0 < t)
    (eps : SkewSpikeNoiseIndex → Ω → ℂ)
    (hMeasurable : ∀ p : SkewSpikeNoiseIndex, Measurable (eps p))
    (hIndependent : iIndepFun eps μ)
    (hIdentical : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (eps p) (eps q) μ μ)
    (hIntegrable : ∀ p : SkewSpikeNoiseIndex, Integrable (eps p) μ)
    (hMean : ∀ p : SkewSpikeNoiseIndex, (∫ ω, eps p ω ∂μ) = 0)
    (hSecondIntegrable : ∀ p : SkewSpikeNoiseIndex,
      Integrable (fun ω : Ω => ‖eps p ω‖ ^ (2 : ℕ)) μ)
    (hSecond : ∀ p : SkewSpikeNoiseIndex, (∫ ω, ‖eps p ω‖ ^ (2 : ℕ) ∂μ) = t ^ (2 : ℕ))
    (hFourth : ∀ p : SkewSpikeNoiseIndex,
      Integrable (fun ω : Ω => ‖eps p ω‖ ^ (4 : ℕ)) μ)
    (T : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hEntries : ∀ (n : ℕ) (ω : Ω) (a b : Fin n),
      T n ω a b = if hab : a.val < b.val then eps ⟨(a.val, b.val), hab⟩ ω
        else if hba : b.val < a.val then star (eps ⟨(b.val, a.val), hba⟩ ω) else 0)
    (hHermitian : ∀ (n : ℕ) (ω : Ω),
      (((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) • T (n + 1) ω).IsHermitian),
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (hHermitian n ω).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos n⟩) atTop (𝓝 (2 * t))))

