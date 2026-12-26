import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

-- External DAG node: ext_model_4 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory Topology in (open scoped BigOperators in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hHermitian : ∀ (n : ℕ) (ω : Ω), (X n ω).IsHermitian)
    (hMeasurable : ∀ (n : ℕ) (i j : Fin n), Measurable (fun ω : Ω => X n ω i j))
    (hIndependent : ∀ n : ℕ, iIndepFun
      (fun (p : {p : Fin n × Fin n // p.1 ≤ p.2}) (ω : Ω) => X n ω p.val.1 p.val.2) μ)
    (hDiagonalLaw : ∀ (n m : ℕ) (i : Fin n) (j : Fin m),
      IdentDistrib (fun ω : Ω => (X n ω i i).re) (fun ω : Ω => (X m ω j j).re) μ μ)
    (hUpperLaw : ∀ (n m : ℕ) (p : Statlib.Imported.SkewSpikeNoiseIndexAt n)
        (q : Statlib.Imported.SkewSpikeNoiseIndexAt m),
      IdentDistrib (fun ω : Ω => X n ω p.val.1 p.val.2)
        (fun ω : Ω => X m ω q.val.1 q.val.2) μ μ)
    (hSquareIntegrable : ∀ (n : ℕ) (p : Statlib.Imported.SkewSpikeNoiseIndexAt n),
      MemLp (fun ω : Ω => X n ω p.val.1 p.val.2) 2 μ)
    (hVariance : ∀ (n : ℕ) (p : Statlib.Imported.SkewSpikeNoiseIndexAt n),
      (∫ ω, ‖X n ω p.val.1 p.val.2 - (∫ s, X n s p.val.1 p.val.2 ∂μ)‖ ^ (2 : ℕ) ∂μ) = 1),
    let eig (n : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
      (Real.sqrt (n : ℝ))⁻¹ * (hHermitian n ω).eigenvalues i
    let sc : Measure ℝ := volume.withDensity (fun t : ℝ =>
      ENNReal.ofReal (if t ∈ Set.Icc (-2 : ℝ) 2 then
        (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ (2 : ℕ)) else 0))
    ∀ᵐ ω ∂μ,
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f (eig n ω i))
          atTop (𝓝 (∫ t, f t ∂sc))) ∧
      (∀ x : ℝ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, if eig n ω i ≤ x then (1 : ℝ) else 0)
          atTop (𝓝 (sc.real (Set.Iic x)))))))
axiom ext_bai_and_silverstein_2010_theorem_2_5_103826e3 : (open Filter MeasureTheory ProbabilityTheory Topology in (open scoped BigOperators in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hHermitian : ∀ (n : ℕ) (ω : Ω), (X n ω).IsHermitian)
    (hMeasurable : ∀ (n : ℕ) (i j : Fin n), Measurable (fun ω : Ω => X n ω i j))
    (hIndependent : ∀ n : ℕ, iIndepFun
      (fun (p : {p : Fin n × Fin n // p.1 ≤ p.2}) (ω : Ω) => X n ω p.val.1 p.val.2) μ)
    (hDiagonalLaw : ∀ (n m : ℕ) (i : Fin n) (j : Fin m),
      IdentDistrib (fun ω : Ω => (X n ω i i).re) (fun ω : Ω => (X m ω j j).re) μ μ)
    (hUpperLaw : ∀ (n m : ℕ) (p : Statlib.Imported.SkewSpikeNoiseIndexAt n)
        (q : Statlib.Imported.SkewSpikeNoiseIndexAt m),
      IdentDistrib (fun ω : Ω => X n ω p.val.1 p.val.2)
        (fun ω : Ω => X m ω q.val.1 q.val.2) μ μ)
    (hSquareIntegrable : ∀ (n : ℕ) (p : Statlib.Imported.SkewSpikeNoiseIndexAt n),
      MemLp (fun ω : Ω => X n ω p.val.1 p.val.2) 2 μ)
    (hVariance : ∀ (n : ℕ) (p : Statlib.Imported.SkewSpikeNoiseIndexAt n),
      (∫ ω, ‖X n ω p.val.1 p.val.2 - (∫ s, X n s p.val.1 p.val.2 ∂μ)‖ ^ (2 : ℕ) ∂μ) = 1),
    let eig (n : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
      (Real.sqrt (n : ℝ))⁻¹ * (hHermitian n ω).eigenvalues i
    let sc : Measure ℝ := volume.withDensity (fun t : ℝ =>
      ENNReal.ofReal (if t ∈ Set.Icc (-2 : ℝ) 2 then
        (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ (2 : ℕ)) else 0))
    ∀ᵐ ω ∂μ,
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f (eig n ω i))
          atTop (𝓝 (∫ t, f t ∂sc))) ∧
      (∀ x : ℝ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, if eig n ω i ≤ x then (1 : ℝ) else 0)
          atTop (𝓝 (sc.real (Set.Iic x)))))))

