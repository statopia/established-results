import Statlib.RandomMatrix.MeasuresAreProbability
import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory in (open scoped Topology Matrix in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ℕ → ℕ) (hP : ∀ n : ℕ, 0 < n → 0 < P n)
    (c : ℝ) (hc : 0 < c)
    (hRatio : Tendsto (fun n : ℕ => (P n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (L : (n : ℕ) → Ω → Matrix (Fin n) (Fin (P n)) ℝ)
    (hMeas : ∀ n : ℕ, 0 < n → Measurable (L n))
    (hGaussian : ∀ n : ℕ, 0 < n →
      iIndepFun (fun (ij : Fin n × Fin (P n)) (ω : Ω) => L n ω ij.1 ij.2) μ ∧
      ∀ (i : Fin n) (j : Fin (P n)),
        Measure.map (fun ω : Ω => L n ω i j) μ = gaussianReal 0 1),
    ∀ᵐ ω ∂μ,
      let esd : ℕ → ProbabilityMeasure ℝ := fun n =>
        let S := Statlib.Imported.WishartD5.sampleCovariance (L n ω)
        let hS : S.IsHermitian := by
          have hPos : S.PosSemidef := by
            simpa only [S, Statlib.Imported.WishartD5.sampleCovariance,
              Matrix.conjTranspose_eq_transpose_of_trivial] using
              (Matrix.posSemidef_conjTranspose_mul_self (L n ω)).smul
                (a := (n : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact hPos.isHermitian
        Statlib.RandomMatrix.Vocabulary.empiricalSpectralMeasure S hS
      let mp : ProbabilityMeasure ℝ :=
        ⟨Statlib.RandomMatrix.Vocabulary.mpMeasure c,
          Statlib.RandomMatrix.mpMeasure_isProbabilityMeasure c hc⟩
      Tendsto esd atTop (𝓝 mp) ∧
      (∀ phi : BoundedContinuousFunction NNReal ℝ,
        (∀ (n : ℕ), 0 < n →
          Matrix.trace (Statlib.Imported.WishartD5.spectralFunction phi (L n ω)) / (P n : ℝ) =
            ∫ x : ℝ, Statlib.Imported.WishartD5.extendNonneg phi x
              ∂(esd n : Measure ℝ)) ∧
        Tendsto
          (fun n : ℕ => Matrix.trace (Statlib.Imported.WishartD5.spectralFunction phi (L n ω)) /
            (P n : ℝ))
          atTop (𝓝 (∫ x : ℝ, Statlib.Imported.WishartD5.extendNonneg phi x
            ∂(mp : Measure ℝ)))))))
axiom ext_marcenko_pastur_theorem_gaussian_sample_6515c10a : (open Filter MeasureTheory ProbabilityTheory in (open scoped Topology Matrix in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ℕ → ℕ) (hP : ∀ n : ℕ, 0 < n → 0 < P n)
    (c : ℝ) (hc : 0 < c)
    (hRatio : Tendsto (fun n : ℕ => (P n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (L : (n : ℕ) → Ω → Matrix (Fin n) (Fin (P n)) ℝ)
    (hMeas : ∀ n : ℕ, 0 < n → Measurable (L n))
    (hGaussian : ∀ n : ℕ, 0 < n →
      iIndepFun (fun (ij : Fin n × Fin (P n)) (ω : Ω) => L n ω ij.1 ij.2) μ ∧
      ∀ (i : Fin n) (j : Fin (P n)),
        Measure.map (fun ω : Ω => L n ω i j) μ = gaussianReal 0 1),
    ∀ᵐ ω ∂μ,
      let esd : ℕ → ProbabilityMeasure ℝ := fun n =>
        let S := Statlib.Imported.WishartD5.sampleCovariance (L n ω)
        let hS : S.IsHermitian := by
          have hPos : S.PosSemidef := by
            simpa only [S, Statlib.Imported.WishartD5.sampleCovariance,
              Matrix.conjTranspose_eq_transpose_of_trivial] using
              (Matrix.posSemidef_conjTranspose_mul_self (L n ω)).smul
                (a := (n : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact hPos.isHermitian
        Statlib.RandomMatrix.Vocabulary.empiricalSpectralMeasure S hS
      let mp : ProbabilityMeasure ℝ :=
        ⟨Statlib.RandomMatrix.Vocabulary.mpMeasure c,
          Statlib.RandomMatrix.mpMeasure_isProbabilityMeasure c hc⟩
      Tendsto esd atTop (𝓝 mp) ∧
      (∀ phi : BoundedContinuousFunction NNReal ℝ,
        (∀ (n : ℕ), 0 < n →
          Matrix.trace (Statlib.Imported.WishartD5.spectralFunction phi (L n ω)) / (P n : ℝ) =
            ∫ x : ℝ, Statlib.Imported.WishartD5.extendNonneg phi x
              ∂(esd n : Measure ℝ)) ∧
        Tendsto
          (fun n : ℕ => Matrix.trace (Statlib.Imported.WishartD5.spectralFunction phi (L n ω)) /
            (P n : ℝ))
          atTop (𝓝 (∫ x : ℝ, Statlib.Imported.WishartD5.extendNonneg phi x
            ∂(mp : Measure ℝ)))))))

