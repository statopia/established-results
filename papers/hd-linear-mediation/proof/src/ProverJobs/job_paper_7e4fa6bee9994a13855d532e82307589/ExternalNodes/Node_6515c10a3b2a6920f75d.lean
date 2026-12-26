import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Base

namespace PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory Matrix Statlib.Imported.GaussianWishartD2 in (open scoped Topology Matrix in (∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    (hn : ∀ k : ℕ, 0 < n k) (hp : ∀ k : ℕ, 0 < p k)
    (hn_lim : Tendsto n atTop atTop)
    (X : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ)
    (hX : ∀ k : ℕ, Measurable (X k))
    (hIndep : ∀ k : ℕ,
      iIndepFun (fun (ij : Fin (p k) × Fin (n k)) (ω : Ω) => X k ω ij.1 ij.2) μ)
    (hLaw : ∀ (k : ℕ) (i : Fin (p k)) (j : Fin (n k)),
      Measure.map (fun ω : Ω => X k ω i j) μ = gaussianReal 0 1)
    (c z : ℝ) (hc : 0 < c) (hz : z < 0)
    (hAspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c))
    






    (hRadial : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun k : ℕ => ∫ x : ℝ, f x ∂radialLaw (p k)) atTop (𝓝 (f 1)))
    (pi : (k : ℕ) → Fin 4 → Fin (p k) → ℝ)
    (hUnit : ∀ (k : ℕ) (j : Fin 4), dotProduct (pi k j) (pi k j) = 1)
    (r : Fin 4 → Fin 4 → ℝ),
    let q : ℕ → ℝ := fun k => (-z) * finiteF1 (p k) (n k) (-z)
    let R : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun k ω =>
      let S0 := (n k : ℝ)⁻¹ • (X k ω * (X k ω)ᵀ)
      let S := ((p k : ℝ) / Real.sqrt ((p k : ℝ)^2 + 2 * (p k : ℝ))) • S0
      (S - z • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹
    (∀ (k : ℕ) (ω : Ω), ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k)) (R k ω)‖ ≤ |z|⁻¹) →
    (∀ k : ℕ, |q k| ≤ 1) →
    (∀ j l : Fin 4,
      Tendsto (fun k : ℕ => q k ^ 2 * dotProduct (pi k j) (pi k l)) atTop (𝓝 (r j l))) →
    let M : ℕ → Ω → ℝ × ℝ := fun k ω =>
      let component := fun (a b : Fin 4) => Real.sqrt (p k : ℝ) *
        (dotProduct (pi k a) (R k ω *ᵥ pi k b) + q k / z * dotProduct (pi k a) (pi k b))
      (component 0 1, component 2 3)
    ∃ ν : ProbabilityMeasure (ℝ × ℝ),
      IsGaussian (ν : Measure (ℝ × ℝ)) ∧
      Integrable (fun x : ℝ × ℝ => x) (ν : Measure (ℝ × ℝ)) ∧
      (∫ x : ℝ × ℝ, x ∂(ν : Measure (ℝ × ℝ))) = 0 ∧
      variance Prod.fst (ν : Measure (ℝ × ℝ)) = h1 c z * (r 0 1 ^ 2 + r 0 0 * r 1 1) ∧
      variance Prod.snd (ν : Measure (ℝ × ℝ)) = h1 c z * (r 2 3 ^ 2 + r 2 2 * r 3 3) ∧
      covariance Prod.fst Prod.snd (ν : Measure (ℝ × ℝ)) =
        h1 c z * (r 0 3 * r 1 2 + r 0 2 * r 1 3) ∧
      ∃ hM : ∀ k : ℕ, AEMeasurable (M k) μ,
        Tendsto (fun k : ℕ => ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (hM k)) atTop (𝓝 ν))))
axiom ext_yin_and_zhou_theorem_2_3_gaussian_identity_6515c10a : (open Filter MeasureTheory ProbabilityTheory Matrix Statlib.Imported.GaussianWishartD2 in (open scoped Topology Matrix in (∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    (hn : ∀ k : ℕ, 0 < n k) (hp : ∀ k : ℕ, 0 < p k)
    (hn_lim : Tendsto n atTop atTop)
    (X : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ)
    (hX : ∀ k : ℕ, Measurable (X k))
    (hIndep : ∀ k : ℕ,
      iIndepFun (fun (ij : Fin (p k) × Fin (n k)) (ω : Ω) => X k ω ij.1 ij.2) μ)
    (hLaw : ∀ (k : ℕ) (i : Fin (p k)) (j : Fin (n k)),
      Measure.map (fun ω : Ω => X k ω i j) μ = gaussianReal 0 1)
    (c z : ℝ) (hc : 0 < c) (hz : z < 0)
    (hAspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c))
    






    (hRadial : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun k : ℕ => ∫ x : ℝ, f x ∂radialLaw (p k)) atTop (𝓝 (f 1)))
    (pi : (k : ℕ) → Fin 4 → Fin (p k) → ℝ)
    (hUnit : ∀ (k : ℕ) (j : Fin 4), dotProduct (pi k j) (pi k j) = 1)
    (r : Fin 4 → Fin 4 → ℝ),
    let q : ℕ → ℝ := fun k => (-z) * finiteF1 (p k) (n k) (-z)
    let R : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun k ω =>
      let S0 := (n k : ℝ)⁻¹ • (X k ω * (X k ω)ᵀ)
      let S := ((p k : ℝ) / Real.sqrt ((p k : ℝ)^2 + 2 * (p k : ℝ))) • S0
      (S - z • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹
    (∀ (k : ℕ) (ω : Ω), ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k)) (R k ω)‖ ≤ |z|⁻¹) →
    (∀ k : ℕ, |q k| ≤ 1) →
    (∀ j l : Fin 4,
      Tendsto (fun k : ℕ => q k ^ 2 * dotProduct (pi k j) (pi k l)) atTop (𝓝 (r j l))) →
    let M : ℕ → Ω → ℝ × ℝ := fun k ω =>
      let component := fun (a b : Fin 4) => Real.sqrt (p k : ℝ) *
        (dotProduct (pi k a) (R k ω *ᵥ pi k b) + q k / z * dotProduct (pi k a) (pi k b))
      (component 0 1, component 2 3)
    ∃ ν : ProbabilityMeasure (ℝ × ℝ),
      IsGaussian (ν : Measure (ℝ × ℝ)) ∧
      Integrable (fun x : ℝ × ℝ => x) (ν : Measure (ℝ × ℝ)) ∧
      (∫ x : ℝ × ℝ, x ∂(ν : Measure (ℝ × ℝ))) = 0 ∧
      variance Prod.fst (ν : Measure (ℝ × ℝ)) = h1 c z * (r 0 1 ^ 2 + r 0 0 * r 1 1) ∧
      variance Prod.snd (ν : Measure (ℝ × ℝ)) = h1 c z * (r 2 3 ^ 2 + r 2 2 * r 3 3) ∧
      covariance Prod.fst Prod.snd (ν : Measure (ℝ × ℝ)) =
        h1 c z * (r 0 3 * r 1 2 + r 0 2 * r 1 3) ∧
      ∃ hM : ∀ k : ℕ, AEMeasurable (M k) μ,
        Tendsto (fun k : ℕ => ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) (hM k)) atTop (𝓝 ν))))

