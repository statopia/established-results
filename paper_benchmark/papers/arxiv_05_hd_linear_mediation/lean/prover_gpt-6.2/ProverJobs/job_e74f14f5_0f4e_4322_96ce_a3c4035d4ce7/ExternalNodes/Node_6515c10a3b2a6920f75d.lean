import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (∀ {Ω : Type*} [MeasurableSpace Ω],
    let centered := fun (q : ℕ) (A : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) =>
      dotProduct x (A.mulVec x) - A.trace;
    let standard := fun (μ : MeasureTheory.Measure Ω) (q : ℕ) (X : Ω → Fin q → ℝ) =>
        Measurable X ∧ ProbabilityTheory.iIndepFun (fun (i : Fin q) (ω : Ω) => X ω i) μ ∧
          ∀ i : Fin q,
            MeasureTheory.Integrable (fun ω : Ω => X ω i) μ ∧ (MeasureTheory.integral μ (fun ω => X ω i)) = 0 ∧
            MeasureTheory.Integrable (fun ω : Ω => (X ω i) ^ 2) μ ∧ (MeasureTheory.integral μ (fun ω => (X ω i) ^ 2)) = 1;
    let momentBound := fun (μ : MeasureTheory.Measure Ω) (q : ℕ) (X : Ω → Fin q → ℝ) (j : ℕ) (nu : ℝ) =>
        ∀ i : Fin q, MeasureTheory.Integrable (fun ω : Ω => |X ω i| ^ j) μ ∧
          (MeasureTheory.integral μ (fun ω => |X ω i| ^ j)) ≤ nu;
    (∀ (k : ℕ), 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (μ : MeasureTheory.Measure Ω),
        MeasureTheory.IsProbabilityMeasure μ →
        ∀ (q : ℕ) (X : Ω → Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ)
          (nu4 nu2k : ℝ),
          standard μ q X → momentBound μ q X 4 nu4 →
          momentBound μ q X (2 * k) nu2k →
          let tr := (A * A.transpose).trace;
          (MeasureTheory.integral μ (fun ω => |centered q A (X ω)| ^ k)) ≤
            C * ((nu4 * tr) ^ ((k : ℝ) / 2) + nu2k * tr ^ ((k : ℝ) / 2))) ∧
    (∀ (nu8 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ (μ : MeasureTheory.Measure Ω),
        MeasureTheory.IsProbabilityMeasure μ →
        ∀ (q : ℕ) (X : Ω → Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ),
          standard μ q X → momentBound μ q X 8 nu8 → ‖Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ) A‖ ≤ 1 →
          (MeasureTheory.integral μ (fun ω => |centered q A (X ω)| ^ 4)) ≤ C * (q : ℝ) ^ 2) ∧
    (∀ (μ : MeasureTheory.Measure Ω),
      MeasureTheory.IsProbabilityMeasure μ →
      ∀ (X : (q : ℕ) → Ω → Fin q → ℝ)
        (A : (q : ℕ) → Matrix (Fin q) (Fin q) ℝ) (nu8 : ℝ),
        (∀ q : ℕ, 0 < q → standard μ q (X q) ∧
          momentBound μ q (X q) 8 nu8 ∧ ‖Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ) (A q)‖ ≤ 1) →
        Filter.Eventually (fun ω : Ω =>
          Filter.Tendsto (fun q : ℕ => (q : ℝ)⁻¹ * centered q (A q) (X q ω))
            Filter.atTop (nhds (0 : ℝ))) (MeasureTheory.ae μ)))
axiom ext_lemma_d_1_adapting_bai_and_silverstein_spectral_6515c10a : (∀ {Ω : Type*} [MeasurableSpace Ω],
    let centered := fun (q : ℕ) (A : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) =>
      dotProduct x (A.mulVec x) - A.trace;
    let standard := fun (μ : MeasureTheory.Measure Ω) (q : ℕ) (X : Ω → Fin q → ℝ) =>
        Measurable X ∧ ProbabilityTheory.iIndepFun (fun (i : Fin q) (ω : Ω) => X ω i) μ ∧
          ∀ i : Fin q,
            MeasureTheory.Integrable (fun ω : Ω => X ω i) μ ∧ (MeasureTheory.integral μ (fun ω => X ω i)) = 0 ∧
            MeasureTheory.Integrable (fun ω : Ω => (X ω i) ^ 2) μ ∧ (MeasureTheory.integral μ (fun ω => (X ω i) ^ 2)) = 1;
    let momentBound := fun (μ : MeasureTheory.Measure Ω) (q : ℕ) (X : Ω → Fin q → ℝ) (j : ℕ) (nu : ℝ) =>
        ∀ i : Fin q, MeasureTheory.Integrable (fun ω : Ω => |X ω i| ^ j) μ ∧
          (MeasureTheory.integral μ (fun ω => |X ω i| ^ j)) ≤ nu;
    (∀ (k : ℕ), 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (μ : MeasureTheory.Measure Ω),
        MeasureTheory.IsProbabilityMeasure μ →
        ∀ (q : ℕ) (X : Ω → Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ)
          (nu4 nu2k : ℝ),
          standard μ q X → momentBound μ q X 4 nu4 →
          momentBound μ q X (2 * k) nu2k →
          let tr := (A * A.transpose).trace;
          (MeasureTheory.integral μ (fun ω => |centered q A (X ω)| ^ k)) ≤
            C * ((nu4 * tr) ^ ((k : ℝ) / 2) + nu2k * tr ^ ((k : ℝ) / 2))) ∧
    (∀ (nu8 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ (μ : MeasureTheory.Measure Ω),
        MeasureTheory.IsProbabilityMeasure μ →
        ∀ (q : ℕ) (X : Ω → Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ),
          standard μ q X → momentBound μ q X 8 nu8 → ‖Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ) A‖ ≤ 1 →
          (MeasureTheory.integral μ (fun ω => |centered q A (X ω)| ^ 4)) ≤ C * (q : ℝ) ^ 2) ∧
    (∀ (μ : MeasureTheory.Measure Ω),
      MeasureTheory.IsProbabilityMeasure μ →
      ∀ (X : (q : ℕ) → Ω → Fin q → ℝ)
        (A : (q : ℕ) → Matrix (Fin q) (Fin q) ℝ) (nu8 : ℝ),
        (∀ q : ℕ, 0 < q → standard μ q (X q) ∧
          momentBound μ q (X q) 8 nu8 ∧ ‖Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ) (A q)‖ ≤ 1) →
        Filter.Eventually (fun ω : Ω =>
          Filter.Tendsto (fun q : ℕ => (q : ℝ)⁻¹ * centered q (A q) (X q ω))
            Filter.atTop (nhds (0 : ℝ))) (MeasureTheory.ae μ)))

