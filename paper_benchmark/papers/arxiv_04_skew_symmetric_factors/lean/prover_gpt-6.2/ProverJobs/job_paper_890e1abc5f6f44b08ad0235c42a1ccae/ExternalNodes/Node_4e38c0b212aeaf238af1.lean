import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory in (open scoped BigOperators in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hHermitian : ∀ N : ℕ, ∀ᵐ a ∂μ, (H N a).IsHermitian)
    (hMeasurable : ∀ (N : ℕ) (i j : Fin N), Measurable (fun a : Ω => H N a i j))
    (hIndependent : ∀ N : ℕ,
      iIndepFun (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2}) (a : Ω) =>
        H N a p.1.1 p.1.2) μ)
    (hIntegrable : ∀ (N : ℕ) (i j : Fin N), Integrable (fun a : Ω => H N a i j) μ)
    (hCentered : ∀ (N : ℕ) (i j : Fin N), i ≤ j → (∫ a, H N a i j ∂μ) = 0)
    (hProfile :
      let s (N : ℕ) (i j : Fin N) : ℝ := ∫ a, ‖H N a i j‖ ^ (2 : ℕ) ∂μ
      (∀ (N : ℕ) (i : Fin N), (∑ j : Fin N, s N i j) = 1) ∧
        ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
          ∀ (N : ℕ) (i j : Fin N), c / (N : ℝ) ≤ s N i j ∧ s N i j ≤ C / (N : ℝ))
    (hMoments : ∀ p : ℕ, 0 < p → ∃ M : ℝ,
      ∀ (N : ℕ) (i j : Fin N),
        let f (a : Ω) : ℝ := ‖(Real.sqrt (N : ℝ) : ℂ) * H N a i j‖ ^ p
        Integrable f μ ∧ (∫ a, f a ∂μ) ≤ M)
    (omega : ℝ) (homega : omega ∈ Set.Ioo (0 : ℝ) 1),
    let semicircle : Measure ℝ := volume.withDensity (fun t : ℝ =>
      if t ∈ Set.Icc (-2 : ℝ) 2 then
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ (2 : ℕ)))
      else 0)
    let msc (z : UpperHalfPlane) : ℂ := ∫ t : ℝ, ((t : ℂ) - (z : ℂ))⁻¹ ∂semicircle
    let G (N : ℕ) (a : Ω) (z : UpperHalfPlane) : Matrix (Fin N) (Fin N) ℂ :=
      (H N a - (z : ℂ) • 1)⁻¹
    ∀ eps D : ℝ, 0 < eps → 0 < D →
      ∀ᶠ N : ℕ in atTop,
        ∀ (v w : EuclideanSpace ℂ (Fin N)) (z : UpperHalfPlane),
          ‖v‖ = 1 → ‖w‖ = 1 → |z.re| ≤ omega⁻¹ →
          (N : ℝ) ^ (-1 + omega) ≤ z.im → z.im ≤ omega⁻¹ →
          μ {a : Ω | (N : ℝ) ^ eps *
              (Real.sqrt ((msc z).im / ((N : ℝ) * z.im)) + 1 / ((N : ℝ) * z.im)) <
            ‖(∑ i : Fin N, star (v i) * ((G N a z).mulVec (fun j : Fin N => w j)) i) -
              msc z * (∑ i : Fin N, star (v i) * w i)‖} ≤
            ENNReal.ofReal ((N : ℝ) ^ (-D)))))
axiom ext_isotropic_local_semicircle_law_bloemendal_et_al_4e38c0b2 : (open Filter MeasureTheory ProbabilityTheory in (open scoped BigOperators in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hHermitian : ∀ N : ℕ, ∀ᵐ a ∂μ, (H N a).IsHermitian)
    (hMeasurable : ∀ (N : ℕ) (i j : Fin N), Measurable (fun a : Ω => H N a i j))
    (hIndependent : ∀ N : ℕ,
      iIndepFun (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2}) (a : Ω) =>
        H N a p.1.1 p.1.2) μ)
    (hIntegrable : ∀ (N : ℕ) (i j : Fin N), Integrable (fun a : Ω => H N a i j) μ)
    (hCentered : ∀ (N : ℕ) (i j : Fin N), i ≤ j → (∫ a, H N a i j ∂μ) = 0)
    (hProfile :
      let s (N : ℕ) (i j : Fin N) : ℝ := ∫ a, ‖H N a i j‖ ^ (2 : ℕ) ∂μ
      (∀ (N : ℕ) (i : Fin N), (∑ j : Fin N, s N i j) = 1) ∧
        ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
          ∀ (N : ℕ) (i j : Fin N), c / (N : ℝ) ≤ s N i j ∧ s N i j ≤ C / (N : ℝ))
    (hMoments : ∀ p : ℕ, 0 < p → ∃ M : ℝ,
      ∀ (N : ℕ) (i j : Fin N),
        let f (a : Ω) : ℝ := ‖(Real.sqrt (N : ℝ) : ℂ) * H N a i j‖ ^ p
        Integrable f μ ∧ (∫ a, f a ∂μ) ≤ M)
    (omega : ℝ) (homega : omega ∈ Set.Ioo (0 : ℝ) 1),
    let semicircle : Measure ℝ := volume.withDensity (fun t : ℝ =>
      if t ∈ Set.Icc (-2 : ℝ) 2 then
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ (2 : ℕ)))
      else 0)
    let msc (z : UpperHalfPlane) : ℂ := ∫ t : ℝ, ((t : ℂ) - (z : ℂ))⁻¹ ∂semicircle
    let G (N : ℕ) (a : Ω) (z : UpperHalfPlane) : Matrix (Fin N) (Fin N) ℂ :=
      (H N a - (z : ℂ) • 1)⁻¹
    ∀ eps D : ℝ, 0 < eps → 0 < D →
      ∀ᶠ N : ℕ in atTop,
        ∀ (v w : EuclideanSpace ℂ (Fin N)) (z : UpperHalfPlane),
          ‖v‖ = 1 → ‖w‖ = 1 → |z.re| ≤ omega⁻¹ →
          (N : ℝ) ^ (-1 + omega) ≤ z.im → z.im ≤ omega⁻¹ →
          μ {a : Ω | (N : ℝ) ^ eps *
              (Real.sqrt ((msc z).im / ((N : ℝ) * z.im)) + 1 / ((N : ℝ) * z.im)) <
            ‖(∑ i : Fin N, star (v i) * ((G N a z).mulVec (fun j : Fin N => w j)) i) -
              msc z * (∑ i : Fin N, star (v i) * w i)‖} ≤
            ENNReal.ofReal ((N : ℝ) ^ (-D)))))

