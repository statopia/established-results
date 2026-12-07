import Lean
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (∀ (n : ℕ) (hn : 0 < n)
    (b103 : ℝ)
    (Φ : Fin n → ℝ → ℝ)
    (hΦ_lip : ∀ i s t, |Φ i s - Φ i t| ≤ b103 * |s - t|)
    (hΦ_zero : ∀ i, Φ i 0 = 0)
    (Ωs : Set (Fin n → ℝ))
    (hΩ_bdd : Bornology.IsBounded Ωs),
    (∫ σ : Fin n → ℝ,
        (⨆ t : Ωs, |(n : ℝ)⁻¹ * ∑ i : Fin n, σ i * Φ i (t.1 i)|)
        ∂Measure.pi (fun _ : Fin n =>
          (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ))))
      ≤ 2 * b103 *
        (∫ σ : Fin n → ℝ,
          (⨆ t : Ωs, |(n : ℝ)⁻¹ * ∑ i : Fin n, σ i * t.1 i|)
          ∂Measure.pi (fun _ : Fin n =>
            (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ)))))))
axiom ext_model_3 : (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (∀ (n : ℕ) (hn : 0 < n)
    (b103 : ℝ)
    (Φ : Fin n → ℝ → ℝ)
    (hΦ_lip : ∀ i s t, |Φ i s - Φ i t| ≤ b103 * |s - t|)
    (hΦ_zero : ∀ i, Φ i 0 = 0)
    (Ωs : Set (Fin n → ℝ))
    (hΩ_bdd : Bornology.IsBounded Ωs),
    (∫ σ : Fin n → ℝ,
        (⨆ t : Ωs, |(n : ℝ)⁻¹ * ∑ i : Fin n, σ i * Φ i (t.1 i)|)
        ∂Measure.pi (fun _ : Fin n =>
          (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ))))
      ≤ 2 * b103 *
        (∫ σ : Fin n → ℝ,
          (⨆ t : Ωs, |(n : ℝ)⁻¹ * ∑ i : Fin n, σ i * t.1 i|)
          ∂Measure.pi (fun _ : Fin n =>
            (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ)))))))

