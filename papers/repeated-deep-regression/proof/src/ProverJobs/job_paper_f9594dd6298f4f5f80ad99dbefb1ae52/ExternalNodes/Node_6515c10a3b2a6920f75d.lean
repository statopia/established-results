import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (∀ (n : ℕ), 0 < n →
    ∀ (Ω' : Set (Fin n → ℝ)), Bornology.IsBounded Ω' →
    ∀ (beta103 : ℝ), 0 ≤ beta103 →
    ∀ (Phi : Fin n → ℝ → ℝ),
      (∀ i s t, |Phi i s - Phi i t| ≤ beta103 * |s - t|) →
      (∀ i, Phi i 0 = 0) →
    (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Bool,
          ⨆ (t : {t : Fin n → ℝ // t ∈ Ω'}),
            |(n : ℝ)⁻¹ * ∑ i : Fin n,
                Statlib.Imported.repeatedMeasuresRademacherSign (σ i) * Phi i (t.1 i)|
      ≤ 2 * beta103 *
        ((Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Bool,
            ⨆ (t : {t : Fin n → ℝ // t ∈ Ω'}),
              |(n : ℝ)⁻¹ * ∑ i : Fin n,
                  Statlib.Imported.repeatedMeasuresRademacherSign (σ i) * t.1 i|))))
axiom ext_model_1 : (open MeasureTheory ProbabilityTheory in (open scoped BigOperators ENNReal NNReal in (∀ (n : ℕ), 0 < n →
    ∀ (Ω' : Set (Fin n → ℝ)), Bornology.IsBounded Ω' →
    ∀ (beta103 : ℝ), 0 ≤ beta103 →
    ∀ (Phi : Fin n → ℝ → ℝ),
      (∀ i s t, |Phi i s - Phi i t| ≤ beta103 * |s - t|) →
      (∀ i, Phi i 0 = 0) →
    (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Bool,
          ⨆ (t : {t : Fin n → ℝ // t ∈ Ω'}),
            |(n : ℝ)⁻¹ * ∑ i : Fin n,
                Statlib.Imported.repeatedMeasuresRademacherSign (σ i) * Phi i (t.1 i)|
      ≤ 2 * beta103 *
        ((Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Bool,
            ⨆ (t : {t : Fin n → ℝ // t ∈ Ω'}),
              |(n : ℝ)⁻¹ * ∑ i : Fin n,
                  Statlib.Imported.repeatedMeasuresRademacherSign (σ i) * t.1 i|))))

