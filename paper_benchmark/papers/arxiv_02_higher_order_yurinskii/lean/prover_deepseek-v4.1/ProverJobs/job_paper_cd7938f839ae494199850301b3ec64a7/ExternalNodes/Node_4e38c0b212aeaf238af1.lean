import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Filter Topology ENNReal in (open Statlib.Imported in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d r : ℕ)
    (W V : Ω → Fin d → ℝ) (hW : Measurable W) (hV : Measurable V)
    (φ : (Fin d → ℝ) → ℝ)
    (hC : ContDiff ℝ (r : WithTop ℕ∞) φ)
    (hbound : ∀ (m : ℕ), m ≤ r → ∃ M : ℝ, ∀ x : Fin d → ℝ,
        ∀ t : Fin m → Fin d,
          |(iteratedFDeriv ℝ m φ x) (fun j => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ))|
            ≤ M)
    (hmom : 1 ≤ r → Integrable (fun ω => lpNorm 2 (V ω) ^ r) μ),
    (1 ≤ r →
      ∃ Θ : Ω → ℝ, Measurable Θ ∧ (∀ᵐ ω ∂μ, 0 ≤ Θ ω ∧ Θ ω ≤ 1) ∧
        (∀ᵐ ω ∂μ, φ (W ω + V ω) = φ (W ω) +
          (∑ m ∈ Finset.Icc 1 r,
            ∑ t : Fin m → Fin d,
              (iteratedFDeriv ℝ m φ (W ω))
                  (fun j => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ))
                * (∏ j : Fin m, V ω (t j)) / (Nat.factorial m : ℝ)) +
          (∑ t : Fin r → Fin d,
            (∏ j : Fin r, V ω (t j)) / (Nat.factorial r : ℝ) *
              ((iteratedFDeriv ℝ r φ (W ω + Θ ω • V ω))
                  (fun j => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ))
                - (iteratedFDeriv ℝ r φ (W ω))
                  (fun j => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ)))))) ∧
    (r = 0 →
      ∃ Θ : Ω → ℝ, Measurable Θ ∧ (∀ᵐ ω ∂μ, Θ ω = 1) ∧
        (∀ᵐ ω ∂μ, φ (W ω + V ω) - φ (W ω) =
          φ (W ω + Θ ω • V ω) - φ (W ω))))))
axiom ext_aliprantis_and_border_2006_theorem_18_18_4e38c0b2 : (open MeasureTheory ProbabilityTheory Filter Topology ENNReal in (open Statlib.Imported in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d r : ℕ)
    (W V : Ω → Fin d → ℝ) (hW : Measurable W) (hV : Measurable V)
    (φ : (Fin d → ℝ) → ℝ)
    (hC : ContDiff ℝ (r : WithTop ℕ∞) φ)
    (hbound : ∀ (m : ℕ), m ≤ r → ∃ M : ℝ, ∀ x : Fin d → ℝ,
        ∀ t : Fin m → Fin d,
          |(iteratedFDeriv ℝ m φ x) (fun j => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ))|
            ≤ M)
    (hmom : 1 ≤ r → Integrable (fun ω => lpNorm 2 (V ω) ^ r) μ),
    (1 ≤ r →
      ∃ Θ : Ω → ℝ, Measurable Θ ∧ (∀ᵐ ω ∂μ, 0 ≤ Θ ω ∧ Θ ω ≤ 1) ∧
        (∀ᵐ ω ∂μ, φ (W ω + V ω) = φ (W ω) +
          (∑ m ∈ Finset.Icc 1 r,
            ∑ t : Fin m → Fin d,
              (iteratedFDeriv ℝ m φ (W ω))
                  (fun j => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ))
                * (∏ j : Fin m, V ω (t j)) / (Nat.factorial m : ℝ)) +
          (∑ t : Fin r → Fin d,
            (∏ j : Fin r, V ω (t j)) / (Nat.factorial r : ℝ) *
              ((iteratedFDeriv ℝ r φ (W ω + Θ ω • V ω))
                  (fun j => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ))
                - (iteratedFDeriv ℝ r φ (W ω))
                  (fun j => (Pi.single (t j) (1 : ℝ) : Fin d → ℝ)))))) ∧
    (r = 0 →
      ∃ Θ : Ω → ℝ, Measurable Θ ∧ (∀ᵐ ω ∂μ, Θ ω = 1) ∧
        (∀ᵐ ω ∂μ, φ (W ω + V ω) - φ (W ω) =
          φ (W ω + Θ ω • V ω) - φ (W ω))))))

