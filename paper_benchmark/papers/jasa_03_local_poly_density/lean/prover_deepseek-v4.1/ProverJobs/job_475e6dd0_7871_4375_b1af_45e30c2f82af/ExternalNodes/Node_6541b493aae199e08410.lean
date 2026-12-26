import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (∀ (g : ℝ → ℝ)
    (hg_compact : Function.support g ⊆ Set.Icc (-1) 1)
    (hg_int : MeasureTheory.Integrable g MeasureTheory.volume)
    (hg_zero : ∫ u : ℝ, g u = 0)
    (ĝ : ℝ → ℂ)
    (hĝ : ∀ ξ : ℝ, ĝ ξ = ∫ u : ℝ, (g u : ℂ) * Complex.exp (-(Complex.I * ξ * u))),
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (-(1 / 2 : ℝ) * (∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v)
          = c₀ * (∫ ξ : ℝ, (‖ĝ ξ‖ ^ (2 : ℕ) : ℝ) / ξ ^ (2 : ℕ))
        ∧ (0 : ℝ) ≤ (∫ ξ : ℝ, (‖ĝ ξ‖ ^ (2 : ℕ) : ℝ) / ξ ^ (2 : ℕ))
        ∧ (0 < -(1 / 2 : ℝ) * (∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v)
            ↔ ¬ (∀ᵐ u ∂MeasureTheory.volume, g u = 0))))
axiom ExternalRevision_73201e3fa3882a65eeac08b6413cc4e6ffe99e2882d1841613000d4a167e342b.citation : (∀ (g : ℝ → ℝ)
    (hg_compact : Function.support g ⊆ Set.Icc (-1) 1)
    (hg_int : MeasureTheory.Integrable g MeasureTheory.volume)
    (hg_zero : ∫ u : ℝ, g u = 0)
    (ĝ : ℝ → ℂ)
    (hĝ : ∀ ξ : ℝ, ĝ ξ = ∫ u : ℝ, (g u : ℂ) * Complex.exp (-(Complex.I * ξ * u))),
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (-(1 / 2 : ℝ) * (∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v)
          = c₀ * (∫ ξ : ℝ, (‖ĝ ξ‖ ^ (2 : ℕ) : ℝ) / ξ ^ (2 : ℕ))
        ∧ (0 : ℝ) ≤ (∫ ξ : ℝ, (‖ĝ ξ‖ ^ (2 : ℕ) : ℝ) / ξ ^ (2 : ℕ))
        ∧ (0 < -(1 / 2 : ℝ) * (∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v)
            ↔ ¬ (∀ᵐ u ∂MeasureTheory.volume, g u = 0))))

