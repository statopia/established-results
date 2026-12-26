import Adaptive
import TightnessTheorem

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

alias theorem_2_1_a := theorem_2_1_noiseless
alias theorem_2_1_b := theorem_2_1_noisy

/-- Bundled statement of Theorem 2.1, parts (a)--(d). -/
theorem theorem_2_1
    {n p : ℕ → ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop) :
    (∀ {ν : Measure ℝ}, IsPriorLaw ν ε → ∀ fam : LassoFamily n p 0 ν,
      ∀ {lam0 η : ℝ}, 0 < lam0 → 0 < η →
        ∃ E : ∀ k, Set (Sample (n k) (p k)),
          (∀ k, MeasurableSet (E k)) ∧
          TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν) E ∧
          (∀ k ω, ω ∈ E k → ∀ lam : ℝ, lam0 ≤ lam →
            FDPof (fam.betaHat k) ω lam ≥
              qStar δ ε (TPPof (fam.betaHat k) ω lam) - η)) ∧
    (∀ {σ : ℝ}, 0 < σ → ∀ {ν : Measure ℝ}, IsPriorLaw ν ε →
      ∀ fam : LassoFamily n p σ ν,
      ∀ {lam0 η : ℝ}, 0 < lam0 → 0 < η →
        ∃ E : ∀ k, Set (Sample (n k) (p k)),
          (∀ k, MeasurableSet (E k)) ∧
          TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
          (∀ k ω, ω ∈ E k → ∀ lam : ℝ, lam0 ≤ lam →
            FDPof (fam.betaHat k) ω lam ≥
              qStar δ ε (TPPof (fam.betaHat k) ω lam) - η)) ∧
    (∀ {σ : ℝ}, 0 ≤ σ → ∀ {ν : Measure ℝ}, IsPriorLaw ν ε →
      ∀ fam : LassoFamily n p σ ν,
      ∀ (lamHat : ∀ k, Mat (n k) (p k) → Vec (n k) → ℝ),
      ∀ {c1 c2 : ℝ}, 0 < c1 → 0 < c2 →
      (∀ k ω, c1 ≤ lamHat k (Xof ω) (yOf ω)) →
        ∃ E : ∀ k, Set (Sample (n k) (p k)),
          (∀ k, MeasurableSet (E k)) ∧
          TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
          (∀ k ω, ω ∈ E k →
            FDPof (fam.betaHat k) ω (lamHat k (Xof ω) (yOf ω)) ≥
              qStar δ ε (TPPof (fam.betaHat k) ω (lamHat k (Xof ω) (yOf ω))) - c2)) ∧
    (∀ {σ : ℝ}, 0 ≤ σ → ∀ q : ℝ → ℝ,
      (∀ u, 0 < u → u < uStar δ ε → ContinuousAt q u) →
      (∀ u, 0 < u → u < uStar δ ε → qStar δ ε u ≤ q u) →
      (∃ u0, 0 < u0 ∧ u0 < uStar δ ε ∧ qStar δ ε u0 < q u0) →
        ∃ ν : Measure ℝ, IsPriorLaw ν ε ∧
          ∃ lam0 η : ℝ, 0 < lam0 ∧ 0 < η ∧
            ∀ fam : LassoFamily n p σ ν,
              ¬ ∃ E : ∀ k, Set (Sample (n k) (p k)),
                (∀ k, MeasurableSet (E k)) ∧
                TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
                (∀ k ω, ω ∈ E k → ∀ lam : ℝ, lam0 ≤ lam →
                  FDPof (fam.betaHat k) ω lam ≥ q (TPPof (fam.betaHat k) ω lam) - η)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν hν fam lam0 η hlam0 hη
    exact theorem_2_1_a hδ hε0 hε1 hnp hp hν fam hlam0 hη
  · intro σ hσ ν hν fam lam0 η hlam0 hη
    exact theorem_2_1_b hδ hε0 hε1 hσ hnp hp hν fam hlam0 hη
  · intro σ hσ ν hν fam lamHat c1 c2 hc1 hc2 hlamHat
    exact theorem_2_1_c hδ hε0 hε1 hσ hnp hp hν fam lamHat hc1 hc2 hlamHat
  · intro σ hσ q hqcont hqge hqstrict
    exact theorem_2_1_d hδ hε0 hε1 hσ hnp hp hqcont hqge hqstrict

end
end LassoFDR
