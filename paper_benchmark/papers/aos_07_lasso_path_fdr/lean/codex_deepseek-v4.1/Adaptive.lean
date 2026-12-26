import Theorem21Noiseless
import Theorem21Noisy

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ## Theorem 2.1(c): adaptive selection of the Lasso parameter -/

lemma theorem_2_1_c_noiseless
    {n p : ℕ → ℕ} {δ ε : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p 0 ν)
    (lamHat : ∀ k, Mat (n k) (p k) → Vec (n k) → ℝ)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hlamHat : ∀ k ω, c1 ≤ lamHat k (Xof ω) (yOf ω)) :
    ∃ E : ∀ k, Set (Sample (n k) (p k)),
      (∀ k, MeasurableSet (E k)) ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν) E ∧
      (∀ k ω, ω ∈ E k →
        FDPof (fam.betaHat k) ω (lamHat k (Xof ω) (yOf ω)) ≥
          qStar δ ε (TPPof (fam.betaHat k) ω (lamHat k (Xof ω) (yOf ω))) - c2) := by
  obtain ⟨E, hEmeas, hEprob, hspec⟩ :=
    theorem_2_1_noiseless (n := n) (p := p) (δ := δ) (ε := ε) (ν := ν)
      hδ hε0 hε1 hnp hp hν fam hc1 hc2
  refine ⟨E, hEmeas, hEprob, ?_⟩
  intro k ω hω
  exact hspec k ω hω (lamHat k (Xof ω) (yOf ω)) (hlamHat k ω)

lemma theorem_2_1_c_noisy
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (lamHat : ∀ k, Mat (n k) (p k) → Vec (n k) → ℝ)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hlamHat : ∀ k ω, c1 ≤ lamHat k (Xof ω) (yOf ω)) :
    ∃ E : ∀ k, Set (Sample (n k) (p k)),
      (∀ k, MeasurableSet (E k)) ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
      (∀ k ω, ω ∈ E k →
        FDPof (fam.betaHat k) ω (lamHat k (Xof ω) (yOf ω)) ≥
          qStar δ ε (TPPof (fam.betaHat k) ω (lamHat k (Xof ω) (yOf ω))) - c2) := by
  obtain ⟨E, hEmeas, hEprob, hspec⟩ :=
    theorem_2_1_noisy (n := n) (p := p) (δ := δ) (ε := ε) (σ := σ) (ν := ν)
      hδ hε0 hε1 hσ hnp hp hν fam hc1 hc2
  refine ⟨E, hEmeas, hEprob, ?_⟩
  intro k ω hω
  exact hspec k ω hω (lamHat k (Xof ω) (yOf ω)) (hlamHat k ω)

lemma theorem_2_1_c
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (lamHat : ∀ k, Mat (n k) (p k) → Vec (n k) → ℝ)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hlamHat : ∀ k ω, c1 ≤ lamHat k (Xof ω) (yOf ω)) :
    ∃ E : ∀ k, Set (Sample (n k) (p k)),
      (∀ k, MeasurableSet (E k)) ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
      (∀ k ω, ω ∈ E k →
        FDPof (fam.betaHat k) ω (lamHat k (Xof ω) (yOf ω)) ≥
          qStar δ ε (TPPof (fam.betaHat k) ω (lamHat k (Xof ω) (yOf ω))) - c2) := by
  rcases lt_or_eq_of_le hσ with hσpos | hσzero
  · exact theorem_2_1_c_noisy hδ hε0 hε1 hσpos hnp hp hν fam lamHat hc1 hc2 hlamHat
  · subst hσzero
    exact theorem_2_1_c_noiseless hδ hε0 hε1 hnp hp hν fam lamHat hc1 hc2 hlamHat

end
end LassoFDR
