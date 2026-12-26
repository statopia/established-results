import AppendixB3
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator
namespace LassoFDR
noncomputable section
axiom bayati_test
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∃ c2 c3 c4 : ℝ, 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam0 ∈ Set.Icc lamMin lamMax →
          ∀ T' : Finset (Fin (p k)),
            (T'.card : ℝ) ≤ c3 * (p k : ℝ) →
            SubMatrixGood (Xof ω)
              ((Finset.univ.filter (fun j : Fin (p k) =>
                1 - c2 ≤ |lassoGrad (Xof ω) (yOf ω)
                  (fam.betaHat k ω lam0) lam0 j|)) ∪ T') c4)
end
end LassoFDR
