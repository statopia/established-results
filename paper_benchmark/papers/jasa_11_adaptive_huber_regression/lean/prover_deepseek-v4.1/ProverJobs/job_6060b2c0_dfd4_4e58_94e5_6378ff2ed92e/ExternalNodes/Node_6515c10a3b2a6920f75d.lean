import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (∀ {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv : ConvexOn ℝ Set.univ L)
    (beta betaStar : EuclideanSpace ℝ (Fin d))
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgradBeta : HasGradientAt L (grad beta) beta)
    (hgradBetaStar : HasGradientAt L (grad betaStar) betaStar)
    (hgradBetaEta : HasGradientAt L (grad (betaStar + eta • (beta - betaStar)))
      (betaStar + eta • (beta - betaStar))),
    (L (betaStar + eta • (beta - betaStar)) - L betaStar
        - inner ℝ (grad betaStar) (eta • (beta - betaStar)))
      + (L betaStar - L (betaStar + eta • (beta - betaStar))
        - inner ℝ (grad (betaStar + eta • (beta - betaStar)))
            (betaStar - (betaStar + eta • (beta - betaStar))))
    ≤ eta * ((L beta - L betaStar - inner ℝ (grad betaStar) (beta - betaStar))
      + (L betaStar - L beta - inner ℝ (grad beta) (betaStar - beta))))
axiom ext_lemma_2_monotonicity_of_the_symmetric_bregman_6515c10a : (∀ {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (hconv : ConvexOn ℝ Set.univ L)
    (beta betaStar : EuclideanSpace ℝ (Fin d))
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgradBeta : HasGradientAt L (grad beta) beta)
    (hgradBetaStar : HasGradientAt L (grad betaStar) betaStar)
    (hgradBetaEta : HasGradientAt L (grad (betaStar + eta • (beta - betaStar)))
      (betaStar + eta • (beta - betaStar))),
    (L (betaStar + eta • (beta - betaStar)) - L betaStar
        - inner ℝ (grad betaStar) (eta • (beta - betaStar)))
      + (L betaStar - L (betaStar + eta • (beta - betaStar))
        - inner ℝ (grad (betaStar + eta • (beta - betaStar)))
            (betaStar - (betaStar + eta • (beta - betaStar))))
    ≤ eta * ((L beta - L betaStar - inner ℝ (grad betaStar) (beta - betaStar))
      + (L betaStar - L beta - inner ℝ (grad beta) (betaStar - beta))))

