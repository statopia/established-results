import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

-- External DAG node: ext_model_5 (AXIOM)
example : Prop := (∀ (N M r : ℕ) (hN : 1 ≤ N) (hM : M ≤ N) (hr : r ≤ N),
    ∀ φ : ℝ → ℝ,
      (∀ x y : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y) →
      (∑ j ∈ Finset.Icc (max 0 (r - (N - M))) (min r M),
          ((Nat.choose M j : ℝ) * (Nat.choose (N - M) (r - j) : ℝ) /
              (Nat.choose N r : ℝ)) * φ (j : ℝ))
        ≤ ∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℝ) * ((M : ℝ) / (N : ℝ)) ^ j *
              (1 - (M : ℝ) / (N : ℝ)) ^ (r - j) * φ (j : ℝ))
axiom ext_convex_ordering_of_the_hypergeometric_f9016d08 : (∀ (N M r : ℕ) (hN : 1 ≤ N) (hM : M ≤ N) (hr : r ≤ N),
    ∀ φ : ℝ → ℝ,
      (∀ x y : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        φ ((1 - t) * x + t * y) ≤ (1 - t) * φ x + t * φ y) →
      (∑ j ∈ Finset.Icc (max 0 (r - (N - M))) (min r M),
          ((Nat.choose M j : ℝ) * (Nat.choose (N - M) (r - j) : ℝ) /
              (Nat.choose N r : ℝ)) * φ (j : ℝ))
        ≤ ∑ j ∈ Finset.range (r + 1),
            (Nat.choose r j : ℝ) * ((M : ℝ) / (N : ℝ)) ^ j *
              (1 - (M : ℝ) / (N : ℝ)) ^ (r - j) * φ (j : ℝ))

