import Lean
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Base

namespace PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open scoped BigOperators in ((∀ (m k : ℕ), 1 ≤ k → k ≤ m → ∀ φ : ℝ → ℝ,
        ConvexOn ℝ Set.univ φ →
        (∑ h ∈ Finset.Icc (max 0 (2 * k - m)) k,
            ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) /
              ((Nat.choose m k : ℕ) : ℝ) * φ (h : ℝ))
          ≤ ∑ b ∈ Finset.range (k + 1),
              ((Nat.choose k b : ℕ) : ℝ) * ((k : ℝ) / (m : ℝ)) ^ b *
                (1 - (k : ℝ) / (m : ℝ)) ^ (k - b) * φ (b : ℝ)) ∧
    (∀ (m k : ℕ), 1 ≤ k → k ≤ m → ∀ μ : ℝ,
        (∑ h ∈ Finset.Icc (max 0 (2 * k - m)) k,
            ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) /
              ((Nat.choose m k : ℕ) : ℝ) * Real.exp (μ ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2)))
          ≤ ∑ b ∈ Finset.range (k + 1),
              ((Nat.choose k b : ℕ) : ℝ) * ((k : ℝ) / (m : ℝ)) ^ b *
                (1 - (k : ℝ) / (m : ℝ)) ^ (k - b) *
                  Real.exp (μ ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2)))))
axiom ExternalRevision_c0008b0ccad45f8669fe5fcfa44f29752a657f204294921684996c2d927f7309.citation : (open scoped BigOperators in ((∀ (m k : ℕ), 1 ≤ k → k ≤ m → ∀ φ : ℝ → ℝ,
        ConvexOn ℝ Set.univ φ →
        (∑ h ∈ Finset.Icc (max 0 (2 * k - m)) k,
            ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) /
              ((Nat.choose m k : ℕ) : ℝ) * φ (h : ℝ))
          ≤ ∑ b ∈ Finset.range (k + 1),
              ((Nat.choose k b : ℕ) : ℝ) * ((k : ℝ) / (m : ℝ)) ^ b *
                (1 - (k : ℝ) / (m : ℝ)) ^ (k - b) * φ (b : ℝ)) ∧
    (∀ (m k : ℕ), 1 ≤ k → k ≤ m → ∀ μ : ℝ,
        (∑ h ∈ Finset.Icc (max 0 (2 * k - m)) k,
            ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) /
              ((Nat.choose m k : ℕ) : ℝ) * Real.exp (μ ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2)))
          ≤ ∑ b ∈ Finset.range (k + 1),
              ((Nat.choose k b : ℕ) : ℝ) * ((k : ℝ) / (m : ℝ)) ^ b *
                (1 - (k : ℝ) / (m : ℝ)) ^ (k - b) *
                  Real.exp (μ ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2)))))

