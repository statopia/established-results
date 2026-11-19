import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (∀ (beta : ℝ) (hbeta_pos : 0 < beta) (d : ℕ)
    (n : ℕ) (sigma : ℝ) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (hbeta : beta = (n : ℝ) + sigma),
    ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, 0 < B → ∀ f : (Fin d → ℝ) → ℝ,
        ContDiffOn ℝ ((n : ℕ∞) : WithTop ℕ∞) f
          (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) →
        (∀ alpha : Fin d → ℕ, (∑ j, alpha j) ≤ n →
          LNN.supNormOn (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
            (LNN.multiDeriv alpha
              (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) f) ≤ B) →
        (∀ alpha : Fin d → ℕ, (∑ j, alpha j) = n →
          ∀ x : Fin d → ℝ,
            x ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
          ∀ y : Fin d → ℝ,
            y ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
          x ≠ y →
          |LNN.multiDeriv alpha
              (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) f x -
            LNN.multiDeriv alpha
              (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) f y| ≤
            B * (LNN.euclidNorm (x - y)) ^ sigma) →
        ∀ x0 : Fin d → ℝ, (∀ j, -(1 / 2 : ℝ) < x0 j ∧ x0 j < 1 / 2) →
          ∃ c : (Fin d → ℕ) → ℝ,
            (∀ alpha : Fin d → ℕ, (∑ j, alpha j) ≤ n → |c alpha| ≤ C * B) ∧
            (∀ alpha : Fin d → ℕ, (∑ j, alpha j) ≤ n →
              c alpha = LNN.multiDeriv alpha
                  (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) f x0 /
                ∏ j, (Nat.factorial (alpha j) : ℝ)) ∧
            (∀ x : Fin d → ℝ,
              x ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
              |f x -
                              ∑ alpha ∈ (Fintype.piFinset
                                  (fun _ : Fin d => Finset.range (n + 1))).filter
                                  (fun alpha => (∑ j, alpha j) ≤ n),
                                c alpha * ∏ j, (x j - x0 j) ^ (alpha j)| ≤
                              C * B * (LNN.euclidNorm (x - x0)) ^ beta))
axiom ext_model_1 : (∀ (beta : ℝ) (hbeta_pos : 0 < beta) (d : ℕ)
    (n : ℕ) (sigma : ℝ) (hsigma_pos : 0 < sigma) (hsigma_le : sigma ≤ 1)
    (hbeta : beta = (n : ℝ) + sigma),
    ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, 0 < B → ∀ f : (Fin d → ℝ) → ℝ,
        ContDiffOn ℝ ((n : ℕ∞) : WithTop ℕ∞) f
          (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) →
        (∀ alpha : Fin d → ℕ, (∑ j, alpha j) ≤ n →
          LNN.supNormOn (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
            (LNN.multiDeriv alpha
              (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) f) ≤ B) →
        (∀ alpha : Fin d → ℕ, (∑ j, alpha j) = n →
          ∀ x : Fin d → ℝ,
            x ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
          ∀ y : Fin d → ℝ,
            y ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
          x ≠ y →
          |LNN.multiDeriv alpha
              (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) f x -
            LNN.multiDeriv alpha
              (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) f y| ≤
            B * (LNN.euclidNorm (x - y)) ^ sigma) →
        ∀ x0 : Fin d → ℝ, (∀ j, -(1 / 2 : ℝ) < x0 j ∧ x0 j < 1 / 2) →
          ∃ c : (Fin d → ℕ) → ℝ,
            (∀ alpha : Fin d → ℕ, (∑ j, alpha j) ≤ n → |c alpha| ≤ C * B) ∧
            (∀ alpha : Fin d → ℕ, (∑ j, alpha j) ≤ n →
              c alpha = LNN.multiDeriv alpha
                  (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) f x0 /
                ∏ j, (Nat.factorial (alpha j) : ℝ)) ∧
            (∀ x : Fin d → ℝ,
              x ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
              |f x -
                              ∑ alpha ∈ (Fintype.piFinset
                                  (fun _ : Fin d => Finset.range (n + 1))).filter
                                  (fun alpha => (∑ j, alpha j) ≤ n),
                                c alpha * ∏ j, (x j - x0 j) ^ (alpha j)| ≤
                              C * B * (LNN.euclidNorm (x - x0)) ^ beta))

