import Lean
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Base

namespace PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (∀ (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (U Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hU : U.transpose * U = 1)
    (hUstar : Ustar.transpose * Ustar = 1)
    (sigma : Fin r → ℝ)
    (hsigma : ∀ i : Fin r, sigma i =
      Statlib.HighDim.Vocabulary.singularValues (U.transpose * Ustar) (Fin.cast (Nat.min_self r).symm i))
    (theta : Fin r → ℝ)
    (hbound : ∀ i : Fin r, 0 ≤ theta i ∧ theta i ≤ Real.pi / 2)
    (hmono : ∀ i j : Fin r, i ≤ j → theta i ≤ theta j)
    (hcos : ∀ i : Fin r, sigma i = Real.cos (theta i)),
    (∀ i : Fin r, 0 ≤ sigma i ∧ sigma i ≤ 1) ∧
    (∀ i j : Fin r, i ≤ j → sigma j ≤ sigma i) ∧
    (∀ f g : Fin r → ℝ,
      (∀ i : Fin r, f i = Real.cos (theta i) ∧ g i = Real.cos (theta i)) →
        ∃ (x y : Fin r → Fin n → ℝ) (c : Fin r → ℝ),
          (∀ i : Fin r,
            0 ≤ c i ∧ c i ≤ 1 ∧
            c i = Real.cos (theta i) ∧
            (∑ k : Fin n, x i k ^ 2) = 1 ∧
            (∑ k : Fin n, y i k ^ 2) = 1 ∧
            (∑ k : Fin n, x i k * y i k) = c i ∧
            (∀ l : Fin r, ∑ k : Fin n, U k l * x i k = 0) ∧
            (∀ l : Fin r, ∑ k : Fin n, Ustar k l * y i k = 0) ∧
            (∀ j : Fin r, j < i → (∑ k : Fin n, x j k * x i k) = 0) ∧
            (∀ j : Fin r, j < i → (∑ k : Fin n, y j k * y i k) = 0) ∧
            (∀ z w : Fin r → Fin n → ℝ,
              (∀ k : Fin r, (∑ l : Fin n, z k l ^ 2) = 1 ∧ (∑ l : Fin n, w k l ^ 2) = 1) →
              (∀ k : Fin r, ∀ l : Fin r, ∑ t : Fin n, U t l * z k t = 0) →
              (∀ k : Fin r, ∀ l : Fin r, ∑ t : Fin n, Ustar t l * w k t = 0) →
              (∀ k : Fin r, ∀ j : Fin r, j < k → (∑ t : Fin n, z j t * z k t) = 0) →
              (∀ k : Fin r, ∀ j : Fin r, j < k → (∑ t : Fin n, w j t * w k t) = 0) →
              (∑ t : Fin n, z i t * w i t) ≤ c i))) ∧
    (∀ i : Fin r, sigma i = Real.cos (theta i)))
axiom ext_singular_values_of_u_t_u_as_cosines_of_canonical_6515c10a : (∀ (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (U Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hU : U.transpose * U = 1)
    (hUstar : Ustar.transpose * Ustar = 1)
    (sigma : Fin r → ℝ)
    (hsigma : ∀ i : Fin r, sigma i =
      Statlib.HighDim.Vocabulary.singularValues (U.transpose * Ustar) (Fin.cast (Nat.min_self r).symm i))
    (theta : Fin r → ℝ)
    (hbound : ∀ i : Fin r, 0 ≤ theta i ∧ theta i ≤ Real.pi / 2)
    (hmono : ∀ i j : Fin r, i ≤ j → theta i ≤ theta j)
    (hcos : ∀ i : Fin r, sigma i = Real.cos (theta i)),
    (∀ i : Fin r, 0 ≤ sigma i ∧ sigma i ≤ 1) ∧
    (∀ i j : Fin r, i ≤ j → sigma j ≤ sigma i) ∧
    (∀ f g : Fin r → ℝ,
      (∀ i : Fin r, f i = Real.cos (theta i) ∧ g i = Real.cos (theta i)) →
        ∃ (x y : Fin r → Fin n → ℝ) (c : Fin r → ℝ),
          (∀ i : Fin r,
            0 ≤ c i ∧ c i ≤ 1 ∧
            c i = Real.cos (theta i) ∧
            (∑ k : Fin n, x i k ^ 2) = 1 ∧
            (∑ k : Fin n, y i k ^ 2) = 1 ∧
            (∑ k : Fin n, x i k * y i k) = c i ∧
            (∀ l : Fin r, ∑ k : Fin n, U k l * x i k = 0) ∧
            (∀ l : Fin r, ∑ k : Fin n, Ustar k l * y i k = 0) ∧
            (∀ j : Fin r, j < i → (∑ k : Fin n, x j k * x i k) = 0) ∧
            (∀ j : Fin r, j < i → (∑ k : Fin n, y j k * y i k) = 0) ∧
            (∀ z w : Fin r → Fin n → ℝ,
              (∀ k : Fin r, (∑ l : Fin n, z k l ^ 2) = 1 ∧ (∑ l : Fin n, w k l ^ 2) = 1) →
              (∀ k : Fin r, ∀ l : Fin r, ∑ t : Fin n, U t l * z k t = 0) →
              (∀ k : Fin r, ∀ l : Fin r, ∑ t : Fin n, Ustar t l * w k t = 0) →
              (∀ k : Fin r, ∀ j : Fin r, j < k → (∑ t : Fin n, z j t * z k t) = 0) →
              (∀ k : Fin r, ∀ j : Fin r, j < k → (∑ t : Fin n, w j t * w k t) = 0) →
              (∑ t : Fin n, z i t * w i t) ≤ c i))) ∧
    (∀ i : Fin r, sigma i = Real.cos (theta i)))

