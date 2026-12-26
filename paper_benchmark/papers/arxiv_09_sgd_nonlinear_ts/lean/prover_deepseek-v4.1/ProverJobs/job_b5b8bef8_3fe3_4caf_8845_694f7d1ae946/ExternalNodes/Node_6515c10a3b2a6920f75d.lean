import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Real in (∀ p : ℝ, 1 < p → p < 2 →
      (let ell : ℝ → ℝ := fun x => (1 - x) ^ p - x ^ p + p * x ^ (p - 1)
       ∃ xp : ℝ, (1 - xp) ^ (p - 1) + xp ^ (p - 1) = (p - 1) * xp ^ (p - 2) ∧
         0 < xp ∧ xp < 1 ∧
         (∀ x : ℝ, 0 < x → x < 1 →
           (1 - x) ^ (p - 1) + x ^ (p - 1) = (p - 1) * x ^ (p - 2) → x = xp) ∧
         (∀ x : ℝ, 0 < x → x < xp → ell x < ell xp) ∧
         (∀ x : ℝ, xp < x → x < 1 → ell x < ell xp) ∧
         (∀ x : ℝ, 0 < x → x < 1 → ell x ≤ ell xp)) ∧
      (let W : ℝ := (2 : ℝ) ^ ((2 : ℝ) - p)
       let ell : ℝ → ℝ := fun x => (1 - x) ^ p - x ^ p + p * x ^ (p - 1)
       let cLow1 : ℝ := (2 : ℝ) ^ (-p) * ((3 - p) ^ p + (p - 1) ^ (p - 1) * (p + 1))
       let cLow2 : ℝ := (5 : ℝ) ^ (-p) * ((6 - p) ^ p + (p - 1) ^ (p - 1) * (4 * p + 1))
       let cUp1 : ℝ := (2 : ℝ) ^ (-p) / (50 * (3 - p)) *
         ((p - 1) ^ (p - 1) * (150 + 181 * p - 152 * p ^ 2 + 21 * p ^ 3) +
          (3 - p) ^ (p - 1) * (450 - 381 * p + 152 * p ^ 2 - 21 * p ^ 3))
       let cUp2 : ℝ := (5 : ℝ) ^ (-p) / (8 * (6 - p)) *
         (4 * (p - 1) ^ (p - 1) * (12 - 35 * p + 94 * p ^ 2 - 21 * p ^ 3) +
          (6 - p) ^ (p - 1) * (288 - 15 * p - 94 * p ^ 2 + 21 * p ^ 3))
       (∀ xp : ℝ, 0 < xp → xp < 1 →
          (1 - xp) ^ (p - 1) + xp ^ (p - 1) = (p - 1) * xp ^ (p - 2) →
          max cLow1 cLow2 < ell xp ∧ ell xp < min cUp1 cUp2 ∧ ell xp < W) ∧
      (∀ x : ℝ, 0 < x → x < 1 →
        ∀ xp : ℝ, 0 < xp → xp < 1 →
          (1 - xp) ^ (p - 1) + xp ^ (p - 1) = (p - 1) * xp ^ (p - 2) →
          ell x ≤ ell xp ∧ ell x < W))))
axiom ext_pinelis_2015_proposition_1_8_parts_i_and_v_6515c10a : (open Real in (∀ p : ℝ, 1 < p → p < 2 →
      (let ell : ℝ → ℝ := fun x => (1 - x) ^ p - x ^ p + p * x ^ (p - 1)
       ∃ xp : ℝ, (1 - xp) ^ (p - 1) + xp ^ (p - 1) = (p - 1) * xp ^ (p - 2) ∧
         0 < xp ∧ xp < 1 ∧
         (∀ x : ℝ, 0 < x → x < 1 →
           (1 - x) ^ (p - 1) + x ^ (p - 1) = (p - 1) * x ^ (p - 2) → x = xp) ∧
         (∀ x : ℝ, 0 < x → x < xp → ell x < ell xp) ∧
         (∀ x : ℝ, xp < x → x < 1 → ell x < ell xp) ∧
         (∀ x : ℝ, 0 < x → x < 1 → ell x ≤ ell xp)) ∧
      (let W : ℝ := (2 : ℝ) ^ ((2 : ℝ) - p)
       let ell : ℝ → ℝ := fun x => (1 - x) ^ p - x ^ p + p * x ^ (p - 1)
       let cLow1 : ℝ := (2 : ℝ) ^ (-p) * ((3 - p) ^ p + (p - 1) ^ (p - 1) * (p + 1))
       let cLow2 : ℝ := (5 : ℝ) ^ (-p) * ((6 - p) ^ p + (p - 1) ^ (p - 1) * (4 * p + 1))
       let cUp1 : ℝ := (2 : ℝ) ^ (-p) / (50 * (3 - p)) *
         ((p - 1) ^ (p - 1) * (150 + 181 * p - 152 * p ^ 2 + 21 * p ^ 3) +
          (3 - p) ^ (p - 1) * (450 - 381 * p + 152 * p ^ 2 - 21 * p ^ 3))
       let cUp2 : ℝ := (5 : ℝ) ^ (-p) / (8 * (6 - p)) *
         (4 * (p - 1) ^ (p - 1) * (12 - 35 * p + 94 * p ^ 2 - 21 * p ^ 3) +
          (6 - p) ^ (p - 1) * (288 - 15 * p - 94 * p ^ 2 + 21 * p ^ 3))
       (∀ xp : ℝ, 0 < xp → xp < 1 →
          (1 - xp) ^ (p - 1) + xp ^ (p - 1) = (p - 1) * xp ^ (p - 2) →
          max cLow1 cLow2 < ell xp ∧ ell xp < min cUp1 cUp2 ∧ ell xp < W) ∧
      (∀ x : ℝ, 0 < x → x < 1 →
        ∀ xp : ℝ, 0 < xp → xp < 1 →
          (1 - xp) ^ (p - 1) + xp ^ (p - 1) = (p - 1) * xp ^ (p - 2) →
          ell x ≤ ell xp ∧ ell x < W))))

