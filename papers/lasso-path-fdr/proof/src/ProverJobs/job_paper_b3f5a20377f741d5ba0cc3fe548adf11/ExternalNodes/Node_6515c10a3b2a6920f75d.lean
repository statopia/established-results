import Lean
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Base

namespace PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Statlib.Imported MeasureTheory in (∀ (n p s : ℕ) (hn : 0 < n) (hp : 0 < p) (hs : 0 < s)
    (hs_le : s ≤ min n p)
    (S : Finset (Fin p)) (hS : S.card = s)
    (t : ℝ) (ht : 0 ≤ t),
    (lassoDesignLaw n p).real
      {X : LassoDesign n p |
        ¬ lassoColumnLowerBound X S (1 - Real.sqrt ((s : ℝ) / (n : ℝ)) - t)} ≤
      Real.exp (-((n : ℝ) * t ^ (2 : ℕ)) / 2)))
axiom ext_gaussian_smallest_singular_value_lower_tail_6515c10a : (open Statlib.Imported MeasureTheory in (∀ (n p s : ℕ) (hn : 0 < n) (hp : 0 < p) (hs : 0 < s)
    (hs_le : s ≤ min n p)
    (S : Finset (Fin p)) (hS : S.card = s)
    (t : ℝ) (ht : 0 ≤ t),
    (lassoDesignLaw n p).real
      {X : LassoDesign n p |
        ¬ lassoColumnLowerBound X S (1 - Real.sqrt ((s : ℝ) / (n : ℝ)) - t)} ≤
      Real.exp (-((n : ℝ) * t ^ (2 : ℕ)) / 2)))

