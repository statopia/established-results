import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory Filter Topology in (∀ (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin q))
    (hf : LocallyLipschitzOn U f),
    ∃ N : Set (EuclideanSpace ℝ (Fin m)),
      N ⊆ U ∧ volume N = 0 ∧
        ∀ x ∈ U \ N, DifferentiableAt ℝ f x))
axiom ExternalRevision_3288312300d98705f1e482d95de3c0da34efe52895a7cd409c68bedc829ceac3.citation : (open MeasureTheory Filter Topology in (∀ (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin q))
    (hf : LocallyLipschitzOn U f),
    ∃ N : Set (EuclideanSpace ℝ (Fin m)),
      N ⊆ U ∧ volume N = 0 ∧
        ∀ x ∈ U \ N, DifferentiableAt ℝ f x))

