import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open scoped BigOperators in (∀ (N r : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N)
    (population : Fin N → ℝ) (I : Set ℝ) (hI : Set.OrdConnected I)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ I f)
    (hsums : ∀ draws : Fin r → Fin N, (∑ i : Fin r, population (draws i)) ∈ I),
    (∑ draws : Fin r ↪ Fin N, f (∑ i : Fin r, population (draws i))) /
        (Fintype.card (Fin r ↪ Fin N) : ℝ) ≤
      (∑ draws : Fin r → Fin N, f (∑ i : Fin r, population (draws i))) /
        (Fintype.card (Fin r → Fin N) : ℝ)))
axiom ext_hoeffding_s_sampling_comparison_hoeffding_1963_4e38c0b2 : (open scoped BigOperators in (∀ (N r : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N)
    (population : Fin N → ℝ) (I : Set ℝ) (hI : Set.OrdConnected I)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ I f)
    (hsums : ∀ draws : Fin r → Fin N, (∑ i : Fin r, population (draws i)) ∈ I),
    (∑ draws : Fin r ↪ Fin N, f (∑ i : Fin r, population (draws i))) /
        (Fintype.card (Fin r ↪ Fin N) : ℝ) ≤
      (∑ draws : Fin r → Fin N, f (∑ i : Fin r, population (draws i))) /
        (Fintype.card (Fin r → Fin N) : ℝ)))

