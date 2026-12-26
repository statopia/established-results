import Lean
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.Base

namespace PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open scoped Classical in (open MeasureTheory ProbabilityTheory Filter Topology in (open Statlib.Imported in (∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
    (μ : Measure (Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (F : Set (Func p chi))
    (hFm : ∀ f ∈ F, Measurable f ∧ MemLp f 2 μ)
    (hFstar : IsStarShaped F)
    (c : ℝ) (hc : 3 ≤ c / 2 - 1)
    (d : ℝ) (hd : IsFiniteL2Diameter μ F d)
    (tree : PackingTree (Func p chi))
    (J : ℕ) (hJ : 2 ≤ J)
    (htree : IsPackingTreeUpTo μ F d c J tree)
    (f : Func p chi) (hf : f ∈ F),
    (((tree.level (J - 1)).filter
        (fun g => g ∈ closedBallL2 μ f (d / (2 : ℝ) ^ (J - 2)))).card : ENNReal) ≤
      (LocalPackingNumber μ F (d / (2 : ℝ) ^ (J - 2)) c :
        ENNReal)))))
axiom ext_lemma_3_4_lemma_3_2_of_prasadan_and_neykov_2026_4e38c0b2 : (open scoped Classical in (open MeasureTheory ProbabilityTheory Filter Topology in (open Statlib.Imported in (∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
    (μ : Measure (Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (F : Set (Func p chi))
    (hFm : ∀ f ∈ F, Measurable f ∧ MemLp f 2 μ)
    (hFstar : IsStarShaped F)
    (c : ℝ) (hc : 3 ≤ c / 2 - 1)
    (d : ℝ) (hd : IsFiniteL2Diameter μ F d)
    (tree : PackingTree (Func p chi))
    (J : ℕ) (hJ : 2 ≤ J)
    (htree : IsPackingTreeUpTo μ F d c J tree)
    (f : Func p chi) (hf : f ∈ F),
    (((tree.level (J - 1)).filter
        (fun g => g ∈ closedBallL2 μ f (d / (2 : ℝ) ^ (J - 2)))).card : ENNReal) ≤
      (LocalPackingNumber μ F (d / (2 : ℝ) ^ (J - 2)) c :
        ENNReal)))))

