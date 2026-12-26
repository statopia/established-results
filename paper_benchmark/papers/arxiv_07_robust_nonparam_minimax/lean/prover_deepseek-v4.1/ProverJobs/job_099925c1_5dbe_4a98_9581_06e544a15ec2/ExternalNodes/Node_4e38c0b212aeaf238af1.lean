import Lean
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Base

namespace PaperProofTasks.job_099925c1_5dbe_4a98_9581_06e544a15ec2

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open scoped Classical in (open MeasureTheory ProbabilityTheory Filter Topology in (∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
    (μ : Measure (Statlib.Imported.Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (F : Set (Statlib.Imported.Func p chi))
    (hmeas : ∀ f ∈ F, Measurable f)
    (hL2 : ∀ f ∈ F, MemLp f 2 μ)
    (hstar : Statlib.Imported.IsStarShaped F)
    (c : ℝ) (hc : 0 < c)
    (eta₁ eta₂ : ℝ) (h1 : 0 < eta₁) (h12 : eta₁ ≤ eta₂),
    Statlib.Imported.LocalPackingNumber μ F eta₂ c ≤
      Statlib.Imported.LocalPackingNumber μ F eta₁ c)))
axiom ext_lemma_1_4_from_prasadan_and_neykov_2026_4e38c0b2 : (open scoped Classical in (open MeasureTheory ProbabilityTheory Filter Topology in (∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
    (μ : Measure (Statlib.Imported.Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (F : Set (Statlib.Imported.Func p chi))
    (hmeas : ∀ f ∈ F, Measurable f)
    (hL2 : ∀ f ∈ F, MemLp f 2 μ)
    (hstar : Statlib.Imported.IsStarShaped F)
    (c : ℝ) (hc : 0 < c)
    (eta₁ eta₂ : ℝ) (h1 : 0 < eta₁) (h12 : eta₁ ≤ eta₂),
    Statlib.Imported.LocalPackingNumber μ F eta₂ c ≤
      Statlib.Imported.LocalPackingNumber μ F eta₁ c)))

