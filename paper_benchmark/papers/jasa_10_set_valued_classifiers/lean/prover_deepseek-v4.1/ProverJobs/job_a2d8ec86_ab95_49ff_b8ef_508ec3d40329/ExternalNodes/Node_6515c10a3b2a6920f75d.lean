import Lean
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Base

namespace PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (U : Fin m → Ω → ℝ)
    (hU_meas : ∀ i, Measurable (U i))
    (hU_iindep : iIndepFun U μ)
    (hU_ident : ∀ i : Fin m, IdentDistrib (U i) (U ⟨0, hm⟩) μ μ)
    (η : ℝ) (hη : 0 < η),
    μ.real {ω : Ω | η < sSup {d : ℝ | ∃ t : ℝ,
      |(1 / (m : ℝ)) * (∑ i : Fin m, if U i ω ≤ t then (1 : ℝ) else 0) -
        μ.real {ω' : Ω | U ⟨0, hm⟩ ω' ≤ t}| = d}}
      ≤ 2 * Real.exp (-2 * (m : ℝ) * η ^ 2)))
axiom ext_dvoretzky_kiefer_wolfowitz_inequality_6515c10a : (open MeasureTheory ProbabilityTheory in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) (U : Fin m → Ω → ℝ)
    (hU_meas : ∀ i, Measurable (U i))
    (hU_iindep : iIndepFun U μ)
    (hU_ident : ∀ i : Fin m, IdentDistrib (U i) (U ⟨0, hm⟩) μ μ)
    (η : ℝ) (hη : 0 < η),
    μ.real {ω : Ω | η < sSup {d : ℝ | ∃ t : ℝ,
      |(1 / (m : ℝ)) * (∑ i : Fin m, if U i ω ≤ t then (1 : ℝ) else 0) -
        μ.real {ω' : Ω | U ⟨0, hm⟩ ω' ≤ t}| = d}}
      ≤ 2 * Real.exp (-2 * (m : ℝ) * η ^ 2)))

