import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

-- External DAG node: ext_model_4 (AXIOM)
example : Prop := (open MeasureTheory in (open scoped BigOperators ENNReal in (∀ {I J : Type}
    [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (p : J → ℝ)
    (T : J → Finset I)
    (ht_nonempty : ∀ j, (T j).Nonempty)
    (hp : ∀ j, 1 ≤ p j)
    (hcover : ∀ i : I, ∑ j : J, (if i ∈ T j then (p j)⁻¹ else (0 : ℝ)) = 1)
    (Ω : I → Type)
    (mΩ : ∀ i : I, MeasurableSpace (Ω i))
    (μ : ∀ i : I, Measure (Ω i))
    (f : ∀ j : J, (∀ i : I, Ω i) → ℝ)
    (hf_meas : ∀ j : J,
      Measurable (f j))
    (hf_dep : ∀ j : J, ∀ x z : (∀ i : I, Ω i),
      (∀ i ∈ T j, x i = z i) → f j x = f j z)
    (hf_mem : ∀ j : J,
      MemLp (fun ω : ∀ i : I, Ω i =>
        if h : (T j).Nonempty then
          f j (fun i => ω i)
        else 0) (ENNReal.ofReal (p j)) (Measure.pi μ)),
    Integrable (fun x : (∀ i : I, Ω i) => ∏ j : J, |f j x|) (Measure.pi μ) ∧
      ∫ x, (∏ j : J, |f j x|) ∂(Measure.pi μ) ≤
        ∏ j : J,
          (∫ x, (|f j x|) ^ (p j) ∂(Measure.pi μ)) ^ ((1 : ℝ) / (p j)))))
axiom ext_finner_s_inequality_finner_1992_see_lemma_6_103826e3 : (open MeasureTheory in (open scoped BigOperators ENNReal in (∀ {I J : Type}
    [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (p : J → ℝ)
    (T : J → Finset I)
    (ht_nonempty : ∀ j, (T j).Nonempty)
    (hp : ∀ j, 1 ≤ p j)
    (hcover : ∀ i : I, ∑ j : J, (if i ∈ T j then (p j)⁻¹ else (0 : ℝ)) = 1)
    (Ω : I → Type)
    (mΩ : ∀ i : I, MeasurableSpace (Ω i))
    (μ : ∀ i : I, Measure (Ω i))
    (f : ∀ j : J, (∀ i : I, Ω i) → ℝ)
    (hf_meas : ∀ j : J,
      Measurable (f j))
    (hf_dep : ∀ j : J, ∀ x z : (∀ i : I, Ω i),
      (∀ i ∈ T j, x i = z i) → f j x = f j z)
    (hf_mem : ∀ j : J,
      MemLp (fun ω : ∀ i : I, Ω i =>
        if h : (T j).Nonempty then
          f j (fun i => ω i)
        else 0) (ENNReal.ofReal (p j)) (Measure.pi μ)),
    Integrable (fun x : (∀ i : I, Ω i) => ∏ j : J, |f j x|) (Measure.pi μ) ∧
      ∫ x, (∏ j : J, |f j x|) ∂(Measure.pi μ) ≤
        ∏ j : J,
          (∫ x, (|f j x|) ^ (p j) ∂(Measure.pi μ)) ^ ((1 : ℝ) / (p j)))))

