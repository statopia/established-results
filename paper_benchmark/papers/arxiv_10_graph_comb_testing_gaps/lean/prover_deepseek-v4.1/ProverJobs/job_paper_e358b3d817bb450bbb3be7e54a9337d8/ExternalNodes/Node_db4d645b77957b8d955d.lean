import Lean
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Base

namespace PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open MeasureTheory in (open scoped ENNReal BigOperators in (∀ (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I]
    (T : J → Finset I)
    (hT : ∀ j : J, (T j).Nonempty)
    (p : J → ℝ)
    (hp : ∀ j : J, (1 : ℝ) ≤ p j)
    (hinc : ∀ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => i ∈ T j), (p j)⁻¹ = 1)
    (Ω : I → Type*) [∀ i : I, MeasurableSpace (Ω i)]
    (μ : ∀ i : I, Measure (Ω i))
      (f : ∀ j : J, (∀ i : {i : I // i ∈ T j}, Ω i.1) → ℝ),
      (∀ j : J, AEMeasurable (f j) (Measure.pi (fun i : {i : I // i ∈ T j} => μ i.1))) →
      (∀ j : J, ∫⁻ y, ENNReal.ofReal (|f j y| ^ p j)
          ∂(Measure.pi (fun i : {i : I // i ∈ T j} => μ i.1)) < ⊤) →
      (∫⁻ x, ENNReal.ofReal (∏ j : J, |f j (fun i : {i : I // i ∈ T j} =>
          x i.1)|) ∂(Measure.pi (fun i : I => μ i)) < ⊤) ∧
        (∫⁻ x, ENNReal.ofReal (∏ j : J, |f j (fun i : {i : I // i ∈ T j} =>
            x i.1)|) ∂(Measure.pi (fun i : I => μ i)) ≤
          ∏ j : J, (∫⁻ y, ENNReal.ofReal (|f j y| ^ p j)
            ∂(Measure.pi (fun i : {i : I // i ∈ T j} => μ i.1))) ^ ((1 : ℝ) / p j)))))
axiom ext_finner_product_measure_inequality_finner_1992_db4d645b : (open MeasureTheory in (open scoped ENNReal BigOperators in (∀ (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I]
    (T : J → Finset I)
    (hT : ∀ j : J, (T j).Nonempty)
    (p : J → ℝ)
    (hp : ∀ j : J, (1 : ℝ) ≤ p j)
    (hinc : ∀ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => i ∈ T j), (p j)⁻¹ = 1)
    (Ω : I → Type*) [∀ i : I, MeasurableSpace (Ω i)]
    (μ : ∀ i : I, Measure (Ω i))
      (f : ∀ j : J, (∀ i : {i : I // i ∈ T j}, Ω i.1) → ℝ),
      (∀ j : J, AEMeasurable (f j) (Measure.pi (fun i : {i : I // i ∈ T j} => μ i.1))) →
      (∀ j : J, ∫⁻ y, ENNReal.ofReal (|f j y| ^ p j)
          ∂(Measure.pi (fun i : {i : I // i ∈ T j} => μ i.1)) < ⊤) →
      (∫⁻ x, ENNReal.ofReal (∏ j : J, |f j (fun i : {i : I // i ∈ T j} =>
          x i.1)|) ∂(Measure.pi (fun i : I => μ i)) < ⊤) ∧
        (∫⁻ x, ENNReal.ofReal (∏ j : J, |f j (fun i : {i : I // i ∈ T j} =>
            x i.1)|) ∂(Measure.pi (fun i : I => μ i)) ≤
          ∏ j : J, (∫⁻ y, ENNReal.ofReal (|f j y| ^ p j)
            ∂(Measure.pi (fun i : {i : I // i ∈ T j} => μ i.1))) ^ ((1 : ℝ) / p j)))))

