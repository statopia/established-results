import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open MeasureTheory in (open scoped BigOperators ENNReal in (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {Omega : I → Type*} [∀ i : I, MeasurableSpace (Omega i)]
    (mu : ∀ i : I, Measure (Omega i))
    (T : J → Finset I) (hT : ∀ j : J, (T j).Nonempty)
    (p : J → ℝ) (hp : ∀ j : J, 1 ≤ p j)
    (hcover : ∀ i : I, (∑ j ∈ Finset.univ.filter (fun j : J => i ∈ T j), (1 : ℝ) / p j) = 1)
    (f : ∀ j : J, (∀ i : {i : I // i ∈ T j}, Omega i.val) → ℝ)
    (hf : ∀ j : J, MemLp (f j) (ENNReal.ofReal (p j))
      (Measure.pi (fun i : {i : I // i ∈ T j} => mu i.val))),
    let g : (∀ i : I, Omega i) → ℝ := fun x => ∏ j : J, |f j (fun i => x i.val)|
    Integrable g (Measure.pi mu) ∧
      (∫ x, g x ∂(Measure.pi mu)) ≤
        ∏ j : J, Real.rpow
          (∫ z, Real.rpow |f j z| (p j) ∂(Measure.pi (fun i : {i : I // i ∈ T j} => mu i.val)))
          ((1 : ℝ) / p j))))
axiom ext_finner_s_inequality_finner_1992_theorem_2_1_db4d645b : (open MeasureTheory in (open scoped BigOperators ENNReal in (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {Omega : I → Type*} [∀ i : I, MeasurableSpace (Omega i)]
    (mu : ∀ i : I, Measure (Omega i))
    (T : J → Finset I) (hT : ∀ j : J, (T j).Nonempty)
    (p : J → ℝ) (hp : ∀ j : J, 1 ≤ p j)
    (hcover : ∀ i : I, (∑ j ∈ Finset.univ.filter (fun j : J => i ∈ T j), (1 : ℝ) / p j) = 1)
    (f : ∀ j : J, (∀ i : {i : I // i ∈ T j}, Omega i.val) → ℝ)
    (hf : ∀ j : J, MemLp (f j) (ENNReal.ofReal (p j))
      (Measure.pi (fun i : {i : I // i ∈ T j} => mu i.val))),
    let g : (∀ i : I, Omega i) → ℝ := fun x => ∏ j : J, |f j (fun i => x i.val)|
    Integrable g (Measure.pi mu) ∧
      (∫ x, g x ∂(Measure.pi mu)) ≤
        ∏ j : J, Real.rpow
          (∫ z, Real.rpow |f j z| (p j) ∂(Measure.pi (fun i : {i : I // i ∈ T j} => mu i.val)))
          ((1 : ℝ) / p j))))

