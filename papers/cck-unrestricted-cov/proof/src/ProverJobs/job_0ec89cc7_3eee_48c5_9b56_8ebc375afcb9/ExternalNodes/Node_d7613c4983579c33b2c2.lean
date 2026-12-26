import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

-- External DAG node: ext_model_6 (AXIOM)
example : Prop := (∀ (C0 : ℝ) (hC0 : 0 < C0),
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
        {T : Type*} [Fintype T] (t0 : T) (X : T → Ω → ℝ)
        (d1 d2 : T → T → ℝ),
        (∀ t : T, MeasureTheory.Integrable (X t) P) →
        (∀ d : T → T → ℝ, (d = d1 ∨ d = d2) →
          (∀ s t : T, 0 ≤ d s t) ∧
          (∀ t : T, d t t = 0) ∧
          (∀ s t : T, d s t = d t s) ∧
          (∀ s t r : T, d s r ≤ d s t + d t r)) →
        (∀ (s t : T) (u : ℝ), 0 < u →
          P.real {ω : Ω | |X t ω - X s ω| >
            C0 * (Real.sqrt u * d2 s t + u * d1 s t)} ≤ 2 * Real.exp (-u)) →
        let gamma : ℝ → (T → T → ℝ) → ℝ := fun a d =>
          (⨅ nets : {N : ℕ → Finset T // (N 0).card = 1 ∧
              ∀ k : ℕ, 1 ≤ k → (N k).card ≤ 2 ^ (2 ^ k)},
            ⨆ t : T, ∑' k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / a)) *
                (⨅ s : {x : T // x ∈ nets.val k}, ENNReal.ofReal (d t s.val))).toReal
        (∫ ω, ⨆ t : T, |X t ω - X t0 ω| ∂P) ≤
          C * (gamma 2 d2 + gamma 1 d1) +
            2 * (⨆ t : T, ∫ ω, |X t ω - X t0 ω| ∂P))
axiom ext_dirksen_s_mixed_tail_chaining_bound_21_theorem_3_d7613c49 : (∀ (C0 : ℝ) (hC0 : 0 < C0),
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
        {T : Type*} [Fintype T] (t0 : T) (X : T → Ω → ℝ)
        (d1 d2 : T → T → ℝ),
        (∀ t : T, MeasureTheory.Integrable (X t) P) →
        (∀ d : T → T → ℝ, (d = d1 ∨ d = d2) →
          (∀ s t : T, 0 ≤ d s t) ∧
          (∀ t : T, d t t = 0) ∧
          (∀ s t : T, d s t = d t s) ∧
          (∀ s t r : T, d s r ≤ d s t + d t r)) →
        (∀ (s t : T) (u : ℝ), 0 < u →
          P.real {ω : Ω | |X t ω - X s ω| >
            C0 * (Real.sqrt u * d2 s t + u * d1 s t)} ≤ 2 * Real.exp (-u)) →
        let gamma : ℝ → (T → T → ℝ) → ℝ := fun a d =>
          (⨅ nets : {N : ℕ → Finset T // (N 0).card = 1 ∧
              ∀ k : ℕ, 1 ≤ k → (N k).card ≤ 2 ^ (2 ^ k)},
            ⨆ t : T, ∑' k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / a)) *
                (⨅ s : {x : T // x ∈ nets.val k}, ENNReal.ofReal (d t s.val))).toReal
        (∫ ω, ⨆ t : T, |X t ω - X t0 ω| ∂P) ≤
          C * (gamma 2 d2 + gamma 1 d1) +
            2 * (⨆ t : T, ∫ ω, |X t ω - X t0 ω| ∂P))

