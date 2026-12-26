import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

-- External DAG node: ext_model_7 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory in (open scoped ENNReal in (∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Type*} {T : Type*} [MeasurableSpace Omega] [Fintype T]
        (P : Measure Omega) [IsProbabilityMeasure P]
        (Y : T → Omega → ℝ) (t0 : T),
        (∀ t : T, Measurable (Y t)) →
        IsGaussian (Measure.map (fun w : Omega => fun t : T => Y t w) P) →
        (∀ t : T, (∫ w, Y t w ∂P) = 0) →
        let d : T → T → ℝ := fun s t =>
          Real.sqrt (∫ w, |Y s w - Y t w| ^ (2 : ℕ) ∂P)
        let gamma : ℝ≥0∞ :=
          sInf {a : ℝ≥0∞ | ∃ nets : ℕ → Finset T,
            (∀ k : ℕ, (nets k).Nonempty) ∧
            (nets 0).card = 1 ∧
            (∀ k : ℕ, 1 ≤ k → (nets k).card ≤ 2 ^ (2 ^ k)) ∧
            a = ⨆ t : T, ∑' k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
                (⨅ s : {s : T // s ∈ nets k}, ENNReal.ofReal (d t s.val))}
        gamma ≤ ENNReal.ofReal (C * (∫ w, (⨆ t : T, |Y t w - Y t0 w|) ∂P)))))
axiom ext_gaussian_majorizing_measure_theorem_as_recalled_c83676eb : (open MeasureTheory ProbabilityTheory in (open scoped ENNReal in (∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Type*} {T : Type*} [MeasurableSpace Omega] [Fintype T]
        (P : Measure Omega) [IsProbabilityMeasure P]
        (Y : T → Omega → ℝ) (t0 : T),
        (∀ t : T, Measurable (Y t)) →
        IsGaussian (Measure.map (fun w : Omega => fun t : T => Y t w) P) →
        (∀ t : T, (∫ w, Y t w ∂P) = 0) →
        let d : T → T → ℝ := fun s t =>
          Real.sqrt (∫ w, |Y s w - Y t w| ^ (2 : ℕ) ∂P)
        let gamma : ℝ≥0∞ :=
          sInf {a : ℝ≥0∞ | ∃ nets : ℕ → Finset T,
            (∀ k : ℕ, (nets k).Nonempty) ∧
            (nets 0).card = 1 ∧
            (∀ k : ℕ, 1 ≤ k → (nets k).card ≤ 2 ^ (2 ^ k)) ∧
            a = ⨆ t : T, ∑' k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
                (⨅ s : {s : T // s ∈ nets k}, ENNReal.ofReal (d t s.val))}
        gamma ≤ ENNReal.ofReal (C * (∫ w, (⨆ t : T, |Y t w - Y t0 w|) ∂P)))))

