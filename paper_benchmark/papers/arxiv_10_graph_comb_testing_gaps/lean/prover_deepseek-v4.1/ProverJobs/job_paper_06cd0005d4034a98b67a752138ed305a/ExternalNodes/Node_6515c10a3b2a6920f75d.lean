import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Statlib.Imported in (open Filter Topology MeasureTheory ProbabilityTheory in (open scoped BigOperators in (∀ (m : ℕ) (μ : ℝ) (D : ℕ) (ν : Measure (Set (Edge m))),
      0 < μ →
      IsProbabilityMeasure ν →
      ∀ (g : (Edge m → ℝ) → ℝ) (P : Measure (Edge m → ℝ)),
        (∀ A : Set (Edge m → ℝ), MeasurableSet A →
          P A = ∫⁻ S : Set (Edge m),
            Measure.pi (fun e : Edge m => by
              classical
              exact if e ∈ S then gaussianReal μ (1 : NNReal)
                else gaussianReal 0 (1 : NNReal)) A ∂ν) →
        (IsPolynomialDegreeLE m D g ∧
          MemLp g (2 : ENNReal) (nullMeasure m) ∧
          MemLp (Measure.rnDeriv P (nullMeasure m)) (2 : ENNReal) (nullMeasure m) ∧
          (∀ h : (Edge m → ℝ) → ℝ,
            IsPolynomialDegreeLE m D h →
            MemLp h (2 : ENNReal) (nullMeasure m) →
              ∫ y : Edge m → ℝ,
                ((Measure.rnDeriv P (nullMeasure m) y).toReal - g y) * h y
                  ∂(nullMeasure m) = 0)) →
        ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) =
          ∫ S : Set (Edge m), ∫ S' : Set (Edge m),
            ∑ d ∈ Finset.range (D + 1),
              (μ ^ (2 * d) * ((S ∩ S').ncard : ℝ) ^ d) / (Nat.factorial d : ℝ)
            ∂ν ∂ν))))
axiom ext_proposition_1_low_degree_likelihood_ratio_second_6515c10a : (open Statlib.Imported in (open Filter Topology MeasureTheory ProbabilityTheory in (open scoped BigOperators in (∀ (m : ℕ) (μ : ℝ) (D : ℕ) (ν : Measure (Set (Edge m))),
      0 < μ →
      IsProbabilityMeasure ν →
      ∀ (g : (Edge m → ℝ) → ℝ) (P : Measure (Edge m → ℝ)),
        (∀ A : Set (Edge m → ℝ), MeasurableSet A →
          P A = ∫⁻ S : Set (Edge m),
            Measure.pi (fun e : Edge m => by
              classical
              exact if e ∈ S then gaussianReal μ (1 : NNReal)
                else gaussianReal 0 (1 : NNReal)) A ∂ν) →
        (IsPolynomialDegreeLE m D g ∧
          MemLp g (2 : ENNReal) (nullMeasure m) ∧
          MemLp (Measure.rnDeriv P (nullMeasure m)) (2 : ENNReal) (nullMeasure m) ∧
          (∀ h : (Edge m → ℝ) → ℝ,
            IsPolynomialDegreeLE m D h →
            MemLp h (2 : ENNReal) (nullMeasure m) →
              ∫ y : Edge m → ℝ,
                ((Measure.rnDeriv P (nullMeasure m) y).toReal - g y) * h y
                  ∂(nullMeasure m) = 0)) →
        ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) =
          ∫ S : Set (Edge m), ∫ S' : Set (Edge m),
            ∑ d ∈ Finset.range (D + 1),
              (μ ^ (2 * d) * ((S ∩ S').ncard : ℝ) ^ d) / (Nat.factorial d : ℝ)
            ∂ν ∂ν))))

