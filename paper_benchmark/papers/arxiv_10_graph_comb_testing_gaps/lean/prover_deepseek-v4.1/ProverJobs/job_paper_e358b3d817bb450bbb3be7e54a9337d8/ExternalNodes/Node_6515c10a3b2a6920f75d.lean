import Lean
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Base

namespace PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory in (∀ (m : ℕ) (hm : 2 ≤ m) (μ : ℝ)
    (ν : Measure (Set (Statlib.Imported.Edge m)))
    (hν : IsProbabilityMeasure ν)
    (P : Measure (Statlib.Imported.Edge m → ℝ))
    (hP : ∀ s : Set (Statlib.Imported.Edge m → ℝ),
      MeasurableSet s →
        P s = ∫⁻ S, (Measure.pi (fun e : Statlib.Imported.Edge m => by
            classical
            exact if e ∈ S then gaussianReal μ (1 : NNReal)
              else gaussianReal 0 (1 : NNReal))) s ∂ν)
    (hac : P ≪ Measure.pi (fun _ : Statlib.Imported.Edge m =>
        gaussianReal 0 (1 : NNReal))),
    ∫⁻ y, ENNReal.ofReal
        ((Measure.rnDeriv P (Measure.pi (fun _ : Statlib.Imported.Edge m =>
            gaussianReal 0 (1 : NNReal))) y).toReal ^ 2)
        ∂(Measure.pi (fun _ : Statlib.Imported.Edge m =>
            gaussianReal 0 (1 : NNReal)))
      = ∫⁻ S, ∫⁻ S',
          ENNReal.ofReal (Real.exp (μ ^ 2 * (S ∩ S').ncard))
            ∂ν ∂ν))
axiom ext_proposition_1_overlap_representation_of_the_6515c10a : (open MeasureTheory ProbabilityTheory in (∀ (m : ℕ) (hm : 2 ≤ m) (μ : ℝ)
    (ν : Measure (Set (Statlib.Imported.Edge m)))
    (hν : IsProbabilityMeasure ν)
    (P : Measure (Statlib.Imported.Edge m → ℝ))
    (hP : ∀ s : Set (Statlib.Imported.Edge m → ℝ),
      MeasurableSet s →
        P s = ∫⁻ S, (Measure.pi (fun e : Statlib.Imported.Edge m => by
            classical
            exact if e ∈ S then gaussianReal μ (1 : NNReal)
              else gaussianReal 0 (1 : NNReal))) s ∂ν)
    (hac : P ≪ Measure.pi (fun _ : Statlib.Imported.Edge m =>
        gaussianReal 0 (1 : NNReal))),
    ∫⁻ y, ENNReal.ofReal
        ((Measure.rnDeriv P (Measure.pi (fun _ : Statlib.Imported.Edge m =>
            gaussianReal 0 (1 : NNReal))) y).toReal ^ 2)
        ∂(Measure.pi (fun _ : Statlib.Imported.Edge m =>
            gaussianReal 0 (1 : NNReal)))
      = ∫⁻ S, ∫⁻ S',
          ENNReal.ofReal (Real.exp (μ ^ 2 * (S ∩ S').ncard))
            ∂ν ∂ν))

