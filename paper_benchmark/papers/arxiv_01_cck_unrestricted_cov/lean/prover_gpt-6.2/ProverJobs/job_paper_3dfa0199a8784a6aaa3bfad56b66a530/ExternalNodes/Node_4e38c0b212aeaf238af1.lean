import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory in (open scoped ENNReal in (∀ (r : ℕ) (hr : 1 ≤ r)
    (V : EuclideanSpace ℝ (Fin r) → ℝ) (hV : ContDiff ℝ ⊤ V)
    (hInt : Integrable (fun y : EuclideanSpace ℝ (Fin r) => Real.exp (-V y)) volume)
    (hZ : 0 < ∫ y : EuclideanSpace ℝ (Fin r), Real.exp (-V y)),
    let E := EuclideanSpace ℝ (Fin r)
    let Z : ℝ := ∫ y : E, Real.exp (-V y)
    let mu : Measure E := volume.withDensity (fun y : E => ENNReal.ofReal (Z⁻¹ * Real.exp (-V y)))
    let L : (E → ℝ) → E → ℝ := fun f y =>
      @Laplacian.laplacian (E → ℝ) (E → ℝ) InnerProductSpace.instLaplacian f y -
        inner ℝ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V y))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y))
    closure {u : Lp ℝ 2 mu | ∃ f : E → ℝ,
      ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ (⇑u =ᵐ[mu] L f)} =
      {u : Lp ℝ 2 mu | (∫ y : E, u y ∂mu) = 0})))
axiom ext_lemma_3_of_cordero_erausquin_fradelizi_and_4e38c0b2 : (open MeasureTheory in (open scoped ENNReal in (∀ (r : ℕ) (hr : 1 ≤ r)
    (V : EuclideanSpace ℝ (Fin r) → ℝ) (hV : ContDiff ℝ ⊤ V)
    (hInt : Integrable (fun y : EuclideanSpace ℝ (Fin r) => Real.exp (-V y)) volume)
    (hZ : 0 < ∫ y : EuclideanSpace ℝ (Fin r), Real.exp (-V y)),
    let E := EuclideanSpace ℝ (Fin r)
    let Z : ℝ := ∫ y : E, Real.exp (-V y)
    let mu : Measure E := volume.withDensity (fun y : E => ENNReal.ofReal (Z⁻¹ * Real.exp (-V y)))
    let L : (E → ℝ) → E → ℝ := fun f y =>
      @Laplacian.laplacian (E → ℝ) (E → ℝ) InnerProductSpace.instLaplacian f y -
        inner ℝ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V y))
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y))
    closure {u : Lp ℝ 2 mu | ∃ f : E → ℝ,
      ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ (⇑u =ᵐ[mu] L f)} =
      {u : Lp ℝ 2 mu | (∫ y : E, u y ∂mu) = 0})))

