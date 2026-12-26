import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (∀ (nu : ℝ) (hNuPos : 0 < nu) (hNuLe : nu ≤ 1),
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (mu : MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)),
          MeasureTheory.IsProbabilityMeasure mu →
          (∀ᵐ P ∂mu, P.transpose = P ∧ P * P = P ∧
            Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin P)) =
              ⌊(d : ℝ) * (1 - nu)⌋₊) →
          (∀ (Q : Matrix (Fin d) (Fin d) ℝ), Q.transpose * Q = 1 →
            MeasureTheory.Measure.map (fun P : Matrix (Fin d) (Fin d) ℝ =>
              Q * P * Q.transpose) mu = mu) →
          1 - (2 : ℝ)⁻¹ ^ d ≤ mu.real
            {P : Matrix (Fin d) (Fin d) ℝ |
              ∀ x : Statlib.Imported.LassoVec d, P.mulVec x = x →
                c * Statlib.Imported.lassoL2Norm x ≤
                  (∑ i : Fin d, |x i|) / Real.sqrt (d : ℝ)})
axiom ext_kashin_s_theorem_theorem_f_1_in_3_6515c10a : (∀ (nu : ℝ) (hNuPos : 0 < nu) (hNuLe : nu ≤ 1),
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (mu : MeasureTheory.Measure (Matrix (Fin d) (Fin d) ℝ)),
          MeasureTheory.IsProbabilityMeasure mu →
          (∀ᵐ P ∂mu, P.transpose = P ∧ P * P = P ∧
            Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin P)) =
              ⌊(d : ℝ) * (1 - nu)⌋₊) →
          (∀ (Q : Matrix (Fin d) (Fin d) ℝ), Q.transpose * Q = 1 →
            MeasureTheory.Measure.map (fun P : Matrix (Fin d) (Fin d) ℝ =>
              Q * P * Q.transpose) mu = mu) →
          1 - (2 : ℝ)⁻¹ ^ d ≤ mu.real
            {P : Matrix (Fin d) (Fin d) ℝ |
              ∀ x : Statlib.Imported.LassoVec d, P.mulVec x = x →
                c * Statlib.Imported.lassoL2Norm x ≤
                  (∑ i : Fin d, |x i|) / Real.sqrt (d : ℝ)})

