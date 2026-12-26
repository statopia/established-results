import Lean
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Base

namespace PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Filter Topology in (∀ (n : ℕ)
    (Q R : Matrix (Fin n) (Fin n) ℂ) (hQ : Q.IsHermitian) (hR : R.IsHermitian),
    (∀ x : ℝ,
        |((Statlib.Imported.hermitianEmpiricalSpectralMeasure Q hQ :
                MeasureTheory.Measure ℝ) (Set.Iic x)).toReal -
          ((Statlib.Imported.hermitianEmpiricalSpectralMeasure R hR :
                MeasureTheory.Measure ℝ) (Set.Iic x)).toReal| ≤
        (n : ℝ)⁻¹ * (Matrix.rank (Q - R) : ℝ))))
axiom ext_bai_and_silverstein_2010_theorem_a_43_restated_6515c10a : (open MeasureTheory ProbabilityTheory Filter Topology in (∀ (n : ℕ)
    (Q R : Matrix (Fin n) (Fin n) ℂ) (hQ : Q.IsHermitian) (hR : R.IsHermitian),
    (∀ x : ℝ,
        |((Statlib.Imported.hermitianEmpiricalSpectralMeasure Q hQ :
                MeasureTheory.Measure ℝ) (Set.Iic x)).toReal -
          ((Statlib.Imported.hermitianEmpiricalSpectralMeasure R hR :
                MeasureTheory.Measure ℝ) (Set.Iic x)).toReal| ≤
        (n : ℝ)⁻¹ * (Matrix.rank (Q - R) : ℝ))))

