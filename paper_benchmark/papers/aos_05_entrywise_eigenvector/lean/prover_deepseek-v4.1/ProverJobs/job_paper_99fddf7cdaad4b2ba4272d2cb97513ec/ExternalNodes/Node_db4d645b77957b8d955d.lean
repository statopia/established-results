import Lean
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Base

namespace PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (∀ (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin n),
    |Statlib.Imported.sortedEigenvalues B hB i -
        Statlib.Imported.sortedEigenvalues A hA i| ≤
      Statlib.HighDim.MatrixAnalysis.opNorm (B - A))
axiom ext_weyl_s_eigenvalue_perturbation_inequality_db4d645b : (∀ (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin n),
    |Statlib.Imported.sortedEigenvalues B hB i -
        Statlib.Imported.sortedEigenvalues A hA i| ≤
      Statlib.HighDim.MatrixAnalysis.opNorm (B - A))

