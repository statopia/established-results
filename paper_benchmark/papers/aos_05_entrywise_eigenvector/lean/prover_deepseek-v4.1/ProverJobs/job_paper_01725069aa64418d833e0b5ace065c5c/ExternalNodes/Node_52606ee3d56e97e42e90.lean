import Lean
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Base

namespace PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (∀ (n : ℕ) (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : N.IsHermitian)
    (i : Fin n),
    |Statlib.Imported.sortedEigenvalues M hM i - Statlib.Imported.sortedEigenvalues N hN i| ≤
      Statlib.HighDim.MatrixAnalysis.opNorm (M - N))
axiom ExternalRevision_80e64ad74f1c77e2536f659915cac3ea6ecb527306adc3026c0331ea61603608.citation : (∀ (n : ℕ) (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (N : Matrix (Fin n) (Fin n) ℝ) (hN : N.IsHermitian)
    (i : Fin n),
    |Statlib.Imported.sortedEigenvalues M hM i - Statlib.Imported.sortedEigenvalues N hN i| ≤
      Statlib.HighDim.MatrixAnalysis.opNorm (M - N))

