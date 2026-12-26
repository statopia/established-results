import Lean
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Base

namespace PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec

-- External DAG node: ext_model_4 (AXIOM)
example : Prop := (∀ (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (U Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hUstar : Ustar.transpose * Ustar = 1),
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    Real.sqrt
      (1 - Statlib.HighDim.MatrixAnalysis.singularValues H ⟨r - 1, by omega⟩ ^ 2) =
    Statlib.HighDim.MatrixAnalysis.opNorm (U * U.transpose - Ustar * Ustar.transpose))
axiom ext_difference_of_orthogonal_projectors_and_the_sine_103826e3 : (∀ (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (U Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hUstar : Ustar.transpose * Ustar = 1),
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    Real.sqrt
      (1 - Statlib.HighDim.MatrixAnalysis.singularValues H ⟨r - 1, by omega⟩ ^ 2) =
    Statlib.HighDim.MatrixAnalysis.opNorm (U * U.transpose - Ustar * Ustar.transpose))

