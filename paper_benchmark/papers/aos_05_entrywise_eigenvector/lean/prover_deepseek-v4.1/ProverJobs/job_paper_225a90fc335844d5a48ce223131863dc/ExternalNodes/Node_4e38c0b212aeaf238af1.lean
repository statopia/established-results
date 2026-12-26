import Lean
import ProverJobs.job_paper_225a90fc335844d5a48ce223131863dc.Base

namespace PaperProofTasks.job_paper_225a90fc335844d5a48ce223131863dc

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (∀ (n : ℕ) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian),
    ∀ i : Fin n,
      |Statlib.Imported.sortedEigenvalues A hA i -
          Statlib.Imported.sortedEigenvalues Astar hAstar i| ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar))
axiom ext_weyl_s_inequality_stewart_and_sun_1990_chp_iv_4e38c0b2 : (∀ (n : ℕ) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian),
    ∀ i : Fin n,
      |Statlib.Imported.sortedEigenvalues A hA i -
          Statlib.Imported.sortedEigenvalues Astar hAstar i| ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar))

