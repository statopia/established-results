import Lean
import ProverJobs.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Vocabulary
import ProverJobs.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.ProvedNodes
import ProverJobs.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Base

namespace PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_fa835b70b2ff4a0ea67643c5379a4f0c (D : ℕ) (hD : 0 < D) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      dyadicSquareInterp D t - t ^ 2
        = (dyadicMesh D) ^ 2 * Int.fract (t / dyadicMesh D)
            * (1 - Int.fract (t / dyadicMesh D))
:= by
  /- @proof-region region.root.b22d75365111 begin -/
  intro t _ _
  have hδpos : (0 : ℝ) < dyadicMesh D := by
    unfold dyadicMesh
    positivity
  have hδ : dyadicMesh D ≠ 0 := ne_of_gt hδpos
  set u : ℝ := Int.fract (t / dyadicMesh D) with hudef
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊t / dyadicMesh D⌋ := ⟨_, rfl⟩
  have hbridge : t = dyadicMesh D * ((j : ℝ) + u) := by
    have H : (j : ℝ) + u = t / dyadicMesh D := by
      rw [hj, hudef]
      exact Int.floor_add_fract (t / dyadicMesh D)
    rw [H]
    field_simp
  by_cases hu : u = 0
  · have hf : Int.fract (t / dyadicMesh D) = 0 := by rw [← hudef]; exact hu
    simp [dyadicSquareInterp, hf, hu]
  · have hf : Int.fract (t / dyadicMesh D) ≠ 0 := by rw [← hudef]; exact hu
    have hunf : dyadicSquareInterp D t
        = (2 * (j : ℝ) + 1) * t * dyadicMesh D
            - (j : ℝ) * ((j : ℝ) + 1) * (dyadicMesh D) ^ 2 := by
      simp only [dyadicSquareInterp, if_neg hf]
      rw [← hj]
    rw [hunf, hbridge]
    ring
  /- @proof-region region.root.b22d75365111 end -/

end Statlib.Imported

