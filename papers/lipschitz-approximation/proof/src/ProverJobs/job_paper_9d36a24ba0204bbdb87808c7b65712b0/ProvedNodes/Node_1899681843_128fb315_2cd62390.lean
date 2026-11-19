import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_834448582_851517fa_f9542675

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_1899681843_128fb315 : ssnpNorm
        (admissibleIdx
          (!![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
             0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2] : Matrix (Fin 6) (Fin 3) ℝ)
          (![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0] : Fin 6 → ℝ))
        (admissibleIdx
          (!![1, 1; 1, -1; -1, 1] : Matrix (Fin 3) (Fin 2) ℝ)
          (![0, 0, 0] : Fin 3 → ℝ))
        (!![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
           0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2] : Matrix (Fin 6) (Fin 3) ℝ)
      ≤ 1 / Real.sqrt 2 := by
  /- @proof-region region.target-node.session.a10acef669e02695 begin -/
  set Wini : Matrix (Fin 6) (Fin 3) ℝ :=
    !![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0;
       0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2] with hWini
  set bini : Fin 6 → ℝ := ![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0] with hbini
  set Wifc : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1] with hWifc
  set bifc : Fin 3 → ℝ := ![0, 0, 0] with hbifc
  have key : ∀ (I : Finset (Fin 6)) (J : Finset (Fin 3)),
      I ∈ admissibleIdx Wini bini → J ∈ admissibleIdx Wifc bifc →
      opNormSpectral (Wini.submatrix (fun i : ↥I => (i : Fin 6)) (fun j : ↥J => (j : Fin 3)))
        ≤ 1 / Real.sqrt 2 := by
    intro I J hI hJ
    unfold opNormSpectral
    apply Real.sSup_le
    · rintro c ⟨x, hx, rfl⟩
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hhalf : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [hhalf]
      simp only [Matrix.submatrix_apply]
      exact statopia_math_node_834448582_851517fa I J x hI hJ hx
    · positivity
  unfold ssnpNorm
  apply Real.sSup_le
  · rintro c ⟨I, hI, J, hJ, rfl⟩
    exact key I J hI hJ
  · positivity
  /- @proof-region region.target-node.session.a10acef669e02695 end -/

end Statlib.Imported

