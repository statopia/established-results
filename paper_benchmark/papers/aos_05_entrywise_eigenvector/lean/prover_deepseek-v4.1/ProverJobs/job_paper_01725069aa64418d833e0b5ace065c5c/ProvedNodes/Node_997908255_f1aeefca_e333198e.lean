import Lean
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Vocabulary
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Base
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ProvedNodes.Node_169167245_9c8d9bad_fd7ad927
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ProvedNodes.Node_4110112645_66347f1f_cf10cb2c
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ExternalNodes.Node_36eb2b2eca0e4261bcdb
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ExternalNodes.Node_52606ee3d56e97e42e90

namespace PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem projection_bound_leave_one_out_f1aeefca : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (gamma : ℝ),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let Um : Fin n → Matrix (Fin n) (Fin r) ℝ :=
      fun m => eigenBlock (leaveOneOut A m) (leaveOneOut_isHermitian A hA m) hsr
    0 < dStar →
    twoToInfNorm Astar ≤ gamma * dStar →
    32 * kappa * gamma ≤ 1 →
    Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar →
    (∀ m : Fin n,
      Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Um m * (Um m).transpose) ≤
        3 * kappa * l2VecNorm (rowOf (U * H) m)) := by
  /- @proof-region region.target-node.session.3174067a6d7c5d9e begin -/
  intro n r s hr hsr A hA Astar hAstar gamma
  dsimp only
  intro hd hAinf hkg hE
  have hproj := leave_one_out_projection_reduction_9c8d9bad
    n r s hr hsr A hA Astar hAstar gamma
  rcases hproj hd hAinf hkg hE with ⟨hgamma, hrest1⟩
  rcases hrest1 with ⟨hdGap, hrest2⟩
  rcases hrest2 with ⟨⟨Hinv, hHright, hHleft, hHinvnorm⟩, hrest3⟩
  rcases hrest3 with ⟨hcommArow, hrest4⟩
  rcases hcommArow with ⟨hcomm, hArow⟩
  rcases hrest4 with ⟨hdmax, hproj_m⟩
  intro m
  have hproj_m' := hproj_m m
  have hrowB := leave_one_out_b_row_bound_66347f1f
    n r s hr hsr A hA Astar hAstar gamma Hinv
    hd hE hgamma hArow hcomm ⟨hHright, hHleft⟩ hHinvnorm hdmax m
  rw [← Matrix.mul_assoc] at hrowB
  have h23 := mul_le_mul_of_nonneg_left hrowB
    (by norm_num : (0 : ℝ) ≤ (23 : ℝ) / 10)
  have h23div := div_le_div_of_nonneg_right h23 (le_of_lt hd)
  have hcombined := le_trans hproj_m' h23div
  have hrv_nonneg :
      0 ≤ l2VecNorm
        (rowOf (eigenBlock A hA hsr *
          ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)) m) :=
    Real.sqrt_nonneg _
  have hk_nonneg :
      0 ≤ absEigMax (sortedEigenvalues Astar hAstar) hsr /
          deltaStar (sortedEigenvalues Astar hAstar) hr hsr :=
    le_of_lt (div_pos (lt_of_lt_of_le hd hdmax) hd)
  refine le_trans hcombined ?_
  calc
    (((23 : ℝ) / 10) *
        ((6 / 5 : ℝ) *
          l2VecNorm
            (rowOf (eigenBlock A hA hsr *
              ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)) m) *
          absEigMax (sortedEigenvalues Astar hAstar) hsr)) /
        deltaStar (sortedEigenvalues Astar hAstar) hr hsr
        = (69 / 25 : ℝ) *
            l2VecNorm
              (rowOf (eigenBlock A hA hsr *
                ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)) m) *
            (absEigMax (sortedEigenvalues Astar hAstar) hsr /
              deltaStar (sortedEigenvalues Astar hAstar) hr hsr) := by
          field_simp [ne_of_gt hd]
          ring
    _ ≤ 3 *
          (absEigMax (sortedEigenvalues Astar hAstar) hsr /
            deltaStar (sortedEigenvalues Astar hAstar) hr hsr) *
          l2VecNorm
            (rowOf (eigenBlock A hA hsr *
              ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)) m) := by
          have hcoef : (69 / 25 : ℝ) ≤ 3 := by norm_num
          have hprod_nonneg :
              0 ≤ l2VecNorm
                    (rowOf (eigenBlock A hA hsr *
                      ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)) m) *
                  (absEigMax (sortedEigenvalues Astar hAstar) hsr /
                    deltaStar (sortedEigenvalues Astar hAstar) hr hsr) :=
            mul_nonneg hrv_nonneg hk_nonneg
          have htmp := mul_le_mul_of_nonneg_right hcoef hprod_nonneg
          simpa [mul_assoc, mul_comm, mul_left_comm] using htmp
    _ = 3 * kappaOf (sortedEigenvalues Astar hAstar) hr hsr *
          l2VecNorm
            (rowOf (eigenBlock A hA hsr *
              ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)) m) := by
          rw [kappaOf]
  /- @proof-region region.target-node.session.3174067a6d7c5d9e end -/

end Statlib.Imported

