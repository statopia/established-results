import Lean
import ProverJobs.job_paper_eef61787c81343ce92fb8969f884c7f4.Vocabulary
import ProverJobs.job_paper_eef61787c81343ce92fb8969f884c7f4.Base

namespace PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScoreA1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScoreA1))
open _root_.PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1
open DecorrelatedScoreA1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScoreA1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScoreA1))
open _root_.PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1

set_option autoImplicit false in
theorem score_error_on_rate_event_6d94b3fa : ∀ {n p : ℕ} {Obs : Type*} [MeasurableSpace Obs]
    (M : Model n p Obs) (x : Fin n → Obs) (b : Param p) (hNull : b none = 0)
    (a1 a2 a3 a4 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hF1 : x ∈ M.F1 b a1) (hF2 : x ∈ M.F2 b a2) (hF3 : x ∈ M.F3 b a3)
    (hF4 : x ∈ M.F4 b a4),
    |M.scoreHat x 0 - M.scoreStar b x| ≤ a2 * a3 + a1 * a4 := by
  /- @proof-region region.target-node.session.146717c9caf68c65 begin -/
  intro n p Obs _ M x b hNull a1 a2 a3 a4 ha1 ha2 ha3 ha4 hF1 hF2 hF3 hF4
  have hjoin : join 0 (nuisance b) = b := by
    funext i
    cases i with
    | none => exact hNull.symm
    | some j => rfl
  have hdot (u z : Nuisance p) (A B : ℝ) (hA : l1 u ≤ A)
      (hB : maxAbs z ≤ B) (hB0 : 0 ≤ B) :
      |∑ j : Fin p, u j * z j| ≤ A * B := by
    have hentry (j : Fin p) : |z j| ≤ maxAbs z := by
      change ((⟨|z j|, abs_nonneg (z j)⟩ : ℝ≥0) : ℝ) ≤ _
      unfold maxAbs
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : Fin p =>
        (⟨|z k|, abs_nonneg (z k)⟩ : ℝ≥0)) (Finset.mem_univ j))
    calc
      |∑ j : Fin p, u j * z j| ≤ ∑ j : Fin p, |u j * z j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin p, |u j| * B := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hentry j).trans hB) (abs_nonneg _)
      _ = l1 u * B := (Finset.sum_mul _ _ _).symm
      _ ≤ A * B := mul_le_mul_of_nonneg_right hA hB0
  let d : Nuisance p := M.gammaHat x - nuisance b
  let g : ℝ → Nuisance p := fun t => nuisance b + t • d
  let f : ℝ → ℝ := fun t => M.score x (join 0 (g t)) (M.wHat x)
  let H : ℝ → Matrix (Coordinate p) (Fin p) ℝ := fun t => M.nuisanceHess x (join 0 (g t))
  have hseg (t : ℝ) : g t = M.gammaSegment b x (1 - t) := by
    funext j
    change nuisance b j + t * (M.gammaHat x j - nuisance b j) =
      (1 - t) * nuisance b j + (1 - (1 - t)) * M.gammaHat x j
    ring
  have hstab (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      M.HasLikelihoodNuisanceHessianAt x (join 0 (g t)) ∧
      maxAbs (rowResidual (H t) (M.wHat x)) ≤ a4 := by
    have hv : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    dsimp [H]
    rw [hseg t]
    exact hF4 (1 - t) hv
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt f (∑ j : Fin p, d j * rowResidual (H t) (M.wHat x) j) t := by
    have hg : HasDerivAt g d t := by
      simpa only [g, one_smul] using
        (((hasDerivAt_id t).smul_const d).const_add (nuisance b))
    have hblock : HasFDerivAt (fun u : Nuisance p => M.blockGrad x (join 0 u))
        (Matrix.toLin' (H t)).toContinuousLinearMap (g t) := (hstab t ht).1.2
    have hc := hblock.comp_hasDerivAt t hg
    have hcoord (i : Coordinate p) : HasDerivAt
        (fun s => M.blockGrad x (join 0 (g s)) i) ((H t).mulVec d i) t := by
      have hi := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Coordinate p => ℝ) i).hasFDerivAt.comp_hasDerivAt t hc
      change HasDerivAt (fun s => M.blockGrad x (join 0 (g s)) i)
        ((Matrix.toLin' (H t)) d i) t at hi
      rwa [Matrix.toLin'_apply] at hi
    have hs : HasDerivAt (fun s => ∑ i : Fin p,
        M.wHat x i * M.blockGrad x (join 0 (g s)) (some i))
        (∑ i : Fin p, M.wHat x i * (H t).mulVec d (some i)) t := by
      apply HasDerivAt.fun_sum
      intro i _
      exact (hcoord (some i)).const_mul (M.wHat x i)
    have heq : (H t).mulVec d none - (∑ i : Fin p, M.wHat x i * (H t).mulVec d (some i)) =
        ∑ j : Fin p, d j * rowResidual (H t) (M.wHat x) j := by
      change (∑ j : Fin p, H t none j * d j) -
        (∑ i : Fin p, M.wHat x i * ∑ j : Fin p, H t (some i) j * d j) = _
      simp only [rowResidual, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
    rw [← heq]
    exact (hcoord none).sub hs
  obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope f (show (0 : ℝ) < 1 by norm_num)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  rw [(hd t ht').deriv, sub_zero, div_one] at hm
  have hmove : |f 1 - f 0| ≤ a1 * a4 := by
    rw [← hm]
    exact hdot d _ a1 a4 hF1 (hstab t ht').2 ha4
  have hg0 : g 0 = nuisance b := by simp [g]
  have hg1 : g 1 = M.gammaHat x := by simp [g, d, add_comm]
  have hf0 : f 0 = M.score x b (M.wHat x) := by
    dsimp only [f]
    rw [hg0, hjoin]
  have hf1 : f 1 = M.scoreHat x 0 := by
    dsimp only [f, Model.scoreHat]
    rw [hg1]
  have hweight : |f 0 - M.scoreStar b x| ≤ a2 * a3 := by
    have heq : f 0 - M.scoreStar b x =
        ∑ j : Fin p, (M.wStar b - M.wHat x) j * M.nuisanceGrad x b j := by
      rw [hf0]
      simp only [Model.scoreStar, Model.score, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [heq]
    apply hdot _ _ a2 a3 _ _ ha3
    · calc
        l1 (M.wStar b - M.wHat x) = l1 (M.wHat x - M.wStar b) := by
          unfold l1
          apply Finset.sum_congr rfl
          intro j _
          exact abs_sub_comm _ _
        _ ≤ a2 := hF2
    · rw [← hjoin] at *
      exact hF3
  rw [← hf1]
  calc
    |f 1 - M.scoreStar b x| = |(f 1 - f 0) + (f 0 - M.scoreStar b x)| := by
      congr 1
      ring
    _ ≤ |f 1 - f 0| + |f 0 - M.scoreStar b x| := abs_add_le _ _
    _ ≤ a2 * a3 + a1 * a4 := by linarith
  /- @proof-region region.target-node.session.146717c9caf68c65 end -/

end

end Statlib.Imported

