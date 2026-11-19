import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1805955932_80f22bee : matOpNorm
        (fun (i : Fin 3) (j : Fin 2) =>
          if (j : ℕ) = 0 then (if (i : ℕ) = 2 then (0 : ℝ) else (1 / 2 : ℝ))
          else (if (i : ℕ) = 1 then (0 : ℝ) else (1 / 2 : ℝ))) = Real.sqrt 3 / 2 ∧
      matOpNorm
        (fun (_i : Fin 1) (j : Fin 3) =>
          if (j : ℕ) = 0 then (2 : ℝ) else (-2 : ℝ)) = 2 * Real.sqrt 3 := by
  /- @proof-region region.target-node.session.82b71cdd2c99f913 begin -/
  classical
  have hsqR : ∀ r : ℝ, ‖r‖ ^ 2 = r ^ 2 := by
    intro r
    rw [Real.norm_eq_abs, sq_abs]
  set A : Matrix (Fin 3) (Fin 2) ℝ := fun i j =>
    if (j : ℕ) = 0 then (if (i : ℕ) = 2 then (0 : ℝ) else (1 / 2 : ℝ))
    else (if (i : ℕ) = 1 then (0 : ℝ) else (1 / 2 : ℝ)) with hAdef
  set b : Matrix (Fin 1) (Fin 3) ℝ := fun _i j =>
    if (j : ℕ) = 0 then (2 : ℝ) else (-2 : ℝ) with hbdef
  have hmvA0 : ∀ v : Fin 2 → ℝ, A.mulVec v 0 = (v 0 + v 1) / 2 := by
    intro v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hAdef]
    ring
  have hmvA1 : ∀ v : Fin 2 → ℝ, A.mulVec v 1 = v 0 / 2 := by
    intro v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hAdef]
    ring
  have hmvA2 : ∀ v : Fin 2 → ℝ, A.mulVec v 2 = v 1 / 2 := by
    intro v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hAdef]
    ring
  have hmvb0 : ∀ v : Fin 3 → ℝ, b.mulVec v 0 = 2 * v 0 - 2 * v 1 - 2 * v 2 := by
    intro v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hbdef]
    ring
  let TA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  let Tb : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) b
  have hTAapply : ∀ v : EuclideanSpace ℝ (Fin 2), (TA v).ofLp = A.mulVec v.ofLp := by
    intro v
    exact Matrix.ofLp_toEuclideanLin_apply A v
  have hTbapply : ∀ v : EuclideanSpace ℝ (Fin 3), (Tb v).ofLp = b.mulVec v.ofLp := by
    intro v
    exact Matrix.ofLp_toEuclideanLin_apply b v
  constructor
  · have hAeq : matOpNorm A = ‖TA‖ := by
      unfold matOpNorm
      rfl
    rw [hAeq]
    apply le_antisymm
    · have hM : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
      refine ContinuousLinearMap.opNorm_le_bound TA hM ?_
      intro x
      have hTx : ‖TA x‖ ^ 2 =
          ((x.ofLp 0 + x.ofLp 1) / 2) ^ 2 + (x.ofLp 0 / 2) ^ 2 + (x.ofLp 1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hTAapply x,
          hmvA0 (x.ofLp), hmvA1 (x.ofLp), hmvA2 (x.ofLp)]
        simp only [hsqR]
      have hx2 : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [hsqR]
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hbd : ‖TA x‖ ^ 2 ≤ ((Real.sqrt 3 / 2) * ‖x‖) ^ 2 := by
        rw [hTx, mul_pow, h3, hx2]
        nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1)]
      have hnn : (0 : ℝ) ≤ (Real.sqrt 3 / 2) * ‖x‖ := by positivity
      calc ‖TA x‖ = Real.sqrt (‖TA x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (((Real.sqrt 3 / 2) * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hbd
        _ = (Real.sqrt 3 / 2) * ‖x‖ := Real.sqrt_sq hnn
    · obtain ⟨z, hzof⟩ :
          ∃ z : EuclideanSpace ℝ (Fin 2),
            z.ofLp = fun _ : Fin 2 => Real.sqrt 2 / 2 :=
        ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ : Fin 2 => Real.sqrt 2 / 2),
          by simp [EuclideanSpace.equiv]⟩
      have hzc0 : z.ofLp 0 = Real.sqrt 2 / 2 := by simp [hzof]
      have hzc1 : z.ofLp 1 = Real.sqrt 2 / 2 := by simp [hzof]
      have hz2 : ‖z‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hzc0, hzc1]
        simp only [hsqR]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have hznorm : ‖z‖ = 1 := by
        calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt 1 := by rw [hz2]
          _ = 1 := Real.sqrt_one
      have hzval : ‖TA z‖ = Real.sqrt 3 / 2 := by
        have h2 : ‖TA z‖ ^ 2 = 3 / 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hTAapply z,
            hmvA0 (z.ofLp), hmvA1 (z.ofLp), hmvA2 (z.ofLp), hzc0, hzc1]
          simp only [hsqR]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        calc ‖TA z‖ = Real.sqrt (‖TA z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt ((Real.sqrt 3 / 2) ^ 2) := by rw [h2, h3]
          _ = Real.sqrt 3 / 2 := Real.sqrt_sq (show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity)
      have hop := ContinuousLinearMap.le_opNorm TA z
      rw [hzval, hznorm, mul_one] at hop
      exact hop
  · have hbeq : matOpNorm b = ‖Tb‖ := by
      unfold matOpNorm
      rfl
    rw [hbeq]
    apply le_antisymm
    · have hM : (0 : ℝ) ≤ 2 * Real.sqrt 3 := by positivity
      refine ContinuousLinearMap.opNorm_le_bound Tb hM ?_
      intro x
      have hTx : ‖Tb x‖ ^ 2 = (2 * x.ofLp 0 - 2 * x.ofLp 1 - 2 * x.ofLp 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hTbapply x, hmvb0 (x.ofLp)]
        simp only [hsqR]
      have hx2 : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [hsqR]
      have hbd : ‖Tb x‖ ^ 2 ≤ ((2 * Real.sqrt 3) * ‖x‖) ^ 2 := by
        have h12 : (2 * Real.sqrt 3) ^ 2 = 12 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        rw [hTx, mul_pow, h12, hx2]
        nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 0 + x.ofLp 2),
          sq_nonneg (x.ofLp 1 - x.ofLp 2)]
      have hnn : (0 : ℝ) ≤ (2 * Real.sqrt 3) * ‖x‖ := by positivity
      calc ‖Tb x‖ = Real.sqrt (‖Tb x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (((2 * Real.sqrt 3) * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hbd
        _ = (2 * Real.sqrt 3) * ‖x‖ := Real.sqrt_sq hnn
    · obtain ⟨w, hwof⟩ :
          ∃ w : EuclideanSpace ℝ (Fin 3),
            w.ofLp = ![-(Real.sqrt 3 / 3), Real.sqrt 3 / 3, Real.sqrt 3 / 3] :=
        ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm
            ![-(Real.sqrt 3 / 3), Real.sqrt 3 / 3, Real.sqrt 3 / 3],
          by simp [EuclideanSpace.equiv]⟩
      have hwc0 : w.ofLp 0 = -(Real.sqrt 3 / 3) := by simp [hwof]
      have hwc1 : w.ofLp 1 = Real.sqrt 3 / 3 := by simp [hwof]
      have hwc2 : w.ofLp 2 = Real.sqrt 3 / 3 := by simp [hwof]
      have hw2 : ‖w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hwc0, hwc1, hwc2]
        simp only [hsqR]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have hwnorm : ‖w‖ = 1 := by
        calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt 1 := by rw [hw2]
          _ = 1 := Real.sqrt_one
      have hwval : ‖Tb w‖ = 2 * Real.sqrt 3 := by
        have h2 : ‖Tb w‖ ^ 2 = 12 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hTbapply w, hmvb0 (w.ofLp),
            hwc0, hwc1, hwc2]
          simp only [hsqR]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
        have h3 : (2 * Real.sqrt 3) ^ 2 = 12 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        calc ‖Tb w‖ = Real.sqrt (‖Tb w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt ((2 * Real.sqrt 3) ^ 2) := by rw [h2, h3]
          _ = 2 * Real.sqrt 3 := Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Real.sqrt 3 by positivity)
      have hop := ContinuousLinearMap.le_opNorm Tb w
      rw [hwval, hwnorm, mul_one] at hop
      exact hop
  /- @proof-region region.target-node.session.82b71cdd2c99f913 end -/

end Statlib.Imported

