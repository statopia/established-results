import Lean
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Vocabulary
import ProverJobs.job_paper_1bc45251575e4383b5ee278a9443401b.Base

namespace PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported
open scoped Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Matrix

set_option autoImplicit false in
theorem statopia_math_node_3020702434_45eda6f6 : ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι κ ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (horth : ∀ j j' : κ, j ≠ j' → (∑ i : ι, C i j * C i j') = 0)
    (hnorm : ∀ j : κ, Real.sqrt (∑ i : ι, (C i j) ^ 2) ≤ γ),
    matOpNorm C ≤ γ := by
  /- @proof-region region.target-node.session.3700c85848f8a49c begin -/
  intro ι κ _ _ _ C γ hγ horth hnorm
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) C)) hγ ?_
  intro w
  show ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ≤ γ * ‖w‖
  let a : κ → ℝ := fun j => w.ofLp j
  have hmv : ∀ i : ι, ((Matrix.toEuclideanLin (𝕜 := ℝ) C) w).ofLp i = ∑ j : κ, C i j * a j := by
    intro i
    rw [Matrix.ofLp_toEuclideanLin_apply]
    rfl
  have hwn : ‖w‖ ^ 2 = ∑ j : κ, (a j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Real.norm_eq_abs, sq_abs]
  have key3 : (∑ i : ι, (∑ j : κ, C i j * a j) ^ 2)
      = ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) := by
    calc ∑ i : ι, (∑ j : κ, C i j * a j) ^ 2
        = ∑ i : ι, ∑ j : κ, ∑ j' : κ, (C i j * a j) * (C i j' * a j') := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ j : κ, ∑ i : ι, ∑ j' : κ, (C i j * a j) * (C i j' * a j') :=
          Finset.sum_comm
      _ = ∑ j : κ, ∑ j' : κ, ∑ i : ι, (C i j * a j) * (C i j' * a j') := by
          refine Finset.sum_congr rfl ?_
          intro j _
          exact Finset.sum_comm
      _ = ∑ j : κ, ∑ j' : κ, (a j * a j') * (∑ i : ι, C i j * C i j') := by
          refine Finset.sum_congr rfl ?_
          intro j _
          refine Finset.sum_congr rfl ?_
          intro j' _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
      _ = ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          have hsingle : (∑ j' : κ, (a j * a j') * (∑ i : ι, C i j * C i j'))
              = (a j * a j) * (∑ i : ι, C i j * C i j) := by
            apply Finset.sum_eq_single
            · intro j' _ hne
              rw [horth j j' hne.symm, mul_zero]
            · intro h
              exact absurd (Finset.mem_univ j) h
          have hsq : (∑ i : ι, C i j * C i j) = ∑ i : ι, (C i j) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [sq]
          rw [hsingle, hsq, sq]
  have hkey : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ^ 2
      = ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖((Matrix.toEuclideanLin (𝕜 := ℝ) C) w).ofLp i‖ ^ 2
        = ∑ i : ι, (∑ j : κ, C i j * a j) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Real.norm_eq_abs, sq_abs, hmv i]
      _ = ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) := key3
  have hb : ∑ j : κ, (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) ≤ γ ^ 2 * ∑ j : κ, (a j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    have hS : ∑ i : ι, (C i j) ^ 2 ≤ γ ^ 2 := by
      have hnn : 0 ≤ ∑ i : ι, (C i j) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (C i j))
      calc ∑ i : ι, (C i j) ^ 2
          = Real.sqrt (∑ i : ι, (C i j) ^ 2) * Real.sqrt (∑ i : ι, (C i j) ^ 2) := by
            rw [← sq, Real.sq_sqrt hnn]
        _ ≤ γ * γ := mul_self_le_mul_self (Real.sqrt_nonneg _) (hnorm j)
        _ = γ ^ 2 := by rw [sq]
    calc (a j) ^ 2 * (∑ i : ι, (C i j) ^ 2) ≤ (a j) ^ 2 * γ ^ 2 :=
          mul_le_mul_of_nonneg_left hS (sq_nonneg (a j))
      _ = γ ^ 2 * (a j) ^ 2 := by ring
  have hkeyle : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ^ 2 ≤ γ ^ 2 * ‖w‖ ^ 2 := by
    rw [hwn]
    exact hkey.trans_le hb
  have hsq2 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ^ 2 ≤ (γ * ‖w‖) ^ 2 := by
    rw [mul_pow]
    exact hkeyle
  calc ‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖
      = Real.sqrt (‖(Matrix.toEuclideanLin (𝕜 := ℝ) C) w‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((γ * ‖w‖) ^ 2) := Real.sqrt_le_sqrt hsq2
    _ = γ * ‖w‖ := Real.sqrt_sq (mul_nonneg hγ (norm_nonneg _))
  /- @proof-region region.target-node.session.3700c85848f8a49c end -/

end Statlib.Imported

