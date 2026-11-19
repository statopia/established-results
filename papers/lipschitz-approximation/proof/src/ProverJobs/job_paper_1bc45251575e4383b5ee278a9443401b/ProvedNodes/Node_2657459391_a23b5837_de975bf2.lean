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
theorem statopia_math_node_2657459391_a23b5837 : ∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ)
    (horth : ∀ i i' : ι, i ≠ i' → ∑ j : κ, A i j * A i' j = 0)
    (hrow : ∀ i : ι, Real.sqrt (∑ j : κ, A i j ^ 2) ≤ 1),
    matOpNorm A ≤ 1 := by
  /- @proof-region region.target-node.session.b1ae973c4aeb3ca0 begin -/
  intro ι κ _ _ _ A horth hrow
  classical
  rw [matOpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => ?_)
  rw [one_mul]
  have hmv : ∀ (M : Matrix ι κ ℝ) (v : κ → ℝ) (i : ι), (M.mulVec v) i = ∑ j : κ, M i j * v j :=
    fun M v i => rfl
  have hrow' : ∀ i : ι, ∑ j : κ, A i j ^ 2 ≤ 1 := by
    intro i
    have hnn : (0:ℝ) ≤ ∑ j : κ, A i j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (A i j))
    have hs := Real.sq_sqrt hnn
    have h2 : (0:ℝ) ≤ Real.sqrt (∑ j : κ, A i j ^ 2) := Real.sqrt_nonneg _
    have h1 : Real.sqrt (∑ j : κ, A i j ^ 2) ≤ 1 := hrow i
    have h3 : Real.sqrt (∑ j : κ, A i j ^ 2) * Real.sqrt (∑ j : κ, A i j ^ 2) ≤ 1 * 1 :=
      mul_le_mul h1 h1 h2 zero_le_one
    nlinarith [hs, h3]
  have hkey : ∀ W : κ → ℝ, ∑ i : ι, (∑ j : κ, A i j * W j) ^ 2 ≤ ∑ j : κ, W j ^ 2 := by
    intro W
    let C : ι → ℝ := fun i => ∑ j : κ, A i j * W j
    let Y : κ → ℝ := fun j => ∑ i : ι, A i j * C i
    have hC' : ∀ i : ι, C i = ∑ j : κ, A i j * W j := fun i => rfl
    have hY' : ∀ j : κ, Y j = ∑ i : ι, A i j * C i := fun j => rfl
    have hS : ∑ j : κ, W j * Y j = ∑ i : ι, C i ^ 2 := by
      have step : ∀ j : κ, W j * Y j = ∑ i : ι, C i * (A i j * W j) := by
        intro j
        rw [hY' j, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      calc ∑ j : κ, W j * Y j
          = ∑ j : κ, ∑ i : ι, C i * (A i j * W j) := Finset.sum_congr rfl (fun j _ => step j)
        _ = ∑ i : ι, ∑ j : κ, C i * (A i j * W j) := Finset.sum_comm
        _ = ∑ i : ι, C i ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.mul_sum, ← hC' i, pow_two]
    have hQ : ∑ j : κ, Y j ^ 2 = ∑ i : ι, C i ^ 2 * (∑ j : κ, A i j ^ 2) := by
      have hexp : ∀ j : κ, Y j ^ 2 = ∑ i : ι, ∑ i' : ι, (A i j * C i) * (A i' j * C i') := by
        intro j
        rw [hY' j, pow_two, Finset.sum_mul_sum]
      calc ∑ j : κ, Y j ^ 2
          = ∑ j : κ, ∑ i : ι, ∑ i' : ι, (A i j * C i) * (A i' j * C i') :=
              Finset.sum_congr rfl (fun j _ => hexp j)
        _ = ∑ i : ι, ∑ j : κ, ∑ i' : ι, (A i j * C i) * (A i' j * C i') := Finset.sum_comm
        _ = ∑ i : ι, ∑ i' : ι, ∑ j : κ, (A i j * C i) * (A i' j * C i') := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              exact Finset.sum_comm
        _ = ∑ i : ι, ∑ i' : ι, (C i * C i') * (∑ j : κ, A i j * A i' j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              refine Finset.sum_congr rfl (fun i' _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ i : ι, C i ^ 2 * (∑ j : κ, A i j ^ 2) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_eq_single i]
              · simp only [pow_two]
              · intro i' _ hi'
                rw [horth i i' (Ne.symm hi'), mul_zero]
              · intro hi
                exact absurd (Finset.mem_univ i) hi
    have hb1 : ∑ j : κ, Y j ^ 2 ≤ ∑ i : ι, C i ^ 2 := by
      rw [hQ]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h1 : (0:ℝ) ≤ ∑ j : κ, A i j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (A i j))
      nlinarith [sq_nonneg (C i), hrow' i, h1]
    have hb2 : ∑ j : κ, W j * Y j ≤ (∑ j : κ, W j ^ 2 + ∑ j : κ, Y j ^ 2) / 2 := by
      have hterm : ∀ j : κ, W j * Y j ≤ (W j ^ 2 + Y j ^ 2) / 2 :=
        fun j => by nlinarith [sq_nonneg (W j - Y j)]
      calc ∑ j : κ, W j * Y j
          ≤ ∑ j : κ, (W j ^ 2 + Y j ^ 2) / 2 := Finset.sum_le_sum (fun j _ => hterm j)
        _ = (∑ j : κ, W j ^ 2 + ∑ j : κ, Y j ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hfin : ∑ i : ι, C i ^ 2 ≤ (∑ j : κ, W j ^ 2 + ∑ j : κ, Y j ^ 2) / 2 := by
      rw [← hS]
      exact hb2
    have hconv : ∑ i : ι, C i ^ 2 = ∑ i : ι, (∑ j : κ, A i j * W j) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [hC' i])
    rw [← hconv]
    linarith [hfin, hb1]
  have hnorm : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    calc ∑ i : ι, ((Matrix.toEuclideanLin (𝕜 := ℝ) A) w).ofLp i ^ 2
        = ∑ i : ι, (∑ j : κ, A i j * w.ofLp j) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [Matrix.ofLp_toEuclideanLin_apply, hmv]
      _ ≤ ∑ j : κ, w.ofLp j ^ 2 := hkey w.ofLp
  have hmain : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) w‖ ≤ ‖w‖ := by
    have h2 := Real.sqrt_le_sqrt hnorm
    have e1 : Real.sqrt (‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) w‖ ^ 2) = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) w‖ :=
      Real.sqrt_sq (norm_nonneg _)
    have e2 : Real.sqrt (‖w‖ ^ 2) = ‖w‖ := Real.sqrt_sq (norm_nonneg _)
    rwa [e1, e2] at h2
  simpa using hmain
  /- @proof-region region.target-node.session.b1ae973c4aeb3ca0 end -/

end Statlib.Imported

