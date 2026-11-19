import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3845821441_f1cb30a2 : ∀ {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)),
    LNN.subOpNorm W I J =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n)))‖ := by
  /- @proof-region region.target-node.session.51a8a2d4864a74d0 begin -/
  intro m n W I J
  classical
  let A := W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n)
  let F := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  let restr : (Fin n → ℝ) → EuclideanSpace ℝ ↥J := fun x => WithLp.toLp 2 (fun j => x j.1)
  have hres : ∀ x, ‖restr x‖ ^ 2 = ∑ j ∈ J, (x j) ^ 2 := by
    intro x
    simp only [EuclideanSpace.norm_sq_eq, restr, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_coe_sort J (fun j => (x j)^2)
  have heval : ∀ (x : Fin n → ℝ), (∀ j, j ∉ J → x j = 0) → ∀ i : ↥I,
      (F (restr x)).ofLp i = Matrix.mulVec W x i.1 := by
    intro x hx i
    change Matrix.mulVec A (fun j : ↥J => x j.1) i = _
    simp only [Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort J (fun j => W i.1 j * x j)]
    apply Finset.sum_subset (Finset.subset_univ J)
    intro j _ hj
    rw [hx j hj, mul_zero]
  have hnorm : ∀ x, (∀ j, j ∉ J → x j = 0) →
      ‖F (restr x)‖ = Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2) := by
    intro x hx
    rw [EuclideanSpace.norm_eq]
    simp only [heval x hx, Real.norm_eq_abs, sq_abs]
    congr 1
    exact Finset.sum_coe_sort I (fun i => (Matrix.mulVec W x i)^2)
  have hbound : ∀ x : Fin n → ℝ,
      (∑ j ∈ J, (x j) ^ 2) ≤ 1 → (∀ j, j ∉ J → x j = 0) →
      Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2) ≤ ‖F‖ := by
    intro x hx hz
    rw [← hnorm x hz]
    have hrle : ‖restr x‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      simpa only [one_pow, hres] using hx
    simpa only [mul_one] using F.le_opNorm_of_le hrle
  have hbounded : BddAbove ((fun x : Fin n → ℝ => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i)^2)) ''
      {x | (∑ j ∈ J, (x j)^2) ≤ 1 ∧ ∀j, j ∉ J → x j = 0}) := by
    refine ⟨‖F‖, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact hbound x hx.1 hx.2
  have hnonneg : 0 ≤ LNN.subOpNorm W I J := by
    apply Real.sSup_nonneg
    rintro y ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  apply le_antisymm
  · apply Real.sSup_le _ (norm_nonneg _)
    rintro y ⟨x, hx, rfl⟩
    exact hbound x hx.1 hx.2
  · change ‖F‖ ≤ LNN.subOpNorm W I J
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hnonneg
    intro v hv
    let x : Fin n → ℝ := fun j => if h : j ∈ J then v.ofLp ⟨j,h⟩ else 0
    have hzero : ∀j, j ∉ J → x j = 0 := by intro j hj; simp only [x, dif_neg hj]
    have hrx : restr x = v := by
      ext j
      simp only [restr, WithLp.ofLp_toLp, x, dif_pos j.2]
    have hx : (∑ j ∈ J, (x j)^2) ≤ 1 := by
      rw [← hres, hrx, hv]
      norm_num
    have hh : Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i)^2) ≤ LNN.subOpNorm W I J :=
      le_csSup hbounded ⟨x, ⟨hx,hzero⟩,rfl⟩
    rwa [← hnorm x hzero, hrx] at hh
  /- @proof-region region.target-node.session.51a8a2d4864a74d0 end -/

end

end Statlib.Imported

