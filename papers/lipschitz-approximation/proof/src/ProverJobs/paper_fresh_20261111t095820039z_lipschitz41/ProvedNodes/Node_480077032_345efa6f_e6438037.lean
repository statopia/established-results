import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_a560fb48608b4fa9877f

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_480077032_345efa6f : ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ),
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ =
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.opNormSpectral A := by
  /- @proof-region region.target-node.session.97371fde871e2c2b begin -/
  intro ι κ _ _ _ A
  have hdef : PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.opNormSpectral A
      = sSup {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    unfold PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.opNormSpectral
    rfl
  set f : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap with hf
  have keynorm : ∀ x : κ → ℝ, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ κ)‖ = Real.sqrt (∑ j, x j ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have key : ∀ x : κ → ℝ, ‖f (WithLp.toLp 2 x)‖ = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq]
    simp [hf, LinearMap.coe_toContinuousLinearMap', Real.norm_eq_abs, sq_abs, Matrix.mulVec]
    rfl
  have hset : ((fun x : EuclideanSpace ℝ κ => ‖f x‖) '' Metric.sphere 0 1)
      = {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    ext c
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hv
      refine ⟨v.ofLp, ?_, ?_⟩
      · have h1 : Real.sqrt (∑ j, (v.ofLp) j ^ 2) = 1 := by
          rw [← keynorm v.ofLp]
          simpa using hv1
        have hs : 0 ≤ ∑ j, (v.ofLp) j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg ((v.ofLp) j))
        rw [← Real.sq_sqrt hs, h1]
        norm_num
      · simpa using key v.ofLp
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WithLp.toLp 2 x, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, sub_zero, keynorm x, hx]
        simp
      · exact key x
  rw [hdef, ← ContinuousLinearMap.sSup_sphere_eq_norm f, hset]
  /- @proof-region region.target-node.session.97371fde871e2c2b end -/

end Statlib.Imported

