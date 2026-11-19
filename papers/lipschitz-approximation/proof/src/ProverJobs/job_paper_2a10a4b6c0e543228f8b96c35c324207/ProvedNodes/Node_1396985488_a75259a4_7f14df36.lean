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
theorem statopia_math_node_1396985488_a75259a4 : ∀ (d D : ℕ) (N : LNN.FNNRep d D),
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ LNN.cube d, |N.toFun x| ≤ B := by
  /- @proof-region region.target-node.session.e68cea46f95ab9a2 begin -/
  intro d D N
  classical
  have haux : ∀ k, ∀ i : Fin (N.p k),
      Continuous (fun x : Fin d → ℝ => N.evalAux k (fun j => x (Fin.cast N.hp_zero j)) i) := by
    intro k
    induction k with
    | zero => intro i; exact continuous_apply _
    | succ k ih =>
      intro i
      change Continuous (fun x : Fin d → ℝ =>
        max ((∑ j : Fin (N.p k), N.W k i j*N.evalAux k (fun q=>x (Fin.cast N.hp_zero q)) j)+N.b k i) 0)
      apply Continuous.max _ continuous_const
      apply Continuous.add _ continuous_const
      exact continuous_finset_sum _ (fun j hj => continuous_const.mul (ih j))
  have hcont : Continuous N.toFun := by
    change Continuous (fun x : Fin d → ℝ =>
      (∑ j : Fin (N.p D), N.W D ⟨0,by have := N.hp_pos (D+1) le_rfl; omega⟩ j*
        N.evalAux D (fun q=>x (Fin.cast N.hp_zero q)) j)+N.b D ⟨0,by have := N.hp_pos (D+1) le_rfl; omega⟩)
    apply Continuous.add _ continuous_const
    exact continuous_finset_sum _ (fun j hj => continuous_const.mul (haux D j))
  have hcube : LNN.cube d = Set.Icc (0 : Fin d→ℝ) 1 := by
    ext x
    simp [LNN.cube,Set.mem_pi,Set.mem_Icc,Pi.le_def]
  have hc : IsCompact (LNN.cube d) := by rw [hcube]; exact isCompact_Icc
  have hne : (LNN.cube d).Nonempty := ⟨0,by simp [hcube]⟩
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hne hcont.abs.continuousOn
  exact ⟨|N.toFun x|,abs_nonneg _,fun y hy=>hmax hy⟩
  /- @proof-region region.target-node.session.e68cea46f95ab9a2 end -/

end

end Statlib.Imported

