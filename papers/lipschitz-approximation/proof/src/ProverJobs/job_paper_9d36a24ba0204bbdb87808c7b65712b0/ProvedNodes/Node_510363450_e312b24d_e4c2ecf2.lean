import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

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
theorem statopia_math_node_510363450_e312b24d : ∀ (nrows ncols : ℕ)
    (W : Matrix (Fin nrows) (Fin ncols) ℝ)
    (b : Fin nrows → ℝ)
    (c : ℝ) (hc : 0 < c),
    admissibleIdx (Matrix.of (fun r s => c * W r s)) (fun r => c * b r) =
      admissibleIdx W b := by
  /- @proof-region region.target-node.session.4894cb854e6ed238 begin -/
  intro nrows ncols W b c hc
  classical
  have hcne : c ≠ 0 := ne_of_gt hc
  have hiff : ∀ x y : ℝ, c * x = -(c * y) ↔ x = -y := by
    intro x y
    have hneg : -(c * y) = c * -y := (mul_neg c y).symm
    rw [hneg]
    exact ⟨fun h => mul_left_cancel₀ hcne h, fun h => by rw [h]⟩
  have hmain : ∀ i j : Fin nrows,
      ((Matrix.of fun r s => c * W r s) i, (fun r => c * b r) i)
        = -((Matrix.of fun r s => c * W r s) j, (fun r => c * b r) j)
      ↔ (W i, b i) = -(W j, b j) := by
    intro i j
    constructor
    · intro h
      have h1 : (Matrix.of fun r s => c * W r s) i
          = -((Matrix.of fun r s => c * W r s) j) := by
        simpa using congrArg Prod.fst h
      have h2 : (fun r => c * b r) i = -((fun r => c * b r) j) := by
        simpa using congrArg Prod.snd h
      refine Prod.ext ?_ ?_
      · funext s
        exact (hiff _ _).1 (congrFun h1 s)
      · exact (hiff _ _).1 h2
    · intro h
      have h1 : W i = -W j := by simpa using congrArg Prod.fst h
      have h2 : b i = -b j := by simpa using congrArg Prod.snd h
      refine Prod.ext ?_ ?_
      · funext s
        exact (hiff _ _).2 (congrFun h1 s)
      · exact (hiff _ _).2 h2
  ext I
  simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and]
  constructor
  · intro h i hi j hj hij hne
    exact h i hi j hj hij ((hmain i j).2 hne)
  · intro h i hi j hj hij hne
    exact h i hi j hj hij ((hmain i j).1 hne)
  /- @proof-region region.target-node.session.4894cb854e6ed238 end -/

end Statlib.Imported

