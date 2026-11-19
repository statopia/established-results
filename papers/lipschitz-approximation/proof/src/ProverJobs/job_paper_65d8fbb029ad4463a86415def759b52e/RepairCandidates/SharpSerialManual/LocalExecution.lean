import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000

theorem local_hidden_execution (W D : ℕ) (N : ReLUNet W D) (y : Fin W→ℝ) :
    runLayers y N.layers = affineMap (N.weight (Fin.last D)) (N.bias (Fin.last D))
      ((List.ofFn (fun j : Fin D=>(N.weight j.castSucc,N.bias j.castSucc))).foldl
        (fun v p=>reluVec (affineMap p.1 p.2 v)) y) := by
  let runHidden (y : Fin W→ℝ) (L : List (Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))) :=
    L.foldl (fun v p=>reluVec (affineMap p.1 p.2 v)) y
  have hlast (L : List (Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ)))
      (last : Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ)) (y : Fin W→ℝ) :
      runLayers y (L++[last])=affineMap last.1 last.2 (runHidden y L) := by
    induction L generalizing y with
    | nil=>rfl
    | cons p L ih=>
      cases L with
      | nil=>rfl
      | cons q rest=>exact ih (reluVec (affineMap p.1 p.2 y))
  change runLayers y (List.ofFn (fun j : Fin (D+1)=>(N.weight j,N.bias j)))=_
  rw [List.ofFn_succ',List.concat_eq_append,hlast]

#print axioms local_hidden_execution
end
end Statlib.Imported.SharpSerialManual

