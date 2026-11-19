import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000

theorem source_binary_restrict_sum (q : ℕ) (E : Finset (Fin q→ℕ))
    (hE : ∀eta∈E,∀i,eta i ≤ 1) (F : (Fin q→ℕ)→ℝ) :
    (∑b:Fin q→Fin 2,if (fun i=>(b i:ℕ))∈E then F (fun i=>(b i:ℕ)) else 0)=∑eta∈E,F eta := by
  classical
  let P : (Fin q→Fin 2)→Prop := fun b=>(fun i=>(b i:ℕ))∈E
  let e : ↥E ≃ {b:Fin q→Fin 2 // P b} := {
    toFun:=fun eta=>⟨(fun i=>⟨eta.val i,by have := hE eta.val eta.property i;omega⟩),eta.property⟩
    invFun:=fun b=>⟨(fun i=>(b.val i:ℕ)),b.property⟩
    left_inv:=by intro eta;rfl
    right_inv:=by intro b;apply Subtype.ext;funext i;apply Fin.ext;rfl }
  calc
    _ = ∑b:{b:Fin q→Fin 2 // P b},F (fun i=>(b.val i:ℕ)) := by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (by intro b;simp [P]) _
    _ = ∑eta:↥E,F eta.val := by
      exact (e.sum_comp (fun b:{b:Fin q→Fin 2 // P b}=>F (fun i=>(b.val i:ℕ)))).symm
    _ = _ := Finset.sum_coe_sort E F
#print axioms source_binary_restrict_sum
end
end Statlib.Imported

