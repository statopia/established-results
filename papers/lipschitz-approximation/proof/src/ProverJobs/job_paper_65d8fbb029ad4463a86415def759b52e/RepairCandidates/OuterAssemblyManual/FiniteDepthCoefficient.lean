import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem source_finite_depth_coefficient (d : ℕ) (b c : ℕ→ℕ) :
    ∃A : ℕ,1 ≤ A ∧ ∀k ≤ 2*d,∀T : ℕ,b k*(T+c k) ≤ A*(T+1) := by
  classical
  let A := 1+(Finset.range (2*d+1)).sup (fun k=>b k*(c k+1))
  refine ⟨A,by omega,?_⟩
  intro k hk T
  have hb : b k*(c k+1) ≤ A := by
    have hh := Finset.le_sup (f:=fun k=>b k*(c k+1)) (Finset.mem_range.mpr (show k<2*d+1 by omega))
    dsimp only at hh
    dsimp [A]
    omega
  have hb' : b k ≤ A := (show b k ≤ b k*(c k+1) by nlinarith).trans hb
  have hbc : b k*c k ≤ A := (show b k*c k ≤ b k*(c k+1) by nlinarith).trans hb
  have hT := Nat.mul_le_mul_right T hb'
  nlinarith
#print axioms source_finite_depth_coefficient
end
end Statlib.Imported

