import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.WeightedMaximum
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ActualZeroFirstSharp

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.LipschitzIntermediateRepair
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem intermediate_source_zero_first_weighted_maximum_sharp : ∀ (d J : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 3/2<s) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (lam : passiveLambda (d-1) J) (hS : passiveDetailSet (d-1) J lam=∅),
    let α : Fin d → ℕ := fun i=>([⟨0,by omega⟩] : List (Fin d)).count i
    ∃dstar : ℝ,0 ≤ dstar ∧ dstar ≤ (2:ℝ)^d ∧
      (∀(k : Fin 1 → Fin (2^J)) (b : passiveCells (d-1) J lam),
        |intermediateTensorCoefficient d 1 J hd α f (fun _=>1) lam k b| ≤ dstar) ∧
      (∃(k : Fin 1 → Fin (2^J)) (b : passiveCells (d-1) J lam),
        |intermediateTensorCoefficient d 1 J hd α f (fun _=>1) lam k b|=dstar) ∧
      (((2:ℝ)^J)⁻¹)^(-(1/2:ℝ))*dstar ≤ 1 := by
  /- @proof-region region.native.ActualZeroFirstMaximumSharp begin -/
  intro d J hd s hs f hf lam hS

  dsimp only
  let α : Fin d → ℕ := fun i=>([⟨0,by omega⟩] : List (Fin d)).count i
  have hα : midxNorm α=1 := by dsimp [α];simp [midxNorm,List.count_cons]
  have hceil : 1<Nat.ceil s := by exact_mod_cast (show (1:ℝ)<Nat.ceil s from lt_of_lt_of_le (by linarith) (Nat.le_ceil s))
  apply intermediate_weighted_coefficient_maximum d 1 J hd s f hf α (by omega) (fun _=>1) lam
  intro k b
  exact intermediate_actual_zero_first_gain_sharp d J hd s hs f hf lam hS k b
  /- @proof-region region.native.ActualZeroFirstMaximumSharp end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_source_zero_first_weighted_maximum_sharp

