import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.WeightedMaximum
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ActualHigherFactorial
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.SourceMargin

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
theorem intermediate_source_higher_weighted_maximum_factorial : ∀ (d q p J : ℕ) (hd : 1 ≤ d) (hp : 1 ≤ p) (hqd : q ≤ d) (hqp : q+p ≤ d) (s : ℝ) (hs : (d:ℝ)/2+1<s) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (α : Fin d → ℕ) (hα : midxNorm α ≤ Nat.ceil s-1) (hr : 2 ≤ midxNorm α) (hqr : q ≤ midxNorm α) (η : Fin q → ℕ) (lam : passiveLambda (d-q) J) (E : Fin p ≃ passiveDetailSet (d-q) J lam),
    let κ := min (1/8 : ℝ) ((s-(d:ℝ)/2-1)/(4*(d:ℝ)))
    let θ := 1/2+2*κ
    ∃dstar : ℝ,0 ≤ dstar ∧ dstar ≤ (2:ℝ)^d ∧
      (∀(k : Fin q → Fin (2^J)) (b : passiveCells (d-q) J lam),
        |intermediateTensorCoefficient d q J hqd α f η lam k b| ≤ dstar) ∧
      (∃(k : Fin q → Fin (2^J)) (b : passiveCells (d-q) J lam),
        |intermediateTensorCoefficient d q J hqd α f η lam k b|=dstar) ∧
      (((2:ℝ)^J)⁻¹)^((midxNorm α:ℝ)-1-(q:ℝ)/2)*dstar ≤
        ((2:ℝ)^d/(midxFact α:ℝ))*∏i : Fin p,(Sum.elim (fun _ : Fin 2=>(1:ℝ))
          (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam (E i)))^θ := by
  /- @proof-region region.native.ActualHigherMaximumFactorial begin -/
  intro d q p J hd hp hqd hqp s hs f hf α hα hr hqr η lam E

  dsimp only
  let κ := min (1/8 : ℝ) ((s-(d:ℝ)/2-1)/(4*(d:ℝ)))
  let θ := 1/2+2*κ
  have hm := intermediate_source_theta_margin d p q hd (by omega) s hs
  change 0<κ ∧ 1/2<θ ∧ θ ≤ 3/4 ∧ (p:ℝ)*θ+(q:ℝ)/2+1<s at hm
  apply intermediate_weighted_coefficient_maximum d q J hqd s f hf α hα η lam
  intro k b
  exact intermediate_actual_tensor_higher_gain_factorial d q p J hp hqd hqp s θ
    (by
      have hdn : (0:ℝ) ≤ d := by positivity
      linarith) ⟨by linarith [hm.2.1],by linarith [hm.2.2.1]⟩
    hm.2.2.2 f hf α hα hr hqr η lam E k b
  /- @proof-region region.native.ActualHigherMaximumFactorial end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_source_higher_weighted_maximum_factorial

