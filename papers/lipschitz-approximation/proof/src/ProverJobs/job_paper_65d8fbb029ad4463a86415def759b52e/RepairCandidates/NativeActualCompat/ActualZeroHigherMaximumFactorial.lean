import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.FactoredEnvelope
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.WeightedMaximum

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
theorem intermediate_source_zero_higher_weighted_maximum_factorial : ∀ (d q J : ℕ) (hqd : q ≤ d) (s : ℝ) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (α : Fin d → ℕ) (hα : midxNorm α ≤ Nat.ceil s-1) (hr : 2 ≤ midxNorm α) (hqr : q ≤ midxNorm α) (η : Fin q → ℕ) (lam : passiveLambda (d-q) J),
    ∃dstar : ℝ,0 ≤ dstar ∧ dstar ≤ (2:ℝ)^d ∧
      (∀(k : Fin q → Fin (2^J)) (b : passiveCells (d-q) J lam),
        |intermediateTensorCoefficient d q J hqd α f η lam k b| ≤ dstar) ∧
      (∃(k : Fin q → Fin (2^J)) (b : passiveCells (d-q) J lam),
        |intermediateTensorCoefficient d q J hqd α f η lam k b|=dstar) ∧
      (((2:ℝ)^J)⁻¹)^((midxNorm α:ℝ)-1-(q:ℝ)/2)*dstar ≤ (2:ℝ)^d/(midxFact α:ℝ) := by
  /- @proof-region region.native.ActualZeroHigherMaximumFactorial begin -/
  intro d q J hqd s f hf α hα hr hqr η lam

  apply intermediate_weighted_coefficient_maximum d q J hqd s f hf α hα η lam
  intro k b
  have hbound := intermediate_tensor_envelope_factorial d q J hqd s f hf α hα η lam k b
  have ha : 0 ≤ (midxNorm α:ℝ)-1-(q:ℝ)/2 := by
    have hrR : (2:ℝ) ≤ midxNorm α := by exact_mod_cast hr
    have hqrR : (q:ℝ) ≤ midxNorm α := by exact_mod_cast hqr
    linarith
  have hh : 0 ≤ ((2:ℝ)^J)⁻¹ ∧ ((2:ℝ)^J)⁻¹ ≤ 1 :=
    ⟨by positivity,(inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hh.1 hh.2 ha)).trans hbound
  /- @proof-region region.native.ActualZeroHigherMaximumFactorial end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_source_zero_higher_weighted_maximum_factorial

