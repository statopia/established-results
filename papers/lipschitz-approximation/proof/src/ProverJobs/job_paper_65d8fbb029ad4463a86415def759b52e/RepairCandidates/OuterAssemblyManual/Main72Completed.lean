import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.FinalSourceAdapter
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ActualSortedLambdaComponent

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
set_option autoImplicit false in
theorem source_original72_completed : ∀ (d : ℕ), 2 ≤ d →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (s : ℝ), (d : ℝ) / 2 + 1 < s →
          ∀ (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s 1 →
            ∀ (J : ℕ), 1 ≤ J →
              ∀ (r : ℕ), 1 ≤ r → r ≤ min d (Nat.ceil s - 1) →
                ∀ (M : ℕ), 1 ≤ M →
                  ∃ (W D : ℕ) (N : ReLUNet W D),
                    1 ≤ D ∧
                      W ≤ Wd d ∧
                        (D : ℝ) ≤ B * ((2 : ℝ) ^ J) ^ d +
                            B * (((J : ℝ) + 2) ^ (d - 1)) * ((M : ℝ) + 1) ∧
                          ReLUNet.rho d N ≤ Gds d s ∧
                            ∀ x ∈ unitCube d,
                              |netFun N x - TKr r (2 ^ J) f x| ≤
                                (2 : ℝ) ^ (3 * d) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ *
                                  (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
  exact source_original72_from_member LipschitzIntermediateRepair.source_sorted_lambda_component
#print axioms source_original72_completed
end
end Statlib.Imported

