import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.RootFromHigh.RootFromHigh
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.Main72Completed

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem paper_65d8fbb029ad4463a86415def759b52e :
    ∀ (d : ℕ), 1 ≤ d → ∀ s : ℝ, (d : ℝ) / 2 + 1 < s →
      ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧
        ∀ (J : ℕ), 1 ≤ J → ∀ f : (Fin d → ℝ) → ℝ, f ∈ HolderClass d s 1 →
          ∀ (r : ℕ), 1 ≤ r → r ≤ min d (Nat.ceil s - 1) →
            ∀ (L : ℕ), A * ((2 : ℝ) ^ J) ^ d ≤ (L : ℝ) →
              ∃ Phi : (Fin d → ℝ) → ℝ,
                Phi ∈ SSNN d (Wd d) L (Gds d s) ∧
                  sSup {t : ℝ | ∃ x ∈ unitCube d,
                      t = |Phi x - TKr r (2 ^ J) f x|} ≤
                    (2 : ℝ) ^ (3 * d + 2) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ *
                      (2 : ℝ) ^ (-(c * (L : ℝ) / (((J : ℝ) + 2) ^ (d - 1))))
 := by
  /- @proof-region region.root.b658764acb9c begin -/
  exact manual_inter_root_from_high source_original72_completed
  /- @proof-region region.root.b658764acb9c end -/
end Statlib.Imported
#print axioms Statlib.Imported.paper_65d8fbb029ad4463a86415def759b52e

