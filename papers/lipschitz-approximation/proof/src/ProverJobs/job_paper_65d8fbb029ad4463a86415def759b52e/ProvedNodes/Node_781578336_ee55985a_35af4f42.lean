import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1356365209_f592b216_7d1fb175

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_781578336_ee55985a : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (B : ℝ) (hB : 0 ≤ B) (f : (Fin d → ℝ) → ℝ) (hf : Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f) (h : Fin d → ℝ) (hh : ∀ k : Fin d, 0 < h k ∧ h k ≤ 1) (x0 : Fin d → ℝ) (hx0 : ∀ k : Fin d, h k / 2 ≤ x0 k ∧ x0 k ≤ 1 - h k / 2) (β : Fin d → ℝ) (hβ : ∀ k : Fin d, 0 ≤ β k ∧ β k ≤ 2) (hβs : (∑ k : Fin d, β k) < s),
    |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (β k) := by
  /- @proof-region region.target-node.session.13844807b64376d6 begin -/
  intro d hd s hs B hB f hf h hh x0 hx0 β hβ hβs
  by_cases hD : Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0 = 0
  · rw [hD, abs_zero]
    have hprod : (0 : ℝ) ≤ ∏ k : Fin d, (h k) ^ (β k) :=
      Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (le_of_lt (hh k).1) (β k))
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ d := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d
    exact mul_nonneg (mul_nonneg hpow hB) hprod
  · exact statopia_math_node_1356365209_f592b216 d hd s hs B hB f hf h hh x0 hx0 hD β hβ hβs
  /- @proof-region region.target-node.session.13844807b64376d6 end -/

end Statlib.Imported
end

