import Lean
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Vocabulary
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Base

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_9c516593dfc847cbafcd42148254d9e9
    (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (B : ℝ) (hB : 0 ≤ B)
    (f : (Fin d → ℝ) → ℝ) (hf : MemHolderWithin d s B f)
    (h : Fin d → ℝ) (hh : ∀ k : Fin d, 0 < h k ∧ h k ≤ 1)
    (x0 : Fin d → ℝ) (hx0 : ∀ k : Fin d, h k / 2 ≤ x0 k ∧ x0 k ≤ 1 - h k / 2)
    (β : Fin d → ℝ) (hβ : ∀ k : Fin d, 0 ≤ β k ∧ β k ≤ 2)
    (hβs : (∑ k : Fin d, β k) < s) :
    |mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (β k)
:= by
  /- @proof-region region.root.3d8bde11ffc7 begin -/
  by_cases hD : mixedCenteredDiff f h x0 = 0
  · rw [hD, abs_zero]
    have hprod : (0 : ℝ) ≤ ∏ k : Fin d, (h k) ^ (β k) :=
      Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (le_of_lt (hh k).1) (β k))
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ d := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d
    exact mul_nonneg (mul_nonneg hpow hB) hprod
  · exact statopia_math_node_2445596620_25e1bc50 d hd s hs B hB f hf h hh x0 hx0 hD β hβ hβs
  /- @proof-region region.root.3d8bde11ffc7 end -/

end Statlib.Imported

-- Paper root revision 8b28a0e8-2d28-4902-83b9-8a4ee5fd6aa6

