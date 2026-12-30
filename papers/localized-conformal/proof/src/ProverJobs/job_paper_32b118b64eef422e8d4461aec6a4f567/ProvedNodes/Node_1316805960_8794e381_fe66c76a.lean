import Lean
import ProverJobs.job_paper_32b118b64eef422e8d4461aec6a4f567.Vocabulary
import ProverJobs.job_paper_32b118b64eef422e8d4461aec6a4f567.Base

namespace PaperProofTasks.job_paper_32b118b64eef422e8d4461aec6a4f567

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b118b64eef422e8d4461aec6a4f567.Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem empirical_lower_ray_mass_8794e381 : ∀ {n : ℕ}
    (w : Fin (n + 1) → ℝ) (a : Fin (n + 1) → EReal)
    (hNonneg : ∀ j : Fin (n + 1), 0 ≤ w j),
    ∀ t : EReal, (lcpA1EmpiricalLaw w a).real (Set.Iic t) =
      ∑ j : Fin (n + 1), (if a j ≤ t then w j else 0) := by
  /- @proof-region region.target-node.session.07be4656996c4ac2 begin -/
  classical
  intro n w a hNonneg t
  let b : Fin (n + 1) → ℝ := fun j => if a j ≤ t then w j else 0
  have hb (j : Fin (n + 1)) : 0 ≤ b j := by
    by_cases hj : a j ≤ t
    · simpa [b, hj] using hNonneg j
    · simp [b, hj]
  have hmass : lcpA1EmpiricalLaw w a (Set.Iic t) =
      ∑ j : Fin (n + 1), ENNReal.ofReal (b j) := by
    rw [lcpA1EmpiricalLaw, Measure.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.smul_apply, Measure.dirac_apply' (a j) measurableSet_Iic]
    by_cases hj : a j ≤ t <;> simp [b, Set.indicator, Set.mem_Iic, hj]
  change (lcpA1EmpiricalLaw w a (Set.Iic t)).toReal = ∑ j, b j
  rw [hmass, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hb j)]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ => hb j))
  /- @proof-region region.target-node.session.07be4656996c4ac2 end -/

end Statlib.Imported

