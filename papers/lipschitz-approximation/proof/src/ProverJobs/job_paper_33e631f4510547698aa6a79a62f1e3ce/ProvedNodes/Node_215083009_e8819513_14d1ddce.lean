import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_215083009_e8819513 : ∀ (S : Set ℝ) (hS : BddAbove S)
    (c : ℝ) (hc : 0 < c),
    sSup {y : ℝ | ∃ x ∈ S, y = c * x} = c * sSup S := by
  /- @proof-region region.target-node.session.411e5c021abb5246 begin -/
  intro S hS c hc
  by_cases hne : S.Nonempty
  · set T : Set ℝ := {y : ℝ | ∃ x ∈ S, y = c * x} with hT
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨c * x, by rw [hT]; exact ⟨x, hx, rfl⟩⟩
    have hbdd : BddAbove T := by
      refine ⟨c * sSup S, ?_⟩
      rintro y hy
      rw [hT] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact mul_le_mul_of_nonneg_left (le_csSup hS hx) hc.le
    have hupper : sSup T ≤ c * sSup S := by
      apply csSup_le hTne
      rintro y hy
      rw [hT] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact mul_le_mul_of_nonneg_left (le_csSup hS hx) hc.le
    have hlower : c * sSup S ≤ sSup T := by
      have h1 : sSup S ≤ c⁻¹ * sSup T := by
        apply csSup_le hne
        intro x hx
        have hxT : c * x ∈ T := by
          rw [hT]
          exact ⟨x, hx, rfl⟩
        have h2 : c * x ≤ sSup T := le_csSup hbdd hxT
        calc x = c⁻¹ * (c * x) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul]
          _ ≤ c⁻¹ * sSup T := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hc).le
      calc c * sSup S ≤ c * (c⁻¹ * sSup T) := mul_le_mul_of_nonneg_left h1 hc.le
        _ = sSup T := by
              rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
    exact le_antisymm hupper hlower
  · have hSe : S = ∅ := by
      ext x
      exact ⟨fun hx => absurd ⟨x, hx⟩ hne, fun hx => absurd hx (by simp)⟩
    rw [hSe]
    simp
  /- @proof-region region.target-node.session.411e5c021abb5246 end -/

end Statlib.Imported

