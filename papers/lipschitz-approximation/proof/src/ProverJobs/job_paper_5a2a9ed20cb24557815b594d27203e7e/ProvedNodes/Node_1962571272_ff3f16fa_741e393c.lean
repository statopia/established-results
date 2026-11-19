import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_2982512821_a5a355ea_89063ed7

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_1962571272_ff3f16fa : ∀ (D : ℕ) (hD : 1 ≤ D),
    supNorm (fun x => dyadicInterp D x - x ^ 2) = (2 : ℝ) ^ (-(2 * (D + 1) : ℤ)) := by
  /- @proof-region region.target-node.session.7872e7fb2abf51c7 begin -/
  intro D hD
  set M : ℝ := (2 : ℝ) ^ (-(2 * (D + 1) : ℤ)) with hM
  have hMnonneg : 0 ≤ M := by
    rw [hM]
    exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hkey := statopia_math_node_2982512821_a5a355ea D
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |dyadicInterp D x - x ^ 2| ≤ M := by
    intro x hx
    have hnonneg : 0 ≤ dyadicInterp D x - x ^ 2 := (hkey x hx).2.1
    have hle : dyadicInterp D x - x ^ 2 ≤ M := (hkey x hx).2.2.1
    rw [abs_of_nonneg hnonneg]
    exact hle
  have hupper : supNorm (fun x => dyadicInterp D x - x ^ 2) ≤ M := by
    unfold supNorm
    refine Real.sSup_le ?_ hMnonneg
    rintro _ ⟨x, hx, rfl⟩
    exact hbound x hx
  have hx0 : (2 : ℝ) ^ (-((D : ℤ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    · rw [zpow_neg,
        show ((D : ℤ) + 1) = ((D + 1 : ℕ) : ℤ) by rw [Nat.cast_add, Nat.cast_one],
        zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := D + 1))
  have hval : dyadicInterp D ((2 : ℝ) ^ (-((D : ℤ) + 1))) -
      ((2 : ℝ) ^ (-((D : ℤ) + 1))) ^ 2 = M := by
    rw [hM]
    exact (hkey _ hx0).2.2.2.2.2
  have hbdd : BddAbove ((fun x => |dyadicInterp D x - x ^ 2|) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hbound x hx
  have hlower : M ≤ supNorm (fun x => dyadicInterp D x - x ^ 2) := by
    unfold supNorm
    have hmem : |dyadicInterp D ((2 : ℝ) ^ (-((D : ℤ) + 1))) -
        ((2 : ℝ) ^ (-((D : ℤ) + 1))) ^ 2| ∈
        (fun x => |dyadicInterp D x - x ^ 2|) '' Set.Icc (0 : ℝ) 1 :=
      ⟨_, hx0, rfl⟩
    have h1 := le_csSup hbdd hmem
    rw [hval, abs_of_nonneg hMnonneg] at h1
    exact h1
  exact le_antisymm hupper hlower
  /- @proof-region region.target-node.session.7872e7fb2abf51c7 end -/

end Statlib.Imported
end

