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
theorem statopia_math_node_3091622321_e0e86d06 : ∀ (A B S : Set ℝ)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_bdd : BddAbove A) (hB_bdd : BddAbove B)
    (hA_nn : ∀ a ∈ A, 0 ≤ a) (hB_nn : ∀ b ∈ B, 0 ≤ b)
    (hS_ne : S.Nonempty)
    (hS_le : ∀ s ∈ S, ∃ a ∈ A, ∃ b ∈ B, s ≤ a * b),
    BddAbove S ∧ sSup S ≤ sSup A * sSup B ∧
      (∀ (M : ℝ → ℝ → ℝ), (∀ a ∈ A, ∀ b ∈ B, M a b ≤ a * b) →
        sSup {v : ℝ | ∃ a ∈ A, ∃ b ∈ B, v = M a b} ≤ sSup A * sSup B) ∧
          (∀ (ι κ : Type) (a : ι → ℝ) (b : κ → ℝ) (V : ι × κ → ℝ),
            (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
            BddAbove (Set.range a) → BddAbove (Set.range b) →
            (∀ i j, V (i, j) ≤ a i * b j) →
            sSup {v : ℝ | ∃ i : ι, ∃ j : κ, v = V (i, j)} ≤
              sSup (Set.range a) * sSup (Set.range b)) := by
  /- @proof-region region.target-node.session.0f11888e87065ac2 begin -/
  intro A B S hA_ne hB_ne hA_bdd hB_bdd hA_nn hB_nn hS_ne hS_le
  have hA0 : ∃ a : ℝ, a ∈ A := hA_ne
  obtain ⟨a0, ha0⟩ := hA0
  have hB0 : ∃ b : ℝ, b ∈ B := hB_ne
  obtain ⟨b0, hb0⟩ := hB0
  have key : ∀ (A' B' S' : Set ℝ), BddAbove A' → BddAbove B' →
      (∀ a ∈ A', 0 ≤ a) → (∀ b ∈ B', 0 ≤ b) → S'.Nonempty →
      (∀ s ∈ S', ∃ a ∈ A', ∃ b ∈ B', s ≤ a * b) →
      BddAbove S' ∧ sSup S' ≤ sSup A' * sSup B' := by
    intro A' B' S' hA'bdd hB'bdd hA'nn hB'nn hS'ne hS'le
    have hA'sup : 0 ≤ sSup A' := Real.sSup_nonneg hA'nn
    have hB'sup : 0 ≤ sSup B' := Real.sSup_nonneg hB'nn
    have hbound : ∀ s ∈ S', s ≤ sSup A' * sSup B' := by
      intro s hs
      obtain ⟨a, ha, b, hb, hab⟩ := hS'le s hs
      have hale : a ≤ sSup A' := le_csSup hA'bdd ha
      have hble : b ≤ sSup B' := le_csSup hB'bdd hb
      exact le_trans hab (le_trans (mul_le_mul_of_nonneg_right hale (hB'nn b hb))
        (mul_le_mul_of_nonneg_left hble hA'sup))
    exact ⟨⟨sSup A' * sSup B', fun s hs => hbound s hs⟩,
      csSup_le hS'ne (fun s hs => hbound s hs)⟩
  have hS := key A B S hA_bdd hB_bdd hA_nn hB_nn hS_ne hS_le
  refine ⟨hS.1, hS.2, ?_, ?_⟩
  · intro M hM
    have hne : ({v : ℝ | ∃ a ∈ A, ∃ b ∈ B, v = M a b}).Nonempty :=
      ⟨M a0 b0, a0, ha0, b0, hb0, rfl⟩
    have hle : ∀ s ∈ {v : ℝ | ∃ a ∈ A, ∃ b ∈ B, v = M a b},
        ∃ a ∈ A, ∃ b ∈ B, s ≤ a * b := by
      rintro s ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, hM a ha b hb⟩
    exact (key A B {v : ℝ | ∃ a ∈ A, ∃ b ∈ B, v = M a b} hA_bdd hB_bdd
      hA_nn hB_nn hne hle).2
  · intro ι κ a b V ha hb hbda hbdb hV
    have hsupA : 0 ≤ sSup (Set.range a) := Real.sSup_nonneg (by rintro _ ⟨i, rfl⟩; exact ha i)
    have hsupB : 0 ≤ sSup (Set.range b) := Real.sSup_nonneg (by rintro _ ⟨j, rfl⟩; exact hb j)
    have hbound : ∀ v ∈ {v : ℝ | ∃ i : ι, ∃ j : κ, v = V (i, j)},
        v ≤ sSup (Set.range a) * sSup (Set.range b) := by
      rintro v ⟨i, j, rfl⟩
      have hai : a i ≤ sSup (Set.range a) := le_csSup hbda ⟨i, rfl⟩
      have hbj : b j ≤ sSup (Set.range b) := le_csSup hbdb ⟨j, rfl⟩
      exact le_trans (hV i j) (le_trans (mul_le_mul_of_nonneg_right hai (hb j))
        (mul_le_mul_of_nonneg_left hbj hsupA))
    exact Real.sSup_le (fun v hv => hbound v hv) (mul_nonneg hsupA hsupB)
  /- @proof-region region.target-node.session.0f11888e87065ac2 end -/

end Statlib.Imported

