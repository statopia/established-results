import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1149439816_c4a81d2a_c52990e3
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1270382841_961a5620_ba3d8d81
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1710804949_c6f16f91_b4c53039

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2294048655_a752c6ce : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k, Nat.mod_lt _ (by
        show (0 : ℕ) < 2 ^ (ℓ k.1)
        exact pow_pos (by norm_num) _)⟩
    let chi : TB → (k : TI) → Fin 2 := fun ab k =>
      ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ k : TI, 0 < pre k) ∧
      (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) ∧
      Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) ∧
      (∀ i : Fin Nblk, first i ↔ ∀ j : ℕ, j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ))) ∧
      (Fintype.card {i : Fin Nblk // first i} = ∏ k : TI, min 2 (K k)) ∧
      (Fintype.card {i : Fin Nblk // ¬ first i} = Nblk - (∏ k : TI, min 2 (K k))) ∧
      Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (K k)))) := by
  /- @proof-region region.target-node.session.beb633cbf950c4d1 begin -/
  intro d hd ℓ
  let i0 : Fin d := ⟨0, by omega⟩
  let TI := {k : Fin d // k ≠ i0}
  let K : TI → ℕ := fun k => levK ℓ k.1
  let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
  let Nblk : ℕ := ∏ k : TI, K k
  let TB := (k : TI) → Fin (K k)
  let dec : ℕ → TB := fun i k =>
    ⟨(i / pre k) % K k, Nat.mod_lt _ (by
      show (0 : ℕ) < 2 ^ (ℓ k.1)
      exact pow_pos (by norm_num) _)⟩
  let chi : TB → (k : TI) → Fin 2 := fun ab k =>
    ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
  let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
  have hdecomp : ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := by
    intro i
    simpa [dec] using statopia_math_node_1149439816_c4a81d2a d hd ℓ i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    apply Finset.prod_pos
    intro k' _
    show (0:ℕ) < 2 ^ (ℓ k'.1)
    positivity
  · exact hdecomp
  · intro i i' h
    have heq : (i : ℕ) = (i' : ℕ) := by
      rw [hdecomp i, hdecomp i']
      apply Finset.sum_congr rfl
      intro k _
      change dec (i : ℕ) = dec (i' : ℕ) at h
      rw [h]
    exact Fin.ext heq
  · exact statopia_math_node_1270382841_961a5620 d hd ℓ hdecomp
  · exact (statopia_math_node_1710804949_c6f16f91 d hd ℓ hdecomp).1
  · exact (statopia_math_node_1710804949_c6f16f91 d hd ℓ hdecomp).2.1
  · exact (statopia_math_node_1710804949_c6f16f91 d hd ℓ hdecomp).2.2
  /- @proof-region region.target-node.session.beb633cbf950c4d1 end -/

end
end Statlib.Imported

