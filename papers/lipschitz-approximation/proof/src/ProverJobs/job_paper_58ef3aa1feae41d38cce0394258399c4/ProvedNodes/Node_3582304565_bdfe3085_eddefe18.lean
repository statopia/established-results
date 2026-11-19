import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2327845208_b64b0884_840d5d62
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_631614335_88bc5c39_1b6ae7d7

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
theorem statopia_math_node_3582304565_bdfe3085 : ∀ (N d : ℕ) (Theta0 Theta : SSNN) (al mu : ℕ → ℝ)
    (hd0 : Theta0.depth = d) (hd : Theta.depth = d)
    (halpos : ∀ j : ℕ, j ≤ d → 0 < al j)
    (hmupos : ∀ j : ℕ, j ≤ d → 0 < mu j)
    (phi : ∀ j : ℕ, j ≤ d + 1 → (Fin (Theta.dim j) ≃ Fin (Theta0.dim j) ⊕ Fin N))
    (hwt : ∀ (j : ℕ) (hj : j ≤ d) (hj1 : j + 1 ≤ d + 1)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
      Theta.weight j i q =
        (match phi (j + 1) hj1 i, phi j (Nat.le_trans hj (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
          | Sum.inr b, Sum.inr g => if b = g then mu j else 0
          | _, _ => 0))
    (hbs : ∀ (j : ℕ) (hj : j ≤ d) (hj1 : j + 1 ≤ d + 1) (i : Fin (Theta.dim (j + 1))),
      Theta.bias j i =
        (match phi (j + 1) hj1 i with
          | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
          | Sum.inr _ => 0)),
    ∀ j : ℕ, j ≤ d → ssnpFactor Theta j ≤ max (al j * ssnpFactor Theta0 j) (mu j) := by
  /- @proof-region region.target-node.session.e472715034c51724 begin -/
  intro N d Theta0 Theta al mu hd0 hd halpos hmupos phi hwt hbs j hj
  have hM0 : 0 ≤ max (al j * ssnpFactor Theta0 j) (mu j) :=
    le_trans (le_of_lt (hmupos j hj)) (le_max_right _ _)
  have hmain : ∀ (I : Finset (Fin (Theta.dim (j + 1)))) (J : Finset (Fin (Theta.dim j))),
      I ∈ admSet Theta (j + 1) → J ∈ admSet Theta j →
      submatrixNorm (Theta.weight j) I J ≤ max (al j * ssnpFactor Theta0 j) (mu j) := by
    intro I J hI hJ
    have hA := statopia_math_node_631614335_88bc5c39 N d Theta0 Theta al mu hd0 hd halpos phi hwt hbs j hj
    have hIin := hA.1 I hI
    have hJin := hA.2 J hJ
    have hC := statopia_math_node_2327845208_b64b0884 N d Theta0 Theta al mu halpos hmupos phi hwt j hj I J
    have hbdd : BddAbove {c : ℝ | ∃ (I' : Finset (Fin (Theta0.dim (j + 1)))) (J' : Finset (Fin (Theta0.dim j))),
        I' ∈ admSet Theta0 (j + 1) ∧ J' ∈ admSet Theta0 j ∧ c = submatrixNorm (Theta0.weight j) I' J'} := by
      have hfin : (Set.range (fun p : Finset (Fin (Theta0.dim (j + 1))) × Finset (Fin (Theta0.dim j)) =>
          submatrixNorm (Theta0.weight j) p.1 p.2)).Finite := Set.finite_range _
      refine (hfin.subset ?_).bddAbove
      rintro c ⟨I', J', -, -, rfl⟩
      exact ⟨(I', J'), rfl⟩
    have hB : submatrixNorm (Theta0.weight j)
        (Finset.univ.filter (fun a : Fin (Theta0.dim (j + 1)) =>
          (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I))
        (Finset.univ.filter (fun c : Fin (Theta0.dim j) =>
          (phi j (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J)) ≤ ssnpFactor Theta0 j :=
      le_csSup hbdd ⟨_, _, hIin, hJin, rfl⟩
    exact le_trans hC (max_le_max (mul_le_mul_of_nonneg_left hB (le_of_lt (halpos j hj))) le_rfl)
  refine Real.sSup_le ?_ hM0
  rintro c ⟨I, J, hI, hJ, rfl⟩
  exact hmain I J hI hJ
  /- @proof-region region.target-node.session.e472715034c51724 end -/

end
end Statlib.Imported

