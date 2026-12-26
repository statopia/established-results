import Lean
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Vocabulary
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Base
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ProvedNodes.Node_3638125650_f4e6caa8_e9f04711

namespace PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15

open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma3 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma3))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3
open EigenvectorLemma3

open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma3 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma3))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3

set_option autoImplicit false in
theorem ordered_eigenbasis_sorted_eigenvalues_rev_02618ae6 : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (lam : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis M lam Q),
    ∀ i : Fin n, Statlib.HighDim.Vocabulary.sortedEigenvalues M hM i.rev = lam i := by
  /- @proof-region region.target-node.session.f27da4aee760f4ee begin -/
  classical
  intro n M hM lam Q hEig i
  obtain ⟨hlam, hQ, hdiag⟩ := hEig
  let mu : Fin n → ℝ := fun j => Statlib.HighDim.Vocabulary.sortedEigenvalues M hM j.rev
  obtain ⟨σ, hσ⟩ := Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_perm M hM
  have hpLam : M.charpoly = ∏ j, (Polynomial.X - Polynomial.C (lam j)) := by
    calc
      M.charpoly = (Q * Matrix.diagonal lam * Qᵀ).charpoly := by rw [hdiag]
      _ = (Qᵀ * (Q * Matrix.diagonal lam)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (Matrix.diagonal lam).charpoly := by rw [← mul_assoc, hQ, one_mul]
      _ = _ := Matrix.charpoly_diagonal _
  have hpMu : M.charpoly = ∏ j, (Polynomial.X - Polynomial.C (mu j)) := by
    calc
      M.charpoly = ∏ j, (Polynomial.X - Polynomial.C (hM.eigenvalues j)) := by
        simpa using hM.charpoly_eq
      _ = ∏ j, (Polynomial.X - Polynomial.C (hM.eigenvalues (σ (Fin.revPerm j)))) :=
        ((Fin.revPerm.trans σ).prod_comp
          (fun j => Polynomial.X - Polynomial.C (hM.eigenvalues j))).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        change Polynomial.X - Polynomial.C (hM.eigenvalues (σ j.rev)) =
          Polynomial.X - Polynomial.C (Statlib.HighDim.Vocabulary.sortedEigenvalues M hM j.rev)
        rw [hσ]
  have roots_of_list (f : Fin n → ℝ) :
      (∏ j, (Polynomial.X - Polynomial.C (f j))).roots =
        (↑(List.ofFn f) : Multiset ℝ) := by
    simpa only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
      Function.comp_apply] using
      Polynomial.roots_multiset_prod_X_sub_C (↑(List.ofFn f) : Multiset ℝ)
  have hmulti : (↑(List.ofFn lam) : Multiset ℝ) = ↑(List.ofFn mu) := by
    rw [← roots_of_list lam, ← roots_of_list mu, ← hpLam, ← hpMu]
  have hmu : Antitone mu := by
    intro a b hab
    exact Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_mono M hM
      (Fin.rev_le_rev.mpr hab)
  have hsorted (f : Fin n → ℝ) (hf : Antitone f) :
      (List.ofFn f).Pairwise (fun a b => b ≤ a) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hf (show (⟨a, _⟩ : Fin n) ≤ ⟨b, _⟩ from Nat.le_of_lt hab)
  have heq : List.ofFn lam = List.ofFn mu := by
    have hp : (List.ofFn lam).Perm (List.ofFn mu) := Multiset.coe_eq_coe.mp hmulti
    exact hp.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hba hab)
      (hsorted lam hlam) (hsorted mu hmu)
  exact congrFun (List.ofFn_inj.mp heq).symm i
  /- @proof-region region.target-node.session.f27da4aee760f4ee end -/

end Statlib.Imported

