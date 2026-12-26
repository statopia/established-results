import Statlib.HighDim.SpectralPerturbation.Weyl
import Lean
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Vocabulary
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Base

namespace PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab

open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma2))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.EigenvectorLemma2
open EigenvectorLemma2

open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma2))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.EigenvectorLemma2

set_option autoImplicit false in
theorem ordered_basis_weyl_144abbf6 : ∀ (n : ℕ)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ)
    (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar),
    ∀ i : Fin n, |lam i - lamStar i| ≤ ‖A - Astar‖ := by
  /- @proof-region region.target-node.session.171f5eabbfa34db7 begin -/
  intro n A Astar lam lamStar Q Qstar hEig hEigStar i
  classical
  have hdata (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
      (S : Matrix (Fin n) (Fin n) ℝ) (h : OrderedEigenbasis M q S) :
      M.IsHermitian ∧ M.charpoly = (Matrix.diagonal q).charpoly := by
    rcases h with ⟨_, horth, hdiag⟩
    constructor
    · change M.conjTranspose = M
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hdiag]
      simp [mul_assoc]
    · rw [hdiag, Matrix.charpoly_mul_comm, ← mul_assoc, horth, one_mul]
  obtain ⟨hA, hcA⟩ := hdata A lam Q hEig
  obtain ⟨hAstar, hcAstar⟩ := hdata Astar lamStar Qstar hEigStar
  have hroots (q : Fin n → ℝ) :
      (∏ j, (Polynomial.X - Polynomial.C (q j))).roots = (List.ofFn q : Multiset ℝ) := by
    rw [Finset.prod_eq_multiset_prod]
    rw [← Function.comp_def (fun a : ℝ => Polynomial.X - Polynomial.C a) q,
      ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C, Fin.univ_val_map]
  have hsort (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
      (q : Fin n → ℝ) (hq : Antitone q)
      (hc : M.charpoly = (Matrix.diagonal q).charpoly) (k : Fin n) :
      Statlib.HighDim.Vocabulary.sortedEigenvalues M hM k = q k.rev := by
    let s := Statlib.HighDim.Vocabulary.sortedEigenvalues M hM
    let r : Fin n → ℝ := fun j => q j.rev
    obtain ⟨σ, hσ⟩ := Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_perm M hM
    have hs : (∏ j, (Polynomial.X - Polynomial.C (s j))) = M.charpoly := by
      rw [hM.charpoly_eq]
      apply Fintype.prod_equiv σ
      intro j
      change Polynomial.X - Polynomial.C (s j) =
        Polynomial.X - Polynomial.C (RCLike.ofReal (hM.eigenvalues (σ j)) : ℝ)
      rw [RCLike.ofReal_real_eq_id]
      exact congrArg (fun x => Polynomial.X - Polynomial.C x) (hσ j)
    have hr : (∏ j, (Polynomial.X - Polynomial.C (r j))) = M.charpoly := by
      rw [hc, Matrix.charpoly_diagonal]
      exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
    have hp : (List.ofFn s).Perm (List.ofFn r) := by
      apply Multiset.coe_eq_coe.mp
      rw [← hroots s, ← hroots r, hs, hr]
    have hl : List.ofFn s = List.ofFn r := by
      apply List.Perm.eq_of_sortedLE _ _ hp
      · apply List.sortedLE_iff_pairwise.mpr
        apply List.pairwise_ofFn.mpr
        intro a b hab
        exact Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_mono M hM (le_of_lt hab)
      · apply List.sortedLE_iff_pairwise.mpr
        apply List.pairwise_ofFn.mpr
        intro a b hab
        exact hq (Fin.rev_le_rev.mpr (le_of_lt hab))
    exact congrFun (List.ofFn_injective hl) k
  have hw (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
      (E : Matrix (Fin n) (Fin n) ℝ) (he : Astar + E = B) :
      |Statlib.HighDim.Vocabulary.sortedEigenvalues B hB i.rev -
        Statlib.HighDim.Vocabulary.sortedEigenvalues Astar hAstar i.rev| ≤ ‖E‖ := by
    subst B
    exact Statlib.HighDim.SpectralPerturbation.weyl_sorted Astar E hAstar hB i.rev
  have h := hw A hA (A - Astar) (by abel)
  rw [hsort A hA lam hEig.1 hcA, hsort Astar hAstar lamStar hEigStar.1 hcAstar,
    Fin.rev_rev] at h
  exact h
  /- @proof-region region.target-node.session.171f5eabbfa34db7 end -/

end Statlib.Imported

