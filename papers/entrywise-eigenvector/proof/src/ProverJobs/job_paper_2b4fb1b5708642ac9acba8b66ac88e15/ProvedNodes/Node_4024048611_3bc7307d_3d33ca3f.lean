import Lean
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Vocabulary
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Base
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ExternalNodes.Node_48994e7022ef4e3e8098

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
theorem ordered_eigenbasis_sorted_eigenvalues_3bc7307d : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hEig : OrderedEigenbasis A lam Q),
    ∃ hA : A.IsHermitian, ∀ i : Fin n,
      Statlib.HighDim.Vocabulary.sortedEigenvalues A hA i.rev = lam i := by
  /- @proof-region region.target-node.session.e26240e0533e8be1 begin -/
  classical
  intro n A lam Q hEig
  rcases hEig with ⟨hlam, hQ, hAeq⟩
  have hD : (Matrix.diagonal lam)ᵀ = Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.transpose_apply, hij, Ne.symm hij]
  have hA : A.IsHermitian := by
    apply Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm
    change Aᵀ = A
    rw [hAeq, Matrix.transpose_mul, Matrix.transpose_mul, hD]
    simp [mul_assoc]
  refine ⟨hA, ?_⟩
  have hchar : A.charpoly = (Matrix.diagonal lam).charpoly := by
    calc
      A.charpoly = ((Q * Matrix.diagonal lam) * Qᵀ).charpoly := congrArg Matrix.charpoly hAeq
      _ = (Qᵀ * (Q * Matrix.diagonal lam)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (Matrix.diagonal lam).charpoly := by rw [← mul_assoc, hQ, one_mul]
  let u : Multiset (Fin n) := Finset.univ.val
  have hroots : A.charpoly.roots = u.map lam := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, u]
    · rw [← Matrix.charpoly_diagonal]
      exact (Matrix.charpoly_monic _).ne_zero
  have heigen : u.map hA.eigenvalues = u.map lam := by
    rw [← hroots]
    exact (Matrix.IsHermitian.roots_charpoly_eq_eigenvalues hA).symm
  obtain ⟨σ, hσ⟩ := Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_perm A hA
  have map_perm (f : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
      u.map (f ∘ e) = u.map f := by
    rw [← Multiset.map_map]
    exact congrArg (Multiset.map f) (Multiset.map_univ_val_equiv e)
  have hsorted : u.map (Statlib.HighDim.Vocabulary.sortedEigenvalues A hA) = u.map lam := by
    rw [show Statlib.HighDim.Vocabulary.sortedEigenvalues A hA = hA.eigenvalues ∘ σ
      from funext hσ, map_perm, heigen]
  let f := Statlib.HighDim.Vocabulary.sortedEigenvalues A hA
  let g : Fin n → ℝ := lam ∘ Fin.revPerm
  have hmap (d : Fin n → ℝ) : (↑(List.ofFn d) : Multiset ℝ) = u.map d := by
    change (↑(List.ofFn d) : Multiset ℝ) = Multiset.map d (Finset.univ : Finset (Fin n)).val
    rw [Fin.univ_def n, List.ofFn_eq_map]
    exact (Multiset.map_coe d _).symm
  have hp : (List.ofFn f).Perm (List.ofFn g) := by
    apply Multiset.coe_eq_coe.mp
    rw [hmap, hmap, map_perm]
    exact hsorted
  have hf : List.Pairwise (· ≤ ·) (List.ofFn f) :=
    List.pairwise_ofFn.mpr (fun _ _ hij =>
      Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_mono A hA hij.le)
  have hg : List.Pairwise (· ≤ ·) (List.ofFn g) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hlam (Fin.rev_le_rev.mpr hij.le)
  have he : f = g := List.ofFn_injective
    (List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba) hf hg hp)
  intro i
  simpa [f, g, Function.comp_def, Fin.revPerm_apply, Fin.rev_rev] using congrFun he i.rev
  /- @proof-region region.target-node.session.e26240e0533e8be1 end -/

end Statlib.Imported

