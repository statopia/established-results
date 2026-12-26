import Lean
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Vocabulary
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Base
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.ProvedNodes.Node_3638125650_f4e6caa8_e9f04711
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
theorem sample_projector_residual_6ffd23ca : ∀ (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n) (m : Fin n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar lamWithout : Fin n → ℝ)
    (Q Qstar QWithout : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
    (hEigWithout : OrderedEigenbasis (zeroRowCol A m) lamWithout QWithout)
    (gamma : ℝ) (hGamma : 0 ≤ gamma) (hGammaUpper : gamma ≤ (1 : ℝ) / 32),
    let gap : ℝ := eigenGap hr hs lamStar
    let D : Matrix (Fin n) (Fin n) ℝ := A - zeroRowCol A m
    ∀ (hGap : 0 < gap) (hSpectral : ‖A - Astar‖ ≤ gamma * gap)
      (hDeletion : ‖D‖ ≤ 4 * gamma * gap),
      let U : Matrix (Fin n) (Fin r) ℝ := fun i j => Q i (blockIndex hs j)
      let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
      let UWithout : Matrix (Fin n) (Fin r) ℝ := fun i j => QWithout i (blockIndex hs j)
      let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Ustar
      ‖U * Uᵀ - UWithout * UWithoutᵀ‖ ≤ ((23 : ℝ) / 10) * ‖D * (U * H)‖ / gap := by
  /- @proof-region region.target-node.session.3ef5d9327e81801e begin -/
  classical
  intro n r s hr hs m A Astar lam lamStar lamWithout Q Qstar QWithout
    hEig hEigStar hEigWithout gamma hGamma hGammaUpper gap D hGap hSpectral hDeletion
    U Ustar UWithout H
  have hHerm (X : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ) (he : OrderedEigenbasis X l V) : X.IsHermitian := by
    rw [he.2.2, ← Matrix.conjTranspose_eq_transpose_of_trivial V]
    exact Matrix.isHermitian_mul_mul_conjTranspose V
      (Matrix.isHermitian_diagonal_of_self_adjoint l (by unfold IsSelfAdjoint; ext i; simp))
  have hChar (X : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ) (he : OrderedEigenbasis X l V) :
      X.charpoly = (Matrix.diagonal l).charpoly := by
    rw [he.2.2, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, he.2.1, Matrix.one_mul]
  have hMatch (X : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ) (he : OrderedEigenbasis X l V) (i : Fin n) :
      Statlib.HighDim.Vocabulary.sortedEigenvalues X (hHerm X l V he) i.rev = l i := by
    have hprod : (Matrix.diagonal l).charpoly =
        (Multiset.map (fun a : ℝ => Polynomial.X - Polynomial.C a)
          (↑(List.ofFn l) : Multiset ℝ)).prod := by
      rw [Matrix.charpoly_diagonal]
      change (∏ j : Fin n, (Polynomial.X - Polynomial.C (l j))) =
        (List.map (fun a : ℝ => Polynomial.X - Polynomial.C a) (List.ofFn l)).prod
      rw [List.map_ofFn, List.prod_ofFn]
      rfl
    have hroots : X.charpoly.roots = (↑(List.ofFn l) : Multiset ℝ) := by
      rw [hChar X l V he, hprod, Polynomial.roots_multiset_prod_X_sub_C]
    let f := (hHerm X l V he).eigenvalues
    let e : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort f)
    let g : Fin n → ℝ := f ∘ e
    have hf : X.charpoly.roots = Multiset.map f Finset.univ.val := by
      rw [(hHerm X l V he).roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id]
      rfl
    have hemap : Multiset.map (e : Fin n → Fin n) Finset.univ.val = Finset.univ.val := by
      change Multiset.map (e.toEmbedding : Fin n → Fin n) Finset.univ.val = Finset.univ.val
      rw [← Finset.map_val e.toEmbedding, Finset.map_univ_equiv]
    have hg : X.charpoly.roots = (↑(List.ofFn g) : Multiset ℝ) := by
      rw [← Fin.univ_val_map, ← Multiset.map_map, hemap, ← hf]
    have hanti : Antitone g := by
      intro a b hab
      exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hab)
    have hperm : (List.ofFn g).Perm (List.ofFn l) := Multiset.coe_eq_coe.mp (hg.symm.trans hroots)
    have hlist := hperm.eq_of_pairwise (le := fun a b : ℝ => b ≤ a)
      (fun a b _ _ hab hba => le_antisymm hba hab)
      (List.pairwise_ofFn.mpr (by intro a b hab; exact hanti hab.le))
      (List.pairwise_ofFn.mpr (by intro a b hab; exact he.1 hab.le))
    exact congrFun (List.ofFn_injective hlist) i
  have hWeyl (i : Fin n) : |lam i - lamStar i| ≤ gamma * gap := by
    have hw := statopia_math_node_3638125650_f4e6caa8 n (by omega) A Astar
      (hHerm A lam Q hEig) (hHerm Astar lamStar Qstar hEigStar) i
    rw [hMatch A lam Q hEig i, hMatch Astar lamStar Qstar hEigStar i] at hw
    exact hw.trans hSpectral
  have hshift (i : Fin n) : -(gamma * gap) ≤ lam i - lamStar i ∧
      lam i - lamStar i ≤ gamma * gap := abs_le.mp (hWeyl i)
  have hgapA : (15 / 16 : ℝ) * gap ≤ eigenGap hr hs lam := by
    have he := mul_le_mul_of_nonneg_right hGammaUpper hGap.le
    have hminStar : gap ≤ Finset.univ.inf'
        (⟨⟨0, hr⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty)
        (fun j => |lamStar (blockIndex hs j)|) := by
      unfold gap eigenGap
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hminA : (15 / 16 : ℝ) * gap ≤ Finset.univ.inf'
        (⟨⟨0, hr⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty)
        (fun j => |lam (blockIndex hs j)|) := by
      apply Finset.le_inf'
      intro j hj
      have hjStar : gap ≤ |lamStar (blockIndex hs j)| :=
        hminStar.trans (Finset.inf'_le _ hj)
      have habs := abs_sub_abs_le_abs_sub (lamStar (blockIndex hs j)) (lam (blockIndex hs j))
      rw [abs_sub_comm] at habs
      have hw := (habs.trans (hWeyl (blockIndex hs j)))
      linarith
    have hboundary (i j : Fin n) (hj : gap ≤ lamStar i - lamStar j) :
        (15 / 16 : ℝ) * gap ≤ lam i - lam j := by
      linarith [(hshift i).1, (hshift j).2]
    unfold eigenGap
    dsimp only
    refine le_min ?_ (le_min ?_ hminA)
    · split
      next ht =>
        apply hboundary
        unfold gap eigenGap
        exact (min_le_left _ _).trans_eq (dif_pos ht)
      next => exact hminA
    · split
      next hb =>
        apply hboundary
        unfold gap eigenGap
        exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (dif_pos hb)
      next => exact hminA
  let gapA := eigenGap hr hs lam
  have hgapA' : (15 / 16 : ℝ) * gap ≤ gapA := hgapA
  have hposA : 0 < gapA := lt_of_lt_of_le (by positivity) hgapA'
  have hDhalf : ‖D‖ ≤ gapA / 2 := by
    have hg := mul_le_mul_of_nonneg_right hGammaUpper hGap.le
    linarith
  have hDA : ‖D‖ ≤ gapA := by linarith
  let b : ℝ := ‖A - Astar‖ / gap
  have hb0 : 0 ≤ b := div_nonneg (norm_nonneg _) hGap.le
  have hbg : b ≤ gamma := (div_le_iff₀ hGap).2 hSpectral
  have hb : b < 1 / 2 := by linarith
  have hi := PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.paper_158000960e604483908feb67dc2053ab
    n r s hr hs A Astar lam lamStar Q Qstar hEig hEigStar hGap
  have hInvData : IsUnit H ∧ (1 - 2 * b) * ‖H⁻¹‖ ≤ (1 - b) ^ 2 :=
    (hi.2.2 hb.le).1 hb
  have hInvBound : ‖H⁻¹‖ ≤ 16 / 15 := by
    have hcoef : (15 / 16 : ℝ) ≤ 1 - 2 * b := by linarith
    have hsq : (1 - b) ^ 2 ≤ 1 := by
      have hmul := mul_nonneg hb0 (show 0 ≤ 2 - b by linarith)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (norm_nonneg H⁻¹)
    linarith [hInvData.2]
  have hHH : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H
    ((Matrix.isUnit_iff_isUnit_det H).mp hInvData.1)
  have hDU : ‖D * U‖ ≤ ‖D * (U * H)‖ * (16 / 15) := by
    calc
      ‖D * U‖ = ‖(D * (U * H)) * H⁻¹‖ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hHH, Matrix.mul_one]
      _ ≤ ‖D * (U * H)‖ * ‖H⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hInvBound (norm_nonneg _)
  have hE : zeroRowCol A m - A = -D := by dsimp [D]; abel
  have hEn : ‖zeroRowCol A m - A‖ = ‖D‖ := by rw [hE, norm_neg]
  have hEUn : ‖(zeroRowCol A m - A) * U‖ = ‖D * U‖ := by
    rw [hE, Matrix.neg_mul, norm_neg]
  have hp := PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.paper_158000960e604483908feb67dc2053ab
    n r s hr hs (zeroRowCol A m) A lamWithout lam QWithout Q hEigWithout hEig hposA
  have hp1 : ‖zeroRowCol A m - A‖ / gapA ≤ 1 := by
    rw [hEn, div_le_iff₀ hposA, one_mul]
    exact hDA
  have hP : (1 - ‖zeroRowCol A m - A‖ / gapA) * gapA *
      ‖UWithout * UWithoutᵀ - U * Uᵀ‖ ≤ ‖(zeroRowCol A m - A) * U‖ :=
    (hp.2.1 hp1).2.1
  rw [hEUn] at hP
  have hP' : (1 - ‖D‖ / gapA) * gapA * ‖U * Uᵀ - UWithout * UWithoutᵀ‖ ≤
      ‖D * U‖ := by
    rw [← hEn, norm_sub_rev (U * Uᵀ) (UWithout * UWithoutᵀ)]
    exact hP
  have hfactor : (1 - ‖D‖ / gapA) * gapA = gapA - ‖D‖ := by
    field_simp
  rw [hfactor] at hP'
  have hcoef : (15 / 32 : ℝ) * gap ≤ gapA - ‖D‖ := by linarith
  have hbound := (mul_le_mul_of_nonneg_right hcoef
    (norm_nonneg (U * Uᵀ - UWithout * UWithoutᵀ))).trans (hP'.trans hDU)
  apply (le_div_iff₀ hGap).2
  have hnum := norm_nonneg (D * (U * H))
  nlinarith
  /- @proof-region region.target-node.session.3ef5d9327e81801e end -/

end Statlib.Imported

