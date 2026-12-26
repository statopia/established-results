import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_4061926006_c0da3b77_5f218a1e
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_9fd2d23e1bf84b98bac4

namespace PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796

open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem leave_one_out_projection_identification_c31bb23c : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) (hgamma : 0 ≤ gamma),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    (0 < dStar) →
    (twoToInfNorm Astar ≤ gamma * dStar) →
    (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar) →
    (32 * kappa * gamma ≤ 1) →
    ∀ (m : Fin n) (Um : Matrix (Fin n) (Fin r) ℝ),
      Um.transpose * Um = (1 : Matrix (Fin r) (Fin r) ℝ) →
      ∀ (hm : (PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut A m).IsHermitian),
        let Am : Matrix (Fin n) (Fin n) ℝ :=
          PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut A m
        Am * Um = Um * eigenBlockDiag (sortedEigenvalues Am hm) hsr →
        ∀ (hm0 : Am.IsHermitian),
          let Um0 : Matrix (Fin n) (Fin r) ℝ := eigenBlock Am hm0 hsr
          Um * (Um.transpose * Ustar) = Um0 * (Um0.transpose * Ustar) ∧
          Um * Um.transpose = Um0 * Um0.transpose := by
  /- @proof-region region.target-node.session.0f9af43640d48946 begin -/
  intro n r s hr hsr A Astar hA hAstar gamma hgamma
  dsimp only
  intro hpos hrow hpert hkappa m Um hUm hm
  intro hEig hm0
  have hmm : hm = hm0 := Subsingleton.elim hm hm0
  rw [← hmm]
  have hGaps := leave_one_out_boundary_gaps_c0da3b77 n r s hr hsr A Astar hA hAstar gamma hgamma hpos hrow hpert hkappa m hm
  dsimp only at hGaps
  set B : Matrix (Fin n) (Fin n) ℝ :=
    PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut A m with hBdef
  have hmB : B.IsHermitian := hm
  have hanti : Antitone (sortedEigenvalues B hm) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun t : Fin n => -hm.eigenvalues t) hij
    simp only [sortedEigenvalues, eigenOrderPerm, Function.comp_apply] at h ⊢
    linarith
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := sortedEigenvectorBasis B hm
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => (b j).ofLp i
  have hBQ : B * Q = Q * Matrix.diagonal (sortedEigenvalues B hm) := by
    ext i j
    have hb : hm.eigenvectorBasis (eigenOrderPerm B hm j) = b j := by
      dsimp only [b, sortedEigenvectorBasis]
      rw [OrthonormalBasis.reindex_apply]
      simp
    have heig : B.mulVec (fun t => (b j).ofLp t) =
        sortedEigenvalues B hm j • (fun t => (b j).ofLp t) := by
      have h := hm.mulVec_eigenvectorBasis (eigenOrderPerm B hm j)
      rw [hb] at h
      simpa [sortedEigenvalues] using h
    calc (B * Q) i j = (B.mulVec (fun t => (b j).ofLp t)) i := rfl
      _ = (sortedEigenvalues B hm j • (fun t => (b j).ofLp t)) i := by rw [heig]
      _ = sortedEigenvalues B hm j * Q i j := by simp [Q]
      _ = (Q * Matrix.diagonal (sortedEigenvalues B hm)) i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · simp [Matrix.diagonal, Q, mul_comm]
          · intro t _ htj
            simp [Matrix.diagonal, htj]
          · intro hj
            simp at hj
  have hQ1 : Q.transpose * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hinner : inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) i j
    have hsum : (∑ x : Fin n, Q.transpose i x * Q x j) = inner ℝ (b i) (b j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl ?_
      intro x _
      simp [Q, Matrix.transpose, RCLike.inner_apply]
      ring
    rw [hsum, hinner]
    simp [Matrix.one_apply]
  have hQ2 : Q * Q.transpose = 1 := by
    ext i j
    have hinner_single : ∀ t : Fin n,
        inner ℝ (b t) (EuclideanSpace.basisFun (Fin n) ℝ i) = (b t).ofLp i := by
      intro t
      exact EuclideanSpace.inner_basisFun_real (Fin n) (b t) i
    calc (Q * Q.transpose) i j
        = ∑ t, (b t).ofLp i * (b t).ofLp j := by
          simp [Matrix.mul_apply, Q, Matrix.transpose]
      _ = ∑ t, inner ℝ (b t) (EuclideanSpace.basisFun (Fin n) ℝ i) * (b t).ofLp j := by
          refine Finset.sum_congr rfl ?_
          intro t _
          rw [← hinner_single t]
      _ = (∑ t, inner ℝ (b t) (EuclideanSpace.basisFun (Fin n) ℝ i) • b t).ofLp j := by
          simp [Finset.sum_apply, Pi.smul_apply]
      _ = (EuclideanSpace.basisFun (Fin n) ℝ i).ofLp j := by
          rw [b.sum_repr']
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
          rw [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, Matrix.one_apply]
          by_cases h : i = j
          · subst h
            simp
          · have hji : ¬ j = i := fun hh => h hh.symm
            simp [h, hji]
  let selIdx : Fin r → Fin n := fun k => ⟨s + k.1, by have hk := k.2; omega⟩
  have hGapL : ∀ i j : Fin n, i.val + 1 = s → j.val = s →
      sortedEigenvalues B hm i > sortedEigenvalues B hm j := by
    intro i j hi hj
    exact (hGaps i j).1 ⟨hi, hj⟩
  have hGapR : ∀ i j : Fin n, i.val + 1 = s + r → j.val = s + r →
      sortedEigenvalues B hm i > sortedEigenvalues B hm j := by
    intro i j hi hj
    exact (hGaps i j).2 ⟨hi, hj⟩
  have hsep : ∀ (i : Fin n) (k : Fin r),
      (i.val < s ∨ s + r ≤ i.val) →
        sortedEigenvalues B hm i ≠ sortedEigenvalues B hm (selIdx k) := by
    intro i k hout
    rcases hout with hlt | hge
    · have hs_pos : 0 < s := by omega
      let L : Fin n := ⟨s - 1, by omega⟩
      let S : Fin n := ⟨s, by omega⟩
      have hLcond : L.val + 1 = s := by simp [L]; omega
      have hScond : S.val = s := rfl
      have hgap := hGapL L S hLcond hScond
      have hiL : i ≤ L := Fin.le_def.mpr (by simp [L]; omega)
      have hSi : S ≤ selIdx k := Fin.le_def.mpr (by simp [S, selIdx])
      have h1 := hanti hiL
      have h2 := hanti hSi
      intro heq
      linarith
    · have hsr_lt : s + r < n := by omega
      let R : Fin n := ⟨s + r - 1, by omega⟩
      let Nx : Fin n := ⟨s + r, by omega⟩
      have hRcond : R.val + 1 = s + r := by simp [R]; omega
      have hNcond : Nx.val = s + r := rfl
      have hgap := hGapR R Nx hRcond hNcond
      have hselR : selIdx k ≤ R := Fin.le_def.mpr (by simp [selIdx, R]; have hk := k.2; omega)
      have hNi : Nx ≤ i := Fin.le_def.mpr (by simp [Nx]; omega)
      have h1 := hanti hselR
      have h2 := hanti hNi
      intro heq
      linarith
  let C : Matrix (Fin n) (Fin r) ℝ := Q.transpose * Um
  have hUmQC : Um = Q * C := by
    dsimp only [C]
    rw [← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  have hEigB : B * Um = Um * eigenBlockDiag (sortedEigenvalues B hm) hsr := hEig
  have hDC : Matrix.diagonal (sortedEigenvalues B hm) * C =
      C * eigenBlockDiag (sortedEigenvalues B hm) hsr := by
    have h1 : Q * (Matrix.diagonal (sortedEigenvalues B hm) * C) =
        Q * (C * eigenBlockDiag (sortedEigenvalues B hm) hsr) := by
      calc Q * (Matrix.diagonal (sortedEigenvalues B hm) * C)
          = (Q * Matrix.diagonal (sortedEigenvalues B hm)) * C := by rw [Matrix.mul_assoc]
        _ = (B * Q) * C := by rw [hBQ]
        _ = B * (Q * C) := by rw [Matrix.mul_assoc]
        _ = B * Um := by rw [hUmQC]
        _ = Um * eigenBlockDiag (sortedEigenvalues B hm) hsr := hEigB
        _ = (Q * C) * eigenBlockDiag (sortedEigenvalues B hm) hsr := by rw [hUmQC]
        _ = Q * (C * eigenBlockDiag (sortedEigenvalues B hm) hsr) := by rw [Matrix.mul_assoc]
    have h2 := congrArg (fun M => Q.transpose * M) h1
    have hL : Q.transpose * (Q * (Matrix.diagonal (sortedEigenvalues B hm) * C)) =
        Matrix.diagonal (sortedEigenvalues B hm) * C := by
      rw [← Matrix.mul_assoc, hQ1, Matrix.one_mul]
    have hR : Q.transpose * (Q * (C * eigenBlockDiag (sortedEigenvalues B hm) hsr)) =
        C * eigenBlockDiag (sortedEigenvalues B hm) hsr := by
      rw [← Matrix.mul_assoc, hQ1, Matrix.one_mul]
    dsimp only at h2
    rw [hL, hR] at h2
    exact h2
  have hCzero : ∀ (i : Fin n) (k : Fin r),
      (i.val < s ∨ s + r ≤ i.val) → C i k = 0 := by
    intro i k hout
    have hDCik : (Matrix.diagonal (sortedEigenvalues B hm) * C) i k =
        (C * eigenBlockDiag (sortedEigenvalues B hm) hsr) i k :=
      congrFun (congrFun hDC i) k
    have h1 : (Matrix.diagonal (sortedEigenvalues B hm) * C) i k =
        sortedEigenvalues B hm i * C i k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [Matrix.diagonal]
      · intro t _ hti
        simp [Matrix.diagonal, hti.symm]
      · intro hi
        simp at hi
    have h2 : (C * eigenBlockDiag (sortedEigenvalues B hm) hsr) i k =
        C i k * sortedEigenvalues B hm (selIdx k) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp [eigenBlockDiag, Matrix.diagonal, selIdx]
      · intro t _ htk
        simp [eigenBlockDiag, Matrix.diagonal, htk]
      · intro hk
        simp at hk
    rw [h1, h2] at hDCik
    have hzero : (sortedEigenvalues B hm i - sortedEigenvalues B hm (selIdx k)) * C i k = 0 := by
      rw [sub_mul, hDCik, mul_comm (C i k) (sortedEigenvalues B hm (selIdx k)), sub_self]
    have hne : sortedEigenvalues B hm i - sortedEigenvalues B hm (selIdx k) ≠ 0 :=
      sub_ne_zero.mpr (hsep i k hout)
    exact (mul_eq_zero.mp hzero).resolve_left hne
  let Sel : Matrix (Fin n) (Fin r) ℝ := fun i k => if i = selIdx k then (1 : ℝ) else 0
  let Csel : Matrix (Fin r) (Fin r) ℝ := fun l k => C (selIdx l) k
  have hUcanEq : eigenBlock B hm hsr = Q * Sel := by
    ext i k
    have hQSel : (Q * Sel) i k = (b (selIdx k)).ofLp i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (selIdx k)]
      · simp [Sel, Q]
      · intro j _ hj
        simp [Sel, hj]
      · intro h
        simp at h
    have heig : eigenBlock B hm hsr i k = (b (selIdx k)).ofLp i := rfl
    rw [heig, hQSel]
  have hSelOrth : Sel.transpose * Sel = 1 := by
    ext l k
    rw [Matrix.mul_apply]
    by_cases hlk : l = k
    · subst hlk
      rw [Finset.sum_eq_single (selIdx l)]
      · simp [Matrix.transpose, Sel, Matrix.one_apply]
      · intro j _ hj
        simp [Matrix.transpose, Sel, hj]
      · intro h
        simp at h
    · have hne : selIdx l ≠ selIdx k := by
        intro h
        apply hlk
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp [selIdx] at hv
        omega
      rw [Matrix.one_apply]
      simp only [if_neg hlk]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjl : j = selIdx l
      · subst hjl
        simp [Matrix.transpose, Sel, hne]
      · simp [Matrix.transpose, Sel, hjl]
  have hUcanOrth : (eigenBlock B hm hsr).transpose * eigenBlock B hm hsr = 1 := by
    calc (eigenBlock B hm hsr).transpose * eigenBlock B hm hsr
        = (Q * Sel).transpose * (Q * Sel) := by rw [hUcanEq]
      _ = (Sel.transpose * Q.transpose) * (Q * Sel) := by rw [Matrix.transpose_mul]
      _ = Sel.transpose * (Q.transpose * (Q * Sel)) := by rw [Matrix.mul_assoc]
      _ = Sel.transpose * ((Q.transpose * Q) * Sel) := by
            rw [← Matrix.mul_assoc Q.transpose Q Sel]
      _ = Sel.transpose * Sel := by rw [hQ1, Matrix.one_mul]
      _ = 1 := hSelOrth
  have hCSel : C = Sel * Csel := by
    ext i k
    by_cases hmem : ∃ l : Fin r, i = selIdx l
    · obtain ⟨l0, hl0⟩ := hmem
      rw [hl0]
      rw [Matrix.mul_apply, Finset.sum_eq_single l0]
      · simp [Sel, Csel]
      · intro l _ hll0
        have hne : selIdx l0 ≠ selIdx l := by
          intro h
          apply hll0
          apply Fin.ext
          have hv := congrArg Fin.val h
          simp [selIdx] at hv
          omega
        simp [Sel, hne]
      · intro h
        simp at h
    · have hout : i.val < s ∨ s + r ≤ i.val := by
        by_contra hout
        push_neg at hout
        obtain ⟨hge_s, hlt_sr⟩ := hout
        apply hmem
        refine ⟨⟨i.val - s, by omega⟩, ?_⟩
        apply Fin.ext
        simp [selIdx]
        omega
      have hiC : C i k = 0 := hCzero i k hout
      rw [Matrix.mul_apply, hiC]
      symm
      apply Finset.sum_eq_zero
      intro l _
      have hne : i ≠ selIdx l := by
        intro h
        exact hmem ⟨l, h⟩
      simp [Sel, hne]
  have hUmEq : Um = eigenBlock B hm hsr * Csel := by
    rw [hUmQC, hUcanEq, hCSel, Matrix.mul_assoc]
  have hCselOrth : Csel.transpose * Csel = 1 := by
    have h := hUm
    rw [hUmEq, Matrix.transpose_mul] at h
    rw [Matrix.mul_assoc] at h
    rw [← Matrix.mul_assoc (eigenBlock B hm hsr).transpose (eigenBlock B hm hsr) Csel] at h
    rw [hUcanOrth, Matrix.one_mul] at h
    exact h
  have hCselOrthRight : Csel * Csel.transpose = 1 := by
    exact (Matrix.mul_eq_one_comm_of_card_eq (Fin r) (Fin r) ℝ
      (A := Csel.transpose) (B := Csel) (by simp)).mp hCselOrth
  have hProj : Um * Um.transpose =
      eigenBlock B hm hsr * (eigenBlock B hm hsr).transpose := by
    rw [hUmEq, Matrix.transpose_mul]
    rw [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Csel Csel.transpose (eigenBlock B hm hsr).transpose]
    rw [hCselOrthRight, Matrix.one_mul]
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hProj]
  · exact hProj
  /- @proof-region region.target-node.session.0f9af43640d48946 end -/

end Statlib.Imported

