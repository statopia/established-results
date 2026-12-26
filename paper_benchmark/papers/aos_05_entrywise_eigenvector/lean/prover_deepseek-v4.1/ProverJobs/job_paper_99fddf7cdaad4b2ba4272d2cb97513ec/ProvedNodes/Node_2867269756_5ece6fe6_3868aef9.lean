import Lean
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Vocabulary
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Base
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped Matrix


namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem commutator_norm_bound_5ece6fe6 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian),
    let lam : Fin n → ℝ := sortedEigenvalues A hA
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let Lam : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lam hsr
    let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    Statlib.HighDim.MatrixAnalysis.opNorm (Lam * H - H * Lam) ≤
      2 * Statlib.HighDim.MatrixAnalysis.opNorm E := by
  /- @proof-region region.target-node.session.56469660bcb4fb2c begin -/
  intro n r s hr hsr A Astar hA hAstar
  dsimp only
  let lam : Fin n → ℝ := sortedEigenvalues A hA
  let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
  let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  let Lam : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lam hsr
  let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
  let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
  let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
  have hAU : A * U = U * Lam := by
    ext i k
    let j : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    have h := congr_fun (mulVec_sortedEigenvectorBasis A hA j) i
    have h' : (∑ x : Fin n,
        A i x * (sortedEigenvectorBasis A hA j).ofLp x) =
        (sortedEigenvectorBasis A hA j).ofLp i * lam j := by
      rw [mul_comm ((sortedEigenvectorBasis A hA j).ofLp i) (lam j)]
      simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using h
    simpa [Matrix.mul_apply, U, Lam, eigenBlock, eigenBlockDiag, Matrix.diagonal_apply, j] using h'
  have hAstUstar : Astar * Ustar = Ustar * LamStar := by
    ext i k
    let j : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    have h := congr_fun (mulVec_sortedEigenvectorBasis Astar hAstar j) i
    have h' : (∑ x : Fin n,
        Astar i x * (sortedEigenvectorBasis Astar hAstar j).ofLp x) =
        (sortedEigenvectorBasis Astar hAstar j).ofLp i * lamStar j := by
      rw [mul_comm ((sortedEigenvectorBasis Astar hAstar j).ofLp i) (lamStar j)]
      simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using h
    simpa [Matrix.mul_apply, Ustar, LamStar, eigenBlock, eigenBlockDiag, Matrix.diagonal_apply, j] using h'
  have hAtU : U.transpose * A = Lam * U.transpose := by
    have h := congrArg Matrix.transpose hAU
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at h
    have hAtrans : A.transpose = A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hA
    have hLamtrans : Lam.transpose = Lam := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rfl
      · simp [Lam, eigenBlockDiag, Matrix.diagonal_apply, hij, Ne.symm hij]
    simpa [hAtrans, hLamtrans] using h
  have hUAU : U.transpose * A * Ustar = Lam * H := by
    rw [hAtU, Matrix.mul_assoc]
  have hUAstarU : U.transpose * Astar * Ustar = H * LamStar := by
    rw [Matrix.mul_assoc, hAstUstar, ← Matrix.mul_assoc]
  have hUEU : U.transpose * E * Ustar = Lam * H - H * LamStar := by
    calc
      U.transpose * E * Ustar
          = (U.transpose * A - U.transpose * Astar) * Ustar := by
              dsimp only [E]
              rw [Matrix.mul_sub]
      _ = U.transpose * A * Ustar - U.transpose * Astar * Ustar := by
              rw [Matrix.sub_mul]
      _ = Lam * H - H * LamStar := by
              rw [hUAU, hUAstarU]
  have hdecomp : Lam * H - H * Lam =
      U.transpose * E * Ustar + H * (LamStar - Lam) := by
    rw [hUEU, Matrix.mul_sub]
    abel
  have hentry : ∀ k : Fin r,
      |lamStar ⟨s + k.1, by have hk := k.2; omega⟩ -
        lam ⟨s + k.1, by have hk := k.2; omega⟩| ≤
        Statlib.HighDim.MatrixAnalysis.opNorm E := by
    intro k
    let j : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    have h := ext_weyl_s_eigenvalue_perturbation_inequality_db4d645b
      n Astar A hAstar hA j
    have h' : |lam j - lamStar j| ≤ Statlib.HighDim.MatrixAnalysis.opNorm E := by
      simpa [lam, lamStar, E] using h
    rw [abs_sub_comm]
    exact h'
  have hdiag : LamStar - Lam =
      Matrix.diagonal (fun k : Fin r =>
        lamStar ⟨s + k.1, by have hk := k.2; omega⟩ -
        lam ⟨s + k.1, by have hk := k.2; omega⟩) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Lam, LamStar, eigenBlockDiag]
    · simp [Lam, LamStar, eigenBlockDiag, hij, Ne.symm hij]
  have hdiagNorm : Statlib.HighDim.MatrixAnalysis.opNorm (LamStar - Lam) ≤
      Statlib.HighDim.MatrixAnalysis.opNorm E := by
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, hdiag,
      Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg E)]
    intro k
    simpa [Real.norm_eq_abs] using hentry k
  have hUtU : U.transpose * U = 1 := by
    ext i j
    let pi : Fin n := ⟨s + i.1, by have hi := i.2; omega⟩
    let pj : Fin n := ⟨s + j.1, by have hj := j.2; omega⟩
    have hsum : inner ℝ (sortedEigenvectorBasis A hA pi)
        (sortedEigenvectorBasis A hA pj) =
        ∑ x : Fin n, (sortedEigenvectorBasis A hA pi).ofLp x *
          (sortedEigenvectorBasis A hA pj).ofLp x := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    have horth := (orthonormal_iff_ite.mp
      (sortedEigenvectorBasis A hA).orthonormal) pi pj
    have hpij : pi = pj ↔ i = j := by
      constructor
      · intro h
        apply Fin.ext
        have hv : s + i.1 = s + j.1 := congrArg Fin.val h
        omega
      · intro h
        subst j
        rfl
    calc
      (U.transpose * U) i j = ∑ x : Fin n, U x i * U x j := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ x : Fin n,
          (sortedEigenvectorBasis A hA pi).ofLp x *
          (sortedEigenvectorBasis A hA pj).ofLp x := by
        simp [U, eigenBlock, pi, pj]
      _ = inner ℝ (sortedEigenvectorBasis A hA pi)
          (sortedEigenvectorBasis A hA pj) := hsum.symm
      _ = if pi = pj then (1 : ℝ) else 0 := horth
      _ = if i = j then (1 : ℝ) else 0 := by simp [hpij]
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) i j := by simp [Matrix.one_apply]
  have hUstarTstar : Ustar.transpose * Ustar = 1 := by
    ext i j
    let pi : Fin n := ⟨s + i.1, by have hi := i.2; omega⟩
    let pj : Fin n := ⟨s + j.1, by have hj := j.2; omega⟩
    have hsum : inner ℝ (sortedEigenvectorBasis Astar hAstar pi)
        (sortedEigenvectorBasis Astar hAstar pj) =
        ∑ x : Fin n, (sortedEigenvectorBasis Astar hAstar pi).ofLp x *
          (sortedEigenvectorBasis Astar hAstar pj).ofLp x := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    have horth := (orthonormal_iff_ite.mp
      (sortedEigenvectorBasis Astar hAstar).orthonormal) pi pj
    have hpij : pi = pj ↔ i = j := by
      constructor
      · intro h
        apply Fin.ext
        have hv : s + i.1 = s + j.1 := congrArg Fin.val h
        omega
      · intro h
        subst j
        rfl
    calc
      (Ustar.transpose * Ustar) i j = ∑ x : Fin n, Ustar x i * Ustar x j := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ x : Fin n,
          (sortedEigenvectorBasis Astar hAstar pi).ofLp x *
          (sortedEigenvectorBasis Astar hAstar pj).ofLp x := by
        simp [Ustar, eigenBlock, pi, pj]
      _ = inner ℝ (sortedEigenvectorBasis Astar hAstar pi)
          (sortedEigenvectorBasis Astar hAstar pj) := hsum.symm
      _ = if pi = pj then (1 : ℝ) else 0 := horth
      _ = if i = j then (1 : ℝ) else 0 := by simp [hpij]
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) i j := by simp [Matrix.one_apply]
  have hUconj : U.conjTranspose = U.transpose := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hUstarConj : Ustar.conjTranspose = Ustar.transpose := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  letI : NormedAddCommGroup (Matrix (Fin n) (Fin r) ℝ) :=
    Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ)
  letI : NormedAddCommGroup (Matrix (Fin r) (Fin n) ℝ) :=
    Matrix.instL2OpNormedAddCommGroup (𝕜 := ℝ)
  have hnormOne : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ = 1 := by
    have hdiagOne : (1 : Matrix (Fin r) (Fin r) ℝ) =
        Matrix.diagonal (fun _ : Fin r => (1 : ℝ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.one_apply, eigenBlockDiag]
      · simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
    rw [hdiagOne, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      norm_num
    · let i0 : Fin r := ⟨0, by omega⟩
      have hle := norm_le_pi_norm (fun _ : Fin r => (1 : ℝ)) i0
      simpa using hle
  have hnormUsq : ‖U‖ * ‖U‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hUconj, hUtU] at h
    calc
      ‖U‖ * ‖U‖ = ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ := h.symm
      _ = 1 := hnormOne
  have hnormU_le : ‖U‖ ≤ 1 := by
    nlinarith [norm_nonneg U]
  have hnormUstarSq : ‖Ustar‖ * ‖Ustar‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Ustar
    rw [hUstarConj, hUstarTstar] at h
    calc
      ‖Ustar‖ * ‖Ustar‖ = ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ := h.symm
      _ = 1 := hnormOne
  have hnormUstar_le : ‖Ustar‖ ≤ 1 := by
    nlinarith [norm_nonneg Ustar]
  have hnormUtrans : ‖U.transpose‖ = ‖U‖ := by
    rw [← hUconj]
    exact Matrix.l2_opNorm_conjTranspose U
  have hnormH_le : ‖H‖ ≤ 1 := by
    calc
      ‖H‖ = ‖U.transpose * Ustar‖ := rfl
      _ ≤ ‖U.transpose‖ * ‖Ustar‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖U‖ * ‖Ustar‖ := by rw [hnormUtrans]
      _ ≤ 1 * 1 := mul_le_mul hnormU_le hnormUstar_le
        (norm_nonneg Ustar) (by norm_num)
      _ = 1 := by norm_num
  have hnormUstarE : ‖U.transpose * E‖ ≤ ‖E‖ := by
    calc
      ‖U.transpose * E‖ ≤ ‖U.transpose‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖U‖ * ‖E‖ := by rw [hnormUtrans]
      _ ≤ 1 * ‖E‖ := mul_le_mul_of_nonneg_right hnormU_le (norm_nonneg E)
      _ = ‖E‖ := one_mul _
  have hnormUEU : ‖U.transpose * E * Ustar‖ ≤ ‖E‖ := by
    calc
      ‖U.transpose * E * Ustar‖ = ‖(U.transpose * E) * Ustar‖ := rfl
      _ ≤ ‖U.transpose * E‖ * ‖Ustar‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖E‖ * 1 := mul_le_mul hnormUstarE hnormUstar_le
        (norm_nonneg Ustar) (norm_nonneg E)
      _ = ‖E‖ := mul_one _
  have hdiagNorm' : ‖LamStar - Lam‖ ≤ ‖E‖ := by
    simpa only [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2] using hdiagNorm
  have hnormHdiff : ‖H * (LamStar - Lam)‖ ≤ ‖E‖ := by
    calc
      ‖H * (LamStar - Lam)‖ ≤ ‖H‖ * ‖LamStar - Lam‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖E‖ := mul_le_mul hnormH_le hdiagNorm'
        (norm_nonneg (LamStar - Lam)) (by norm_num)
      _ = ‖E‖ := one_mul _
  have hfinal : ‖Lam * H - H * Lam‖ ≤ 2 * ‖E‖ := by
    rw [hdecomp]
    calc
      ‖U.transpose * E * Ustar + H * (LamStar - Lam)‖
          ≤ ‖U.transpose * E * Ustar‖ + ‖H * (LamStar - Lam)‖ :=
              norm_add_le _ _
      _ ≤ ‖E‖ + ‖E‖ := add_le_add hnormUEU hnormHdiff
      _ = 2 * ‖E‖ := by ring
  simpa only [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2] using hfinal
  /- @proof-region region.target-node.session.56469660bcb4fb2c end -/

end Statlib.Imported
-- Main formalization revision ab01cd5ff41bbf2b13f00c1a

