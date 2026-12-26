import Lean
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Vocabulary
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Base
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ExternalNodes.Node_52606ee3d56e97e42e90

namespace PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem leave_one_out_b_row_bound_66347f1f : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) (Hinv : Matrix (Fin r) (Fin r) ℝ),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let Mstar : ℝ := absEigMax lamStar hsr
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let Lam : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun k : Fin r =>
        sortedEigenvalues A hA ⟨s + k.1, by have hk := k.2; omega⟩)
    (0 < dStar) →
    (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar) →
    (gamma ≤ (1 : ℝ) / 32) →
    (twoToInfNorm A ≤ 2 * gamma * dStar) →
    (Statlib.HighDim.MatrixAnalysis.opNorm (Lam * H - H * Lam) ≤
      2 * gamma * dStar) →
    (H * Hinv = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      Hinv * H = (1 : Matrix (Fin r) (Fin r) ℝ)) →
    (Statlib.HighDim.MatrixAnalysis.opNorm Hinv ≤
      (1 : ℝ) / (1 - 2 * gamma)) →
    (dStar ≤ Mstar) →
    (∀ m : Fin n,
      Statlib.HighDim.MatrixAnalysis.opNorm
          ((A - leaveOneOut A m) * (U * H)) ≤
        (6 / 5 : ℝ) * l2VecNorm (rowOf (U * H) m) * Mstar) := by
  /- @proof-region region.target-node.session.ca06d5ec82122835 begin -/
  intro n r s hr hsr A hA Astar hAstar gamma Hinv
  intro lamStar Ustar dStar Mstar U H Lam
  intro hdStar hDiff hGamma hRow hComm hHInv hHInvNorm hDM m
  have hn : 1 ≤ n := by omega
  have hMstar_pos : 0 < Mstar := lt_of_lt_of_le hdStar hDM
  have hTwoNonneg : 0 ≤ twoToInfNorm A := by
    rw [twoToInfNorm]
    have hterm : 0 ≤ l2VecNorm
        (fun j : Fin n => A (⟨0, by omega⟩ : Fin n) j) := Real.sqrt_nonneg _
    exact hterm.trans
      (le_ciSup (f := fun i : Fin n => l2VecNorm (fun j : Fin n => A i j))
        (Set.finite_range _).bddAbove ⟨0, by omega⟩)
  have hgamma_nonneg : 0 ≤ gamma := by
    by_contra hneg
    push_neg at hneg
    have hgd : gamma * dStar < 0 := mul_neg_of_neg_of_pos hneg hdStar
    have h2 : 2 * gamma * dStar < 0 := by linarith
    linarith
  have hOpNorm_eq_clm : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm M =
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := by
    intro p q M
    rfl
  have hTwoSq : ∀ (d : ℕ) (v : Fin d → ℝ),
      Statlib.HighDim.Vocabulary.l2NormSq v = ∑ i, (v i) ^ 2 := by
    intro d v
    simp [Statlib.HighDim.Vocabulary.l2NormSq]
  have hEuclidNorm : ∀ (d : ℕ) (v : Fin d → ℝ),
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ = l2VecNorm v := by
    intro d v
    rw [EuclideanSpace.norm_eq, l2VecNorm, hTwoSq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs, sq_abs]
  have hAU_col (p : Fin n) :
      A.mulVec (fun i => (sortedEigenvectorBasis A hA p).ofLp i) =
        sortedEigenvalues A hA p •
          (fun i => (sortedEigenvectorBasis A hA p).ofLp i) := by
    simpa [sortedEigenvectorBasis, sortedEigenvalues] using
      hA.mulVec_eigenvectorBasis (eigenOrderPerm A hA p)
  have hAU : A * U = U * Lam := by
    ext i k
    let p : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    have hcol := congr_fun (hAU_col p) i
    have hcol' : (A.mulVec (fun j => U j k)) i =
        sortedEigenvalues A hA p * U i k := by
      simpa [U, eigenBlock, p, Pi.smul_apply] using hcol
    rw [Matrix.mul_apply]
    trans (A.mulVec (fun j => U j k)) i
    · rfl
    rw [hcol', Matrix.mul_apply]
    simp [Lam, Matrix.diagonal, p, mul_comm]
  have hEigDiff (p : Fin n) :
      |sortedEigenvalues A hA p - lamStar p| ≤ gamma * dStar := by
    exact (ExternalRevision_80e64ad74f1c77e2536f659915cac3ea6ecb527306adc3026c0331ea61603608.citation
      n hn A hA Astar hAstar p).trans hDiff
  have hLambda_le (k : Fin r) :
      |sortedEigenvalues A hA ⟨s + k.1, by have hk := k.2; omega⟩| ≤
        (1 + gamma) * Mstar := by
    let p : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    have hStar : |lamStar p| ≤ Mstar := by
      have hb : BddAbove (Set.range (fun k : Fin r =>
          |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|)) :=
        (Set.finite_range _).bddAbove
      have hle := le_ciSup (f := fun k : Fin r =>
        |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|) hb k
      simpa [Mstar, absEigMax, p] using hle
    calc
      |sortedEigenvalues A hA ⟨s + k.1, by have hk := k.2; omega⟩|
          = |(sortedEigenvalues A hA p - lamStar p) + lamStar p| := by
              simp [p, sub_add_cancel]
      _ ≤ |sortedEigenvalues A hA p - lamStar p| + |lamStar p| := abs_add_le _ _
      _ ≤ gamma * dStar + Mstar := add_le_add (hEigDiff p) hStar
      _ ≤ gamma * Mstar + Mstar := by
            gcongr
      _ = (1 + gamma) * Mstar := by ring
  have hOpLam : Statlib.HighDim.MatrixAnalysis.opNorm Lam ≤
      (1 + gamma) * Mstar := by
    rw [hOpNorm_eq_clm]
    apply ContinuousLinearMap.opNorm_le_bound
    · exact mul_nonneg (by linarith) (le_of_lt hMstar_pos)
    · intro x
      change ‖(Matrix.toEuclideanLin Lam) x‖ ≤
        ((1 + gamma) * Mstar) * ‖x‖
      let L : ℝ := (1 + gamma) * Mstar
      have hL : 0 ≤ L := mul_nonneg (by linarith) (le_of_lt hMstar_pos)
      have hsqx : ‖x‖ ^ 2 = ∑ i : Fin r, (x.ofLp i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.norm_eq_abs, sq_abs]
      have hcoord : ∀ i : Fin r, (Lam.mulVec x.ofLp) i =
          sortedEigenvalues A hA ⟨s + i.1, by have hi := i.2; omega⟩ *
            x.ofLp i := by
        intro i
        simp [Lam, Matrix.diagonal, Matrix.mulVec, dotProduct]
      have hlin_norm_sq : ‖(Matrix.toEuclideanLin Lam) x‖ ^ 2 =
          ∑ i : Fin r,
            (sortedEigenvalues A hA ⟨s + i.1, by have hi := i.2; omega⟩ *
              x.ofLp i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro i _
        have hcoordE : ((Matrix.toEuclideanLin Lam) x).ofLp i =
            (Lam.mulVec x.ofLp) i := by
          simp [Matrix.toEuclideanLin_apply]
        rw [hcoordE, hcoord i, Real.norm_eq_abs, sq_abs]
      have hsumle : ∑ i : Fin r,
            (sortedEigenvalues A hA ⟨s + i.1, by have hi := i.2; omega⟩ *
              x.ofLp i) ^ 2 ≤ L ^ 2 * ∑ i : Fin r, (x.ofLp i) ^ 2 := by
        have hpoint : ∀ i : Fin r,
            (sortedEigenvalues A hA ⟨s + i.1, by have hi := i.2; omega⟩ *
              x.ofLp i) ^ 2 ≤ L ^ 2 * (x.ofLp i) ^ 2 := by
          intro i
          have hlam := hLambda_le i
          have hlam_sq :
              (sortedEigenvalues A hA
                ⟨s + i.1, by have hi := i.2; omega⟩) ^ 2 ≤ L ^ 2 := by
            have hlam_abs :
                |sortedEigenvalues A hA
                  ⟨s + i.1, by have hi := i.2; omega⟩| ≤ |L| := by
              rw [abs_of_nonneg hL]
              simpa [L] using hlam
            exact sq_le_sq.mpr hlam_abs
          have hx2 : 0 ≤ (x.ofLp i) ^ 2 := sq_nonneg _
          have hm := mul_le_mul_of_nonneg_right hlam_sq hx2
          nlinarith
        have hsum1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
        simpa [Finset.mul_sum] using hsum1
      have hsq_le : ‖(Matrix.toEuclideanLin Lam) x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
        rw [hlin_norm_sq]
        rw [show (L * ‖x‖) ^ 2 = L ^ 2 * ∑ i : Fin r, (x.ofLp i) ^ 2 by
          rw [mul_pow, hsqx]]
        exact hsumle
      have habs := sq_le_sq.mp hsq_le
      have hnorm_nonneg := norm_nonneg ((Matrix.toEuclideanLin Lam) x)
      have hrhs_nonneg : 0 ≤ L * ‖x‖ := mul_nonneg hL (norm_nonneg x)
      rwa [abs_of_nonneg hnorm_nonneg, abs_of_nonneg hrhs_nonneg] at habs
  let W : Matrix (Fin n) (Fin r) ℝ := U * H
  let B : Matrix (Fin n) (Fin r) ℝ := (A - leaveOneOut A m) * W
  let v : Fin r → ℝ := rowOf W m
  let C : Matrix (Fin r) (Fin r) ℝ := Lam * H - H * Lam
  let N : Matrix (Fin r) (Fin r) ℝ := Lam + Hinv * C
  change Statlib.HighDim.MatrixAnalysis.opNorm B ≤
    (6 / 5 : ℝ) * l2VecNorm v * Mstar
  have hUeq : W * Hinv = U := by
    simp [W, Matrix.mul_assoc, hHInv.1]
  have hAW : A * W = U * (Lam * H) := by
    calc
      A * W = (A * U) * H := by simp [W, Matrix.mul_assoc]
      _ = (U * Lam) * H := by rw [hAU]
      _ = U * (Lam * H) := by rw [Matrix.mul_assoc]
  have hrow_mul : ∀ (M : Matrix (Fin n) (Fin r) ℝ)
      (Q : Matrix (Fin r) (Fin r) ℝ) (i : Fin n),
      rowOf (M * Q) i = Matrix.vecMul (rowOf M i) Q := by
    intro M Q i
    ext j
    simp [rowOf, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hB_m : rowOf B m = rowOf (A * W) m := by
    ext j
    simp [B, rowOf, Matrix.mul_apply, leaveOneOut]
  have hHinvLamH : Hinv * (Lam * H) = N := by
    have hLH : Lam * H = H * Lam + C := by
      dsimp [C]
      abel
    rw [hLH, Matrix.mul_add, ← Matrix.mul_assoc, hHInv.2, Matrix.one_mul]
  have hrowm_vec : rowOf B m = Matrix.vecMul v N := by
    calc
      rowOf B m = rowOf (A * W) m := hB_m
      _ = rowOf (U * (Lam * H)) m := by rw [hAW]
      _ = rowOf ((W * Hinv) * (Lam * H)) m := by rw [hUeq]
      _ = rowOf (W * (Hinv * (Lam * H))) m := by rw [Matrix.mul_assoc]
      _ = Matrix.vecMul (rowOf W m) (Hinv * (Lam * H)) :=
            hrow_mul W (Hinv * (Lam * H)) m
      _ = Matrix.vecMul v N := by rw [hHinvLamH]
  have hOpNonneg : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
      0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm M := by
    intro p q M
    rw [hOpNorm_eq_clm]
    exact norm_nonneg _
  have hC_M : Statlib.HighDim.MatrixAnalysis.opNorm C ≤
      2 * gamma * Mstar := by
    have h2g : 2 * gamma * dStar ≤ 2 * gamma * Mstar :=
      mul_le_mul_of_nonneg_left hDM (by linarith [hgamma_nonneg])
    exact hComm.trans h2g
  have hDenPos : 0 < 1 - 2 * gamma := by nlinarith [hGamma]
  have hInvBound : Statlib.HighDim.MatrixAnalysis.opNorm Hinv ≤
      (16 / 15 : ℝ) := by
    have hfrac : (1 : ℝ) / (1 - 2 * gamma) ≤ (16 / 15 : ℝ) := by
      rw [div_le_iff₀ hDenPos]
      nlinarith [hGamma]
    exact hHInvNorm.trans hfrac
  have hInvC_M : Statlib.HighDim.MatrixAnalysis.opNorm Hinv *
      Statlib.HighDim.MatrixAnalysis.opNorm C ≤ (1 / 15 : ℝ) * Mstar := by
    have h1 := mul_le_mul hInvBound hC_M (hOpNonneg C)
      (by norm_num : (0 : ℝ) ≤ (16 / 15 : ℝ))
    have hg2 : 2 * gamma ≤ (1 / 16 : ℝ) := by linarith [hGamma]
    have hg2M : 2 * gamma * Mstar ≤ (1 / 16 : ℝ) * Mstar :=
      mul_le_mul_of_nonneg_right hg2 (le_of_lt hMstar_pos)
    have h2 : (16 / 15 : ℝ) * (2 * gamma * Mstar) ≤
        (16 / 15 : ℝ) * ((1 / 16 : ℝ) * Mstar) :=
      mul_le_mul_of_nonneg_left hg2M (by norm_num)
    have h3 := h1.trans h2
    have hconst : (16 / 15 : ℝ) * ((1 / 16 : ℝ) * Mstar) =
        (1 / 15 : ℝ) * Mstar := by ring
    rw [hconst] at h3
    exact h3
  have hCoeff : Statlib.HighDim.MatrixAnalysis.opNorm Lam +
      Statlib.HighDim.MatrixAnalysis.opNorm Hinv *
        Statlib.HighDim.MatrixAnalysis.opNorm C ≤
        (11 / 10 : ℝ) * Mstar := by
    have hLamGamma : Statlib.HighDim.MatrixAnalysis.opNorm Lam ≤
        (1 + 1 / 32 : ℝ) * Mstar := by
      have h1 : (1 + gamma) * Mstar ≤ (1 + 1 / 32 : ℝ) * Mstar :=
        mul_le_mul_of_nonneg_right (by linarith [hGamma])
          (le_of_lt hMstar_pos)
      exact hOpLam.trans h1
    have hsum := add_le_add hLamGamma hInvC_M
    have hconst : (1 + 1 / 32 : ℝ) * Mstar + (1 / 15 : ℝ) * Mstar ≤
        (11 / 10 : ℝ) * Mstar := by
      have hc : (1 + 1 / 32 + 1 / 15 : ℝ) ≤ 11 / 10 := by norm_num
      have hrw : (1 + 1 / 32 : ℝ) * Mstar + (1 / 15 : ℝ) * Mstar =
          (1 + 1 / 32 + 1 / 15 : ℝ) * Mstar := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hc (le_of_lt hMstar_pos)
    exact hsum.trans hconst
  have hNvec (x : EuclideanSpace ℝ (Fin r)) :
      (Matrix.toEuclideanLin N) x =
        (Matrix.toEuclideanLin Lam) x +
          (Matrix.toEuclideanLin Hinv) ((Matrix.toEuclideanLin C) x) := by
    ext i
    simp [Matrix.toEuclideanLin_apply, N, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Pi.add_apply]
  have hNBound : Statlib.HighDim.MatrixAnalysis.opNorm N ≤
      (11 / 10 : ℝ) * Mstar := by
    rw [hOpNorm_eq_clm]
    apply ContinuousLinearMap.opNorm_le_bound
    · exact mul_nonneg (by norm_num) (le_of_lt hMstar_pos)
    · intro x
      change ‖(Matrix.toEuclideanLin N) x‖ ≤
        ((11 / 10 : ℝ) * Mstar) * ‖x‖
      rw [hNvec x]
      have hLamx :=
        Statlib.HighDim.MatrixAnalysis.opNorm_vec_le Lam x
      have hCx :=
        Statlib.HighDim.MatrixAnalysis.opNorm_vec_le C x
      have hHinvC := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le Hinv
        ((Matrix.toEuclideanLin C) x)
      have hHinvC' :
          ‖(Matrix.toEuclideanLin Hinv) ((Matrix.toEuclideanLin C) x)‖ ≤
            Statlib.HighDim.MatrixAnalysis.opNorm Hinv *
              (Statlib.HighDim.MatrixAnalysis.opNorm C * ‖x‖) :=
        hHinvC.trans
          (mul_le_mul_of_nonneg_left hCx (hOpNonneg Hinv))
      calc
        ‖(Matrix.toEuclideanLin Lam) x +
            (Matrix.toEuclideanLin Hinv) ((Matrix.toEuclideanLin C) x)‖
            ≤ ‖(Matrix.toEuclideanLin Lam) x‖ +
                ‖(Matrix.toEuclideanLin Hinv) ((Matrix.toEuclideanLin C) x)‖ :=
              norm_add_le _ _
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm Lam * ‖x‖ +
              Statlib.HighDim.MatrixAnalysis.opNorm Hinv *
                (Statlib.HighDim.MatrixAnalysis.opNorm C * ‖x‖) :=
              add_le_add hLamx hHinvC'
        _ = (Statlib.HighDim.MatrixAnalysis.opNorm Lam +
              Statlib.HighDim.MatrixAnalysis.opNorm Hinv *
                Statlib.HighDim.MatrixAnalysis.opNorm C) * ‖x‖ := by ring
        _ ≤ ((11 / 10 : ℝ) * Mstar) * ‖x‖ :=
              mul_le_mul_of_nonneg_right hCoeff (norm_nonneg x)
  let vE : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
  have htransvec : N.transpose.mulVec v = Matrix.vecMul v N := by
    rw [← Matrix.vecMul_transpose N.transpose v]
    simp
  have hvec_eq : (Matrix.toEuclideanLin N.transpose) vE =
      WithLp.toLp 2 (rowOf B m) := by
    rw [Matrix.toEuclideanLin_apply]
    change WithLp.toLp 2 (N.transpose.mulVec v) = WithLp.toLp 2 (rowOf B m)
    rw [htransvec, ← hrowm_vec]
  have hRowm_trans :=
    Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le N vE
  rw [hvec_eq, hEuclidNorm, hEuclidNorm] at hRowm_trans
  have hrowm_norm_le : l2VecNorm (rowOf B m) ≤
      (11 / 10 : ℝ) * l2VecNorm v * Mstar := by
    have hvnonneg : 0 ≤ l2VecNorm v := Real.sqrt_nonneg _
    have h1 := hRowm_trans.trans
      (mul_le_mul_of_nonneg_right hNBound hvnonneg)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  have hRowSq : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : Fin p),
      ∑ j : Fin q, (M i j) ^ 2 = (l2VecNorm (rowOf M i)) ^ 2 := by
    intro p q M i
    rw [l2VecNorm, hTwoSq]
    simp only [rowOf]
    have hnonneg : 0 ≤ ∑ j : Fin q, (M i j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    rw [Real.sq_sqrt hnonneg]
  have hrowm_sq : ∑ j : Fin r, (B m j) ^ 2 ≤
      ((11 / 10 : ℝ) * l2VecNorm v * Mstar) ^ 2 := by
    rw [hRowSq B m]
    have hleft : 0 ≤ l2VecNorm (rowOf B m) := Real.sqrt_nonneg _
    have hright : 0 ≤ (11 / 10 : ℝ) * l2VecNorm v * Mstar :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (le_of_lt hMstar_pos)
    have habs : |l2VecNorm (rowOf B m)| ≤
        |(11 / 10 : ℝ) * l2VecNorm v * Mstar| := by
      rwa [abs_of_nonneg hleft, abs_of_nonneg hright]
    exact sq_le_sq.mpr habs
  have hBi_point (i : Fin n) (him : i ≠ m) (j : Fin r) :
      B i j = A i m * v j := by
    have hcond : ∀ k : Fin n,
        (A - leaveOneOut A m) i k = if k = m then A i k else 0 := by
      intro k
      by_cases hk : k = m <;> simp [leaveOneOut, him, hk]
    calc
      B i j = ∑ k : Fin n, (if k = m then A i k else 0) * W k j := by
        simp [B, Matrix.mul_apply, hcond]
      _ = ∑ k : Fin n, (if k = m then A i k * W k j else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp
      _ = A i m * W m j := by
        simpa using
          (Finset.sum_ite_eq' (Finset.univ) m (fun k : Fin n => A i k * W k j))
      _ = A i m * v j := rfl
  have hrowi_sq (i : Fin n) (him : i ≠ m) :
      ∑ j : Fin r, (B i j) ^ 2 =
        (A i m) ^ 2 * ∑ j : Fin r, (v j) ^ 2 := by
    calc
      ∑ j : Fin r, (B i j) ^ 2 =
          ∑ j : Fin r, (A i m * v j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hBi_point i him j]
      _ = (A i m) ^ 2 * ∑ j : Fin r, (v j) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  let vSq : ℝ := ∑ j : Fin r, (v j) ^ 2
  have hvSq_nonneg : 0 ≤ vSq := by
    dsimp [vSq]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hOtherSum :
      ∑ i ∈ Finset.univ.erase m, ∑ j : Fin r, (B i j) ^ 2 =
        (∑ i ∈ Finset.univ.erase m, (A i m) ^ 2) * vSq := by
    have hstep : ∀ i ∈ Finset.univ.erase m,
        ∑ j : Fin r, (B i j) ^ 2 = (A i m) ^ 2 * vSq := by
      intro i hi
      have him : i ≠ m := Finset.ne_of_mem_erase hi
      exact hrowi_sq i him
    calc
      ∑ i ∈ Finset.univ.erase m, ∑ j : Fin r, (B i j) ^ 2 =
          ∑ i ∈ Finset.univ.erase m, (A i m) ^ 2 * vSq :=
            Finset.sum_congr rfl hstep
      _ = (∑ i ∈ Finset.univ.erase m, (A i m) ^ 2) * vSq := by
            rw [Finset.sum_mul]
  have hAcSum_le : ∑ i ∈ Finset.univ.erase m, (A i m) ^ 2 ≤
      ∑ i : Fin n, (A m i) ^ 2 := by
    have hsymm : ∑ i ∈ Finset.univ.erase m, (A i m) ^ 2 =
        ∑ i ∈ Finset.univ.erase m, (A m i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := hA.apply i m
      have hsym : A i m = A m i := by
        rw [TrivialStar.star_trivial] at h
        exact h.symm
      rw [hsym]
    rw [hsymm]
    have hsplit := Finset.sum_erase_add (Finset.univ)
      (fun i : Fin n => (A m i) ^ 2) (Finset.mem_univ m)
    have hterm : 0 ≤ (A m m) ^ 2 := sq_nonneg _
    linarith
  have hRowA_le : l2VecNorm (rowOf A m) ≤ twoToInfNorm A := by
    rw [twoToInfNorm]
    exact le_ciSup
      (f := fun i : Fin n => l2VecNorm (fun j : Fin n => A i j))
      (Set.finite_range _).bddAbove m
  have hTwo_le_M : twoToInfNorm A ≤ 2 * gamma * Mstar := by
    exact hRow.trans
      (mul_le_mul_of_nonneg_left hDM (by linarith [hgamma_nonneg]))
  have hRowA_sq_le : (l2VecNorm (rowOf A m)) ^ 2 ≤
      (2 * gamma * Mstar) ^ 2 := by
    have hleft : 0 ≤ l2VecNorm (rowOf A m) := Real.sqrt_nonneg _
    have hmid : 0 ≤ twoToInfNorm A := hTwoNonneg
    have hright : 0 ≤ 2 * gamma * Mstar :=
      mul_nonneg (mul_nonneg (by norm_num) hgamma_nonneg)
        (le_of_lt hMstar_pos)
    have h1 : (l2VecNorm (rowOf A m)) ^ 2 ≤ (twoToInfNorm A) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg hleft, abs_of_nonneg hmid]
        exact hRowA_le)
    have h2 : (twoToInfNorm A) ^ 2 ≤ (2 * gamma * Mstar) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg hmid, abs_of_nonneg hright]
        exact hTwo_le_M)
    exact h1.trans h2
  have hAcSum_le_M : ∑ i ∈ Finset.univ.erase m, (A i m) ^ 2 ≤
      (2 * gamma * Mstar) ^ 2 := by
    calc
      ∑ i ∈ Finset.univ.erase m, (A i m) ^ 2
          ≤ ∑ i : Fin n, (A m i) ^ 2 := hAcSum_le
      _ = (l2VecNorm (rowOf A m)) ^ 2 := hRowSq A m
      _ ≤ (2 * gamma * Mstar) ^ 2 := hRowA_sq_le
  have hOtherSq_le :
      ∑ i ∈ Finset.univ.erase m, ∑ j : Fin r, (B i j) ^ 2 ≤
        (2 * gamma * Mstar) ^ 2 * vSq := by
    rw [hOtherSum]
    exact mul_le_mul_of_nonneg_right hAcSum_le_M hvSq_nonneg
  have hvSq_eq : vSq = (l2VecNorm v) ^ 2 := by
    simpa [vSq, v, rowOf] using hRowSq W m
  let Cfin : ℝ := (6 / 5 : ℝ) * l2VecNorm v * Mstar
  have hCfin_nonneg : 0 ≤ Cfin :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (le_of_lt hMstar_pos)
  change Statlib.HighDim.MatrixAnalysis.opNorm B ≤ Cfin
  have h2gsq : (2 * gamma) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    have h2g_nonneg : 0 ≤ 2 * gamma := by linarith [hgamma_nonneg]
    have h2g_le : 2 * gamma ≤ (1 / 16 : ℝ) := by linarith [hGamma]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg h2g_nonneg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      exact h2g_le)
  have hconst_le : (11 / 10 : ℝ) ^ 2 + (2 * gamma) ^ 2 ≤
      (6 / 5 : ℝ) ^ 2 := by
    nlinarith [h2gsq]
  have hsum_rhs_le : (2 * gamma * Mstar) ^ 2 * vSq +
      ((11 / 10 : ℝ) * l2VecNorm v * Mstar) ^ 2 ≤ Cfin ^ 2 := by
    rw [hvSq_eq]
    have hfac1 : (2 * gamma * Mstar) ^ 2 * (l2VecNorm v) ^ 2 +
        ((11 / 10 : ℝ) * l2VecNorm v * Mstar) ^ 2 =
          ((11 / 10 : ℝ) ^ 2 + (2 * gamma) ^ 2) *
            ((l2VecNorm v) ^ 2 * Mstar ^ 2) := by ring
    have hfac2 : Cfin ^ 2 =
        (6 / 5 : ℝ) ^ 2 * ((l2VecNorm v) ^ 2 * Mstar ^ 2) := by
      dsimp [Cfin]
      ring
    rw [hfac1, hfac2]
    exact mul_le_mul_of_nonneg_right hconst_le
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hTotalRows : ∑ i : Fin n, ∑ j : Fin r, (B i j) ^ 2 ≤ Cfin ^ 2 := by
    have hsplit := Finset.sum_erase_add (Finset.univ)
      (fun i : Fin n => ∑ j : Fin r, (B i j) ^ 2) (Finset.mem_univ m)
    rw [← hsplit]
    exact (add_le_add hOtherSq_le hrowm_sq).trans hsum_rhs_le
  have hOpB : Statlib.HighDim.MatrixAnalysis.opNorm B ≤ Cfin := by
    rw [hOpNorm_eq_clm]
    apply ContinuousLinearMap.opNorm_le_bound
    · exact hCfin_nonneg
    · intro x
      change ‖(Matrix.toEuclideanLin B) x‖ ≤ Cfin * ‖x‖
      have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin r, (x.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.norm_eq_abs, sq_abs]
      have hxSq_nonneg : 0 ≤ ∑ j : Fin r, (x.ofLp j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hrow_cauchy : ∀ i : Fin n,
          (∑ j : Fin r, B i j * x.ofLp j) ^ 2 ≤
            (∑ j : Fin r, (B i j) ^ 2) *
              (∑ j : Fin r, (x.ofLp j) ^ 2) := by
        intro i
        simpa using
          (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ)
            (fun j : Fin r => B i j) (fun j : Fin r => x.ofLp j))
      have hy_sq : ‖(Matrix.toEuclideanLin B) x‖ ^ 2 =
          ∑ i : Fin n,
            (∑ j : Fin r, B i j * x.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro i _
        have hcoord : ((Matrix.toEuclideanLin B) x).ofLp i =
            ∑ j : Fin r, B i j * x.ofLp j := by
          rw [Matrix.toEuclideanLin_apply]
          simp [Matrix.mulVec, dotProduct]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
      have hsum_le :
          ∑ i : Fin n,
              (∑ j : Fin r, B i j * x.ofLp j) ^ 2 ≤
            ∑ i : Fin n,
              ((∑ j : Fin r, (B i j) ^ 2) *
                (∑ j : Fin r, (x.ofLp j) ^ 2)) := by
        exact Finset.sum_le_sum (fun i _ => hrow_cauchy i)
      have hbound_sq :
          ‖(Matrix.toEuclideanLin B) x‖ ^ 2 ≤ (Cfin * ‖x‖) ^ 2 := by
        rw [hy_sq]
        calc
          (∑ i : Fin n,
              (∑ j : Fin r, B i j * x.ofLp j) ^ 2)
              ≤ ∑ i : Fin n,
                  ((∑ j : Fin r, (B i j) ^ 2) *
                    (∑ j : Fin r, (x.ofLp j) ^ 2)) := hsum_le
          _ = (∑ i : Fin n, ∑ j : Fin r, (B i j) ^ 2) *
                (∑ j : Fin r, (x.ofLp j) ^ 2) := by
                  rw [Finset.sum_mul]
          _ ≤ Cfin ^ 2 * (∑ j : Fin r, (x.ofLp j) ^ 2) :=
                mul_le_mul_of_nonneg_right hTotalRows hxSq_nonneg
          _ = Cfin ^ 2 * ‖x‖ ^ 2 := by rw [hx_sq]
          _ = (Cfin * ‖x‖) ^ 2 := by ring
      have hleft_nonneg := norm_nonneg ((Matrix.toEuclideanLin B) x)
      have hright_nonneg := mul_nonneg hCfin_nonneg (norm_nonneg x)
      have habs := sq_le_sq.mp hbound_sq
      rwa [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg] at habs
  exact hOpB
  /- @proof-region region.target-node.session.ca06d5ec82122835 end -/

end Statlib.Imported

