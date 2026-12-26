import Lean
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ExternalNodes.Node_36eb2b2eca0e4261bcdb
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ExternalNodes.Node_6791a9e31ff341aebbcd
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Vocabulary
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ProvedNodes
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Base

namespace PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

theorem paper_01725069aa64418d833e0b5ace065c5c
    (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) :
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let Um : Fin n → Matrix (Fin n) (Fin r) ℝ :=
      fun m => eigenBlock (leaveOneOut A m) (leaveOneOut_isHermitian A hA m) hsr
    let Hm : Fin n → Matrix (Fin r) (Fin r) ℝ :=
      fun m => (Um m).transpose * Ustar
    (0 < dStar) →
    (twoToInfNorm Astar ≤ gamma * dStar) →
    (32 * kappa * gamma ≤ 1) →
    (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar) →
    (∀ m : Fin n,
      Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Um m * (Um m).transpose) ≤
        3 * kappa * l2VecNorm (rowOf (U * H) m)) ∧
    (∀ m : Fin n,
      l2VecNorm (rowMatMul A m (U * H - Um m * Hm m)) ≤
        3 * kappa * twoToInfNorm A * l2VecNorm (rowOf (U * H) m)) ∧
    (∀ m : Fin n,
      l2VecNorm (rowOf (U * H) m) ≤
        (4 / dStar) *
          (l2VecNorm (rowMatMul A m Ustar) +
            l2VecNorm (rowMatMul A m (Um m * Hm m - Ustar)))) ∧
    ((⨆ m : Fin n,
        Statlib.HighDim.MatrixAnalysis.opNorm (Um m * Hm m - Ustar)) ≤
      6 * gamma) ∧
    ((⨆ m : Fin n, twoToInfNorm (Um m * Hm m - Ustar)) ≤
      4 * kappa * twoToInfNorm (U * H) + twoToInfNorm Ustar)
:= by
  /- @proof-region region.root.8ab0d06093c4 begin -/
  intro lamStar Ustar dStar kappa U H Um Hm hdStar hAstarNorm hKappa hDiff
  have hdPos : 0 < dStar := hdStar
  haveI hFinNNonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hL2 : ∀ {d : ℕ} (v : Fin d → ℝ),
      l2VecNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
    intro d v
    simp [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq, EuclideanSpace.norm_eq]
  have hopMul : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm (X * Y) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm X *
          Statlib.HighDim.MatrixAnalysis.opNorm Y := by
    intro X Y
    apply ContinuousLinearMap.opNorm_le_bound
    · exact mul_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg X)
        (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg Y)
    · intro v
      change ‖Matrix.toEuclideanLin (X * Y) v‖ ≤
        (Statlib.HighDim.MatrixAnalysis.opNorm X *
          Statlib.HighDim.MatrixAnalysis.opNorm Y) * ‖v‖
      have hcomp : Matrix.toEuclideanLin (X * Y) v =
          Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y v) := by
        rw [Matrix.toEuclideanLin_apply, Matrix.toEuclideanLin_apply,
          Matrix.toEuclideanLin_apply]
        simp [Matrix.mulVec_mulVec]
      rw [hcomp]
      calc
        ‖Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y v)‖
            ≤ Statlib.HighDim.MatrixAnalysis.opNorm X *
                ‖Matrix.toEuclideanLin Y v‖ :=
              Statlib.HighDim.MatrixAnalysis.opNorm_vec_le X _
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm X *
              (Statlib.HighDim.MatrixAnalysis.opNorm Y * ‖v‖) := by
              exact mul_le_mul_of_nonneg_left
                (Statlib.HighDim.MatrixAnalysis.opNorm_vec_le Y v)
                (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg X)
        _ = (Statlib.HighDim.MatrixAnalysis.opNorm X *
              Statlib.HighDim.MatrixAnalysis.opNorm Y) * ‖v‖ := by ring
  have hTwoOp : ∀ {d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ),
      twoToInfNorm M ≤ Statlib.HighDim.MatrixAnalysis.opNorm M := by
    intro d M
    unfold twoToInfNorm
    apply ciSup_le
    intro m
    let e : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun j : Fin n => if j = m then (1 : ℝ) else 0)
    have heNorm : ‖e‖ = 1 := by
      dsimp [e]
      rw [EuclideanSpace.norm_eq]
      simp
    have hrowVec : Matrix.toEuclideanLin M.transpose e =
        WithLp.toLp 2 (rowOf M m) := by
      dsimp [e]
      congr 1
      funext k
      simp [Matrix.mulVec, dotProduct, rowOf]
    calc
      l2VecNorm (fun j : Fin d => M m j)
          = ‖(WithLp.toLp 2 (rowOf M m) : EuclideanSpace ℝ (Fin d))‖ := hL2 _
      _ = ‖Matrix.toEuclideanLin M.transpose e‖ := by rw [hrowVec]
      _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm M.transpose * ‖e‖ :=
            Statlib.HighDim.MatrixAnalysis.opNorm_vec_le M.transpose e
      _ = Statlib.HighDim.MatrixAnalysis.opNorm M := by
            rw [Statlib.HighDim.MatrixAnalysis.opNorm_transpose, heNorm, mul_one]
  have hrowMul : ∀ (W : Matrix (Fin n) (Fin r) ℝ) (m : Fin n),
      l2VecNorm (rowMatMul A m W) ≤ twoToInfNorm A *
        Statlib.HighDim.MatrixAnalysis.opNorm W := by
    intro W m
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (rowOf A m)
    have hout : Matrix.toEuclideanLin W.transpose x =
        WithLp.toLp 2 (rowMatMul A m W) := by
      dsimp [x]
      congr 1
      funext k
      simp [Matrix.mulVec, dotProduct, rowMatMul, rowOf, mul_comm]
    calc
      l2VecNorm (rowMatMul A m W)
          = ‖(WithLp.toLp 2 (rowMatMul A m W) : EuclideanSpace ℝ (Fin r))‖ := hL2 _
      _ = ‖Matrix.toEuclideanLin W.transpose x‖ := by rw [hout]
      _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm W.transpose * ‖x‖ :=
            Statlib.HighDim.MatrixAnalysis.opNorm_vec_le W.transpose x
      _ = Statlib.HighDim.MatrixAnalysis.opNorm W * l2VecNorm (rowOf A m) := by
            rw [Statlib.HighDim.MatrixAnalysis.opNorm_transpose, hL2]
      _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm W * twoToInfNorm A := by
            exact mul_le_mul_of_nonneg_left
              (le_ciSup (Set.Finite.bddAbove (Set.finite_range
                (fun i : Fin n => l2VecNorm (rowOf A i)))) m)
              (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg W)
      _ = twoToInfNorm A * Statlib.HighDim.MatrixAnalysis.opNorm W := by ring
  have hRowLeSup : ∀ {d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (m : Fin n),
      l2VecNorm (rowOf M m) ≤ twoToInfNorm M := by
    intro d M m
    unfold twoToInfNorm
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
      (fun i : Fin n => l2VecNorm (rowOf M i)))) m
  have hTwoNonneg : ∀ {d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ),
      0 ≤ twoToInfNorm M := by
    intro d M
    obtain ⟨m0⟩ := hFinNNonempty
    exact le_trans (Real.sqrt_nonneg _) (hRowLeSup M m0)
  have hL2add : ∀ {d : ℕ} (v w : Fin d → ℝ),
      l2VecNorm (v + w) ≤ l2VecNorm v + l2VecNorm w := by
    intro d v w
    rw [hL2, hL2, hL2]
    simpa using norm_add_le
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))
  have hL2sub : ∀ {d : ℕ} (v w : Fin d → ℝ),
      l2VecNorm (v - w) ≤ l2VecNorm v + l2VecNorm w := by
    intro d v w
    rw [hL2, hL2, hL2]
    simpa using norm_sub_le
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))
  have hTwoAddLe : ∀ {d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ),
      twoToInfNorm (X + Y) ≤ twoToInfNorm X + twoToInfNorm Y := by
    intro d X Y
    unfold twoToInfNorm
    apply ciSup_le
    intro m
    calc
      l2VecNorm (rowOf (X + Y) m)
          ≤ l2VecNorm (rowOf X m) + l2VecNorm (rowOf Y m) := by
            exact hL2add (rowOf X m) (rowOf Y m)
      _ ≤ twoToInfNorm X + twoToInfNorm Y :=
            add_le_add (hRowLeSup X m) (hRowLeSup Y m)
  have hTwoSubLe : ∀ {d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ),
      twoToInfNorm (X - Y) ≤ twoToInfNorm X + twoToInfNorm Y := by
    intro d X Y
    unfold twoToInfNorm
    apply ciSup_le
    intro m
    calc
      l2VecNorm (rowOf (X - Y) m)
          ≤ l2VecNorm (rowOf X m) + l2VecNorm (rowOf Y m) := by
            exact hL2sub (rowOf X m) (rowOf Y m)
      _ ≤ twoToInfNorm X + twoToInfNorm Y :=
            add_le_add (hRowLeSup X m) (hRowLeSup Y m)
  have hProj : ∀ m : Fin n,
      Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Um m * (Um m).transpose) ≤
        3 * kappa * l2VecNorm (rowOf (U * H) m) :=
    projection_bound_leave_one_out_f1aeefca n r s hr hsr A hA Astar hAstar gamma
      hdStar hAstarNorm hKappa hDiff
  have hopUstar : Statlib.HighDim.MatrixAnalysis.opNorm Ustar ≤ 1 := by
    let b := sortedEigenvectorBasis Astar hAstar
    let idx : Fin r → Fin n := fun k => ⟨s + k.1, by have hk := k.2; omega⟩
    have hidx : Function.Injective idx := by
      intro k1 k2 h
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp [idx] at hv
      omega
    have horth : Orthonormal ℝ ((⇑b) ∘ idx) := b.orthonormal.comp idx hidx
    apply ContinuousLinearMap.opNorm_le_bound
    · norm_num
    · intro v
      change ‖Matrix.toEuclideanLin Ustar v‖ ≤ 1 * ‖v‖
      have hsum : Matrix.toEuclideanLin Ustar v =
          ∑ k : Fin r, v.ofLp k • b (idx k) := by
        rw [Matrix.toEuclideanLin_apply]
        ext i
        simp [Ustar, eigenBlock, b, idx, Matrix.mulVec, dotProduct, Finset.sum_apply,
          mul_comm]
      have hnormSq : ‖Matrix.toEuclideanLin Ustar v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [hsum]
        have hts := Statlib.StatFoundation.BasicAnalysis.norm_sq_tsum_orthonormal
          (fun k : Fin r => b (idx k)) horth (c := fun k => v.ofLp k)
          Summable.of_finite
        rw [tsum_fintype] at hts
        rw [hts, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      have hnormEq : ‖Matrix.toEuclideanLin Ustar v‖ = ‖v‖ := by
        have hs := congrArg Real.sqrt hnormSq
        simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hs
      rw [hnormEq, one_mul]
  have hopAddLe : ∀ {m d : ℕ} (X Y : Matrix (Fin m) (Fin d) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm (X + Y) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm X +
          Statlib.HighDim.MatrixAnalysis.opNorm Y := by
    intro m d X Y
    apply ContinuousLinearMap.opNorm_le_bound
    · exact add_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg X)
        (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg Y)
    · intro v
      change ‖Matrix.toEuclideanLin (X + Y) v‖ ≤
        (Statlib.HighDim.MatrixAnalysis.opNorm X +
          Statlib.HighDim.MatrixAnalysis.opNorm Y) * ‖v‖
      have hsum : Matrix.toEuclideanLin (X + Y) v =
          Matrix.toEuclideanLin X v + Matrix.toEuclideanLin Y v := by
        ext i
        simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
          Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hsum]
      calc
        ‖Matrix.toEuclideanLin X v + Matrix.toEuclideanLin Y v‖
            ≤ ‖Matrix.toEuclideanLin X v‖ +
                ‖Matrix.toEuclideanLin Y v‖ := norm_add_le _ _
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm X * ‖v‖ +
              Statlib.HighDim.MatrixAnalysis.opNorm Y * ‖v‖ :=
              add_le_add (Statlib.HighDim.MatrixAnalysis.opNorm_vec_le X v)
                (Statlib.HighDim.MatrixAnalysis.opNorm_vec_le Y v)
        _ = (Statlib.HighDim.MatrixAnalysis.opNorm X +
              Statlib.HighDim.MatrixAnalysis.opNorm Y) * ‖v‖ := by ring
  have hopSubLe : ∀ {m d : ℕ} (X Y : Matrix (Fin m) (Fin d) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm (X - Y) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm X +
          Statlib.HighDim.MatrixAnalysis.opNorm Y := by
    intro m d X Y
    apply ContinuousLinearMap.opNorm_le_bound
    · exact add_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg X)
        (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg Y)
    · intro v
      change ‖Matrix.toEuclideanLin (X - Y) v‖ ≤
        (Statlib.HighDim.MatrixAnalysis.opNorm X +
          Statlib.HighDim.MatrixAnalysis.opNorm Y) * ‖v‖
      have hsub : Matrix.toEuclideanLin (X - Y) v =
          Matrix.toEuclideanLin X v - Matrix.toEuclideanLin Y v := by
        ext i
        simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
          Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hsub]
      calc
        ‖Matrix.toEuclideanLin X v - Matrix.toEuclideanLin Y v‖
            ≤ ‖Matrix.toEuclideanLin X v‖ +
                ‖Matrix.toEuclideanLin Y v‖ := norm_sub_le _ _
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm X * ‖v‖ +
              Statlib.HighDim.MatrixAnalysis.opNorm Y * ‖v‖ :=
              add_le_add (Statlib.HighDim.MatrixAnalysis.opNorm_vec_le X v)
                (Statlib.HighDim.MatrixAnalysis.opNorm_vec_le Y v)
        _ = (Statlib.HighDim.MatrixAnalysis.opNorm X +
              Statlib.HighDim.MatrixAnalysis.opNorm Y) * ‖v‖ := by ring
  have hLeaveBound : ∀ m : Fin n,
      Statlib.HighDim.MatrixAnalysis.opNorm (A - leaveOneOut A m) ≤
        2 * twoToInfNorm A := by
    intro m
    apply ContinuousLinearMap.opNorm_le_bound
    · exact mul_nonneg (by norm_num) (hTwoNonneg A)
    · intro x
      change ‖Matrix.toEuclideanLin (A - leaveOneOut A m) x‖ ≤
        (2 * twoToInfNorm A) * ‖x‖
      let rA : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (rowOf A m)
      let e : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun i : Fin n => if i = m then (1 : ℝ) else 0)
      let c : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun i : Fin n => if i = m then (0 : ℝ) else A i m)
      let y : EuclideanSpace ℝ (Fin n) :=
        Matrix.toEuclideanLin (A - leaveOneOut A m) x
      have hy : y = (inner ℝ rA x) • e + (x.ofLp m) • c := by
        dsimp [y]
        ext i
        by_cases hi : i = m
        · subst i
          simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
            leaveOneOut, rA, e, c, PiLp.inner_apply, rowOf]
          apply Finset.sum_congr rfl
          intro j _
          ring
        · have hsym : A i m = A m i := by
            simpa using (hA.apply i m).symm
          simp [hi, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
            leaveOneOut, rA, e, c, PiLp.inner_apply, rowOf]
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single m]
          · simp [hsym, mul_comm]
          · intro j _ hj
            simp [hj]
          · intro h
            simp at h
      have heNorm : ‖e‖ = 1 := by
        dsimp [e]
        rw [EuclideanSpace.norm_eq]
        simp
      have hCoord : |x.ofLp m| ≤ ‖x‖ := by
        have h := abs_real_inner_le_norm e x
        have hEq : inner ℝ e x = x.ofLp m := by
          rw [PiLp.inner_apply]
          simp [e]
        simpa [hEq, heNorm] using h
      have hcSq : ‖c‖ ^ 2 ≤ ‖rA‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        apply Finset.sum_le_sum
        intro i _
        change ‖c.ofLp i‖ ^ 2 ≤ ‖rA.ofLp i‖ ^ 2
        by_cases hi : i = m
        · subst i
          simp [c, rA, rowOf, Real.norm_eq_abs, sq_nonneg]
        · have hsym : A i m = A m i := by
            simpa using (hA.apply i m).symm
          simp [c, rA, rowOf, hi, hsym, Real.norm_eq_abs]
      have hcNorm : ‖c‖ ≤ ‖rA‖ := by
        have hs := Real.sqrt_le_sqrt hcSq
        simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hs
      have hRANorm : ‖rA‖ = l2VecNorm (rowOf A m) := by
        simpa [rA] using (hL2 (rowOf A m)).symm
      have hRASup : ‖rA‖ ≤ twoToInfNorm A := by
        rw [hRANorm]
        exact hRowLeSup A m
      have hInner : |inner ℝ rA x| ≤ twoToInfNorm A * ‖x‖ := by
        calc
          |inner ℝ rA x| ≤ ‖rA‖ * ‖x‖ := abs_real_inner_le_norm rA x
          _ ≤ twoToInfNorm A * ‖x‖ :=
                mul_le_mul_of_nonneg_right hRASup (norm_nonneg x)
      have hcLe : ‖c‖ ≤ twoToInfNorm A := le_trans hcNorm hRASup
      have hyBound : ‖y‖ ≤ (2 * twoToInfNorm A) * ‖x‖ := by
        rw [hy]
        calc
          ‖(inner ℝ rA x) • e + (x.ofLp m) • c‖
              ≤ ‖(inner ℝ rA x) • e‖ + ‖(x.ofLp m) • c‖ := norm_add_le _ _
          _ = |inner ℝ rA x| * ‖e‖ + |x.ofLp m| * ‖c‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = |inner ℝ rA x| + |x.ofLp m| * ‖c‖ := by rw [heNorm, mul_one]
          _ ≤ twoToInfNorm A * ‖x‖ + ‖x‖ * twoToInfNorm A := by
                apply add_le_add hInner
                exact mul_le_mul hCoord hcLe (norm_nonneg c) (norm_nonneg x)
          _ = (2 * twoToInfNorm A) * ‖x‖ := by ring
      simpa [y] using hyBound
  have hUstarLeftInv : Ustar.transpose * Ustar = 1 := by
    let b := sortedEigenvectorBasis Astar hAstar
    let idx : Fin r → Fin n := fun k => ⟨s + k.1, by have hk := k.2; omega⟩
    have hidx : Function.Injective idx := by
      intro k1 k2 h
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp [idx] at hv
      omega
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum_eq : (∑ i : Fin n, Ustar.transpose k i * Ustar i l) =
        inner ℝ (b (idx k)) (b (idx l)) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [Ustar, eigenBlock, b, idx, Matrix.transpose_apply, mul_comm]
    rw [hsum_eq]
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) (idx k) (idx l)
    rw [hinner]
    by_cases hkl : k = l
    · subst l
      simp
    · have hne : idx k ≠ idx l := fun h => hkl (hidx h)
      simp [hkl, hne]
  have hFinRNonempty : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hAbsMinLeMax :
      absEigMin lamStar hsr ≤ absEigMax lamStar hsr := by
    unfold absEigMin absEigMax
    let f : Fin r → ℝ := fun k =>
      |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|
    let k0 : Fin r := ⟨0, by omega⟩
    change (⨅ k : Fin r, f k) ≤ (⨆ k : Fin r, f k)
    exact le_trans
      (ciInf_le (Set.Finite.bddBelow (Set.finite_range f)) k0)
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) k0)
  have hDStarLeAbsMin : dStar ≤ absEigMin lamStar hsr := by
    dsimp [dStar, deltaStar]
    split_ifs <;> simp [min_le_iff]
  have hKappaGe : 1 ≤ kappa := by
    have hmax : dStar ≤ absEigMax lamStar hsr :=
      le_trans hDStarLeAbsMin hAbsMinLeMax
    change 1 ≤ absEigMax lamStar hsr / dStar
    rw [le_div_iff₀ hdStar]
    simpa using hmax
  have hGammaNonneg : 0 ≤ gamma := by
    have hprod : 0 ≤ gamma * dStar :=
      le_trans (hTwoNonneg Astar) hAstarNorm
    nlinarith [hdStar, hprod]
  have hGammaLe32 : gamma ≤ 1 / 32 := by
    have hkg : gamma ≤ kappa * gamma := by
      have h := mul_nonneg (sub_nonneg.mpr hKappaGe) hGammaNonneg
      nlinarith
    nlinarith [hKappa, hkg]
  have hBarLe10 :
      Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) / dStar ≤ 1 / 10 := by
    have h1 : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) / dStar ≤ gamma := by
      rw [div_le_iff₀ hdStar]
      simpa [mul_comm] using hDiff
    linarith
  have hTwoA : twoToInfNorm A ≤ 2 * gamma * dStar := by
    have hdecomp : A = (A - Astar) + Astar := by abel
    have h1 : twoToInfNorm A ≤
        twoToInfNorm (A - Astar) + twoToInfNorm Astar := by
      have h := hTwoAddLe (A - Astar) Astar
      rwa [← hdecomp] at h
    have h2 : twoToInfNorm (A - Astar) ≤ gamma * dStar :=
      le_trans (hTwoOp (A - Astar)) hDiff
    nlinarith [h1, h2, hAstarNorm]
  have hModel2 :=
    PaperProofTasks.job_paper_225a90fc335844d5a48ce223131863dc.Statlib.Imported.paper_225a90fc335844d5a48ce223131863dc
      n r s hr hsr A Astar hA hAstar hdStar hBarLe10
  have hSecond : ∀ m : Fin n,
      l2VecNorm (rowMatMul A m (U * H - Um m * Hm m)) ≤
        3 * kappa * twoToInfNorm A * l2VecNorm (rowOf (U * H) m) := by
    intro m
    let Pdiff : Matrix (Fin n) (Fin n) ℝ :=
      U * U.transpose - Um m * (Um m).transpose
    have hW : U * H - Um m * Hm m = Pdiff * Ustar := by
      dsimp [Pdiff, H, Hm]
      simp only [Matrix.mul_assoc, Matrix.sub_mul]
    rw [hW]
    calc
      l2VecNorm (rowMatMul A m (Pdiff * Ustar))
          ≤ twoToInfNorm A *
              Statlib.HighDim.MatrixAnalysis.opNorm (Pdiff * Ustar) :=
            hrowMul (Pdiff * Ustar) m
      _ ≤ twoToInfNorm A *
            (Statlib.HighDim.MatrixAnalysis.opNorm Pdiff *
              Statlib.HighDim.MatrixAnalysis.opNorm Ustar) :=
            mul_le_mul_of_nonneg_left (hopMul Pdiff Ustar) (hTwoNonneg A)
      _ ≤ twoToInfNorm A *
            (Statlib.HighDim.MatrixAnalysis.opNorm Pdiff * 1) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hopUstar
                (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg Pdiff))
              (hTwoNonneg A)
      _ = twoToInfNorm A * Statlib.HighDim.MatrixAnalysis.opNorm Pdiff := by ring
      _ ≤ twoToInfNorm A *
            (3 * kappa * l2VecNorm (rowOf (U * H) m)) :=
            mul_le_mul_of_nonneg_left (hProj m) (hTwoNonneg A)
      _ = 3 * kappa * twoToInfNorm A *
            l2VecNorm (rowOf (U * H) m) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hProj
  · exact hSecond
  · intro m
    let r0 := l2VecNorm (rowOf (U * H) m)
    let a0 := l2VecNorm (rowMatMul A m Ustar)
    let b0 := l2VecNorm (rowMatMul A m (U * H - Um m * Hm m))
    let c0 := l2VecNorm (rowMatMul A m (Um m * Hm m - Ustar))
    have hcoefNonneg : 0 ≤ 2 / dStar :=
      le_of_lt (div_pos (by norm_num) hdStar)
    have hlin :
        rowMatMul A m ((U * H - Um m * Hm m) + (Um m * Hm m - Ustar)) =
          rowMatMul A m (U * H - Um m * Hm m) +
            rowMatMul A m (Um m * Hm m - Ustar) := by
      funext k
      simp only [rowMatMul, Pi.add_apply, Matrix.add_apply, mul_add,
        Finset.sum_add_distrib]
    have htri : l2VecNorm (rowMatMul A m (U * H - Ustar)) ≤ b0 + c0 := by
      have hdecompW : U * H - Ustar =
          (U * H - Um m * Hm m) + (Um m * Hm m - Ustar) := by abel
      rw [hdecompW, hlin]
      exact hL2add (rowMatMul A m (U * H - Um m * Hm m))
        (rowMatMul A m (Um m * Hm m - Ustar))
    have hA8 := (hModel2 m).1
    have hcore0 : r0 ≤ (2 / dStar) * (a0 + (b0 + c0)) := by
      calc
        r0 ≤ (2 / dStar) *
              (a0 + l2VecNorm (rowMatMul A m (U * H - Ustar))) := hA8
        _ ≤ (2 / dStar) * (a0 + (b0 + c0)) :=
              mul_le_mul_of_nonneg_left (by linarith [htri]) hcoefNonneg
    have hbBound : b0 ≤ (dStar / 4) * r0 := by
      have hkappaNonneg : 0 ≤ 3 * kappa := by linarith [hKappaGe]
      have hTwoBound : 3 * kappa * twoToInfNorm A ≤
          3 * kappa * (2 * gamma * dStar) :=
        mul_le_mul_of_nonneg_left hTwoA hkappaNonneg
      have hkappaGamma6 : 6 * (kappa * gamma) ≤ 1 / 4 := by
        nlinarith [hKappa]
      have hcoeffBound : 3 * kappa * (2 * gamma * dStar) ≤ dStar / 4 := by
        have hmul := mul_le_mul_of_nonneg_right hkappaGamma6 (le_of_lt hdStar)
        nlinarith [hmul]
      have hr0Nonneg : 0 ≤ r0 := by
        dsimp [r0, l2VecNorm]
        exact Real.sqrt_nonneg _
      calc
        b0 = l2VecNorm (rowMatMul A m (U * H - Um m * Hm m)) := rfl
        _ ≤ 3 * kappa * twoToInfNorm A * r0 := hSecond m
        _ ≤ (3 * kappa * (2 * gamma * dStar)) * r0 :=
              mul_le_mul_of_nonneg_right hTwoBound hr0Nonneg
        _ ≤ (dStar / 4) * r0 :=
              mul_le_mul_of_nonneg_right hcoeffBound hr0Nonneg
    have hcore1 : r0 ≤
        (2 / dStar) * (a0 + ((dStar / 4) * r0 + c0)) := by
      calc
        r0 ≤ (2 / dStar) * (a0 + (b0 + c0)) := hcore0
        _ ≤ (2 / dStar) * (a0 + ((dStar / 4) * r0 + c0)) :=
              mul_le_mul_of_nonneg_left (by linarith [hbBound]) hcoefNonneg
    have hcore2 : r0 ≤ (2 / dStar) * (a0 + c0) + (1 / 2) * r0 := by
      calc
        r0 ≤ (2 / dStar) * (a0 + ((dStar / 4) * r0 + c0)) := hcore1
        _ = (2 / dStar) * (a0 + c0) + (1 / 2) * r0 := by
              field_simp [ne_of_gt hdStar]
              ring
    have hhalf : r0 / 2 ≤ (2 / dStar) * (a0 + c0) := by
      linarith [hcore2]
    calc
      l2VecNorm (rowOf (U * H) m) = r0 := rfl
      _ = 2 * (r0 / 2) := by ring
      _ ≤ 2 * ((2 / dStar) * (a0 + c0)) :=
            mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ = (4 / dStar) * (a0 + c0) := by ring
  · apply ciSup_le
    intro m
    have hAmBound :
        Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar) ≤
          5 * gamma * dStar := by
      have hleave4 :
          Statlib.HighDim.MatrixAnalysis.opNorm (A - leaveOneOut A m) ≤
            4 * gamma * dStar := by
        calc
          Statlib.HighDim.MatrixAnalysis.opNorm (A - leaveOneOut A m)
              ≤ 2 * twoToInfNorm A := hLeaveBound m
          _ ≤ 2 * (2 * gamma * dStar) := by
                exact mul_le_mul_of_nonneg_left hTwoA (by norm_num)
          _ = 4 * gamma * dStar := by ring
      have hdecomp : leaveOneOut A m - Astar =
          (A - Astar) - (A - leaveOneOut A m) := by abel
      calc
        Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar)
            ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) +
                Statlib.HighDim.MatrixAnalysis.opNorm (A - leaveOneOut A m) := by
              rw [hdecomp]
              exact hopSubLe (A - Astar) (A - leaveOneOut A m)
        _ ≤ gamma * dStar + 4 * gamma * dStar :=
              add_le_add hDiff hleave4
        _ = 5 * gamma * dStar := by ring
    have hbarLe :
        Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar) / dStar ≤
          5 * gamma := by
      rw [div_le_iff₀ hdStar]
      simpa [mul_assoc] using hAmBound
    have hbarNonneg :
        0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar) / dStar :=
      div_nonneg
        (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (leaveOneOut A m - Astar))
        (le_of_lt hdStar)
    have hbarLt1 :
        Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar) / dStar < 1 := by
      nlinarith [hbarLe, hGammaLe32]
    have hE1 :=
      PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported.paper_99fddf7cdaad4b2ba4272d2cb97513ec
        n r s hr hsr (leaveOneOut A m) Astar
        (leaveOneOut_isHermitian A hA m) hAstar hdStar
    have hprojChain :
        Statlib.HighDim.MatrixAnalysis.opNorm
            (Um m * (Um m).transpose - Ustar * Ustar.transpose) ≤
          (Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar) / dStar) /
            (1 - Statlib.HighDim.MatrixAnalysis.opNorm
              (leaveOneOut A m - Astar) / dStar) := by
      have hE1proj := hE1.2.1 hbarLt1
      exact le_trans hE1proj.2.1 hE1proj.2.2.1
    have hfrac :
        (Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar) / dStar) /
            (1 - Statlib.HighDim.MatrixAnalysis.opNorm
              (leaveOneOut A m - Astar) / dStar) ≤
          6 * gamma := by
      have hdenPos : 0 < 1 -
          Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar) / dStar := by
        linarith
      rw [div_le_iff₀ hdenPos]
      have hprod : gamma *
          (Statlib.HighDim.MatrixAnalysis.opNorm (leaveOneOut A m - Astar) / dStar) ≤
          gamma * (5 * gamma) :=
        mul_le_mul_of_nonneg_left hbarLe hGammaNonneg
      have hg2 : gamma * gamma ≤ gamma * (1 / 32) :=
        mul_le_mul_of_nonneg_left hGammaLe32 hGammaNonneg
      nlinarith [hbarLe, hGammaNonneg, hGammaLe32, hprod, hg2]
    have hUstarProj : Ustar * Ustar.transpose * Ustar = Ustar := by
      rw [Matrix.mul_assoc, hUstarLeftInv, Matrix.mul_one]
    have hW4 : Um m * Hm m - Ustar =
        (Um m * (Um m).transpose - Ustar * Ustar.transpose) * Ustar := by
      calc
        Um m * Hm m - Ustar =
            Um m * (Um m).transpose * Ustar - Ustar := by
              dsimp [Hm]
              rw [← Matrix.mul_assoc]
        _ = Um m * (Um m).transpose * Ustar -
              (Ustar * Ustar.transpose) * Ustar :=
              congrArg
                (fun Z => Um m * (Um m).transpose * Ustar - Z)
                hUstarProj.symm
        _ = (Um m * (Um m).transpose - Ustar * Ustar.transpose) * Ustar := by
              rw [← Matrix.sub_mul]
    rw [hW4]
    calc
      Statlib.HighDim.MatrixAnalysis.opNorm
          ((Um m * (Um m).transpose - Ustar * Ustar.transpose) * Ustar)
          ≤ Statlib.HighDim.MatrixAnalysis.opNorm
                (Um m * (Um m).transpose - Ustar * Ustar.transpose) *
              Statlib.HighDim.MatrixAnalysis.opNorm Ustar :=
            hopMul (Um m * (Um m).transpose - Ustar * Ustar.transpose) Ustar
      _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm
              (Um m * (Um m).transpose - Ustar * Ustar.transpose) * 1 := by
            exact mul_le_mul_of_nonneg_left hopUstar
              (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg
                (Um m * (Um m).transpose - Ustar * Ustar.transpose))
      _ = Statlib.HighDim.MatrixAnalysis.opNorm
              (Um m * (Um m).transpose - Ustar * Ustar.transpose) := by ring
      _ ≤ (Statlib.HighDim.MatrixAnalysis.opNorm
              (leaveOneOut A m - Astar) / dStar) /
            (1 - Statlib.HighDim.MatrixAnalysis.opNorm
              (leaveOneOut A m - Astar) / dStar) := hprojChain
      _ ≤ 6 * gamma := hfrac
  · apply ciSup_le
    intro m
    have hopNeg : ∀ {a d : ℕ} (X : Matrix (Fin a) (Fin d) ℝ),
        Statlib.HighDim.MatrixAnalysis.opNorm (-X) =
          Statlib.HighDim.MatrixAnalysis.opNorm X := by
      intro a d X
      apply le_antisymm
      · apply ContinuousLinearMap.opNorm_le_bound
        · exact Statlib.HighDim.MatrixAnalysis.opNorm_nonneg X
        · intro v
          change ‖Matrix.toEuclideanLin (-X) v‖ ≤
            Statlib.HighDim.MatrixAnalysis.opNorm X * ‖v‖
          have hneg : Matrix.toEuclideanLin (-X) v =
              -Matrix.toEuclideanLin X v := by
            ext i
            simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
              Matrix.neg_apply]
          rw [hneg, norm_neg]
          exact Statlib.HighDim.MatrixAnalysis.opNorm_vec_le X v
      · have h := ContinuousLinearMap.opNorm_le_bound
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (-(-X))))
            (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (-X)) (by
              intro v
              change ‖Matrix.toEuclideanLin (-(-X)) v‖ ≤
                Statlib.HighDim.MatrixAnalysis.opNorm (-X) * ‖v‖
              have hneg : Matrix.toEuclideanLin (-(-X)) v =
                  -Matrix.toEuclideanLin (-X) v := by
                ext i
                simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
                  Matrix.neg_apply]
              rw [hneg, norm_neg]
              exact Statlib.HighDim.MatrixAnalysis.opNorm_vec_le (-X) v)
        simpa using h
    have hWmEq : Um m * Hm m - U * H =
        (Um m * (Um m).transpose - U * U.transpose) * Ustar := by
      dsimp [H, Hm]
      simp only [Matrix.mul_assoc, Matrix.sub_mul]
    have hWmBound :
        twoToInfNorm (Um m * Hm m - U * H) ≤
          3 * kappa * twoToInfNorm (U * H) := by
      calc
        twoToInfNorm (Um m * Hm m - U * H)
            ≤ Statlib.HighDim.MatrixAnalysis.opNorm
                (Um m * Hm m - U * H) := hTwoOp _
        _ = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Um m * (Um m).transpose - U * U.transpose) * Ustar) := by
              rw [hWmEq]
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm
                (Um m * (Um m).transpose - U * U.transpose) *
              Statlib.HighDim.MatrixAnalysis.opNorm Ustar :=
              hopMul (Um m * (Um m).transpose - U * U.transpose) Ustar
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm
                (Um m * (Um m).transpose - U * U.transpose) * 1 := by
              exact mul_le_mul_of_nonneg_left hopUstar
                (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg
                  (Um m * (Um m).transpose - U * U.transpose))
        _ = Statlib.HighDim.MatrixAnalysis.opNorm
                (Um m * (Um m).transpose - U * U.transpose) := by ring
        _ = Statlib.HighDim.MatrixAnalysis.opNorm
                (-(U * U.transpose - Um m * (Um m).transpose)) := by
              congr 1
              abel
        _ = Statlib.HighDim.MatrixAnalysis.opNorm
                (U * U.transpose - Um m * (Um m).transpose) := by
              rw [hopNeg]
        _ ≤ 3 * kappa * l2VecNorm (rowOf (U * H) m) := hProj m
        _ ≤ 3 * kappa * twoToInfNorm (U * H) := by
              exact mul_le_mul_of_nonneg_left (hRowLeSup (U * H) m)
                (by linarith [hKappaGe])
    have hdecomp5 : Um m * Hm m - Ustar =
        (Um m * Hm m - U * H) + (U * H - Ustar) := by abel
    calc
      twoToInfNorm (Um m * Hm m - Ustar)
          ≤ twoToInfNorm (Um m * Hm m - U * H) +
              twoToInfNorm (U * H - Ustar) := by
            rw [hdecomp5]
            exact hTwoAddLe (Um m * Hm m - U * H) (U * H - Ustar)
      _ ≤ 3 * kappa * twoToInfNorm (U * H) +
            (twoToInfNorm (U * H) + twoToInfNorm Ustar) := by
            exact add_le_add hWmBound (hTwoSubLe (U * H) Ustar)
      _ ≤ 4 * kappa * twoToInfNorm (U * H) + twoToInfNorm Ustar := by
            have hcoef : 3 * kappa + 1 ≤ 4 * kappa := by
              linarith [hKappaGe]
            have hmul := mul_le_mul_of_nonneg_right hcoef
              (hTwoNonneg (U * H))
            linarith
  /- @proof-region region.root.8ab0d06093c4 end -/

end Statlib.Imported

-- Paper root revision f960826c-ef22-4ee2-83eb-e5867e244e3c

