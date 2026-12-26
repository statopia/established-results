import Lean
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Vocabulary
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.ProvedNodes
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Base

namespace PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

theorem paper_99fddf7cdaad4b2ba4272d2cb97513ec
    (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian) :
    let lam : Fin n → ℝ := sortedEigenvalues A hA
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let Lam : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lam hsr
    let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let dStar : ℝ := deltaStar lamStar hr hsr
    (0 < dStar) →
    let barGamma : ℝ :=
      Statlib.HighDim.MatrixAnalysis.opNorm E / dStar
    (Statlib.HighDim.MatrixAnalysis.opNorm H ≤ 1) ∧
    (barGamma < (1 : ℝ) →
      Real.sqrt
          (Statlib.HighDim.MatrixAnalysis.opNorm (H - matrixSign H)) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Ustar * Ustar.transpose) ∧
      Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Ustar * Ustar.transpose) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
          ((1 - barGamma) * dStar) ∧
      Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
          ((1 - barGamma) * dStar) ≤
        barGamma / (1 - barGamma) ∧
      Statlib.HighDim.MatrixAnalysis.opNorm (Lam * H - H * Lam) ≤
        2 * Statlib.HighDim.MatrixAnalysis.opNorm E) ∧
    (barGamma < (1 : ℝ) / 2 →
      Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ ≤
        (1 - barGamma) ^ 2 / (1 - 2 * barGamma) ∧
      ∀ m : Fin n,
        l2VecNorm (fun j : Fin r => ∑ k : Fin r,
            U m k * (H * Lam - Lam * H) k j) ≤
          (2 * (1 - barGamma) ^ 2 / (1 - 2 * barGamma)) *
            Statlib.HighDim.MatrixAnalysis.opNorm E *
              l2VecNorm (fun j : Fin r => (U * H) m j))
:= by
  /- @proof-region region.root.12730f2bcd9f begin -/
  dsimp only
  intro hStar
  set barGamma : ℝ :=
    Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
      deltaStar (sortedEigenvalues Astar hAstar) hr hsr with hbarGamma
  have horthBlock (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
      (eigenBlock B hB hsr).transpose * eigenBlock B hB hsr =
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, eigenBlock, Matrix.of_apply,
      Matrix.one_apply]
    rw [← Statlib.HighDim.Vocabulary.inner_eq_sum]
    have hidx :
        ((⟨s + k.1, by have hk := k.2; omega⟩ : Fin n) =
            ⟨s + l.1, by have hl := l.2; omega⟩) ↔ k = l := by
      constructor
      · intro h
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
      · intro h
        subst h
        rfl
    simp [OrthonormalBasis.inner_eq_ite, hidx]
  have hUgram :
      (eigenBlock A hA hsr).transpose * eigenBlock A hA hsr =
        (1 : Matrix (Fin r) (Fin r) ℝ) := horthBlock A hA
  have hUstarg :
      (eigenBlock Astar hAstar hsr).transpose * eigenBlock Astar hAstar hsr =
        (1 : Matrix (Fin r) (Fin r) ℝ) := horthBlock Astar hAstar
  refine ⟨?_, ?_⟩
  · have hopNorm_le_of_vec_le {m n : ℕ}
        (X : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
        (hX : ∀ v : EuclideanSpace ℝ (Fin n),
          ‖(Matrix.toEuclideanLin X) v‖ ≤ C * ‖v‖) :
        Statlib.HighDim.MatrixAnalysis.opNorm X ≤ C := by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 X, Matrix.l2_opNorm_def X]
      apply ContinuousLinearMap.opNorm_le_bound
      · exact hC
      · intro v
        simpa using hX v
    have hopNorm_mul_le {m n p : ℕ}
        (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin p) ℝ) :
        Statlib.HighDim.MatrixAnalysis.opNorm (X * Y) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm X *
            Statlib.HighDim.MatrixAnalysis.opNorm Y := by
      apply hopNorm_le_of_vec_le _
        (mul_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg X)
          (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg Y))
      intro v
      have hlin :
          (Matrix.toEuclideanLin (X * Y)) v =
            (Matrix.toEuclideanLin X) ((Matrix.toEuclideanLin Y) v) := by
        rw [Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul]
        rfl
      rw [hlin]
      calc
        ‖(Matrix.toEuclideanLin X) ((Matrix.toEuclideanLin Y) v)‖ ≤
            Statlib.HighDim.MatrixAnalysis.opNorm X *
              ‖(Matrix.toEuclideanLin Y) v‖ :=
          Statlib.HighDim.MatrixAnalysis.opNorm_vec_le X _
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm X *
              (Statlib.HighDim.MatrixAnalysis.opNorm Y * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (Statlib.HighDim.MatrixAnalysis.opNorm_vec_le Y v)
            (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg X)
        _ = (Statlib.HighDim.MatrixAnalysis.opNorm X *
              Statlib.HighDim.MatrixAnalysis.opNorm Y) * ‖v‖ := by ring
    have hOneOp_le :
        Statlib.HighDim.MatrixAnalysis.opNorm
          (1 : Matrix (Fin r) (Fin r) ℝ) ≤ 1 := by
      apply hopNorm_le_of_vec_le _ (by norm_num)
      intro v
      have hlin :
          (Matrix.toEuclideanLin (1 : Matrix (Fin r) (Fin r) ℝ)) v = v := by
        simp [Matrix.toEuclideanLin]
      rw [hlin]
      simp
    have hconjTranspose_eq_transpose
        (X : Matrix (Fin n) (Fin r) ℝ) :
        X.conjTranspose = X.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hUsq :=
      Matrix.l2_opNorm_conjTranspose_mul_self (eigenBlock A hA hsr)
    simp only [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2] at hUsq
    rw [hconjTranspose_eq_transpose, hUgram] at hUsq
    have hUop_le :
        Statlib.HighDim.MatrixAnalysis.opNorm (eigenBlock A hA hsr) ≤ 1 := by
      have hmul : Statlib.HighDim.MatrixAnalysis.opNorm (eigenBlock A hA hsr) *
          Statlib.HighDim.MatrixAnalysis.opNorm (eigenBlock A hA hsr) ≤ 1 := by
        rw [← hUsq]
        exact hOneOp_le
      nlinarith [Statlib.HighDim.MatrixAnalysis.opNorm_nonneg
        (eigenBlock A hA hsr)]
    have hUstarsq :=
      Matrix.l2_opNorm_conjTranspose_mul_self (eigenBlock Astar hAstar hsr)
    simp only [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2] at hUstarsq
    rw [hconjTranspose_eq_transpose, hUstarg] at hUstarsq
    have hUstarop_le :
        Statlib.HighDim.MatrixAnalysis.opNorm
          (eigenBlock Astar hAstar hsr) ≤ 1 := by
      have hmul : Statlib.HighDim.MatrixAnalysis.opNorm
            (eigenBlock Astar hAstar hsr) *
          Statlib.HighDim.MatrixAnalysis.opNorm
            (eigenBlock Astar hAstar hsr) ≤ 1 := by
        rw [← hUstarsq]
        exact hOneOp_le
      nlinarith [Statlib.HighDim.MatrixAnalysis.opNorm_nonneg
        (eigenBlock Astar hAstar hsr)]
    have hmul :=
      hopNorm_mul_le (eigenBlock A hA hsr).transpose (eigenBlock Astar hAstar hsr)
    have htrans :
        Statlib.HighDim.MatrixAnalysis.opNorm
            (eigenBlock A hA hsr).transpose =
          Statlib.HighDim.MatrixAnalysis.opNorm (eigenBlock A hA hsr) :=
      Statlib.HighDim.MatrixAnalysis.opNorm_transpose _
    calc
      Statlib.HighDim.MatrixAnalysis.opNorm
          ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm
              (eigenBlock A hA hsr).transpose *
            Statlib.HighDim.MatrixAnalysis.opNorm
              (eigenBlock Astar hAstar hsr) := hmul
      _ ≤ 1 * 1 := by
        rw [htrans]
        exact mul_le_mul hUop_le hUstarop_le
          (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _) (by norm_num)
      _ = 1 := by ring
  · refine ⟨?_, ?_⟩
    · intro hGamma1
      have hchain :=
        matrix_sign_spectral_chain_b7a28972 n r s hr hsr A Astar hA hAstar hStar hGamma1
      rcases hchain with ⟨_, _, hstep1, hstep2, hstep3⟩
      refine ⟨hstep1, hstep2, hstep3, ?_⟩
      exact commutator_norm_bound_5ece6fe6 n r s hr hsr A Astar hA hAstar
    · intro hGammaHalf
      have hGamma1 : barGamma < 1 := by linarith
      have hchain :=
        matrix_sign_spectral_chain_b7a28972 n r s hr hsr A Astar hA hAstar hStar hGamma1
      rcases hchain with ⟨hSleft, hSright, hstep1, hstep2, hstep3⟩
      have hsqrt_le :
          Real.sqrt
            (Statlib.HighDim.MatrixAnalysis.opNorm
              ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr - matrixSign
                ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr))) ≤
            barGamma / (1 - barGamma) := by
        exact le_trans (le_trans hstep1 hstep2) hstep3
      have hg0 : 0 ≤ barGamma := by
        rw [hbarGamma]
        exact div_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (A - Astar))
          (le_of_lt hStar)
      have hdenpos : 0 < 1 - barGamma := by linarith
      have hratio0 : 0 ≤ barGamma / (1 - barGamma) :=
        div_nonneg hg0 (le_of_lt hdenpos)
      have hratio1 : barGamma / (1 - barGamma) < 1 := by
        rw [div_lt_one hdenpos]
        linarith
      let d : ℝ := (barGamma / (1 - barGamma)) ^ 2
      have hd0 : 0 ≤ d := by positivity
      have hd1 : d < 1 := by
        dsimp [d]
        nlinarith [hratio0, hratio1]
      have hclose :
          Statlib.HighDim.MatrixAnalysis.opNorm
            ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr - matrixSign
              ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)) ≤ d := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
        have hsqsqrt :
            (Real.sqrt
              (Statlib.HighDim.MatrixAnalysis.opNorm
                ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr - matrixSign
                  ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)))) ^ 2 =
              Statlib.HighDim.MatrixAnalysis.opNorm
                ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr - matrixSign
                  ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)) :=
          Real.sq_sqrt (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _)
        dsimp [d]
        nlinarith
      have hinv :=
        orthogonal_reference_inverse_bound_d2a364b3 r hr
          ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)
          (matrixSign ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr))
          ⟨hSleft, hSright⟩ d hd0 hd1 hclose
      rcases hinv with ⟨hUnitH, hInvBound⟩
      have hden2pos : 0 < 1 - 2 * barGamma := by linarith
      have hInvBound' :
          Statlib.HighDim.MatrixAnalysis.opNorm
            ((eigenBlock A hA hsr).transpose * eigenBlock Astar hAstar hsr)⁻¹ ≤
            (1 - barGamma) ^ 2 / (1 - 2 * barGamma) := by
        refine le_trans hInvBound ?_
        have h1d : 1 - d = (1 - 2 * barGamma) / (1 - barGamma) ^ 2 := by
          dsimp [d]
          field_simp [hdenpos.ne']
          ring
        rw [h1d, one_div_div]
      refine ⟨hInvBound', ?_⟩
      intro m
      have hl2_eq (v : Fin r → ℝ) :
          l2VecNorm v = ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ := by
        rw [l2VecNorm]
        have h :=
          Statlib.HighDim.Geometry.l2NormSq_sub_toEuclidean_eq_norm_sq v
            (fun _ : Fin r => (0 : ℝ))
        have hzero :
            Statlib.HighDim.Vocabulary.toEuclidean (fun _ : Fin r => (0 : ℝ)) = 0 := by
          ext i
          simp [Statlib.HighDim.Vocabulary.toEuclidean]
        have h' :
            Statlib.HighDim.Vocabulary.l2NormSq v =
              ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ ^ 2 := by
          rw [hzero, sub_zero] at h
          simpa using h
        rw [h', Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hrow_bound (x : Fin r → ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
          l2VecNorm (fun j : Fin r => ∑ k : Fin r, x k * M k j) ≤
            l2VecNorm x * Statlib.HighDim.MatrixAnalysis.opNorm M := by
        rw [hl2_eq, hl2_eq]
        have happly :
            Statlib.HighDim.Vocabulary.toEuclidean
              (fun j : Fin r => ∑ k : Fin r, x k * M k j) =
            (Matrix.toEuclideanLin M.transpose)
              (Statlib.HighDim.Vocabulary.toEuclidean x) := by
          ext j
          simp [Statlib.HighDim.Vocabulary.toEuclidean, Matrix.toEuclideanLin,
            Matrix.mulVec, Matrix.transpose, dotProduct, mul_comm]
        rw [happly]
        calc
          ‖(Matrix.toEuclideanLin M.transpose)
              (Statlib.HighDim.Vocabulary.toEuclidean x)‖ ≤
              Statlib.HighDim.MatrixAnalysis.opNorm M *
                ‖Statlib.HighDim.Vocabulary.toEuclidean x‖ :=
            Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le M
              (Statlib.HighDim.Vocabulary.toEuclidean x)
          _ = ‖Statlib.HighDim.Vocabulary.toEuclidean x‖ *
              Statlib.HighDim.MatrixAnalysis.opNorm M := by ring
      let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
      let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
      let Lam : Matrix (Fin r) (Fin r) ℝ :=
        eigenBlockDiag (sortedEigenvalues A hA) hsr
      let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
      let N : Matrix (Fin r) (Fin r) ℝ := H * Lam - Lam * H
      have hdetUnit : IsUnit H.det :=
        (Matrix.isUnit_iff_isUnit_det H).mp hUnitH
      have hHinv : H * H⁻¹ = (1 : Matrix (Fin r) (Fin r) ℝ) :=
        Matrix.mul_nonsing_inv H hdetUnit
      have hNnorm :
          Statlib.HighDim.MatrixAnalysis.opNorm N ≤
            2 * Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) := by
        have hcomm :=
          commutator_norm_bound_5ece6fe6 n r s hr hsr A Astar hA hAstar
        have hneg : N = -(Lam * H - H * Lam) := by
          dsimp [N]
          abel
        calc
          Statlib.HighDim.MatrixAnalysis.opNorm N =
              Statlib.HighDim.MatrixAnalysis.opNorm (Lam * H - H * Lam) := by
            rw [hneg, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
              Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, norm_neg]
          _ ≤ 2 * Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) := hcomm
      have hleft :
          (fun j : Fin r => ∑ k : Fin r, U m k * N k j) =
            (fun j : Fin r => ∑ k : Fin r, (U * H * H⁻¹) m k * N k j) := by
        have hmat : U * N = (U * H * H⁻¹) * N := by
          dsimp [N]
          simp only [Matrix.mul_assoc, hHinv, Matrix.one_mul]
        funext j
        rw [← Matrix.mul_apply, ← Matrix.mul_apply, hmat]
      have hstep :
          l2VecNorm (fun j : Fin r => ∑ k : Fin r, (U * H * H⁻¹) m k * N k j) ≤
            (l2VecNorm (fun j : Fin r => (U * H) m j) *
                Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹) *
              Statlib.HighDim.MatrixAnalysis.opNorm N := by
        have hx1 :
            (fun k : Fin r => (U * H * H⁻¹) m k) =
              (fun k : Fin r => ∑ j : Fin r, (U * H) m j * H⁻¹ j k) := by
          funext k
          simp [Matrix.mul_apply]
        calc
          l2VecNorm (fun j : Fin r => ∑ k : Fin r, (U * H * H⁻¹) m k * N k j) ≤
              l2VecNorm (fun k : Fin r => (U * H * H⁻¹) m k) *
                Statlib.HighDim.MatrixAnalysis.opNorm N := hrow_bound _ N
          _ = l2VecNorm
                (fun j : Fin r => ∑ k : Fin r, (U * H) m k * H⁻¹ k j) *
                Statlib.HighDim.MatrixAnalysis.opNorm N := by rw [hx1]
          _ ≤ (l2VecNorm (fun j : Fin r => (U * H) m j) *
                  Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹) *
                Statlib.HighDim.MatrixAnalysis.opNorm N := by
            exact mul_le_mul_of_nonneg_right
              (hrow_bound (fun j : Fin r => (U * H) m j) H⁻¹)
              (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg N)
      have hA0 : 0 ≤ (1 - barGamma) ^ 2 / (1 - 2 * barGamma) :=
        div_nonneg (sq_nonneg _) (le_of_lt hden2pos)
      have hprod :=
        mul_le_mul hInvBound' hNnorm
          (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg N) hA0
      have hl20 :
          0 ≤ l2VecNorm (fun j : Fin r => (U * H) m j) :=
        Real.sqrt_nonneg _
      have hfinalprod := mul_le_mul_of_nonneg_left hprod hl20
      calc
        l2VecNorm (fun j : Fin r => ∑ k : Fin r, U m k * N k j)
            = l2VecNorm
                (fun j : Fin r => ∑ k : Fin r, (U * H * H⁻¹) m k * N k j) := by
          rw [hleft]
        _ ≤ (l2VecNorm (fun j : Fin r => (U * H) m j) *
                Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹) *
              Statlib.HighDim.MatrixAnalysis.opNorm N := hstep
        _ = l2VecNorm (fun j : Fin r => (U * H) m j) *
              (Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ *
                Statlib.HighDim.MatrixAnalysis.opNorm N) := by ring
        _ ≤ l2VecNorm (fun j : Fin r => (U * H) m j) *
              ((1 - barGamma) ^ 2 / (1 - 2 * barGamma) *
                (2 * Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar))) :=
          hfinalprod
        _ = (2 * (1 - barGamma) ^ 2 / (1 - 2 * barGamma)) *
              Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) *
              l2VecNorm (fun j : Fin r => (U * H) m j) := by ring
  /- @proof-region region.root.12730f2bcd9f end -/

end Statlib.Imported
-- Main formalization revision ab01cd5ff41bbf2b13f00c1a

-- Main formalization revision ab01cd5ff41bbf2b13f00c1ac83a23fdc05a15061c06123f8761e6aebada8d76

