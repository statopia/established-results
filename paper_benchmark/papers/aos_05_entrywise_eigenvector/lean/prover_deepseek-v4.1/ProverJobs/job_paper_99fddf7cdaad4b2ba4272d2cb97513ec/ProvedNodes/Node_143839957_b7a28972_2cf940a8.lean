import Lean
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Vocabulary
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Base
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.ExternalNodes.Node_103826e30030eda123b2
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported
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
theorem matrix_sign_spectral_chain_b7a28972 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian),
    let lam : Fin n → ℝ := sortedEigenvalues A hA
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let dStar : ℝ := deltaStar lamStar hr hsr
    (0 < dStar) →
    let gamma : ℝ := Statlib.HighDim.MatrixAnalysis.opNorm E / dStar
    (gamma < 1) →
    let S : Matrix (Fin r) (Fin r) ℝ := matrixSign H
    S.transpose * S = 1 ∧ S * S.transpose = 1 ∧
      Real.sqrt (Statlib.HighDim.MatrixAnalysis.opNorm (H - S)) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Ustar * Ustar.transpose) ∧
      Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Ustar * Ustar.transpose) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
          ((1 - gamma) * dStar) ∧
      Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
          ((1 - gamma) * dStar) ≤
        gamma / (1 - gamma) := by
  /- @proof-region region.target-node.session.ae8ebedb779567bf begin -/
  intro n r s hr hsr A Astar hA hAstar
  dsimp only
  intro hdStar hgamma
  let dStar : ℝ := deltaStar (sortedEigenvalues Astar hAstar) hr hsr
  let gamma : ℝ := Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) / dStar
  let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
  let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
  let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
  let S : Matrix (Fin r) (Fin r) ℝ := matrixSign H
  have hdStar' : 0 < dStar := hdStar
  have hgamma' : gamma < 1 := hgamma
  have hU : (eigenBlock A hA hsr).transpose * eigenBlock A hA hsr = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eigenBlock,
      Matrix.of_apply]
    let bi := (sortedEigenvectorBasis A hA) (⟨s + i.1, by omega⟩ : Fin n)
    let bj := (sortedEigenvectorBasis A hA) (⟨s + j.1, by omega⟩ : Fin n)
    change (∑ x, bi.ofLp x * bj.ofLp x) = (if i = j then 1 else 0)
    have horth := (sortedEigenvectorBasis A hA).orthonormal
    have hsum : (∑ x, bi.ofLp x * bj.ofLp x) = inner ℝ bj bi := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_comm]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      have hnorm := horth.norm_eq_one (⟨s + i.1, by omega⟩ : Fin n)
      rw [real_inner_self_eq_norm_sq, hnorm, if_pos rfl]
      norm_num
    · have hne : (⟨s + i.1, by omega⟩ : Fin n) ≠ ⟨s + j.1, by omega⟩ := by
        intro h
        apply hij
        apply Fin.ext
        have hval : (⟨s + i.1, by omega⟩ : Fin n).1 = (⟨s + j.1, by omega⟩ : Fin n).1 :=
          congrArg Fin.val h
        simp only at hval
        omega
      rw [horth.inner_eq_zero hne.symm, if_neg hij]
  have hUstar : (eigenBlock Astar hAstar hsr).transpose * eigenBlock Astar hAstar hsr = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eigenBlock,
      Matrix.of_apply]
    let bi := (sortedEigenvectorBasis Astar hAstar) (⟨s + i.1, by omega⟩ : Fin n)
    let bj := (sortedEigenvectorBasis Astar hAstar) (⟨s + j.1, by omega⟩ : Fin n)
    change (∑ x, bi.ofLp x * bj.ofLp x) = (if i = j then 1 else 0)
    have horth := (sortedEigenvectorBasis Astar hAstar).orthonormal
    have hsum : (∑ x, bi.ofLp x * bj.ofLp x) = inner ℝ bj bi := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_comm]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      have hnorm := horth.norm_eq_one (⟨s + i.1, by omega⟩ : Fin n)
      rw [real_inner_self_eq_norm_sq, hnorm, if_pos rfl]
      norm_num
    · have hne : (⟨s + i.1, by omega⟩ : Fin n) ≠ ⟨s + j.1, by omega⟩ := by
        intro h
        apply hij
        apply Fin.ext
        have hval : (⟨s + i.1, by omega⟩ : Fin n).1 = (⟨s + j.1, by omega⟩ : Fin n).1 :=
          congrArg Fin.val h
        simp only at hval
        omega
      rw [horth.inner_eq_zero hne.symm, if_neg hij]
  have hOneMinusGammaPos : 0 < 1 - gamma := by linarith
  have hSorth : S.transpose * S = 1 ∧ S * S.transpose = 1 := by
    dsimp only [S]
    unfold matrixSign
    dsimp only
    generalize Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists H) = sv
    rcases sv with ⟨U0, V0, Sigma0, hU0, hV0, hdiag0, hnonneg0, heq0⟩
    simp_all only [Matrix.transpose_mul, Matrix.transpose_transpose]
    constructor
    · have hVright : V0 * V0.transpose = 1 := mul_eq_one_comm.mp hV0
      rw [Matrix.mul_assoc V0 U0.transpose (U0 * V0.transpose),
        ← Matrix.mul_assoc U0.transpose U0 V0.transpose, hU0]
      simpa using hVright
    · have hUright : U0 * U0.transpose = 1 := mul_eq_one_comm.mp hU0
      rw [Matrix.mul_assoc U0 V0.transpose (V0 * U0.transpose),
        ← Matrix.mul_assoc V0.transpose V0 U0.transpose, hV0]
      simpa using hUright
  have hU' : U.transpose * U = 1 := hU
  have hUstar' : Ustar.transpose * Ustar = 1 := hUstar
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hopOne : Statlib.HighDim.MatrixAnalysis.opNorm
      (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
    have hCLM : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)).toFun
        (1 : Matrix (Fin r) (Fin r) ℝ) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)).map_one
    have h1 := Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real
      (1 : Matrix (Fin r) (Fin r) ℝ)
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)).toFun
        (1 : Matrix (Fin r) (Fin r) ℝ)‖ = ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ at h1
    rw [hCLM, ContinuousLinearMap.norm_id] at h1
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact h1.symm
  have hUop : Statlib.HighDim.MatrixAnalysis.opNorm U = 1 := by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self U
    have hconj : U.conjTranspose = U.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hconj, hU'] at hsq
    rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 U,
      ← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 (1 : Matrix (Fin r) (Fin r) ℝ)] at hsq
    rw [hopOne] at hsq
    nlinarith [Statlib.HighDim.MatrixAnalysis.opNorm_nonneg U]
  have hUstarop : Statlib.HighDim.MatrixAnalysis.opNorm Ustar = 1 := by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self Ustar
    have hconj : Ustar.conjTranspose = Ustar.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hconj, hUstar'] at hsq
    rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 Ustar,
      ← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 (1 : Matrix (Fin r) (Fin r) ℝ)] at hsq
    rw [hopOne] at hsq
    nlinarith [Statlib.HighDim.MatrixAnalysis.opNorm_nonneg Ustar]
  have square_opNorm_le_of_vec :
      ∀ {M : Matrix (Fin r) (Fin r) ℝ} {C : ℝ}, 0 ≤ C →
      (∀ x : EuclideanSpace ℝ (Fin r),
        ‖(Matrix.toEuclideanLin M) x‖ ≤ C * ‖x‖) →
      Statlib.HighDim.MatrixAnalysis.opNorm M ≤ C := by
    intro M C hC hM
    have hCLM : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)).toFun M‖ ≤ C := by
      refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
      intro x
      have hx : ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)).toFun M) x =
          (Matrix.toEuclideanLin M) x := by
        ext i
        exact congrFun (Matrix.ofLp_toEuclideanCLM M x) i
      rw [hx]
      exact hM x
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
      ← Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real M]
    simpa using hCLM
  have hH_action : ∀ x : EuclideanSpace ℝ (Fin r),
      ‖(Matrix.toEuclideanLin H) x‖ ≤ 1 * ‖x‖ := by
    intro x
    have hmul : Matrix.toEuclideanLin H =
        (Matrix.toEuclideanLin U.transpose) ∘ₗ (Matrix.toEuclideanLin Ustar) := by
      dsimp only [H]
      exact Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul U.transpose Ustar
    rw [hmul]
    change ‖(Matrix.toEuclideanLin U.transpose)
      ((Matrix.toEuclideanLin Ustar) x)‖ ≤ 1 * ‖x‖
    have h1 := Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le U
      ((Matrix.toEuclideanLin Ustar) x)
    have h2 := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le Ustar x
    rw [hUop] at h1
    rw [hUstarop] at h2
    calc
      ‖(Matrix.toEuclideanLin U.transpose)
          ((Matrix.toEuclideanLin Ustar) x)‖
          ≤ 1 * ‖(Matrix.toEuclideanLin Ustar) x‖ := by simpa using h1
      _ ≤ 1 * (1 * ‖x‖) := by gcongr
      _ = 1 * ‖x‖ := by ring
  have hHop_le : Statlib.HighDim.MatrixAnalysis.opNorm H ≤ 1 := by
    apply square_opNorm_le_of_vec (M := H) (C := 1) (by norm_num)
    intro x
    simpa using hH_action x
  have hEUstar_le : Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) ≤
      Statlib.HighDim.MatrixAnalysis.opNorm E := by
    let A : Matrix (Fin n) (Fin r) ℝ := E * Ustar
    have hconjA : A.conjTranspose = A.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hCstar : Statlib.HighDim.MatrixAnalysis.opNorm (A.transpose * A) =
        Statlib.HighDim.MatrixAnalysis.opNorm A * Statlib.HighDim.MatrixAnalysis.opNorm A := by
      have hsq := Matrix.l2_opNorm_conjTranspose_mul_self A
      rw [hconjA] at hsq
      rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 A] at hsq
      rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 (A.transpose * A)] at hsq
      exact hsq
    have hM_action : ∀ x : EuclideanSpace ℝ (Fin r),
        ‖(Matrix.toEuclideanLin (A.transpose * A)) x‖ ≤
          (Statlib.HighDim.MatrixAnalysis.opNorm E *
            Statlib.HighDim.MatrixAnalysis.opNorm E) * ‖x‖ := by
      intro x
      have hmul1 : Matrix.toEuclideanLin (A.transpose * A) =
          (Matrix.toEuclideanLin A.transpose) ∘ₗ (Matrix.toEuclideanLin A) :=
        Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul A.transpose A
      have hmulA : Matrix.toEuclideanLin A =
          (Matrix.toEuclideanLin E) ∘ₗ (Matrix.toEuclideanLin Ustar) := by
        dsimp only [A]
        exact Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul E Ustar
      have hmulAT : Matrix.toEuclideanLin A.transpose =
          (Matrix.toEuclideanLin Ustar.transpose) ∘ₗ
            (Matrix.toEuclideanLin E.transpose) := by
        dsimp only [A]
        rw [Matrix.transpose_mul]
        exact Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul Ustar.transpose E.transpose
      rw [hmul1, hmulAT, hmulA]
      let y := (Matrix.toEuclideanLin Ustar) x
      let z := (Matrix.toEuclideanLin E) y
      let w := (Matrix.toEuclideanLin E.transpose) z
      change ‖(Matrix.toEuclideanLin Ustar.transpose) w‖ ≤
        (Statlib.HighDim.MatrixAnalysis.opNorm E *
          Statlib.HighDim.MatrixAnalysis.opNorm E) * ‖x‖
      have h1 := Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le Ustar w
      have h2 := Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le E z
      have h3 := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le E y
      have h4 := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le Ustar x
      rw [hUstarop] at h1
      rw [hUstarop] at h4
      have hEnn : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm E :=
        Statlib.HighDim.MatrixAnalysis.opNorm_nonneg E
      calc
        ‖(Matrix.toEuclideanLin Ustar.transpose) w‖
            ≤ 1 * ‖w‖ := h1
        _ ≤ 1 * (Statlib.HighDim.MatrixAnalysis.opNorm E * ‖z‖) := by gcongr
        _ ≤ 1 * (Statlib.HighDim.MatrixAnalysis.opNorm E *
            (Statlib.HighDim.MatrixAnalysis.opNorm E * ‖y‖)) := by gcongr
        _ ≤ 1 * (Statlib.HighDim.MatrixAnalysis.opNorm E *
            (Statlib.HighDim.MatrixAnalysis.opNorm E * (1 * ‖x‖))) := by gcongr
        _ = (Statlib.HighDim.MatrixAnalysis.opNorm E *
            Statlib.HighDim.MatrixAnalysis.opNorm E) * ‖x‖ := by ring
    have hM_le : Statlib.HighDim.MatrixAnalysis.opNorm (A.transpose * A) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm E *
          Statlib.HighDim.MatrixAnalysis.opNorm E := by
      apply square_opNorm_le_of_vec
        (M := A.transpose * A)
        (C := Statlib.HighDim.MatrixAnalysis.opNorm E *
          Statlib.HighDim.MatrixAnalysis.opNorm E)
      · exact mul_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg E)
          (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg E)
      · exact hM_action
    have hsq_le : Statlib.HighDim.MatrixAnalysis.opNorm A *
        Statlib.HighDim.MatrixAnalysis.opNorm A ≤
        Statlib.HighDim.MatrixAnalysis.opNorm E *
          Statlib.HighDim.MatrixAnalysis.opNorm E := by
      rw [← hCstar]
      exact hM_le
    have hsq_le' : Statlib.HighDim.MatrixAnalysis.opNorm A ^ 2 ≤
        Statlib.HighDim.MatrixAnalysis.opNorm E ^ 2 := by
      simpa [pow_two] using hsq_le
    exact (sq_le_sq₀ (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg A)
      (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg E)).mp hsq_le'
  let sigLast : ℝ :=
    Statlib.HighDim.MatrixAnalysis.singularValues H ⟨r - 1, by omega⟩
  have hSV := Statlib.HighDim.MatrixAnalysis.singular_value_properties H
    (Or.inl ⟨⟨0, by omega⟩⟩)
  obtain ⟨hSV_zero, hSV_nonneg, hSV_anti, hSV_rank⟩ := hSV
  have hSV0_eq : Statlib.HighDim.MatrixAnalysis.singularValues H ⟨0, by omega⟩ =
      Statlib.HighDim.MatrixAnalysis.opNorm H := by
    have hz := hSV_zero (by omega)
    rw [hz, ← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 H]
  have hSV0_le : Statlib.HighDim.MatrixAnalysis.singularValues H ⟨0, by omega⟩ ≤ 1 := by
    rw [hSV0_eq]
    exact hHop_le
  have hSV_le_one : ∀ k : Fin (min r r),
      Statlib.HighDim.MatrixAnalysis.singularValues H k ≤ 1 := by
    intro k
    have h0k : (⟨0, by omega⟩ : Fin (min r r)) ≤ k := by
      rw [Fin.le_def]
      simp
    exact (hSV_anti h0k).trans hSV0_le
  have hsigmin_eq : sInf (Set.range fun i : Fin (min r r) =>
      Statlib.HighDim.MatrixAnalysis.singularValues H i) = sigLast := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact hSV_nonneg i
      · exact ⟨⟨r - 1, by omega⟩, rfl⟩
    · apply le_csInf
      · exact ⟨Statlib.HighDim.MatrixAnalysis.singularValues H ⟨0, by omega⟩,
          ⟨⟨0, by omega⟩, rfl⟩⟩
      · intro b hb
        rcases hb with ⟨i, rfl⟩
        apply hSV_anti
        rw [Fin.le_def]
        simp only
        have hi := i.isLt
        omega
  have hsigLast_nonneg : 0 ≤ sigLast := hSV_nonneg ⟨r - 1, by omega⟩
  have hsigLast_le_one : sigLast ≤ 1 := hSV_le_one ⟨r - 1, by omega⟩
  have square_opNorm_mul_le : ∀ M N : Matrix (Fin r) (Fin r) ℝ,
      Statlib.HighDim.MatrixAnalysis.opNorm (M * N) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm M *
          Statlib.HighDim.MatrixAnalysis.opNorm N := by
    intro M N
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
      Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
      Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact norm_mul_le M N
  have hHS_bound : Statlib.HighDim.MatrixAnalysis.opNorm (H - S) ≤ 1 - sigLast := by
    let sv0 := Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists H)
    have hSeq : S = sv0.U * sv0.V.transpose := by
      dsimp only [S]
      unfold matrixSign
      dsimp only
    obtain ⟨svSorted, hsorted⟩ :=
      Statlib.HighDim.MatrixAnalysis.sorted_svd_exists r H
    obtain ⟨π, hπ⟩ :=
      Statlib.HighDim.MatrixAnalysis.svd_singular_values_unique H sv0 svSorted
    rw [hSeq]
    rcases sv0 with ⟨U0, V0, Sigma0, hU0, hV0, hdiag0, hnonneg0, heq0⟩
    have hSigma_bounds : ∀ i : Fin r, sigLast ≤ Sigma0 i i ∧ Sigma0 i i ≤ 1 := by
      intro i
      let i' : Fin (min r r) := Fin.cast (Nat.min_self r).symm i
      let k : Fin r := Fin.castLE (by omega : min r r ≤ r) (π i')
      have hsign_eq : Sigma0 i i =
          Statlib.HighDim.MatrixAnalysis.singularValues H (π i') := by
        calc
          Sigma0 i i = svSorted.sigma k k := by
            simpa [i', k] using hπ i'
          _ = Statlib.HighDim.Vocabulary.singularValues H (π i') := by
            have h2 := hsorted k
            simpa [i', k] using h2
          _ = Statlib.HighDim.MatrixAnalysis.singularValues H (π i') := by
            rw [← Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary]
      constructor
      · dsimp only [sigLast]
        rw [hsign_eq]
        apply hSV_anti
        rw [Fin.le_def]
        have hi := (π i').isLt
        simp only
        omega
      · rw [hsign_eq]
        exact hSV_le_one (π i')
    have hSigma_sub_one : Sigma0 - 1 =
        Matrix.diagonal (fun i : Fin r => Sigma0 i i - 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        simp [hij, hdiag0 i j hne]
    have hU0op : Statlib.HighDim.MatrixAnalysis.opNorm U0 = 1 := by
      have hsq := Matrix.l2_opNorm_conjTranspose_mul_self U0
      have hconj : U0.conjTranspose = U0.transpose := by
        ext i j
        simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hconj, hU0] at hsq
      rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 U0,
        ← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 (1 : Matrix (Fin r) (Fin r) ℝ)] at hsq
      rw [hopOne] at hsq
      nlinarith [Statlib.HighDim.MatrixAnalysis.opNorm_nonneg U0]
    have hV0op : Statlib.HighDim.MatrixAnalysis.opNorm V0 = 1 := by
      have hsq := Matrix.l2_opNorm_conjTranspose_mul_self V0
      have hconj : V0.conjTranspose = V0.transpose := by
        ext i j
        simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hconj, hV0] at hsq
      rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 V0,
        ← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 (1 : Matrix (Fin r) (Fin r) ℝ)] at hsq
      rw [hopOne] at hsq
      nlinarith [Statlib.HighDim.MatrixAnalysis.opNorm_nonneg V0]
    have hdiag_norm : Statlib.HighDim.MatrixAnalysis.opNorm (Sigma0 - 1) =
        ‖fun i : Fin r => Sigma0 i i - 1‖ := by
      rw [hSigma_sub_one, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
        Matrix.l2_opNorm_diagonal]
    have hdiag_bound : Statlib.HighDim.MatrixAnalysis.opNorm (Sigma0 - 1) ≤
        1 - sigLast := by
      rw [hdiag_norm]
      rw [pi_norm_le_iff_of_nonneg (by linarith [hsigLast_le_one])]
      intro i
      have hdlo := (hSigma_bounds i).1
      have hdhi := (hSigma_bounds i).2
      have hnonpos : Sigma0 i i - 1 ≤ 0 := by linarith
      have habs : |Sigma0 i i - 1| = 1 - Sigma0 i i := by
        rw [abs_of_nonpos hnonpos]
        ring
      simpa [Real.norm_eq_abs, habs] using (by linarith [hdlo] : 1 - Sigma0 i i ≤ 1 - sigLast)
    have hHS_eq : H - U0 * V0.transpose =
        U0 * (Sigma0 - 1) * V0.transpose := by
      rw [heq0]
      simp [Matrix.mul_sub, Matrix.sub_mul]
    have hVt_nonneg : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm V0.transpose :=
      Statlib.HighDim.MatrixAnalysis.opNorm_nonneg V0.transpose
    calc
      Statlib.HighDim.MatrixAnalysis.opNorm (H - U0 * V0.transpose)
          = Statlib.HighDim.MatrixAnalysis.opNorm
              (U0 * (Sigma0 - 1) * V0.transpose) := by rw [hHS_eq]
      _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm (U0 * (Sigma0 - 1)) *
            Statlib.HighDim.MatrixAnalysis.opNorm V0.transpose :=
          square_opNorm_mul_le _ _
      _ ≤ (Statlib.HighDim.MatrixAnalysis.opNorm U0 *
            Statlib.HighDim.MatrixAnalysis.opNorm (Sigma0 - 1)) *
            Statlib.HighDim.MatrixAnalysis.opNorm V0.transpose :=
          mul_le_mul_of_nonneg_right
            (square_opNorm_mul_le U0 (Sigma0 - 1)) hVt_nonneg
      _ = Statlib.HighDim.MatrixAnalysis.opNorm (Sigma0 - 1) := by
          rw [hU0op, Statlib.HighDim.MatrixAnalysis.opNorm_transpose, hV0op]
          ring
      _ ≤ 1 - sigLast := hdiag_bound
  have hsqrt_H_le : Real.sqrt (Statlib.HighDim.MatrixAnalysis.opNorm (H - S)) ≤
      Statlib.HighDim.MatrixAnalysis.opNorm
        (U * U.transpose - Ustar * Ustar.transpose) := by
    have hHS_sqbound : Statlib.HighDim.MatrixAnalysis.opNorm (H - S) ≤
        1 - sigLast ^ 2 := by
      have hle : 1 - sigLast ≤ 1 - sigLast ^ 2 := by
        have hprod : 0 ≤ sigLast * (1 - sigLast) :=
          mul_nonneg hsigLast_nonneg (by linarith)
        nlinarith
      exact hHS_bound.trans hle
    have hs := Real.sqrt_le_sqrt hHS_sqbound
    have hs' : Real.sqrt (Statlib.HighDim.MatrixAnalysis.opNorm (H - S)) ≤
        Real.sqrt (1 - Statlib.HighDim.MatrixAnalysis.singularValues H
          ⟨r - 1, by omega⟩ ^ 2) := by
      simpa [sigLast] using hs
    have hext := ext_difference_of_orthogonal_projectors_and_the_sine_103826e3
      n r hr (by omega) U Ustar hU' hUstar'
    rw [hext] at hs'
    exact hs'
  have hE_lt_dStar : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) < dStar := by
    have hg := hgamma'
    dsimp only [gamma] at hg
    have h := (div_lt_iff₀ hdStar').mp hg
    simpa using h
  have hWeyl : ∀ i : Fin n,
      |sortedEigenvalues A hA i - sortedEigenvalues Astar hAstar i| ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) := by
    intro i
    exact ext_weyl_s_eigenvalue_perturbation_inequality_db4d645b n Astar A hAstar hA i
  have hleft_star (hs : 0 < s) :
      dStar ≤ sortedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
        sortedEigenvalues Astar hAstar ⟨s, by omega⟩ := by
    dsimp only [dStar, deltaStar]
    split_ifs with h0 hN
    · omega
    · omega
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hright_star (hright : s + r < n) :
      dStar ≤ sortedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
        sortedEigenvalues Astar hAstar ⟨s + r, by omega⟩ := by
    dsimp only [dStar, deltaStar]
    split_ifs with h0 hN
    · omega
    · exact min_le_right _ _
    · omega
    · exact min_le_right _ _
  have hleft_gap_pos (hs : 0 < s) :
      0 < sortedEigenvalues A hA ⟨s - 1, by omega⟩ -
        sortedEigenvalues Astar hAstar ⟨s, by omega⟩ := by
    have hstar := hleft_star hs
    have hW := hWeyl ⟨s - 1, by omega⟩
    have hElt := hE_lt_dStar
    have hlow := (abs_le.mp hW).1
    linarith
  have hright_gap_pos (hright : s + r < n) :
      0 < sortedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
        sortedEigenvalues A hA ⟨s + r, by omega⟩ := by
    have hstar := hright_star hright
    have hW := hWeyl ⟨s + r, by omega⟩
    have hElt := hE_lt_dStar
    have hhigh := (abs_le.mp hW).2
    linarith
  have hDenPos : 0 < (1 - gamma) * dStar := mul_pos hOneMinusGammaPos hdStar'
  have hden_eq : (1 - gamma) * dStar =
      dStar - Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) := by
    dsimp only [gamma]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hdStar')]
  have hlast_ineq :
      Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
          ((1 - gamma) * dStar) ≤ gamma / (1 - gamma) := by
    have hdiv : Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
          ((1 - gamma) * dStar) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
          ((1 - gamma) * dStar) := by
      exact div_le_div_of_nonneg_right hEUstar_le (le_of_lt hDenPos)
    have heq : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
          ((1 - gamma) * dStar) = gamma / (1 - gamma) := by
      dsimp only [gamma]
      field_simp [ne_of_gt hdStar', ne_of_gt hOneMinusGammaPos]
    exact hdiv.trans_eq heq
  have hproj_eq : Real.sqrt (1 - sigLast ^ 2) =
      Statlib.HighDim.MatrixAnalysis.opNorm
        (U * U.transpose - Ustar * Ustar.transpose) := by
    have hext := ext_difference_of_orthogonal_projectors_and_the_sine_103826e3
      n r hr (by omega) U Ustar hU' hUstar'
    simpa [sigLast] using hext
  let upperGap : EReal :=
    if s = 0 then ⊤ else
      (sortedEigenvalues A hA ⟨s - 1, by omega⟩ : EReal) -
        (sortedEigenvalues Astar hAstar ⟨s, by omega⟩ : EReal)
  let lowerGap : EReal :=
    if h : s + r < n then
      (sortedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ : EReal) -
        (sortedEigenvalues A hA ⟨s + r, by omega⟩ : EReal)
    else ⊤
  let deltaDK : EReal := min (max upperGap 0) (max lowerGap 0)
  have hDK0 := ext_davis_kahan_sin_theorem_finite_dimensional_4e38c0b2
    n r s hr hsr A Astar hA hAstar
  dsimp only at hDK0
  have hDK_mid :
      Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Ustar * Ustar.transpose) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
          ((1 - gamma) * dStar) := by
    have finish_real_delta : ∀ (δr : ℝ), 0 < δr →
        deltaDK = (δr : EReal) → (1 - gamma) * dStar ≤ δr →
        Statlib.HighDim.MatrixAnalysis.opNorm
            (U * U.transpose - Ustar * Ustar.transpose) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
            ((1 - gamma) * dStar) := by
      intro δr hδpos hδeq hδge
      have hdelta_pos : 0 < deltaDK := by
        rw [hδeq]
        exact EReal.coe_pos.mpr hδpos
      have hD := hDK0 hdelta_pos
      obtain ⟨hcosD, hsinD, hfinD, htopD⟩ := hD
      have hsin_proj : Real.sin (Real.arccos
          (sInf (Set.range fun i : Fin (min r r) =>
            Statlib.HighDim.MatrixAnalysis.singularValues H i))) =
          Statlib.HighDim.MatrixAnalysis.opNorm
            (U * U.transpose - Ustar * Ustar.transpose) := by
        rw [hsigmin_eq, Real.sin_arccos]
        exact hproj_eq
      have hpair := hfinD δr hδpos hδeq
      have hbound1 : Statlib.HighDim.MatrixAnalysis.opNorm
            (U * U.transpose - Ustar * Ustar.transpose) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) / δr := by
        rw [← hsin_proj]
        exact hpair.1.trans hpair.2
      have hnum_nonneg :
          0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) :=
        Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (E * Ustar)
      have hdivle :
          Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) / δr ≤
            Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) /
              ((1 - gamma) * dStar) := by
        rw [div_le_div_iff₀ hδpos hDenPos]
        exact mul_le_mul_of_nonneg_left hδge hnum_nonneg
      exact hbound1.trans hdivle
    by_cases hs0 : s = 0
    · by_cases hright : s + r < n
      · let rg : ℝ :=
          sortedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
            sortedEigenvalues A hA ⟨s + r, by omega⟩
        have hrg_pos : 0 < rg := hright_gap_pos hright
        have hrg_nonneg_ER : (0 : EReal) ≤ (rg : EReal) :=
          EReal.coe_nonneg.mpr (le_of_lt hrg_pos)
        have hdelta_eq : deltaDK = (rg : EReal) := by
          have hupper : max upperGap 0 = ⊤ := by
            dsimp only [upperGap]
            rw [if_pos hs0]
            exact max_eq_left le_top
          have hlower : max lowerGap 0 = (rg : EReal) := by
            dsimp only [lowerGap, rg]
            rw [dif_pos hright]
            exact max_eq_left hrg_nonneg_ER
          dsimp only [deltaDK]
          rw [hupper, hlower]
          exact le_antisymm (min_le_right _ _) (le_min le_top le_rfl)
        have hrg_ge : (1 - gamma) * dStar ≤ rg := by
          have hstar := hright_star hright
          have hW := hWeyl ⟨s + r, by omega⟩
          have hhigh := (abs_le.mp hW).2
          have hbase : dStar - Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ rg := by
            dsimp only [rg]
            linarith
          rwa [hden_eq]
        exact finish_real_delta rg hrg_pos hdelta_eq hrg_ge
      · have hfull : s + r = n := by omega
        have hnotright : ¬ s + r < n := by omega
        have hdelta_top : deltaDK = ⊤ := by
          have hupper : max upperGap 0 = ⊤ := by
            dsimp only [upperGap]
            rw [if_pos hs0]
            exact max_eq_left le_top
          have hlower : max lowerGap 0 = ⊤ := by
            dsimp only [lowerGap]
            rw [dif_neg hnotright]
            exact max_eq_left le_top
          dsimp only [deltaDK]
          rw [hupper, hlower, min_self]
        have hdelta_pos : 0 < deltaDK := by
          rw [hdelta_top]
          simp
        have hD := hDK0 hdelta_pos
        obtain ⟨hcosD, hsinD, hfinD, htopD⟩ := hD
        have hsin_le0 := (htopD hdelta_top).1
        have hsin_proj : Real.sin (Real.arccos
            (sInf (Set.range fun i : Fin (min r r) =>
              Statlib.HighDim.MatrixAnalysis.singularValues H i))) =
            Statlib.HighDim.MatrixAnalysis.opNorm
              (U * U.transpose - Ustar * Ustar.transpose) := by
          rw [hsigmin_eq, Real.sin_arccos]
          exact hproj_eq
        have hsin_nonneg : 0 ≤ Real.sin (Real.arccos
            (sInf (Set.range fun i : Fin (min r r) =>
              Statlib.HighDim.MatrixAnalysis.singularValues H i))) := by
          rw [hsin_proj]
          exact Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
        have hsin_zero : Real.sin (Real.arccos
            (sInf (Set.range fun i : Fin (min r r) =>
              Statlib.HighDim.MatrixAnalysis.singularValues H i))) = 0 :=
          le_antisymm hsin_le0 hsin_nonneg
        have hproj_zero : Statlib.HighDim.MatrixAnalysis.opNorm
            (U * U.transpose - Ustar * Ustar.transpose) = 0 := by
          rw [← hsin_proj]
          exact hsin_zero
        rw [hproj_zero]
        exact div_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _)
          (le_of_lt hDenPos)
    · have hs : 0 < s := by omega
      by_cases hright : s + r < n
      · let lg : ℝ :=
          sortedEigenvalues A hA ⟨s - 1, by omega⟩ -
            sortedEigenvalues Astar hAstar ⟨s, by omega⟩
        let rg : ℝ :=
          sortedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
            sortedEigenvalues A hA ⟨s + r, by omega⟩
        have hlg_pos : 0 < lg := hleft_gap_pos hs
        have hrg_pos : 0 < rg := hright_gap_pos hright
        have hlg_nonneg_ER : (0 : EReal) ≤ (lg : EReal) :=
          EReal.coe_nonneg.mpr (le_of_lt hlg_pos)
        have hrg_nonneg_ER : (0 : EReal) ≤ (rg : EReal) :=
          EReal.coe_nonneg.mpr (le_of_lt hrg_pos)
        have hlg_ge : (1 - gamma) * dStar ≤ lg := by
          have hstar := hleft_star hs
          have hW := hWeyl ⟨s - 1, by omega⟩
          have hlow := (abs_le.mp hW).1
          have hbase : dStar - Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ lg := by
            dsimp only [lg]
            linarith
          rwa [hden_eq]
        have hrg_ge : (1 - gamma) * dStar ≤ rg := by
          have hstar := hright_star hright
          have hW := hWeyl ⟨s + r, by omega⟩
          have hhigh := (abs_le.mp hW).2
          have hbase : dStar - Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ rg := by
            dsimp only [rg]
            linarith
          rwa [hden_eq]
        by_cases hcmp : lg ≤ rg
        · have hcmpER : (lg : EReal) ≤ (rg : EReal) :=
            EReal.coe_le_coe_iff.mpr hcmp
          have hdelta_eq : deltaDK = (lg : EReal) := by
            have hupper : max upperGap 0 = (lg : EReal) := by
              dsimp only [upperGap, lg]
              rw [if_neg hs0]
              exact max_eq_left hlg_nonneg_ER
            have hlower : max lowerGap 0 = (rg : EReal) := by
              dsimp only [lowerGap, rg]
              rw [dif_pos hright]
              exact max_eq_left hrg_nonneg_ER
            dsimp only [deltaDK]
            rw [hupper, hlower]
            exact min_eq_left hcmpER
          exact finish_real_delta lg hlg_pos hdelta_eq hlg_ge
        · have hge : rg ≤ lg := le_of_not_ge hcmp
          have hgeER : (rg : EReal) ≤ (lg : EReal) :=
            EReal.coe_le_coe_iff.mpr hge
          have hdelta_eq : deltaDK = (rg : EReal) := by
            have hupper : max upperGap 0 = (lg : EReal) := by
              dsimp only [upperGap, lg]
              rw [if_neg hs0]
              exact max_eq_left hlg_nonneg_ER
            have hlower : max lowerGap 0 = (rg : EReal) := by
              dsimp only [lowerGap, rg]
              rw [dif_pos hright]
              exact max_eq_left hrg_nonneg_ER
            dsimp only [deltaDK]
            rw [hupper, hlower]
            exact min_eq_right hgeER
          exact finish_real_delta rg hrg_pos hdelta_eq hrg_ge
      · have hnotright : ¬ s + r < n := hright
        let lg : ℝ :=
          sortedEigenvalues A hA ⟨s - 1, by omega⟩ -
            sortedEigenvalues Astar hAstar ⟨s, by omega⟩
        have hlg_pos : 0 < lg := hleft_gap_pos hs
        have hlg_nonneg_ER : (0 : EReal) ≤ (lg : EReal) :=
          EReal.coe_nonneg.mpr (le_of_lt hlg_pos)
        have hdelta_eq : deltaDK = (lg : EReal) := by
          have hupper : max upperGap 0 = (lg : EReal) := by
            dsimp only [upperGap, lg]
            rw [if_neg hs0]
            exact max_eq_left hlg_nonneg_ER
          have hlower : max lowerGap 0 = ⊤ := by
            dsimp only [lowerGap]
            rw [dif_neg hnotright]
            exact max_eq_left le_top
          dsimp only [deltaDK]
          rw [hupper, hlower]
          exact le_antisymm (min_le_left _ _) (le_min le_rfl le_top)
        have hlg_ge : (1 - gamma) * dStar ≤ lg := by
          have hstar := hleft_star hs
          have hW := hWeyl ⟨s - 1, by omega⟩
          have hlow := (abs_le.mp hW).1
          have hbase : dStar - Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ lg := by
            dsimp only [lg]
            linarith
          rwa [hden_eq]
        exact finish_real_delta lg hlg_pos hdelta_eq hlg_ge
  exact ⟨hSorth.1, hSorth.2, hsqrt_H_le, hDK_mid, hlast_ineq⟩
  /- @proof-region region.target-node.session.ae8ebedb779567bf end -/

end Statlib.Imported
-- Main formalization revision ab01cd5ff41bbf2b13f00c1a

