import Lean
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Vocabulary
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Base
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.ProvedNodes.Node_3741808677_4f73b988_6ac9c664

namespace PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.HighDim.MatrixAnalysis (frobeniusNorm singularValues)

set_option autoImplicit false in
theorem real_hermitian_weyl_from_complex_5f47cf95 : ∀ (p : ℕ) (hp : 1 ≤ p)
    (A B : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin p),
    |davisKahanEigenvalues hA i - davisKahanEigenvalues hB i| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (A - B)‖ := by
  /- @proof-region region.target-node.session.e6dabae8e5f15709 begin -/
  classical
  intro p hp A B hA hB i
  let C (M : Matrix (Fin p) (Fin p) ℝ) := M.map Complex.ofRealHom
  have hherm (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsHermitian) : (C M).IsHermitian := by
    change (C M).conjTranspose = C M
    ext j k
    have he := congrArg (fun N : Matrix (Fin p) (Fin p) ℝ => N j k) hM.eq
    change M.conjTranspose j k = M j k at he
    rw [Matrix.conjTranspose_apply] at he ⊢
    change M k j = M j k at he
    change star ((M k j : ℝ) : ℂ) = ((M j k : ℝ) : ℂ)
    simp [he]
  have heig (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsHermitian) :
      (hherm M hM).eigenvalues₀ = hM.eigenvalues₀ := by
    apply List.ofFn_injective
    rw [← (hherm M hM).sort_roots_charpoly_eq_eigenvalues₀,
      ← hM.sort_roots_charpoly_eq_eigenvalues₀]
    have hc : (C M).charpoly = Polynomial.map Complex.ofRealHom M.charpoly :=
      Matrix.charpoly_map M Complex.ofRealHom
    rw [hc, hM.splits_charpoly.roots_map, Multiset.map_map]
    rfl
  have hsub : C A - C B = C (A - B) := by
    ext j k
    change (Complex.ofRealHom (A j k) - Complex.ofRealHom (B j k)) =
      Complex.ofRealHom (A j k - B j k)
    rw [map_sub]
  have hnorm (M : Matrix (Fin p) (Fin p) ℝ) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin p) (C M)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) M‖ := by
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) M
    let U := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin p) (C M)
    change ‖U‖ ≤ ‖T‖
    apply ContinuousLinearMap.opNorm_le_bound U (norm_nonneg T)
    intro z
    let x : EuclideanSpace ℝ (Fin p) :=
      (WithLp.equiv 2 (Fin p → ℝ)).symm (fun j => (z.ofLp j).re)
    let y : EuclideanSpace ℝ (Fin p) :=
      (WithLp.equiv 2 (Fin p → ℝ)).symm (fun j => (z.ofLp j).im)
    have hx (j : Fin p) : x.ofLp j = (z.ofLp j).re := by rfl
    have hy (j : Fin p) : y.ofLp j = (z.ofLp j).im := by rfl
    have hr (j : Fin p) : ((U z).ofLp j).re = (T x).ofLp j := by
      change ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin p) (C M) z).ofLp j).re =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) M x).ofLp j
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
      simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, C, Matrix.map_apply, hx]
    have hi (j : Fin p) : ((U z).ofLp j).im = (T y).ofLp j := by
      change ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin p) (C M) z).ofLp j).im =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) M y).ofLp j
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
      simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, C, Matrix.map_apply, hy]
    have hsplit (w : EuclideanSpace ℂ (Fin p)) (a b : EuclideanSpace ℝ (Fin p))
        (ha : ∀ j, (w.ofLp j).re = a.ofLp j) (hb : ∀ j, (w.ofLp j).im = b.ofLp j) :
        ‖w‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq w, EuclideanSpace.norm_sq_eq a, EuclideanSpace.norm_sq_eq b]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.sq_norm, Complex.normSq_apply, ha j, hb j]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, pow_two, pow_two]
    have hz := hsplit z x y (fun j => (hx j).symm) (fun j => (hy j).symm)
    have huz := hsplit (U z) (T x) (T y) hr hi
    have hbound (v : EuclideanSpace ℝ (Fin p)) : ‖T v‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (ContinuousLinearMap.le_opNorm T v)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
    rw [mul_pow, hz, huz, mul_add]
    exact add_le_add (hbound x) (hbound y)
  have hw := statopia_math_node_3741808677_4f73b988 p hp (C A) (C B)
    (hherm A hA) (hherm B hB) i
  rw [heig A hA, heig B hB, hsub] at hw
  exact hw.trans (hnorm (A - B))
  /- @proof-region region.target-node.session.e6dabae8e5f15709 end -/

end Statlib.Imported

