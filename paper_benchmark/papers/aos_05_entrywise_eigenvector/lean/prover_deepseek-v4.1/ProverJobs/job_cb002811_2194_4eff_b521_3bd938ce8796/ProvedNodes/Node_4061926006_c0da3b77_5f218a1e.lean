import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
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
theorem leave_one_out_boundary_gaps_c0da3b77 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) (hgamma : 0 ≤ gamma),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    (0 < dStar) →
    (twoToInfNorm Astar ≤ gamma * dStar) →
    (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar) →
    (32 * kappa * gamma ≤ 1) →
    ∀ (m : Fin n)
      (hB : (PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut
        A m).IsHermitian),
      let lamB : Fin n → ℝ := sortedEigenvalues
        (PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut
          A m) hB
      ∀ i j : Fin n,
        ((i.val + 1 = s ∧ j.val = s) → lamB i > lamB j) ∧
        ((i.val + 1 = s + r ∧ j.val = s + r) → lamB i > lamB j) := by
  /- @proof-region region.target-node.session.5a51521ca31b0283 begin -/
  classical
  intro n r s hr hsr A Astar hA hAstar gamma hgamma
  dsimp only
  intro hd hrow hpert hkappa m hB
  let B : Matrix (Fin n) (Fin n) ℝ :=
    PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut A m
  have hdpos : 0 < deltaStar (sortedEigenvalues Astar hAstar) hr hsr := hd
  have hB' : B.IsHermitian := hB
  have hsum : Astar + (B - Astar) = B := by abel
  have hBsum : (Astar + (B - Astar)).IsHermitian := by
    rw [hsum]
    exact hB'
  have hsort_rev : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (k : Fin n),
      sortedEigenvalues M hM k =
        Statlib.HighDim.Vocabulary.sortedEigenvalues M hM (Fin.rev k) := by
    intro M hM k
    let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort hM.eigenvalues)
    have hmono_rev : Monotone ((fun i : Fin n => -hM.eigenvalues i) ∘ ⇑τ) := by
      intro a b hab
      have hτa : τ a = Tuple.sort hM.eigenvalues (Fin.rev a) := by
        simp [τ, Fin.revPerm]
      have hτb : τ b = Tuple.sort hM.eigenvalues (Fin.rev b) := by
        simp [τ, Fin.revPerm]
      simp only [Function.comp_apply]
      rw [hτa, hτb]
      have hrev : Fin.rev b ≤ Fin.rev a := (Fin.rev_le_rev (i := b) (j := a)).mpr hab
      have hv := Tuple.monotone_sort hM.eigenvalues hrev
      dsimp only [Function.comp_apply] at hv
      linarith
    have huniq := Tuple.unique_monotone (f := fun i : Fin n => -hM.eigenvalues i)
      (Tuple.monotone_sort (fun i : Fin n => -hM.eigenvalues i)) hmono_rev
    have hk := congrFun huniq k
    have hτk : τ k = Tuple.sort hM.eigenvalues (Fin.rev k) := by
      simp [τ, Fin.revPerm]
    simp only [Function.comp_apply] at hk
    rw [hτk] at hk
    simp only [sortedEigenvalues, Statlib.Imported.eigenOrderPerm,
      Statlib.HighDim.Vocabulary.sortedEigenvalues]
    linarith
  have hBA_le : ‖B - Astar‖ ≤ 7 * (gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr) := by
    let δ : ℝ := deltaStar (sortedEigenvalues Astar hAstar) hr hsr
    have hnorm_to_l2 : ∀ v : Fin n → ℝ,
        l2VecNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
      intro v
      rw [l2VecNorm, EuclideanSpace.norm_eq]
      simp [Statlib.HighDim.Vocabulary.l2NormSq]
    have coord_le : ∀ (v : Fin n → ℝ) (i : Fin n), |v i| ≤ l2VecNorm v := by
      intro v i
      rw [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
      have hsum : (v i) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 := by
        simpa using Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin n => (v j) ^ 2)
          (fun j hj => sq_nonneg (v j)) (Finset.mem_univ i)
      calc
        |v i| = √((v i) ^ 2) := (Real.sqrt_sq_eq_abs (v i)).symm
        _ ≤ √(∑ j : Fin n, (v j) ^ 2) := Real.sqrt_le_sqrt hsum
    have dot_le : ∀ u v : Fin n → ℝ,
        |∑ j : Fin n, u j * v j| ≤ l2VecNorm u * l2VecNorm v := by
      intro u v
      have hu0 : 0 ≤ ∑ j : Fin n, (u j) ^ 2 :=
        Finset.sum_nonneg (fun j hj => sq_nonneg (u j))
      have hv0 : 0 ≤ ∑ j : Fin n, (v j) ^ 2 :=
        Finset.sum_nonneg (fun j hj => sq_nonneg (v j))
      have hsq : (∑ j : Fin n, u j * v j) ^ 2 ≤
          (∑ j : Fin n, (u j) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (Fin n)) u v
      have huSq : (l2VecNorm u) ^ 2 = ∑ j : Fin n, (u j) ^ 2 := by
        rw [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq, Real.sq_sqrt hu0]
      have hvSq : (l2VecNorm v) ^ 2 = ∑ j : Fin n, (v j) ^ 2 := by
        rw [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq, Real.sq_sqrt hv0]
      have hsq2 : (∑ j : Fin n, u j * v j) ^ 2 ≤
          (l2VecNorm u * l2VecNorm v) ^ 2 := by
        rw [mul_pow, huSq, hvSq]
        exact hsq
      calc
        |∑ j : Fin n, u j * v j| = √((∑ j : Fin n, u j * v j) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √((l2VecNorm u * l2VecNorm v) ^ 2) := Real.sqrt_le_sqrt hsq2
        _ = |l2VecNorm u * l2VecNorm v| := Real.sqrt_sq_eq_abs _
        _ = l2VecNorm u * l2VecNorm v :=
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hrow_star : l2VecNorm (fun j : Fin n => Astar m j) ≤ gamma * δ := by
      calc
        l2VecNorm (fun j : Fin n => Astar m j)
            ≤ twoToInfNorm Astar :=
          le_ciSup (f := fun i : Fin n => l2VecNorm (fun j : Fin n => Astar i j))
            (Set.finite_range _).bddAbove m
        _ ≤ gamma * δ := hrow
    have hrow_sub_vec :
        ‖(Matrix.toEuclideanLin (A - Astar).transpose) (EuclideanSpace.single m 1)‖ =
          l2VecNorm (fun j : Fin n => (A - Astar) m j) := by
      rw [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq,
        Matrix.toEuclideanLin_apply, EuclideanSpace.norm_eq]
      simp [Matrix.mulVec, WithLp.ofLp_toLp, EuclideanSpace.ofLp_single,
        Pi.single_apply, Real.norm_eq_abs]
    have hrow_sub : l2VecNorm (fun j : Fin n => (A - Astar) m j) ≤ gamma * δ := by
      rw [← hrow_sub_vec]
      calc
        ‖(Matrix.toEuclideanLin (A - Astar).transpose) (EuclideanSpace.single m 1)‖
            ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) *
                ‖EuclideanSpace.single m 1‖ :=
          Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le (A - Astar) _
        _ = Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) := by
          rw [EuclideanSpace.norm_single]
          simp
        _ ≤ gamma * δ := hpert
    have hrow_A : l2VecNorm (fun j : Fin n => A m j) ≤ 2 * (gamma * δ) := by
      have hfun : (fun j : Fin n => A m j) =
          (fun j : Fin n => Astar m j) + (fun j : Fin n => (A - Astar) m j) := by
        ext j
        simp
      calc
        l2VecNorm (fun j : Fin n => A m j)
            = ‖(WithLp.toLp 2
                ((fun j : Fin n => Astar m j) + (fun j : Fin n => (A - Astar) m j)) :
                  EuclideanSpace ℝ (Fin n))‖ := by
              rw [hfun, hnorm_to_l2]
        _ = ‖(WithLp.toLp 2 (fun j : Fin n => Astar m j) : EuclideanSpace ℝ (Fin n)) +
              (WithLp.toLp 2 (fun j : Fin n => (A - Astar) m j) : EuclideanSpace ℝ (Fin n))‖ := by
              rw [WithLp.toLp_add]
        _ ≤ ‖(WithLp.toLp 2 (fun j : Fin n => Astar m j) : EuclideanSpace ℝ (Fin n))‖ +
              ‖(WithLp.toLp 2 (fun j : Fin n => (A - Astar) m j) : EuclideanSpace ℝ (Fin n))‖ :=
              norm_add_le _ _
        _ = l2VecNorm (fun j : Fin n => Astar m j) +
              l2VecNorm (fun j : Fin n => (A - Astar) m j) := by
              rw [← hnorm_to_l2, ← hnorm_to_l2]
        _ ≤ gamma * δ + gamma * δ := add_le_add hrow_star hrow_sub
        _ = 2 * (gamma * δ) := by ring
    have hBA_norm_le : ‖B - A‖ ≤ 3 * l2VecNorm (fun j : Fin n => A m j) := by
      let r : Fin n → ℝ := fun j : Fin n => A m j
      let rnorm : ℝ := l2VecNorm r
      let U : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 r
      have hrnorm_nonneg : 0 ≤ rnorm := Real.sqrt_nonneg _
      have hU_norm : ‖U‖ = rnorm := (hnorm_to_l2 r).symm
      have hsymm : ∀ i : Fin n, A i m = A m i := by
        intro i
        have h := hA.apply i m
        simpa using h.symm
      let clmOf : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) (B - A)
      rw [← Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real]
      change ‖clmOf‖ ≤ 3 * l2VecNorm (fun j : Fin n => A m j)
      apply ContinuousLinearMap.opNorm_le_bound
      · exact mul_nonneg (by norm_num) hrnorm_nonneg
      · intro x
        let X : Fin n → ℝ := x.ofLp
        let c : ℝ := ∑ j : Fin n, r j * X j
        let xm : ℝ := X m
        let rm : ℝ := r m
        let Sm : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single m 1
        have hX_norm : l2VecNorm X = ‖x‖ := by
          dsimp [X]
          rw [hnorm_to_l2]
        have hS_norm : ‖Sm‖ = 1 := by
          simp [Sm]
        have hxcoord : |xm| ≤ ‖x‖ := by
          have h := coord_le X m
          dsimp [xm]
          rw [hX_norm] at h
          exact h
        have hrcoord : |rm| ≤ rnorm := by
          have h := coord_le r m
          dsimp [rm]
          exact h
        have hdot : |c| ≤ rnorm * ‖x‖ := by
          have h := dot_le r X
          dsimp [c]
          rw [hX_norm] at h
          exact h
        have hact : clmOf x = WithLp.toLp 2 ((B - A).mulVec X) := by
          have hcoe : (↑clmOf :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
              Matrix.toEuclideanLin (B - A) :=
            Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (B - A)
          change (↑clmOf :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) x = _
          rw [hcoe, Matrix.toEuclideanLin_apply]
        have hYcombo :
            WithLp.toLp 2 ((B - A).mulVec X) =
              (-c) • Sm + (-xm) • U + (xm * rm) • Sm := by
          apply WithLp.ofLp_injective (p := 2)
          funext i
          by_cases him : i = m
          · subst i
            simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, Matrix.sub_apply, B,
              PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut,
              c, r, X, xm, rm, Sm, U, EuclideanSpace.ofLp_single]
          · have hsym := hsymm i
            simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, Matrix.sub_apply, B,
              PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut,
              c, r, X, xm, rm, Sm, U, him, hsym, EuclideanSpace.ofLp_single]
            rw [Finset.sum_eq_single m]
            · simp [hsym]
              ring
            · intro b hb hbm
              simp [hbm]
            · intro hmnot
              exact absurd (Finset.mem_univ m) hmnot
        have hterm1 : ‖(-c) • Sm‖ = |c| := by
          rw [norm_smul, hS_norm, mul_one, Real.norm_eq_abs, abs_neg]
        have hterm2 : ‖(-xm) • U‖ = |xm| * rnorm := by
          rw [norm_smul, hU_norm, Real.norm_eq_abs, abs_neg]
        have hterm3 : ‖(xm * rm) • Sm‖ = |xm * rm| := by
          rw [norm_smul, hS_norm, mul_one, Real.norm_eq_abs]
        have hxm_bound : |xm| * rnorm ≤ rnorm * ‖x‖ := by
          have h := mul_le_mul_of_nonneg_right hxcoord hrnorm_nonneg
          rw [mul_comm rnorm ‖x‖]
          exact h
        have hmul_bound : |xm * rm| ≤ rnorm * ‖x‖ := by
          have h : |xm * rm| ≤ ‖x‖ * rnorm := by
            rw [abs_mul]
            exact mul_le_mul hxcoord hrcoord (abs_nonneg rm) (norm_nonneg x)
          rw [mul_comm ‖x‖ rnorm] at h
          exact h
        have hY_norm : ‖clmOf x‖ ≤ 3 * rnorm * ‖x‖ := by
          rw [hact, hYcombo]
          calc
            ‖(-c) • Sm + (-xm) • U + (xm * rm) • Sm‖
                ≤ ‖(-c) • Sm + (-xm) • U‖ + ‖(xm * rm) • Sm‖ := norm_add_le _ _
            _ ≤ ‖(-c) • Sm‖ + ‖(-xm) • U‖ + ‖(xm * rm) • Sm‖ := by
              have h := norm_add_le ((-c) • Sm) ((-xm) • U)
              linarith
            _ = |c| + |xm| * rnorm + |xm * rm| := by
              rw [hterm1, hterm2, hterm3]
            _ ≤ rnorm * ‖x‖ + rnorm * ‖x‖ + rnorm * ‖x‖ := by
              linarith [hdot, hxm_bound, hmul_bound]
            _ = 3 * rnorm * ‖x‖ := by ring
        exact hY_norm
    calc
      ‖B - Astar‖ = ‖(B - A) + (A - Astar)‖ := by
        congr 1
        abel
      _ ≤ ‖B - A‖ + ‖A - Astar‖ := norm_add_le _ _
      _ ≤ 3 * l2VecNorm (fun j : Fin n => A m j) + ‖A - Astar‖ := by
        linarith [hBA_norm_le]
      _ = 3 * l2VecNorm (fun j : Fin n => A m j) +
            Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) := by
        rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      _ ≤ 3 * (2 * (gamma * δ)) + gamma * δ := by
        have h1 : 3 * l2VecNorm (fun j : Fin n => A m j) ≤ 3 * (2 * (gamma * δ)) := by
          nlinarith [hrow_A]
        linarith [h1, hpert]
      _ = 7 * (gamma * δ) := by ring
  have hweyl : ∀ k : Fin n,
      |sortedEigenvalues B hB' k - sortedEigenvalues Astar hAstar k| ≤ ‖B - Astar‖ := by
    intro k
    rw [hsort_rev B hB' k, hsort_rev Astar hAstar k]
    have hw := Statlib.HighDim.SpectralPerturbation.weyl_sorted
      Astar (B - Astar) hAstar hBsum (Fin.rev k)
    simpa [hsum] using hw
  let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  let dStar : ℝ := deltaStar lamStar hr hsr
  let lamB : Fin n → ℝ := sortedEigenvalues B hB'
  have hdStar_pos : 0 < dStar := hd
  have hd_le_absMin : dStar ≤ absEigMin lamStar hsr := by
    dsimp [dStar, deltaStar]
    by_cases h0 : s = 0
    · rw [dif_pos h0]
      by_cases hN : s + r = n
      · rw [dif_pos hN]
      · rw [dif_neg hN]
        exact min_le_left _ _
    · rw [dif_neg h0]
      by_cases hN : s + r = n
      · rw [dif_pos hN]
        exact min_le_left _ _
      · rw [dif_neg hN]
        exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hd_le_gap1 (hs0 : s ≠ 0) :
      dStar ≤ lamStar ⟨s - 1, by omega⟩ - lamStar ⟨s, by omega⟩ := by
    dsimp [dStar, deltaStar]
    rw [dif_neg hs0]
    by_cases hN : s + r = n
    · rw [dif_pos hN]
      exact min_le_right _ _
    · rw [dif_neg hN]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hd_le_gap2 (hN0 : s + r ≠ n) :
      dStar ≤ lamStar ⟨s + r - 1, by omega⟩ - lamStar ⟨s + r, by omega⟩ := by
    dsimp [dStar, deltaStar]
    by_cases h0 : s = 0
    · rw [dif_pos h0, dif_neg hN0]
      exact min_le_right _ _
    · rw [dif_neg h0, dif_neg hN0]
      exact min_le_right _ _
  have hmin_le_v0 : absEigMin lamStar hsr ≤
      |lamStar ⟨s + (0 : ℕ), by omega⟩| := by
    simpa [absEigMin] using ciInf_le
      (f := fun k : Fin r => |lamStar ⟨s + k.val, by have hk := k.2; omega⟩|)
      (Set.finite_range _).bddBelow ⟨0, by omega⟩
  have hval_le_max : |lamStar ⟨s, by omega⟩| ≤ absEigMax lamStar hsr := by
    simpa [absEigMax] using le_ciSup
      (f := fun k : Fin r => |lamStar ⟨s + k.val, by have hk := k.2; omega⟩|)
      (Set.finite_range _).bddAbove ⟨0, by omega⟩
  have hd_le_absMax : dStar ≤ absEigMax lamStar hsr := by
    refine le_trans hd_le_absMin (le_trans ?_ hval_le_max)
    simpa using hmin_le_v0
  have hkappa_ge : 1 ≤ kappaOf lamStar hr hsr := by
    rw [kappaOf]
    change 1 ≤ absEigMax lamStar hsr / dStar
    rw [le_div_iff₀ hdStar_pos]
    simpa using hd_le_absMax
  have hgamma32 : 32 * gamma ≤ 1 := by
    have hmul_nonneg : 0 ≤ (kappaOf lamStar hr hsr - 1) * gamma :=
      mul_nonneg (sub_nonneg.mpr hkappa_ge) hgamma
    nlinarith [hkappa, hmul_nonneg]
  have hgamma14 : 14 * gamma < 1 := by
    linarith
  have hfactor_pos : 0 < (1 - 14 * gamma) * dStar := by
    have h1 : 0 < 1 - 14 * gamma := by linarith
    exact mul_pos h1 hdStar_pos
  have hweyl7 : ∀ k : Fin n,
      |lamB k - lamStar k| ≤ 7 * (gamma * dStar) := by
    intro k
    calc
      |lamB k - lamStar k| ≤ ‖B - Astar‖ := hweyl k
      _ ≤ 7 * (gamma * dStar) := hBA_le
  have hgap_transfer : ∀ k l : Fin n,
      lamB k - lamB l ≥
        (lamStar k - lamStar l) - 14 * (gamma * dStar) := by
    intro k l
    have hk := abs_le.mp (hweyl7 k)
    have hl := abs_le.mp (hweyl7 l)
    linarith [hk.1, hk.2, hl.1, hl.2]
  intro i j
  constructor
  · intro hij
    have hs0 : s ≠ 0 := by omega
    let k1 : Fin n := ⟨s - 1, by omega⟩
    let k2 : Fin n := ⟨s, by omega⟩
    have hi : i = k1 := by
      apply Fin.ext
      dsimp [k1]
      omega
    have hj : j = k2 := by
      apply Fin.ext
      dsimp [k2]
      exact hij.2
    rw [hi, hj]
    have hgap_star : dStar ≤ lamStar k1 - lamStar k2 := by
      simpa [k1, k2] using hd_le_gap1 hs0
    have htr := hgap_transfer k1 k2
    have hposraw : 0 < dStar - 14 * (gamma * dStar) := by
      have h := hfactor_pos
      have heq : dStar - 14 * (gamma * dStar) = (1 - 14 * gamma) * dStar := by ring
      rw [heq]
      exact h
    have hpositive : 0 < lamB k1 - lamB k2 := by
      have hraw : dStar - 14 * (gamma * dStar) ≤ lamB k1 - lamB k2 := by
        linarith [hgap_star, htr]
      linarith
    linarith
  · intro hij
    have hlt : s + r < n := by
      rw [← hij.2]
      exact j.isLt
    have hN0 : s + r ≠ n := by omega
    let k1 : Fin n := ⟨s + r - 1, by omega⟩
    let k2 : Fin n := ⟨s + r, by omega⟩
    have hi : i = k1 := by
      apply Fin.ext
      dsimp [k1]
      omega
    have hj : j = k2 := by
      apply Fin.ext
      dsimp [k2]
      exact hij.2
    rw [hi, hj]
    have hgap_star : dStar ≤ lamStar k1 - lamStar k2 := by
      simpa [k1, k2] using hd_le_gap2 hN0
    have htr := hgap_transfer k1 k2
    have hposraw : 0 < dStar - 14 * (gamma * dStar) := by
      have h := hfactor_pos
      have heq : dStar - 14 * (gamma * dStar) = (1 - 14 * gamma) * dStar := by ring
      rw [heq]
      exact h
    have hpositive : 0 < lamB k1 - lamB k2 := by
      have hraw : dStar - 14 * (gamma * dStar) ≤ lamB k1 - lamB k2 := by
        linarith [hgap_star, htr]
      linarith
    linarith
  /- @proof-region region.target-node.session.5a51521ca31b0283 end -/

end Statlib.Imported

