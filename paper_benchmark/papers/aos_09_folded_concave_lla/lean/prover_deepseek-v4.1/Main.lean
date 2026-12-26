import ProverJobs.job_a7a0ad1d_9dfd_484b_85ff_c425fa897a4f.Vocabulary
import ProverJobs.job_a7a0ad1d_9dfd_484b_85ff_c425fa897a4f.ProvedNodes
import ProverJobs.job_a7a0ad1d_9dfd_484b_85ff_c425fa897a4f.Base

namespace Statlib.Imported
open scoped BigOperators

theorem aos09_folded_concave_lla_theorem_1
    {p : ℕ}
    (betaStar : Fin p → ℝ)
    (hA : (coordSupport betaStar).Nonempty)
    (hAc : (coordComplement betaStar).Nonempty)
    (loss : (Fin p → ℝ) → ℝ)
    (hConv : ConvexOn ℝ (Set.univ : Set (Fin p → ℝ)) loss)
    (hDiff : Differentiable ℝ loss)
    (betaOracle : Fin p → ℝ)
    (hOracle_ac : ∀ j : Fin p, j ∉ coordSupport betaStar → betaOracle j = 0)
    (hOracle_min : ∀ beta : Fin p → ℝ,
      (∀ j : Fin p, j ∉ coordSupport betaStar → beta j = 0) →
      loss betaOracle ≤ loss beta)
    (hOracle_unique : ∀ beta : Fin p → ℝ,
      (∀ j : Fin p, j ∉ coordSupport betaStar → beta j = 0) →
      loss beta ≤ loss betaOracle → beta = betaOracle)
    (hOracle_stat : ∀ j : Fin p, j ∈ coordSupport betaStar →
      gradient loss betaOracle j = 0)
    (P Pderiv : ℝ → ℝ)
    (a a1 a2 lam : ℝ)
    (ha2 : 0 < a2)
    (ha : a2 < a)
    (ha1 : 0 < a1)
    (hlam : 0 < lam)
    (hPenalty : IsFoldedConcavePenalty a a1 a2 lam P Pderiv)
    (hA0 : (a + 1) * lam < minAbsOn (coordSupport betaStar) hA betaStar)
    (betaInit : Fin p → ℝ)
    (hE1_init : ‖betaInit - betaStar‖ ≤ a0 a2 * lam)
    (hE1_grad : maxAbsOn (coordComplement betaStar) hAc
      (fun j => gradient loss betaOracle j) < a1 * lam) :
    (∀ beta : Fin p → ℝ,
        llaWeightedObjective loss Pderiv betaInit betaOracle ≤
          llaWeightedObjective loss Pderiv betaInit beta) ∧
    (∀ beta : Fin p → ℝ,
        (∀ gamma : Fin p → ℝ,
          llaWeightedObjective loss Pderiv betaInit beta ≤
            llaWeightedObjective loss Pderiv betaInit gamma) →
        beta = betaOracle)
:= by
  /- @proof-region region.root.eaedbdafa9e9 begin -/
  haveI : Nonempty (Fin p) := by
    obtain ⟨j0, _⟩ := hA
    exact ⟨j0⟩
  have hcoord : ∀ j : Fin p, |betaInit j - betaStar j| ≤ a0 a2 * lam := by
    intro j
    have hle_norm : |(betaInit - betaStar) j| ≤ ‖betaInit - betaStar‖ := by
      rw [Statlib.HighDim.CovarianceMatrix.pi_real_norm_eq_sup_abs (betaInit - betaStar)]
      exact Finset.le_sup' (fun i => |(betaInit - betaStar) i|) (Finset.mem_univ j)
    calc
      |betaInit j - betaStar j| = |(betaInit - betaStar) j| := by simp
      _ ≤ ‖betaInit - betaStar‖ := hle_norm
      _ ≤ a0 a2 * lam := hE1_init
  have ha0_le_one : a0 a2 ≤ 1 := by
    rw [a0]
    exact min_le_left _ _
  have ha0_le_a2 : a0 a2 ≤ a2 := by
    rw [a0]
    exact min_le_right _ _
  have hcoord_lam : ∀ j : Fin p, |betaInit j - betaStar j| ≤ lam := by
    intro j
    calc
      |betaInit j - betaStar j| ≤ a0 a2 * lam := hcoord j
      _ ≤ 1 * lam := mul_le_mul_of_nonneg_right ha0_le_one (le_of_lt hlam)
      _ = lam := by ring
  have hcoord_a2 : ∀ j : Fin p, |betaInit j - betaStar j| ≤ a2 * lam := by
    intro j
    calc
      |betaInit j - betaStar j| ≤ a0 a2 * lam := hcoord j
      _ ≤ a2 * lam := mul_le_mul_of_nonneg_right ha0_le_a2 (le_of_lt hlam)
  obtain ⟨_, _, _, _, hPen0, hPenInter, hPenZero⟩ := hPenalty
  have hW_A : ∀ j : Fin p, j ∈ coordSupport betaStar → Pderiv (|betaInit j|) = 0 := by
    intro j hj
    have hmin : minAbsOn (coordSupport betaStar) hA betaStar ≤ |betaStar j| := by
      rw [minAbsOn]
      exact Finset.inf'_le (fun k => |betaStar k|) hj
    have hstar_gt : (a + 1) * lam < |betaStar j| := lt_of_lt_of_le hA0 hmin
    have htri : |betaStar j| ≤ |betaInit j| + |betaInit j - betaStar j| := by
      calc
        |betaStar j| = |betaInit j + (betaStar j - betaInit j)| := by
          rw [show betaInit j + (betaStar j - betaInit j) = betaStar j by ring]
        _ ≤ |betaInit j| + |betaStar j - betaInit j| := abs_add_le _ _
        _ = |betaInit j| + |betaInit j - betaStar j| := by rw [abs_sub_comm]
    have hstar_expanded : a * lam + lam < |betaStar j| := by
      simpa [add_mul, one_mul] using hstar_gt
    have hinit_gt : a * lam < |betaInit j| := by
      linarith [hcoord_lam j]
    exact hPenZero (|betaInit j|) (le_of_lt hinit_gt)
  have hW_C : ∀ j : Fin p, j ∈ coordComplement betaStar →
      a1 * lam ≤ Pderiv (|betaInit j|) := by
    intro j hj
    have hstar_zero : betaStar j = 0 := by simpa [coordComplement] using hj
    have hinit_le : |betaInit j| ≤ a2 * lam := by
      calc
        |betaInit j| = |betaInit j - betaStar j| := by simp [hstar_zero]
        _ ≤ a2 * lam := hcoord_a2 j
    by_cases hzero : |betaInit j| = 0
    · rw [hzero]
      exact hPen0
    · have hpos : 0 < |betaInit j| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
      exact hPenInter (|betaInit j|) hpos hinit_le
  have hgap := oracle_weighted_objective_gap_fe769dcc
    betaStar hAc betaInit betaOracle loss hConv hDiff Pderiv a1 lam
    hOracle_ac hOracle_stat hE1_grad hW_A hW_C
  have horacle_le : ∀ beta : Fin p → ℝ,
      llaWeightedObjective loss Pderiv betaInit betaOracle ≤
        llaWeightedObjective loss Pderiv betaInit beta := by
    intro beta
    have h1 := hgap.1 beta
    have h2 := hgap.2.1 beta
    linarith
  refine ⟨horacle_le, ?_⟩
  intro beta hmin
  have hle : llaWeightedObjective loss Pderiv betaInit beta ≤
      llaWeightedObjective loss Pderiv betaInit betaOracle := hmin betaOracle
  have heqW : llaWeightedObjective loss Pderiv betaInit beta =
      llaWeightedObjective loss Pderiv betaInit betaOracle :=
    le_antisymm hle (horacle_le beta)
  have hbeta_C : ∀ j : Fin p, j ∈ coordComplement betaStar → beta j = 0 := by
    intro j hj
    by_contra hne
    have hstrict := hgap.2.2 beta ⟨j, hj, hne⟩
    linarith
  have hbeta_out : ∀ j : Fin p, j ∉ coordSupport betaStar → beta j = 0 := by
    intro j hj
    apply hbeta_C j
    have hstar_zero : betaStar j = 0 := by simpa [coordSupport] using hj
    simpa [coordComplement, hstar_zero]
  have hsumBeta : (∑ j : Fin p, Pderiv (|betaInit j|) * |beta j|) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hjs : j ∈ coordSupport betaStar
    · rw [hW_A j hjs]
      simp
    · rw [hbeta_out j hjs]
      simp
  have hsumOracle : (∑ j : Fin p, Pderiv (|betaInit j|) * |betaOracle j|) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hjs : j ∈ coordSupport betaStar
    · rw [hW_A j hjs]
      simp
    · rw [hOracle_ac j hjs]
      simp
  have hloss_eq : loss beta = loss betaOracle := by
    have hW := heqW
    unfold llaWeightedObjective at hW
    rw [hsumBeta, hsumOracle] at hW
    simpa using hW
  exact hOracle_unique beta hbeta_out (le_of_eq hloss_eq)
  /- @proof-region region.root.eaedbdafa9e9 end -/

end Statlib.Imported
