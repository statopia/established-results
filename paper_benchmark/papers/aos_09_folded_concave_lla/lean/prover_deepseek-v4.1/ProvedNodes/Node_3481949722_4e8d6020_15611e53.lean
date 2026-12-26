import ProverJobs.job_a7a0ad1d_9dfd_484b_85ff_c425fa897a4f.Vocabulary
import ProverJobs.job_a7a0ad1d_9dfd_484b_85ff_c425fa897a4f.Base

open Statlib.Imported
open scoped BigOperators

namespace Statlib.Imported
open scoped BigOperators

set_option autoImplicit false in
theorem penalty_weight_dichotomy_4e8d6020 : ∀ {p : ℕ}
    (betaStar : Fin p → ℝ)
    (hA : (coordSupport betaStar).Nonempty)
    (betaInit : Fin p → ℝ)
    (a a1 a2 lam : ℝ)
    (hlam : 0 < lam)
    (Pderiv : ℝ → ℝ)
    (hP0 : a1 * lam ≤ Pderiv 0)
    (hPpos : ∀ t : ℝ, 0 < t → t ≤ a2 * lam → a1 * lam ≤ Pderiv t)
    (hPzero : ∀ t : ℝ, a * lam ≤ t → Pderiv t = 0)
    (hA0 : (a + 1) * lam < minAbsOn (coordSupport betaStar) hA betaStar)
    (hInit : ‖betaInit - betaStar‖ ≤ a0 a2 * lam),
    (∀ j : Fin p, j ∈ coordSupport betaStar → Pderiv (|betaInit j|) = 0) ∧
    (∀ j : Fin p, j ∉ coordSupport betaStar → a1 * lam ≤ Pderiv (|betaInit j|)) := by
  /- @proof-region region.target-node.session.6cc09d1710467343 begin -/
  intro p betaStar hA betaInit a a1 a2 lam hlam Pderiv hP0 hPpos hPzero hA0 hInit
  haveI : Nonempty (Fin p) := by
    obtain ⟨j, _⟩ := hA
    exact ⟨j⟩
  have hcoord_all (j : Fin p) : |betaInit j - betaStar j| ≤ a0 a2 * lam := by
    have hnorm : |(betaInit - betaStar) j| ≤ ‖betaInit - betaStar‖ := by
      rw [Statlib.HighDim.CovarianceMatrix.pi_real_norm_eq_sup_abs (betaInit - betaStar)]
      exact Finset.le_sup' (fun i => |(betaInit - betaStar) i|) (Finset.mem_univ j)
    exact le_trans (by simpa using hnorm) hInit
  constructor
  · intro j hj
    have hmin : minAbsOn (coordSupport betaStar) hA betaStar ≤ |betaStar j| := by
      simpa [minAbsOn] using
        Finset.inf'_le (s := coordSupport betaStar) (fun i => |betaStar i|) hj
    have hsep : (a + 1) * lam < |betaStar j| := lt_of_lt_of_le hA0 hmin
    have hcoord : |betaInit j - betaStar j| ≤ a0 a2 * lam := hcoord_all j
    have ha0_le_one : a0 a2 ≤ 1 := by
      simp [a0]
    have hcoord_lam : |betaInit j - betaStar j| ≤ lam := by
      exact le_trans hcoord
        (by simpa using mul_le_mul_of_nonneg_right ha0_le_one (le_of_lt hlam))
    have htri : |betaStar j| ≤ |betaInit j| + |betaInit j - betaStar j| := by
      have h := abs_add_le (betaStar j - betaInit j) (betaInit j)
      have hsum : (betaStar j - betaInit j) + betaInit j = betaStar j := by ring
      rw [hsum] at h
      rw [abs_sub_comm (betaStar j) (betaInit j)] at h
      linarith
    have hsub : (a + 1) * lam - lam = a * lam := by ring
    have habs : a * lam < |betaInit j| := by
      linarith
    exact hPzero |betaInit j| (le_of_lt habs)
  · intro j hj
    have hzero : betaStar j = 0 := by
      by_contra hne
      exact hj (by simp [coordSupport, hne])
    have ha0_le_a2 : a0 a2 ≤ a2 := by
      simp [a0]
    have ha2_bound : |betaInit j| ≤ a2 * lam := by
      have h' : |betaInit j| ≤ a0 a2 * lam := by
        simpa [hzero] using hcoord_all j
      exact le_trans h' (mul_le_mul_of_nonneg_right ha0_le_a2 (le_of_lt hlam))
    by_cases hpos : 0 < |betaInit j|
    · exact hPpos |betaInit j| hpos ha2_bound
    · have hnonneg : 0 ≤ |betaInit j| := abs_nonneg _
      have heq : |betaInit j| = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
      simpa [heq] using hP0
  /- @proof-region region.target-node.session.6cc09d1710467343 end -/

end Statlib.Imported
