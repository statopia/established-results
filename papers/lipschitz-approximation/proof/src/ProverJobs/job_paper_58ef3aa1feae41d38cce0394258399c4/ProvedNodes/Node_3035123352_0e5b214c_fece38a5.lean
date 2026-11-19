import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3035123352_0e5b214c : ∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A)
    (M : Matrix (Fin 1) (Fin (2 ^ d)) ℝ)
    (hM : ∀ j : Fin (2 ^ d), M 0 j = A ∨ M 0 j = -A),
    SSNN.matOpNorm M = A * Real.rpow 2 ((d : ℝ) / 2) := by
  /- @proof-region region.target-node.session.ccf6737c085ea1a3 begin -/
  intro d hd A hA M hM
  have hsumsq : ∑ j : Fin (2 ^ d), (M 0 j) ^ 2 = (((2 ^ d : ℕ)) : ℝ) * A ^ 2 := by
    have hterm : ∀ j : Fin (2 ^ d), (M 0 j) ^ 2 = A ^ 2 := by
      intro j
      rcases hM j with h | h
      · rw [h]
      · rw [h]; ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    simp
  have hsqrt : Real.sqrt ((((2 ^ d : ℕ)) : ℝ)) = Real.rpow 2 ((d : ℝ) / 2) := by
    have hcast : ((((2 ^ d : ℕ)) : ℝ)) = (2 : ℝ) ^ d := by push_cast; rfl
    rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) d,
      ← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 from by ring]
    rfl
  have hTvnorm : ∀ v : EuclideanSpace ℝ (Fin (2 ^ d)),
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) v‖
        = |∑ j : Fin (2 ^ d), M 0 j * v.ofLp j| := by
    intro v
    rw [show (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) v
          = (Matrix.toEuclideanLin M) v from rfl]
    have hnorm1 : ‖(Matrix.toEuclideanLin M) v‖ = |((Matrix.toEuclideanLin M) v).ofLp 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, pow_two,
        Real.sqrt_mul_self (abs_nonneg _)]
    rw [hnorm1, Matrix.ofLp_toEuclideanLin_apply]
    congr 1
  have hnormv : ∀ v : EuclideanSpace ℝ (Fin (2 ^ d)),
      Real.sqrt (∑ j : Fin (2 ^ d), (v.ofLp j) ^ 2) = ‖v‖ := by
    intro v
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Real.norm_eq_abs]
  have hsqrtM : Real.sqrt (∑ j : Fin (2 ^ d), (M 0 j) ^ 2) = A * Real.rpow 2 ((d : ℝ) / 2) := by
    rw [hsumsq]
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ (((2 ^ d : ℕ)) : ℝ) by positivity)]
    rw [pow_two, Real.sqrt_mul_self hA, hsqrt]
    ring
  have hupper : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖
      ≤ A * Real.rpow 2 ((d : ℝ) / 2) := by
    apply ContinuousLinearMap.opNorm_le_bound
    · rw [← hsqrt]
      exact mul_nonneg hA (Real.sqrt_nonneg _)
    · intro v
      rw [hTvnorm v]
      calc |∑ j : Fin (2 ^ d), M 0 j * v.ofLp j|
          ≤ Real.sqrt (∑ j : Fin (2 ^ d), (M 0 j) ^ 2) *
              Real.sqrt (∑ j : Fin (2 ^ d), (v.ofLp j) ^ 2) := by
            refine abs_le.mpr ⟨?_, ?_⟩
            · have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (2 ^ d)))
                (fun j => -(M 0 j)) (fun j => v.ofLp j)
              have h3 := neg_le_neg h2
              simpa using h3
            · have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (2 ^ d)))
                (fun j => M 0 j) (fun j => v.ofLp j)
              simpa using h1
        _ = (A * Real.rpow 2 ((d : ℝ) / 2)) * ‖v‖ := by rw [hsqrtM, hnormv v]
  have hlower : A * Real.rpow 2 ((d : ℝ) / 2)
      ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := by
    by_cases hA0 : A = 0
    · rw [hA0, zero_mul]
      exact norm_nonneg _
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hrpow_sq : (Real.rpow 2 ((d : ℝ) / 2)) ^ 2 = (((2 ^ d : ℕ)) : ℝ) := by
        rw [← hsqrt, pow_two,
          ← Real.sqrt_mul (show (0 : ℝ) ≤ (((2 ^ d : ℕ)) : ℝ) by positivity),
          Real.sqrt_mul_self (show (0 : ℝ) ≤ (((2 ^ d : ℕ)) : ℝ) by positivity)]
      have hc_sq : (A * Real.rpow 2 ((d : ℝ) / 2)) ^ 2 = (((2 ^ d : ℕ)) : ℝ) * A ^ 2 := by
        rw [mul_pow, hrpow_sq]; ring
      let x : EuclideanSpace ℝ (Fin (2 ^ d)) := WithLp.toLp 2 (fun j => M 0 j)
      have hxof : ∀ j, x.ofLp j = M 0 j := fun j => rfl
      have hxnorm : ‖x‖ = A * Real.rpow 2 ((d : ℝ) / 2) := by
        rw [← hnormv x]
        rw [show (∑ j : Fin (2 ^ d), (x.ofLp j) ^ 2) = ∑ j : Fin (2 ^ d), (M 0 j) ^ 2 from
          Finset.sum_congr rfl (fun j _ => by rw [hxof])]
        exact hsqrtM
      have hsumx : (∑ j : Fin (2 ^ d), M 0 j * x.ofLp j) = (((2 ^ d : ℕ)) : ℝ) * A ^ 2 := by
        rw [show (∑ j : Fin (2 ^ d), M 0 j * x.ofLp j) = ∑ j : Fin (2 ^ d), (M 0 j) ^ 2 from
          Finset.sum_congr rfl (fun j _ => by rw [hxof]; ring)]
        exact hsumsq
      have hTxval : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x‖
          = (A * Real.rpow 2 ((d : ℝ) / 2)) ^ 2 := by
        rw [hTvnorm x, hsumx, hc_sq, abs_of_nonneg (by positivity)]
      have hxne : x ≠ 0 := by
        intro hx
        have h0 : x.ofLp 0 = 0 := by rw [hx]; simp
        rw [hxof 0] at h0
        rcases hM 0 with h | h
        · rw [h] at h0; exact hA0 h0
        · rw [h] at h0; exact hA0 (neg_eq_zero.mp h0)
      have hcpos : 0 < A * Real.rpow 2 ((d : ℝ) / 2) := by
        rw [← hxnorm]
        exact norm_pos_iff.mpr hxne
      have hle := ContinuousLinearMap.le_opNorm
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x
      rw [hTxval, hxnorm] at hle
      have hstep : (A * Real.rpow 2 ((d : ℝ) / 2)) * (A * Real.rpow 2 ((d : ℝ) / 2))
          ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ *
              (A * Real.rpow 2 ((d : ℝ) / 2)) := by
        rw [← pow_two]; exact hle
      exact le_of_mul_le_mul_right hstep hcpos
  exact le_antisymm hupper hlower
  /- @proof-region region.target-node.session.ccf6737c085ea1a3 end -/

end
end Statlib.Imported

