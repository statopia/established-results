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
theorem statopia_math_node_755451564_d02c5d98 : ∀ (d : ℕ) (J : Finset (Fin d))
    (h mu lam : Fin d → ℝ) (H beta s theta : ℝ)
    (hs : 0 < s) (hH : 0 < H) (hH1 : H ≤ 1) (hbeta : 0 < beta)
    (htheta : 0 < theta) (htheta1 : theta ≤ 1) (hst : s * (1 - theta) = beta)
    (hhpos : ∀ k ∈ J, 0 < h k) (hh1 : ∀ k ∈ J, h k ≤ 1)
    (hmulam : ∀ k : Fin d, mu k * theta = lam k),
    ((2 : ℝ) ^ J.card * (H / 2) ^ s) ^ (1 - theta) *
        ((2 : ℝ) ^ J.card * 2 * ∏ k ∈ J, (h k) ^ (mu k)) ^ theta
      ≤ (2 : ℝ) ^ J.card * 2 * (H ^ beta * ∏ k ∈ J, (h k) ^ (lam k)) := by
  /- @proof-region region.target-node.session.0185ab4f5d5d6a72 begin -/
  intro d J h mu lam H beta s theta hs hH hH1 hbeta htheta htheta1 hst hhpos hh1 hmulam
  have hC : (0 : ℝ) ≤ (2 : ℝ) ^ J.card := by positivity
  have hKpos : (0 : ℝ) < (2 : ℝ) ^ J.card * 2 := by positivity
  have hK : (0 : ℝ) ≤ (2 : ℝ) ^ J.card * 2 := le_of_lt hKpos
  have hX : (0 : ℝ) ≤ (H / 2) ^ s := Real.rpow_nonneg (show (0 : ℝ) ≤ H / 2 by linarith) s
  have hP : (0 : ℝ) ≤ ∏ k ∈ J, (h k) ^ (mu k) :=
    Finset.prod_nonneg (fun k hk => Real.rpow_nonneg (le_of_lt (hhpos k hk)) (mu k))
  have hPl : (0 : ℝ) ≤ ∏ k ∈ J, (h k) ^ (lam k) :=
    Finset.prod_nonneg (fun k hk => Real.rpow_nonneg (le_of_lt (hhpos k hk)) (lam k))
  have hXbeta : ((H / 2) ^ s) ^ (1 - theta) = (H / 2) ^ beta := by
    rw [← Real.rpow_mul (show (0 : ℝ) ≤ H / 2 by linarith) s (1 - theta), hst]
  have hPtheta : (∏ k ∈ J, (h k) ^ (mu k)) ^ theta = ∏ k ∈ J, (h k) ^ (lam k) := by
    rw [← Real.finset_prod_rpow J (fun k => (h k) ^ (mu k))
          (fun k hk => Real.rpow_nonneg (le_of_lt (hhpos k hk)) (mu k)) theta]
    apply Finset.prod_congr rfl
    intro k hk
    rw [← Real.rpow_mul (le_of_lt (hhpos k hk)) (mu k) theta, hmulam k]
  have hCK : (2 : ℝ) ^ J.card ≤ (2 : ℝ) ^ J.card * 2 := by linarith [hC]
  have h1 : ((2 : ℝ) ^ J.card) ^ (1 - theta) ≤ ((2 : ℝ) ^ J.card * 2) ^ (1 - theta) :=
    Real.rpow_le_rpow hC hCK (show (0 : ℝ) ≤ 1 - theta by linarith)
  have hKsplit : ((2 : ℝ) ^ J.card * 2) ^ (1 - theta) * ((2 : ℝ) ^ J.card * 2) ^ theta
      = (2 : ℝ) ^ J.card * 2 := by
    rw [← Real.rpow_add hKpos (1 - theta) theta,
      show (1 - theta) + theta = (1 : ℝ) by ring, Real.rpow_one]
  have hstep2 : ((2 : ℝ) ^ J.card) ^ (1 - theta) * ((2 : ℝ) ^ J.card * 2) ^ theta
      ≤ (2 : ℝ) ^ J.card * 2 := by
    have h2 : ((2 : ℝ) ^ J.card) ^ (1 - theta) * ((2 : ℝ) ^ J.card * 2) ^ theta
        ≤ ((2 : ℝ) ^ J.card * 2) ^ (1 - theta) * ((2 : ℝ) ^ J.card * 2) ^ theta :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hK theta)
    rw [hKsplit] at h2
    exact h2
  have hHB : (H / 2) ^ beta ≤ H ^ beta :=
    Real.rpow_le_rpow (show (0 : ℝ) ≤ H / 2 by linarith) (show H / 2 ≤ H by linarith)
      (le_of_lt hbeta)
  rw [Real.mul_rpow (z := 1 - theta) hC hX, Real.mul_rpow (z := theta) hK hP]
  rw [hXbeta, hPtheta]
  have hrearr : (((2 : ℝ) ^ J.card) ^ (1 - theta) * (H / 2) ^ beta) * (((2 : ℝ) ^ J.card * 2) ^ theta * (∏ k ∈ J, (h k) ^ (lam k)))
      = (((2 : ℝ) ^ J.card) ^ (1 - theta) * ((2 : ℝ) ^ J.card * 2) ^ theta) * ((H / 2) ^ beta * (∏ k ∈ J, (h k) ^ (lam k))) := by ring
  rw [hrearr]
  exact mul_le_mul hstep2 (mul_le_mul_of_nonneg_right hHB hPl)
    (mul_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ H / 2 by linarith) beta) hPl) hK
  /- @proof-region region.target-node.session.0185ab4f5d5d6a72 end -/

end
end Statlib.Imported

