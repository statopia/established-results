import Lean
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Vocabulary
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Base

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_613533746_40d2a539 : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ) (hh : ∀ k : Fin d, 0 < h k)
    (B : ℝ) (hB : 0 ≤ B) (D : ℝ) (hD : D ≠ 0),
    (∀ (gamma gamma' : Fin d → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ ((t • gamma + (1 - t) • gamma') k)
        = ((2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k)) ^ t
          * ((2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma' k)) ^ (1 - t)) ∧
    (∀ (gamma gamma' : Fin d → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |D| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k) →
      |D| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma' k) →
      |D| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ ((t • gamma + (1 - t) • gamma') k)) := by
  /- @proof-region region.target-node.session.7459a2195acfbeb5 begin -/
  intro d hd h hh B hB D hD
  have keyA : ∀ (gamma gamma2 : Fin d → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ ((t • gamma + (1 - t) • gamma2) k)
        = ((2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k)) ^ t
          * ((2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma2 k)) ^ (1 - t) := by
    intro gamma gamma2 t ht0 ht1
    set C : ℝ := (2 : ℝ) ^ d * B with hC
    set P1 : ℝ := ∏ k : Fin d, (h k) ^ (gamma k) with hP1def
    set P2 : ℝ := ∏ k : Fin d, (h k) ^ (gamma2 k) with hP2def
    set Q : ℝ := ∏ k : Fin d, (h k) ^ ((t • gamma + (1 - t) • gamma2) k) with hQdef
    have h1t : 0 ≤ 1 - t := by linarith
    have hCnonneg : 0 ≤ C := by
      rw [hC]
      exact mul_nonneg (pow_nonneg (by norm_num) d) hB
    have hP1pos : 0 < P1 := by
      rw [hP1def]
      exact Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hh k) (gamma k))
    have hP2pos : 0 < P2 := by
      rw [hP2def]
      exact Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hh k) (gamma2 k))
    have hstep : ∀ k : Fin d, (h k) ^ ((t • gamma + (1 - t) • gamma2) k)
        = ((h k) ^ (gamma k)) ^ t * ((h k) ^ (gamma2 k)) ^ (1 - t) := by
      intro k
      have hk : (t • gamma + (1 - t) • gamma2) k = t * gamma k + (1 - t) * gamma2 k := by
        simp
      rw [hk, Real.rpow_add (hh k)]
      have e1 : (h k) ^ (t * gamma k) = ((h k) ^ (gamma k)) ^ t := by
        rw [mul_comm t (gamma k), Real.rpow_mul (hh k).le]
      have e2 : (h k) ^ ((1 - t) * gamma2 k) = ((h k) ^ (gamma2 k)) ^ (1 - t) := by
        rw [mul_comm (1 - t) (gamma2 k), Real.rpow_mul (hh k).le]
      rw [e1, e2]
    have hQ : Q = ∏ k : Fin d, (((h k) ^ (gamma k)) ^ t * ((h k) ^ (gamma2 k)) ^ (1 - t)) := by
      rw [hQdef]
      exact Finset.prod_congr rfl (fun k _ => hstep k)
    have hsplit : ∏ k : Fin d, (((h k) ^ (gamma k)) ^ t * ((h k) ^ (gamma2 k)) ^ (1 - t))
        = (∏ k : Fin d, ((h k) ^ (gamma k)) ^ t)
          * ∏ k : Fin d, ((h k) ^ (gamma2 k)) ^ (1 - t) :=
      Finset.prod_mul_distrib
    have hp1 : ∏ k : Fin d, ((h k) ^ (gamma k)) ^ t = (∏ k : Fin d, (h k) ^ (gamma k)) ^ t :=
      Real.finset_prod_rpow Finset.univ (fun k => (h k) ^ (gamma k))
        (fun k _ => (Real.rpow_pos_of_pos (hh k) (gamma k)).le) t
    have hp2 : ∏ k : Fin d, ((h k) ^ (gamma2 k)) ^ (1 - t)
        = (∏ k : Fin d, (h k) ^ (gamma2 k)) ^ (1 - t) :=
      Real.finset_prod_rpow Finset.univ (fun k => (h k) ^ (gamma2 k))
        (fun k _ => (Real.rpow_pos_of_pos (hh k) (gamma2 k)).le) (1 - t)
    have hP : Q = P1 ^ t * P2 ^ (1 - t) := by
      rw [hQ, hsplit, hp1, hp2, ← hP1def, ← hP2def]
    have hCid : C ^ t * C ^ (1 - t) = C := by
      rw [← Real.rpow_add_of_nonneg hCnonneg ht0 h1t, show t + (1 - t) = 1 by ring,
        Real.rpow_one]
    calc C * Q = C * (P1 ^ t * P2 ^ (1 - t)) := by rw [hP]
      _ = (C ^ t * C ^ (1 - t)) * (P1 ^ t * P2 ^ (1 - t)) := by rw [hCid]
      _ = (C ^ t * P1 ^ t) * (C ^ (1 - t) * P2 ^ (1 - t)) := mul_mul_mul_comm _ _ _ _
      _ = (C * P1) ^ t * (C * P2) ^ (1 - t) := by
            rw [Real.mul_rpow hCnonneg hP1pos.le, Real.mul_rpow hCnonneg hP2pos.le]
  constructor
  · intro gamma gamma2 t ht0 ht1
    exact keyA gamma gamma2 t ht0 ht1
  · intro gamma gamma2 t ht0 ht1 h1 h2
    have h1t : 0 ≤ 1 - t := by linarith
    have hDabs : |D| = |D| ^ t * |D| ^ (1 - t) := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg D) ht0 h1t, show t + (1 - t) = 1 by ring,
        Real.rpow_one]
    calc |D| = |D| ^ t * |D| ^ (1 - t) := hDabs
      _ ≤ ((2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k)) ^ t
            * ((2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma2 k)) ^ (1 - t) := by
            refine mul_le_mul (Real.rpow_le_rpow (abs_nonneg D) h1 ht0)
              (Real.rpow_le_rpow (abs_nonneg D) h2 h1t)
              (Real.rpow_nonneg (abs_nonneg D) (1 - t))
              (Real.rpow_nonneg (le_trans (abs_nonneg D) h1) t)
      _ = (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ ((t • gamma + (1 - t) • gamma2) k) :=
            (keyA gamma gamma2 t ht0 ht1).symm
  /- @proof-region region.target-node.session.7459a2195acfbeb5 end -/

end Statlib.Imported

