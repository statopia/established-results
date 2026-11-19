import Lean
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Vocabulary
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Base
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_3314916751_d58521d5_dac70927

namespace PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2272406350_14da0f00 : ∀ (D : ℕ) (hD : 0 < D) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (j : ℕ) (hj : j ≤ 2 ^ D),
    (2 * (j : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ * z
        - (j : ℝ) * ((j : ℝ) + 1) * (((2 : ℝ) ^ D)⁻¹) ^ 2
      ≤ (2 * (Nat.floor (z * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ * z
        - (Nat.floor (z * (2 : ℝ) ^ D) : ℝ)
            * ((Nat.floor (z * (2 : ℝ) ^ D) : ℝ) + 1)
            * (((2 : ℝ) ^ D)⁻¹) ^ 2 := by
  /- @proof-region region.target-node.session.eb288821cced8bf5 begin -/
  intro D hD z hz0 hz1 j hj
  set k : ℕ := Nat.floor (z * (2 : ℝ) ^ D) with hk
  obtain ⟨hk_le, hlb, hub, hk0, hk1⟩ :=
    statopia_math_node_3314916751_d58521d5 D hD z hz0 hz1
  rw [← hk] at hlb hub
  set δ : ℝ := ((2 : ℝ) ^ D)⁻¹ with hδdef

  have hδpos : 0 < δ := by
    rw [hδdef]
    exact inv_pos.mpr (by positivity)
  have hdiff : (2 * (k : ℝ) + 1) * δ * z - (k : ℝ) * ((k : ℝ) + 1) * δ ^ 2
      - ((2 * (j : ℝ) + 1) * δ * z - (j : ℝ) * ((j : ℝ) + 1) * δ ^ 2)
      = ((k : ℝ) - (j : ℝ)) * δ * (2 * z - δ * ((j : ℝ) + (k : ℝ) + 1)) := by
    ring
  have hmain : 0 ≤ ((k : ℝ) - (j : ℝ)) * δ * (2 * z - δ * ((j : ℝ) + (k : ℝ) + 1)) := by
    rcases lt_trichotomy j k with hlt | heq | hgt
    · have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by
        have h' : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        push_cast at h'
        exact h'
      have hkj : (0 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
        have h' : ((j : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hlt
        linarith
      have hbr : 0 ≤ 2 * z - δ * ((j : ℝ) + (k : ℝ) + 1) := by
        have h1 : δ * ((j : ℝ) + 1) ≤ δ * (k : ℝ) := mul_le_mul_of_nonneg_left hjk hδpos.le
        nlinarith [h1, hlb]
      exact mul_nonneg (mul_nonneg hkj hδpos.le) hbr
    · rw [heq]
      simp
    · have hkj : (k : ℝ) + 1 ≤ (j : ℝ) := by
        have h' : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        push_cast at h'
        exact h'
      have h1 : (k : ℝ) - (j : ℝ) ≤ 0 := by
        have h' : ((k : ℕ) : ℝ) < (j : ℝ) := by exact_mod_cast hgt
        linarith
      have hbr : 2 * z - δ * ((j : ℝ) + (k : ℝ) + 1) ≤ 0 := by
        have h2 : δ * ((k : ℝ) + 1) ≤ δ * (j : ℝ) := mul_le_mul_of_nonneg_left hkj hδpos.le
        nlinarith [hub, h2]
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 hδpos.le) hbr
  linarith [hdiff, hmain]

  /- @proof-region region.target-node.session.eb288821cced8bf5 end -/

end Statlib.Imported

