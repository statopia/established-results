import Lean
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Vocabulary
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Base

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
theorem statopia_math_node_3314916751_d58521d5 : ∀ (D : ℕ) (hD : 0 < D) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
    Nat.floor (x * (2 : ℝ) ^ D) ≤ 2 ^ D ∧
      ((2 : ℝ) ^ D)⁻¹ * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) ≤ x ∧
      x < ((2 : ℝ) ^ D)⁻¹ * ((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) ∧
      0 ≤ ((2 : ℝ) ^ D)⁻¹ * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) ∧
      ((2 : ℝ) ^ D)⁻¹ * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) ≤ 1 := by
  /- @proof-region region.target-node.session.0de7b8624fdd67f6 begin -/
  intro D hD x hx0 hx1
  have h2pos : (0:ℝ) < (2:ℝ)^D := by positivity
  have h2ne : (2:ℝ)^D ≠ 0 := ne_of_gt h2pos
  have hinvpos : (0:ℝ) < ((2:ℝ)^D)⁻¹ := inv_pos.mpr h2pos
  have hinvnonneg : (0:ℝ) ≤ ((2:ℝ)^D)⁻¹ := le_of_lt hinvpos
  have hfold : ((2:ℝ)^D)⁻¹ * ((2:ℝ)^D) = 1 := inv_mul_cancel₀ h2ne
  have hx2 : x * (2:ℝ)^D ≤ ((2^D : ℕ) : ℝ) := by
    have h1 : x * (2:ℝ)^D ≤ (2:ℝ)^D := by
      simpa using mul_le_mul_of_nonneg_right hx1 (le_of_lt h2pos)
    calc x * (2:ℝ)^D ≤ (2:ℝ)^D := h1
      _ = ((2^D : ℕ) : ℝ) := by push_cast; ring
  set k := Nat.floor (x * (2:ℝ)^D) with hk
  have hfloor : (k:ℝ) ≤ x * (2:ℝ)^D := by
    rw [hk]
    exact Nat.floor_le (mul_nonneg hx0 (le_of_lt h2pos))
  have hkcast : (k:ℝ) ≤ ((2^D : ℕ) : ℝ) := le_trans hfloor hx2
  have hk_le : k ≤ 2^D := by exact_mod_cast hkcast
  have hlt : x * (2:ℝ)^D < (k:ℝ) + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one _
  have hmulx : ((2:ℝ)^D)⁻¹ * (x * (2:ℝ)^D) = x := by
    rw [mul_comm x ((2:ℝ)^D), ← mul_assoc, hfold, one_mul]
  refine ⟨hk_le, ?_, ?_, ?_, ?_⟩
  · calc ((2:ℝ)^D)⁻¹ * (k:ℝ) ≤ ((2:ℝ)^D)⁻¹ * (x * (2:ℝ)^D) :=
          mul_le_mul_of_nonneg_left hfloor hinvnonneg
      _ = x := hmulx
  · calc x = ((2:ℝ)^D)⁻¹ * (x * (2:ℝ)^D) := hmulx.symm
      _ < ((2:ℝ)^D)⁻¹ * ((k:ℝ) + 1) := mul_lt_mul_of_pos_left hlt hinvpos
  · exact mul_nonneg hinvnonneg (Nat.cast_nonneg k)
  · calc ((2:ℝ)^D)⁻¹ * (k:ℝ) ≤ ((2:ℝ)^D)⁻¹ * ((2^D : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hkcast hinvnonneg
      _ = 1 := by push_cast; exact hfold
  /- @proof-region region.target-node.session.0de7b8624fdd67f6 end -/

end Statlib.Imported

