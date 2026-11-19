import Lean
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Vocabulary
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Base
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_1833846285_2a32ec27_4ed49102
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_3314916751_d58521d5_dac70927
import ProverJobs.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.ProvedNodes.Node_3993978877_871e932a_8f166693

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
theorem statopia_math_node_3095813645_0b19ee70 : ∀ (D : ℕ) (hD : 0 < D) (f : ℝ → ℝ)
    (h_node : ∀ j : ℕ, j ≤ 2 ^ D →
      f ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) = ((j : ℝ) * ((2 : ℝ) ^ D)⁻¹) ^ 2)
    (h_lin : ∀ (j : ℕ), j < 2 ^ D → ∀ x : ℝ,
      (j : ℝ) * ((2 : ℝ) ^ D)⁻¹ < x → x < ((j : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ →
      f x = (2 * (j : ℝ) + 1) * x * ((2 : ℝ) ^ D)⁻¹
              - (j : ℝ) * ((j : ℝ) + 1) * (((2 : ℝ) ^ D)⁻¹) ^ 2),
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1 := by
  /- @proof-region region.target-node.session.e5dd6a12a08225d6 begin -/
  intro D hD f h_node h_lin x hx
  rw [Set.mem_Icc] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hδpos : (0 : ℝ) < ((2 : ℝ) ^ D)⁻¹ := inv_pos.mpr hpowpos
  have hpowmulp : (2 : ℝ) ^ D * ((2 : ℝ) ^ D)⁻¹ = 1 := mul_inv_cancel₀ hpowpos.ne'
  obtain ⟨hk_le, hkδx, hxk1, hkδ0, hkδ1⟩ :=
    statopia_math_node_3314916751_d58521d5 D hD x hx0 hx1
  have heval := statopia_math_node_1833846285_2a32ec27 D hD f h_node h_lin x hx0 hx1
  constructor
  · have hxK : (0 : ℝ) ≤ x - (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) * ((2 : ℝ) ^ D)⁻¹ := by
      linarith [hkδx]
    have hsq1 : (0 : ℝ) ≤ ((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) * ((2 : ℝ) ^ D)⁻¹) ^ 2 :=
      sq_nonneg _
    have hfac : (0 : ℝ) ≤ 2 * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1 := by positivity
    have hprod : (0 : ℝ) ≤ (2 * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹
        * (x - (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) * ((2 : ℝ) ^ D)⁻¹) :=
      mul_nonneg (mul_nonneg hfac hδpos.le) hxK
    rw [heval]
    linarith [hsq1, hprod]
  · rcases lt_or_ge (Nat.floor (x * (2 : ℝ) ^ D)) (2 ^ D) with hklt | hkge
    · have hcast_nat : Nat.floor (x * (2 : ℝ) ^ D) + 1 ≤ 2 ^ D := hklt
      have hcast : (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1 ≤ (2 : ℝ) ^ D := by
        have h1 : ((Nat.floor (x * (2 : ℝ) ^ D) + 1 : ℕ) : ℝ) ≤ ((2 ^ D : ℕ) : ℝ) := by
          exact_mod_cast hcast_nat
        have h2 : ((2 ^ D : ℕ) : ℝ) = (2 : ℝ) ^ D := by push_cast; ring
        push_cast at h1
        linarith
      have hmulδ : ((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hcast hδpos.le
        rwa [hpowmulp] at h
      have hk0 : (0 : ℝ) ≤ (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1 := by positivity
      have ht0 : (0 : ℝ) ≤ ((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ :=
        mul_nonneg hk0 hδpos.le
      have hsq : (((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹) ^ 2 ≤ 1 := by
        have hm := mul_le_mul hmulδ hmulδ ht0 (by norm_num : (0 : ℝ) ≤ 1)
        nlinarith [hm]
      have hup : f x ≤ (((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹) ^ 2 := by
        have hid : (((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹) ^ 2
            - ((2 * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * x * ((2 : ℝ) ^ D)⁻¹
              - (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) * ((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1)
                * (((2 : ℝ) ^ D)⁻¹) ^ 2)
            = (2 * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹
              * (((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ - x) := by
          ring
        have hc : (0 : ℝ) ≤ ((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ - x := by
          linarith [hxk1]
        have hnn : (0 : ℝ) ≤ (2 * (Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹
            * (((Nat.floor (x * (2 : ℝ) ^ D) : ℝ) + 1) * ((2 : ℝ) ^ D)⁻¹ - x) :=
          mul_nonneg (mul_nonneg (by positivity) hδpos.le) hc
        rw [heval]
        linarith [hid, hnn]
      linarith [hup, hsq]
    · have hkeq : Nat.floor (x * (2 : ℝ) ^ D) = 2 ^ D := le_antisymm hk_le hkge
      have hone : ((2 : ℝ) ^ D)⁻¹ * ((2 ^ D : ℕ) : ℝ) = 1 := by
        have h2 : ((2 ^ D : ℕ) : ℝ) = (2 : ℝ) ^ D := by push_cast; ring
        rw [h2, mul_comm]
        exact hpowmulp
      have hxone : x = 1 := by
        refine le_antisymm hx1 ?_
        have h := hkδx
        rw [hkeq, hone] at h
        exact h
      have hf1 : f 1 = 1 := by
        have h := h_node (2 ^ D) (le_refl (2 ^ D))
        have harg : ((2 ^ D : ℕ) : ℝ) * ((2 : ℝ) ^ D)⁻¹ = 1 := by
          have h2 : ((2 ^ D : ℕ) : ℝ) = (2 : ℝ) ^ D := by push_cast; ring
          rw [h2]
          exact mul_inv_cancel₀ hpowpos.ne'
        rw [harg] at h
        simpa using h
      simp [hxone, hf1]
  /- @proof-region region.target-node.session.e5dd6a12a08225d6 end -/

end Statlib.Imported

