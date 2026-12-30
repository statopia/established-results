import Lean
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Vocabulary
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Base

namespace PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DualRepresentations then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DualRepresentations))
open _root_.PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported.DualRepresentations
open DualRepresentations

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DualRepresentations then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DualRepresentations))
open _root_.PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported.DualRepresentations

set_option autoImplicit false in
theorem psd_cone_trace_supremum_7048fa69 : ∀ {d : ℕ}
    (H : SquareMatrix d) (hH : H.IsHermitian),
    let S : Set ℝ := tracePairing H '' {X : SquareMatrix d | X.PosSemidef}
    ((-H).PosSemidef → IsGreatest S 0) ∧
      (¬ (-H).PosSemidef → ¬ BddAbove S) := by
  /- @proof-region region.target-node.session.8e7825d4542bfb08 begin -/
  intro d H hH
  dsimp only
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · exact ⟨0, Matrix.PosSemidef.zero, by simp [tracePairing]⟩
    · rintro y ⟨X, hX, rfl⟩
      have hXp : X.PosSemidef := hX
      obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hXp
      have ht := (hn.conjTranspose_mul_mul_same B.conjTranspose).trace_nonneg
      have ht' : 0 ≤ Matrix.trace ((-H) * (B.conjTranspose * B)) := by
        rw [← mul_assoc, Matrix.trace_mul_cycle]
        simpa using ht
      have hr := (Complex.nonneg_iff.mp ht').1
      simpa [tracePairing] using hr
  · intro hn hb
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hn
    have hbad : ¬ ∀ u : Fin d → ℂ, 0 ≤ star u ⬝ᵥ (-H).mulVec u :=
      fun h => hn ⟨hH.neg, h⟩
    push_neg at hbad
    obtain ⟨u, hu⟩ := hbad
    let a : ℝ := (star u ⬝ᵥ H.mulVec u).re
    have ha : 0 < a := by
      apply lt_of_not_ge
      intro ha0
      apply hu
      apply Complex.nonneg_iff.mpr
      refine ⟨?_, (hH.neg.im_star_dotProduct_mulVec_self u).symm⟩
      simpa [Matrix.neg_mulVec, dotProduct_neg, a] using neg_nonneg.mpr ha0
    obtain ⟨b, hb⟩ := hb
    let t : ℝ := (max b 0 + 1) / a
    have ht : 0 ≤ t := by
      dsimp [t]
      have hm : 0 ≤ max b 0 := le_max_right _ _
      exact div_nonneg (add_nonneg hm zero_le_one) ha.le
    let X : SquareMatrix d := t • Matrix.vecMulVec u (star u)
    have hX : X.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star u).smul ht
    have htr : tracePairing H X = t * a := by
      unfold tracePairing X a
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, Matrix.mul_vecMulVec,
        Matrix.trace_vecMulVec, dotProduct_comm]
      rfl
    have hle : tracePairing H X ≤ b := hb ⟨X, hX, rfl⟩
    rw [htr] at hle
    have heq : t * a = max b 0 + 1 := by
      dsimp [t]
      exact div_mul_cancel₀ _ ha.ne'
    rw [heq] at hle
    exact (not_lt_of_ge (le_trans hle (le_max_left b 0))) (by simp)
  /- @proof-region region.target-node.session.8e7825d4542bfb08 end -/

end Statlib.Imported

