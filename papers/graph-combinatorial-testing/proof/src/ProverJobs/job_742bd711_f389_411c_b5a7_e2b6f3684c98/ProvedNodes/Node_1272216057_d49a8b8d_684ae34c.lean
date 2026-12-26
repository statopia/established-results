import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Statlib.StatFoundation.BasicAnalysis.ExponentialBounds

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1272216057_d49a8b8d : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (hXnonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (lam : ℝ) (hlam : 0 < lam) (hmean : (∫ ω, X ω ∂P) = lam)
    (hmgf : ∀ t : ℝ, 0 < t →
      Integrable (fun ω => Real.exp (t * X ω)) P ∧
        mgf X P t ≤ Real.exp (lam * (Real.exp t - 1)))
    (d : ℝ) (hd : 0 < d),
    (∫ ω, (X ω / lam) ^ d ∂P) ≤ ((d / lam) / Real.log (1 + d / lam)) ^ d ∧
    ((d / lam) / Real.log (1 + d / lam)) ^ d ≤ (1 + d / (2 * lam)) ^ d ∧
    (1 + d / (2 * lam)) ^ d ≤ Real.exp (d ^ (2 : ℕ) / (2 * lam)) := by
  /- @proof-region region.external.fa12a56e2bf910aaaff289a208e35dfe begin -/
  intro Ω _ P _ X hX hXnonneg lam hlam _ hmgf d hd
  let u : ℝ := d / lam
  let t : ℝ := Real.log (1 + u)
  have hu : 0 < u := div_pos hd hlam
  have ht : 0 < t := Real.log_pos (by linarith)
  have hb : 0 < u / t := div_pos hu ht
  have hhalf : d / (2 * lam) = u / 2 := by
    dsimp [u]
    ring
  change (∫ ω, (X ω / lam) ^ d ∂P) ≤ (u / t) ^ d ∧
    (u / t) ^ d ≤ (1 + d / (2 * lam)) ^ d ∧
    (1 + d / (2 * lam)) ^ d ≤ Real.exp (d ^ (2 : ℕ) / (2 * lam))
  rw [hhalf]
  refine ⟨?_, ?_, ?_⟩
  · let C : ℝ := Real.exp (Real.log (u / t) * d - d)
    have hC : 0 < C := Real.exp_pos _
    have hpoint : ∀ x : ℝ, 0 ≤ x → (x / lam) ^ d ≤ C * Real.exp (t * x) := by
      intro x hx
      rcases hx.eq_or_lt with hzero | hxpos
      · rw [← hzero, zero_div, Real.zero_rpow hd.ne']
        exact mul_nonneg hC.le (Real.exp_pos _).le
      · have hxlam : 0 < x / lam := div_pos hxpos hlam
        have hratio : (x / lam) / (u / t) = t * x / d := by
          dsimp [u]
          field_simp [hlam.ne', ht.ne', hd.ne'] <;> ring
        have hlog : Real.log (x / lam) - Real.log (u / t) ≤ t * x / d - 1 := by
          rw [← Real.log_div hxlam.ne' hb.ne', hratio]
          exact Real.log_le_sub_one_of_pos (div_pos (mul_pos ht hxpos) hd)
        have hscaled := mul_le_mul_of_nonneg_right hlog hd.le
        have hcancel : (t * x / d) * d = t * x := by
          field_simp [hd.ne']
        rw [sub_mul, sub_mul, hcancel, one_mul] at hscaled
        rw [Real.rpow_def_of_pos hxlam, show C = Real.exp (Real.log (u / t) * d - d) from rfl,
          ← Real.exp_add, Real.exp_le_exp]
        linarith
    obtain ⟨hInt, hBound⟩ := hmgf t ht
    have hdom := hInt.const_mul C
    have hf : Integrable (fun ω => (X ω / lam) ^ d) P := by
      apply hdom.mono' ((hX.div_const lam).pow_const d).aestronglyMeasurable
      filter_upwards [hXnonneg] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hω hlam.le) d)]
      exact hpoint (X ω) hω
    have hEt : lam * (Real.exp t - 1) = d := by
      have hpos : 0 < 1 + u := by linarith
      change lam * (Real.exp (Real.log (1 + u)) - 1) = d
      rw [Real.exp_log hpos]
      dsimp [u]
      field_simp [hlam.ne'] <;> ring
    calc
      (∫ ω, (X ω / lam) ^ d ∂P) ≤ ∫ ω, C * Real.exp (t * X ω) ∂P := by
        apply integral_mono_ae hf hdom
        filter_upwards [hXnonneg] with ω hω using hpoint (X ω) hω
      _ = C * mgf X P t := by rw [integral_const_mul]; rfl
      _ ≤ C * Real.exp (lam * (Real.exp t - 1)) := mul_le_mul_of_nonneg_left hBound hC.le
      _ = (u / t) ^ d := by
        rw [hEt, Real.rpow_def_of_pos hb]
        change Real.exp (Real.log (u / t) * d - d) * Real.exp d = _
        rw [← Real.exp_add, sub_add_cancel]
  · apply Real.rpow_le_rpow hb.le _ hd.le
    have hlog : 2 * u / (u + 2) ≤ t := Real.le_log_one_add_of_nonneg hu.le
    have hden : 0 < u + 2 := by linarith
    have hm := (div_le_iff₀ hden).mp hlog
    apply (div_le_iff₀ ht).mpr
    linarith [hm, show t * (u + 2) = 2 * ((1 + u / 2) * t) by ring]
  · have hpos : 0 < 1 + u / 2 := by linarith
    have hlog : Real.log (1 + u / 2) ≤ u / 2 :=
      Statlib.StatFoundation.BasicAnalysis.ExponentialBounds.log_one_add_x_le_x (by linarith)
    rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp]
    calc
      Real.log (1 + u / 2) * d ≤ u / 2 * d := mul_le_mul_of_nonneg_right hlog hd.le
      _ = d ^ (2 : ℕ) / (2 * lam) := by
        dsimp [u]
        ring
  /- @proof-region region.external.fa12a56e2bf910aaaff289a208e35dfe end -/

end

end Statlib.Imported

