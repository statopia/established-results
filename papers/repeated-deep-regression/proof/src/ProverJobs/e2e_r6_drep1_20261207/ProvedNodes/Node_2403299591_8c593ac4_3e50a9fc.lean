import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2403299591_8c593ac4 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Measurable Z) {B : ℝ} (hB : 0 ≤ B)
    (hexp : Integrable (fun ω => Real.exp (|Z ω| / B)) μ)
    (h_exp : 0 < B → ∫ ω, Real.exp (|Z ω| / B) ∂μ ≤ 2)
    (h_zero : B = 0 → ∀ᵐ ω ∂μ, Z ω = 0)
    {beta : ℝ} (hbeta : 0 ≤ beta),
    ∫ ω, |(Z ω - Real.sign (Z ω) * min (|Z ω|) beta)| ∂μ
      ≤ 2 * B * Real.exp (-beta / B) := by
  /- @proof-region region.target-node.session.b2dd78c8f30e06f4 begin -/
  intro Ω _ μ _ Z _ B hB hexp h_exp h_zero beta hbeta
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have hZ0 : ∀ᵐ ω ∂μ, Z ω = 0 := h_zero hB0.symm
    have hae : (fun ω => |(Z ω - Real.sign (Z ω) * min (|Z ω|) beta)|) =ᵐ[μ]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hZ0] with ω hω
      rw [hω, Real.sign_zero]
      have hmin : min |(0 : ℝ)| beta = 0 := by
        rw [abs_zero]
        exact min_eq_left hbeta
      rw [hmin, mul_zero, sub_zero, abs_zero]
    have h0 : (∫ ω, |(Z ω - Real.sign (Z ω) * min (|Z ω|) beta)| ∂μ) = 0 := by
      rw [integral_congr_ae hae]
      simp
    rw [h0, ← hB0]
    simp
  · have hBne : B ≠ 0 := ne_of_gt hBpos
    have hpt0 : |((0 : ℝ) - 0 * min |(0 : ℝ)| beta)| = max 0 (|(0 : ℝ)| - beta) := by
      have hmin : min |(0 : ℝ)| beta = 0 := by
        rw [abs_zero]
        exact min_eq_left hbeta
      rw [hmin, mul_zero, sub_zero, abs_zero]
      have hle : (0 : ℝ) - beta ≤ 0 := by linarith
      rw [max_eq_left hle]
    have hpoint : ∀ z : ℝ, |z - Real.sign z * min |z| beta| = max 0 (|z| - beta) := by
      intro z
      rcases le_total 0 z with hz | hz
      · rcases eq_or_lt_of_le hz with hz0 | hzpos
        · rw [← hz0, Real.sign_zero]
          exact hpt0
        · have hsign : Real.sign z = 1 := Real.sign_of_pos hzpos
          have habs : |z| = z := abs_of_nonneg hzpos.le
          rw [hsign, habs, one_mul]
          rcases le_total z beta with hb1 | hb1
          · have hmin : min z beta = z := min_eq_left hb1
            rw [hmin, sub_self, abs_zero]
            have hsub : z - beta ≤ 0 := by linarith
            rw [max_eq_left hsub]
          · have hmin : min z beta = beta := min_eq_right hb1
            rw [hmin]
            have hsub : 0 ≤ z - beta := by linarith
            rw [abs_of_nonneg hsub, max_eq_right hsub]
      · rcases eq_or_lt_of_le hz with hz0 | hzneg
        · rw [hz0, Real.sign_zero]
          exact hpt0
        · have hsign : Real.sign z = -1 := Real.sign_of_neg hzneg
          have habs : |z| = -z := abs_of_nonpos hzneg.le
          rw [hsign, habs]
          have hcalc : z - -1 * min (-z) beta = -(-z - min (-z) beta) := by ring
          rw [hcalc, abs_neg]
          rcases le_total (-z) beta with hb1 | hb1
          · have hmin : min (-z) beta = -z := min_eq_left hb1
            rw [hmin, sub_self, abs_zero]
            have hsub : -z - beta ≤ 0 := by linarith
            rw [max_eq_left hsub]
          · have hmin : min (-z) beta = beta := min_eq_right hb1
            rw [hmin]
            have hsub : 0 ≤ -z - beta := by linarith
            rw [abs_of_nonneg hsub, max_eq_right hsub]
    have hpt_exp : ∀ z : ℝ, max 0 (|z| - beta) ≤ B * Real.exp (-beta / B) * Real.exp (|z| / B) := by
      intro z
      set s := |z| with hs
      rcases le_total s beta with hle | hlt
      · have hsub : s - beta ≤ 0 := by linarith
        rw [max_eq_left hsub]
        positivity
      · have hsub : 0 ≤ s - beta := by linarith
        rw [max_eq_right hsub]
        have hexp_split : Real.exp (-beta / B) * Real.exp (s / B) = Real.exp ((s - beta) / B) := by
          rw [← Real.exp_add]
          congr 1
          field_simp
          ring
        have hx : (s - beta) / B ≤ Real.exp ((s - beta) / B) := by
          have h1 := Real.add_one_le_exp ((s - beta) / B)
          linarith
        have hBx : B * ((s - beta) / B) = s - beta := by
          field_simp
        have hmul : s - beta ≤ B * Real.exp ((s - beta) / B) := by
          have h2 : B * ((s - beta) / B) ≤ B * Real.exp ((s - beta) / B) :=
            mul_le_mul_of_nonneg_left hx hBpos.le
          rwa [hBx] at h2
        calc s - beta ≤ B * Real.exp ((s - beta) / B) := hmul
          _ = B * Real.exp (-beta / B) * Real.exp (s / B) := by
              rw [← hexp_split]
              ring
    have hle_ae : (fun ω => |(Z ω - Real.sign (Z ω) * min (|Z ω|) beta)|) ≤ᵐ[μ]
        (fun ω => B * Real.exp (-beta / B) * Real.exp (|Z ω| / B)) := by
      filter_upwards with ω
      rw [hpoint (Z ω)]
      exact hpt_exp (Z ω)
    have hnonneg : 0 ≤ᵐ[μ] (fun ω => |(Z ω - Real.sign (Z ω) * min (|Z ω|) beta)|) := by
      filter_upwards with ω
      exact abs_nonneg (Z ω - Real.sign (Z ω) * min (|Z ω|) beta)
    have hg_int : Integrable (fun ω => B * Real.exp (-beta / B) * Real.exp (|Z ω| / B)) μ :=
      hexp.const_mul (B * Real.exp (-beta / B))
    calc (∫ ω, |(Z ω - Real.sign (Z ω) * min (|Z ω|) beta)| ∂μ)
        ≤ ∫ ω, B * Real.exp (-beta / B) * Real.exp (|Z ω| / B) ∂μ :=
          integral_mono_of_nonneg hnonneg hg_int hle_ae
      _ = B * Real.exp (-beta / B) * ∫ ω, Real.exp (|Z ω| / B) ∂μ :=
          integral_const_mul (B * Real.exp (-beta / B)) (fun ω => Real.exp (|Z ω| / B))
      _ ≤ B * Real.exp (-beta / B) * 2 :=
          mul_le_mul_of_nonneg_left (h_exp hBpos) (by positivity)
      _ = 2 * B * Real.exp (-beta / B) := by ring_nf
  /- @proof-region region.target-node.session.b2dd78c8f30e06f4 end -/

end

end Statlib.Imported

