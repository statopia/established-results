import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_4184773118_dfc03219_f9917dc5

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_1175010768_00768e18 : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (hlam : 0 < lam) (w x : H),
    Real.cosh (lam * ‖w + x‖) ≤
      Real.cosh (lam * ‖w‖)
        + lam * (Real.sinh (lam * ‖w‖) / ‖w‖) * inner ℝ w x
        + Real.cosh (lam * ‖w‖) * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) := by
  /- @proof-region region.target-node.session.f42b06d8f7dcee69 begin -/
  intros
  rename_i lm hlm v y
  by_cases hc : ‖v‖ = 0
  · have hv : v = 0 := norm_eq_zero.mp hc
    rw [hv]
    simp only [norm_zero, zero_add, mul_zero, zero_mul, zero_div,
      Real.cosh_zero, Real.sinh_zero, one_mul, add_zero]
    have ht : 0 ≤ lm * ‖y‖ := mul_nonneg hlm.le (norm_nonneg y)
    have h1 : lm * ‖y‖ ≤ Real.sinh (lm * ‖y‖) := Real.self_le_sinh_iff.mpr ht
    have h2 := Real.cosh_add_sinh (lm * ‖y‖)
    linarith
  · have hcpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hc)
    set g : ℝ → ℝ := fun p => Real.cosh (lm * Real.sqrt (‖v‖ ^ 2 + 2 * p + ‖y‖ ^ 2)) - (Real.cosh (lm * ‖v‖) + (lm * Real.sinh (lm * ‖v‖) / ‖v‖) * p + Real.cosh (lm * ‖v‖) * (Real.exp (lm * ‖y‖) - 1 - lm * ‖y‖)) with hgdef
    have hg : ConvexOn ℝ (Set.Icc (-(‖v‖ * ‖y‖)) (‖v‖ * ‖y‖)) g := by
      rw [hgdef]
      exact statopia_math_node_4184773118_dfc03219 lm ‖v‖ ‖y‖ hlm hcpos (norm_nonneg y)
    have hle : -(‖v‖ * ‖y‖) ≤ ‖v‖ * ‖y‖ := by
      have h0 : 0 ≤ ‖v‖ * ‖y‖ := mul_nonneg (norm_nonneg v) (norm_nonneg y)
      linarith
    have hxm : (-(‖v‖ * ‖y‖)) ∈ Set.Icc (-(‖v‖ * ‖y‖)) (‖v‖ * ‖y‖) := Set.left_mem_Icc.mpr hle
    have hym : (‖v‖ * ‖y‖) ∈ Set.Icc (-(‖v‖ * ‖y‖)) (‖v‖ * ‖y‖) := Set.right_mem_Icc.mpr hle
    have hp_abs : |inner ℝ v y| ≤ ‖v‖ * ‖y‖ := abs_real_inner_le_norm v y
    have hp_mem : inner ℝ v y ∈ Set.Icc (-(‖v‖ * ‖y‖)) (‖v‖ * ‖y‖) := Set.mem_Icc.mpr (abs_le.mp hp_abs)
    have hseg : inner ℝ v y ∈ segment ℝ (-(‖v‖ * ‖y‖)) (‖v‖ * ‖y‖) := by
      rw [segment_eq_Icc', min_eq_left hle, max_eq_right hle]
      exact hp_mem
    have hbound := ConvexOn.le_on_segment hg hxm hym hseg
    have hgneg : g (-(‖v‖ * ‖y‖)) ≤ 0 := by
      have hB : ∀ a b : ℝ, 0 ≤ b → Real.cosh (a - b) ≤ Real.cosh a - b * Real.sinh a + Real.cosh a * (Real.exp b - 1 - b) := by
        intro a b hb
        have hsb : b ≤ Real.sinh b := Real.self_le_sinh_iff.mpr hb
        have h1 : 0 ≤ Real.sinh b - b := by linarith
        have h2 : 0 ≤ Real.cosh a + Real.sinh a := by
          rw [Real.cosh_add_sinh a]
          exact (Real.exp_pos a).le
        have hcoshsub : Real.cosh (a - b) = Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b := by
          rw [sub_eq_add_neg, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]
          ring
        have hkey : Real.cosh a - b * Real.sinh a + Real.cosh a * (Real.exp b - 1 - b) - Real.cosh (a - b) = (Real.sinh b - b) * (Real.cosh a + Real.sinh a) := by
          rw [hcoshsub, ← Real.cosh_add_sinh b]
          ring
        have hnn : 0 ≤ (Real.sinh b - b) * (Real.cosh a + Real.sinh a) := mul_nonneg h1 h2
        linarith [hkey, hnn]
      have hcoshabs : ∀ s : ℝ, Real.cosh (|s|) = Real.cosh s := by
        intro s
        rcases le_total 0 s with hs | hs
        · rw [abs_of_nonneg hs]
        · rw [abs_of_nonpos hs, Real.cosh_neg]
      simp only [hgdef]
      have hs : Real.sqrt (‖v‖ ^ 2 + 2 * (-(‖v‖ * ‖y‖)) + ‖y‖ ^ 2) = |‖v‖ - ‖y‖| := by
        have hsq : ‖v‖ ^ 2 + 2 * (-(‖v‖ * ‖y‖)) + ‖y‖ ^ 2 = (‖v‖ - ‖y‖) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq_eq_abs]
      rw [hs]
      have habs : lm * |‖v‖ - ‖y‖| = |lm * ‖v‖ - lm * ‖y‖| := by
        rw [← mul_sub, abs_mul, abs_of_pos hlm]
      rw [habs, hcoshabs]
      have hkey2 : (lm * Real.sinh (lm * ‖v‖) / ‖v‖) * (-(‖v‖ * ‖y‖)) = -(lm * ‖y‖ * Real.sinh (lm * ‖v‖)) := by
        have hvne : ‖v‖ ≠ 0 := ne_of_gt hcpos
        field_simp
      rw [hkey2]
      have hBinst := hB (lm * ‖v‖) (lm * ‖y‖) (mul_nonneg hlm.le (norm_nonneg y))
      linarith [hBinst]
    have hgpos : g (‖v‖ * ‖y‖) ≤ 0 := by
      have hA : ∀ a b : ℝ, 0 ≤ b → Real.cosh (a + b) ≤ Real.cosh a + b * Real.sinh a + Real.cosh a * (Real.exp b - 1 - b) := by
        intro a b hb
        have hsb : b ≤ Real.sinh b := Real.self_le_sinh_iff.mpr hb
        have h1 : 0 ≤ Real.sinh b - b := by linarith
        have h2 : 0 ≤ Real.cosh a - Real.sinh a := by
          rw [Real.cosh_sub_sinh a]
          exact (Real.exp_pos (-a)).le
        have hkey : Real.cosh a + b * Real.sinh a + Real.cosh a * (Real.exp b - 1 - b) - Real.cosh (a + b) = (Real.sinh b - b) * (Real.cosh a - Real.sinh a) := by
          rw [Real.cosh_add, ← Real.cosh_add_sinh b]
          ring
        have hnn : 0 ≤ (Real.sinh b - b) * (Real.cosh a - Real.sinh a) := mul_nonneg h1 h2
        linarith [hkey, hnn]
      simp only [hgdef]
      have hs : Real.sqrt (‖v‖ ^ 2 + 2 * (‖v‖ * ‖y‖) + ‖y‖ ^ 2) = ‖v‖ + ‖y‖ := by
        have hsq : ‖v‖ ^ 2 + 2 * (‖v‖ * ‖y‖) + ‖y‖ ^ 2 = (‖v‖ + ‖y‖) ^ 2 := by ring
        rw [hsq]
        exact Real.sqrt_sq (by positivity)
      rw [hs, mul_add]
      have hkey2 : (lm * Real.sinh (lm * ‖v‖) / ‖v‖) * (‖v‖ * ‖y‖) = (lm * ‖y‖) * Real.sinh (lm * ‖v‖) := by
        have hvne : ‖v‖ ≠ 0 := ne_of_gt hcpos
        field_simp
      rw [hkey2]
      have hAinst := hA (lm * ‖v‖) (lm * ‖y‖) (mul_nonneg hlm.le (norm_nonneg y))
      linarith [hAinst]
    have hgp : g (inner ℝ v y) ≤ 0 := le_trans hbound (max_le hgneg hgpos)
    simp only [hgdef] at hgp
    have heq : (lm * Real.sinh (lm * ‖v‖) / ‖v‖) * inner ℝ v y = lm * (Real.sinh (lm * ‖v‖) / ‖v‖) * inner ℝ v y := by ring
    rw [heq] at hgp
    have hmainsqrt : Real.sqrt (‖v‖ ^ 2 + 2 * inner ℝ v y + ‖y‖ ^ 2) = ‖v + y‖ := by
      rw [← norm_add_sq_real v y]
      exact Real.sqrt_sq (norm_nonneg (v + y))
    have hmain : Real.cosh (lm * Real.sqrt (‖v‖ ^ 2 + 2 * inner ℝ v y + ‖y‖ ^ 2)) ≤ Real.cosh (lm * ‖v‖) + lm * (Real.sinh (lm * ‖v‖) / ‖v‖) * inner ℝ v y + Real.cosh (lm * ‖v‖) * (Real.exp (lm * ‖y‖) - 1 - lm * ‖y‖) := by
      linarith [hgp]
    rw [hmainsqrt] at hmain
    exact hmain
  /- @proof-region region.target-node.session.f42b06d8f7dcee69 end -/

end Statlib.Imported
end

