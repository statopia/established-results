import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_1175010768_00768e18_a2036ee8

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
theorem statopia_math_node_3785314067_9d95a13a : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {ν : Measure H} [IsProbabilityMeasure ν]
    {lam : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun x : H => Real.exp (lam * ‖x‖)) ν)
    (hid : Integrable (fun x : H => x) ν)
    (hcenter : ∫ x, x ∂ν = 0)
    (w : H),
    ∫ x, Real.cosh (lam * ‖w + x‖) ∂ν
      ≤ Real.cosh (lam * ‖w‖) *
          Real.exp (∫ x, (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) ∂ν) := by
  /- @proof-region region.target-node.session.f6c83e097cb7fe3e begin -/
  intro H _ _ _ _ _ ν _ lam hlam hexp hid hcenter w
  set A : ℝ := Real.cosh (lam * ‖w‖) with hA
  set L : ℝ := lam * (Real.sinh (lam * ‖w‖) / ‖w‖) with hL
  set S : ℝ := ∫ x : H, (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) ∂ν with hS
  have hpoint : ∀ x : H, Real.cosh (lam * ‖w + x‖) ≤ A + L * inner ℝ w x + A * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) := by
    intro x
    have h := statopia_math_node_1175010768_00768e18 lam hlam w x
    rw [hA, hL]
    exact h
  have hnorm_le : ∀ x : H, ‖x‖ ≤ (1 / lam) * Real.exp (lam * ‖x‖) := by
    intro x
    have h1 : lam * ‖x‖ ≤ Real.exp (lam * ‖x‖) := by
      have h := Real.add_one_le_exp (lam * ‖x‖)
      linarith
    have h3 : (1 / lam) * (lam * ‖x‖) = ‖x‖ := by
      have hne : lam ≠ 0 := ne_of_gt hlam
      field_simp
    calc ‖x‖ = (1 / lam) * (lam * ‖x‖) := h3.symm
      _ ≤ (1 / lam) * Real.exp (lam * ‖x‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hnorm_int : Integrable (fun x : H => ‖x‖) ν := by
    refine Integrable.mono (hexp.const_mul (1 / lam)) continuous_norm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    have hpos : (0:ℝ) < (1 / lam) * Real.exp (lam * ‖x‖) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), abs_of_pos hpos]
    exact hnorm_le x
  have hlin_cont : Continuous fun x : H => inner ℝ w x := by
    simpa using (innerSL ℝ w).continuous
  have hlin_int : Integrable (fun x : H => inner ℝ w x) ν := by
    refine Integrable.mono (hnorm_int.const_mul ‖w‖) hlin_cont.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    have hle := abs_real_inner_le_norm w x
    have hnn : (0:ℝ) ≤ ‖w‖ * ‖x‖ := by positivity
    calc ‖inner ℝ w x‖ = |inner ℝ w x| := Real.norm_eq_abs _
      _ ≤ ‖w‖ * ‖x‖ := hle
      _ = ‖‖w‖ * ‖x‖‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hg_int : Integrable (fun x : H => Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) ν := by
    have h1 : Integrable (fun x : H => lam * ‖x‖) ν := hnorm_int.const_mul lam
    have h2 : Integrable (fun x : H => Real.exp (lam * ‖x‖) - 1) ν :=
      hexp.sub (integrable_const 1)
    exact h2.sub h1
  have hcosh_cont : Continuous fun x : H => Real.cosh (lam * ‖w + x‖) := by
    have h1 : Continuous fun x : H => w + x := continuous_const.add continuous_id
    have h2 : Continuous fun x : H => ‖w + x‖ := continuous_norm.comp h1
    exact Real.continuous_cosh.comp (continuous_const.mul h2)
  have hcosh_int : Integrable (fun x : H => Real.cosh (lam * ‖w + x‖)) ν := by
    refine Integrable.mono (hexp.const_mul (Real.exp (lam * ‖w‖))) hcosh_cont.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    have hle : lam * ‖w + x‖ ≤ lam * (‖w‖ + ‖x‖) := by
      have h := norm_add_le w x
      nlinarith [hlam, h]
    have hcosh : Real.cosh (lam * ‖w + x‖) ≤ Real.exp (lam * (‖w‖ + ‖x‖)) := by
      have hs : (0:ℝ) ≤ lam * ‖w + x‖ := by positivity
      have hexp1 : Real.exp (-(lam * ‖w + x‖)) ≤ Real.exp (lam * ‖w + x‖) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp2 : Real.exp (lam * ‖w + x‖) ≤ Real.exp (lam * (‖w‖ + ‖x‖)) :=
        Real.exp_le_exp.mpr hle
      rw [Real.cosh_eq]
      linarith
    have harg : lam * (‖w‖ + ‖x‖) = lam * ‖w‖ + lam * ‖x‖ := by ring
    have hnn : (0:ℝ) ≤ Real.exp (lam * ‖w‖) * Real.exp (lam * ‖x‖) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos _).le, abs_of_nonneg hnn,
      ← Real.exp_add]
    calc Real.cosh (lam * ‖w + x‖) ≤ Real.exp (lam * (‖w‖ + ‖x‖)) := hcosh
      _ = Real.exp (lam * ‖w‖ + lam * ‖x‖) := by rw [harg]
  have hrhs_int : Integrable (fun x : H => A + L * inner ℝ w x + A * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖)) ν := by
    have h1 : Integrable (fun x : H => A + L * inner ℝ w x) ν :=
      (integrable_const A).add (hlin_int.const_mul L)
    have h2 : Integrable (fun x : H => A * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖)) ν :=
      hg_int.const_mul A
    exact h1.add h2
  have hmono : ∫ x, Real.cosh (lam * ‖w + x‖) ∂ν ≤ ∫ x, (A + L * inner ℝ w x + A * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖)) ∂ν := by
    apply integral_mono hcosh_int hrhs_int
    exact hpoint
  have hcompute : ∫ x, (A + L * inner ℝ w x + A * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖)) ∂ν = A * (1 + S) := by
    have hlin0 : ∫ x, inner ℝ w x ∂ν = 0 := by
      rw [integral_inner hid w, hcenter, inner_zero_right]
    have hLI : ∫ x, L * inner ℝ w x ∂ν = 0 := by
      have h := MeasureTheory.Integrable.integral_smul (c := L) (f := fun x : H => inner ℝ w x) hlin_int
      simp only [smul_eq_mul] at h
      rw [h, hlin0, mul_zero]
    have hAg : ∫ x, A * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) ∂ν = A * S := by
      have h := MeasureTheory.Integrable.integral_smul (c := A)
        (f := fun x : H => (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖)) hg_int
      simp only [smul_eq_mul] at h
      rw [h, ← hS]
    have hAint : ∫ x : H, A ∂ν = A := by
      rw [integral_const]
      simp
    have h1 : Integrable (fun x : H => A + L * inner ℝ w x) ν :=
      (integrable_const A).add (hlin_int.const_mul L)
    have h2 : Integrable (fun x : H => A * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖)) ν :=
      hg_int.const_mul A
    have h3 : Integrable (fun x : H => A) ν := integrable_const A
    have h4 : Integrable (fun x : H => L * inner ℝ w x) ν := hlin_int.const_mul L
    rw [integral_add h1 h2, integral_add h3 h4, hAint, hLI, hAg]
    ring
  have hAle : 0 ≤ A := by
    rw [hA]
    exact (Real.cosh_pos _).le
  have hexpS : 1 + S ≤ Real.exp S := by
    have h := Real.add_one_le_exp S
    linarith
  calc ∫ x, Real.cosh (lam * ‖w + x‖) ∂ν
      ≤ ∫ x, (A + L * inner ℝ w x + A * (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖)) ∂ν := hmono
    _ = A * (1 + S) := hcompute
    _ ≤ A * Real.exp S := mul_le_mul_of_nonneg_left hexpS hAle
    _ = Real.cosh (lam * ‖w‖) * Real.exp (∫ x, (Real.exp (lam * ‖x‖) - 1 - lam * ‖x‖) ∂ν) := by rw [hA, hS]
  /- @proof-region region.target-node.session.f6c83e097cb7fe3e end -/

end Statlib.Imported
end

