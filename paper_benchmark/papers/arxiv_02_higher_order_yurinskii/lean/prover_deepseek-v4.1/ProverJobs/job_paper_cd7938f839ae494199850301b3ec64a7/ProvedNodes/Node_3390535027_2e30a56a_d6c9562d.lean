import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

import Statlib.StatFoundation.RandomVariable.Gaussian.Hermite
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Statlib.StatFoundation.Convergence.AnalysisTools.CharacteristicFunction

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7
open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3390535027_2e30a56a : ∀ (d : ℕ) (hd : 1 ≤ d) (α β : Fin d → ℕ),
    (∫ x : Fin d → ℝ,
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (x j)) *
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (β j) (x j))
      ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d))
      = (if α = β then multiFact α else 0) ∧
    (∀ γ : Fin d → ℕ,
      MemLp (fun x : Fin d → ℝ =>
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) /
            Real.sqrt (multiFact γ)) 2
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) ∧
    (∀ γ δ : Fin d → ℕ,
      (∫ x : Fin d → ℝ,
          ((∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) /
              Real.sqrt (multiFact γ)) *
          ((∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (δ j) (x j)) /
              Real.sqrt (multiFact δ))
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d))
        = (if γ = δ then 1 else 0)) ∧
    (∀ γ : Fin d → ℕ, 0 < (∑ j : Fin d, γ j) →
      (∫ x : Fin d → ℝ,
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j))
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) = 0) ∧
    (∫ x : Fin d → ℝ,
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval ((0 : Fin d → ℕ) j) (x j)) *
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval ((0 : Fin d → ℕ) j) (x j))
      ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) = 1 := by
  /- @proof-region region.external.ad4044321866819e719b472638eed272 begin -/
  intro d hd α β
  have horth : ∀ α β : Fin d → ℕ,
      (∫ x : Fin d → ℝ,
          (∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (x j)) *
          (∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (β j) (x j))
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d))
        = (if α = β then multiFact α else 0) := by
    intro α β
    have hfun : (fun x : Fin d → ℝ =>
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (x j)) *
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (β j) (x j))) =
        (fun x : Fin d → ℝ => ∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (x j) *
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (β j) (x j)) := by
      funext x
      exact Finset.prod_mul_distrib.symm
    rw [hfun]
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun j y =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) y *
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (β j) y)]
    simp_rw [Statlib.StatFoundation.RandomVariable.Gaussian.integral_hermite_eval_mul_eq]
    by_cases h : α = β
    · subst h
      simp [multiFact]
    · have hne : ∃ j : Fin d, α j ≠ β j := by
        by_contra hno
        push_neg at hno
        exact h (funext hno)
      rcases hne with ⟨j, hj⟩
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hcoord_memLp : ∀ n : ℕ,
      MemLp (fun y : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n y) 2
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := by
    intro n
    simpa [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval] using
      (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_hermite_eval_mul n 0)
  have hcoord_sq_integrable : ∀ n : ℕ,
      Integrable (fun y : ℝ =>
        (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n y) ^ 2)
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := by
    intro n
    exact (MeasureTheory.memLp_two_iff_integrable_sq
      (f := fun y : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n y)
      ((Polynomial.continuous_aeval (Polynomial.hermite n)).aestronglyMeasurable)).mp
      (hcoord_memLp n)
  have hP_continuous : ∀ γ : Fin d → ℕ,
      Continuous (fun x : Fin d → ℝ =>
        ∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) := by
    intro γ
    simpa using (continuous_finset_prod (s := Finset.univ)
      (f := fun j : Fin d => fun x : Fin d → ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j))
      (fun j _ =>
        (Polynomial.continuous_aeval (Polynomial.hermite (γ j))).comp
          (continuous_apply j)))
  have hP_sq_integrable : ∀ γ : Fin d → ℕ,
      Integrable (fun x : Fin d → ℝ =>
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) ^ 2)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    intro γ
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
    have h := MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : Fin d =>
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal)
      (f := fun j y =>
        (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) y) ^ 2)
      (fun j => hcoord_sq_integrable (γ j))
    simpa [Finset.prod_pow] using h
  have hP_memLp : ∀ γ : Fin d → ℕ,
      MemLp (fun x : Fin d → ℝ =>
        ∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) 2
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    intro γ
    exact (MeasureTheory.memLp_two_iff_integrable_sq
      (hP_continuous γ).aestronglyMeasurable).mpr (hP_sq_integrable γ)
  have hmem : ∀ γ : Fin d → ℕ,
      MemLp (fun x : Fin d → ℝ =>
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) /
            Real.sqrt (multiFact γ)) 2
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    intro γ
    have h := (hP_memLp γ).const_mul ((Real.sqrt (multiFact γ))⁻¹)
    simpa [div_eq_mul_inv, mul_comm] using h
  have hcoord_mul_integrable : ∀ m n : ℕ,
      Integrable (fun y : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval m y *
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n y)
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := by
    intro m n
    exact Statlib.StatFoundation.RandomVariable.Gaussian.integrable_mul_hermite_eval_of_memLp_standard
      n (hcoord_memLp m)
  have hprod_int : ∀ γ δ : Fin d → ℕ,
      Integrable (fun x : Fin d → ℝ =>
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) *
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (δ j) (x j)))
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    intro γ δ
    have hfun : (fun x : Fin d → ℝ =>
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) *
        (∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (δ j) (x j))) =
        (fun x : Fin d → ℝ => ∏ j : Fin d,
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j) *
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (δ j) (x j)) := by
      funext x
      exact Finset.prod_mul_distrib.symm
    rw [hfun]
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
    exact MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : Fin d =>
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal)
      (f := fun j y =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) y *
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (δ j) y)
      (fun j => hcoord_mul_integrable (γ j) (δ j))
  refine ⟨horth α β, hmem, ?_, ?_, ?_⟩
  · intro γ δ
    by_cases h : γ = δ
    · subst δ
      have hscale_fun : (fun x : Fin d → ℝ =>
          ((∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) /
              Real.sqrt (multiFact γ)) *
          ((∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) /
              Real.sqrt (multiFact γ))) =
          (fun x : Fin d → ℝ =>
            ((Real.sqrt (multiFact γ))⁻¹ * (Real.sqrt (multiFact γ))⁻¹) *
            ((∏ j : Fin d,
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) *
            (∏ j : Fin d,
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)))) := by
        funext x
        simp only [div_eq_mul_inv]
        ring
      rw [hscale_fun, MeasureTheory.integral_const_mul, horth γ γ]
      simp
      have hmpos : 0 < multiFact γ := by
        unfold multiFact
        exact Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      have hsqrt_sq : (Real.sqrt (multiFact γ)) ^ 2 = multiFact γ :=
        Real.sq_sqrt (le_of_lt hmpos)
      have hsqrt_ne : Real.sqrt (multiFact γ) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hmpos)
      field_simp [hsqrt_ne]
      linarith [hsqrt_sq]
    · have hscale_fun : (fun x : Fin d → ℝ =>
          ((∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) /
              Real.sqrt (multiFact γ)) *
          ((∏ j : Fin d,
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (δ j) (x j)) /
              Real.sqrt (multiFact δ))) =
          (fun x : Fin d → ℝ =>
            ((Real.sqrt (multiFact γ))⁻¹ * (Real.sqrt (multiFact δ))⁻¹) *
            ((∏ j : Fin d,
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (γ j) (x j)) *
            (∏ j : Fin d,
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (δ j) (x j)))) := by
        funext x
        simp only [div_eq_mul_inv]
        ring
      rw [hscale_fun, MeasureTheory.integral_const_mul, horth γ δ]
      simp [h]
  · intro γ hγ
    have hγ0 : γ ≠ (0 : Fin d → ℕ) := by
      intro h
      subst h
      simp at hγ
    have h' := horth γ (0 : Fin d → ℕ)
    rw [if_neg hγ0] at h'
    simpa [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval] using h'
  · have h00 := horth (0 : Fin d → ℕ) (0 : Fin d → ℕ)
    rw [if_pos rfl] at h00
    simpa [multiFact] using h00
  /- @proof-region region.external.ad4044321866819e719b472638eed272 end -/

end Statlib.Imported

