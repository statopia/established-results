import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem integrable_bound_translated_gaussian_deriv_prod_2b453580 : ∀ (d : ℕ) (a : Fin d → ℕ) (sigma R : ℝ) (hsigma : 0 < sigma) (hR : 0 < R)
    (hpoly :
      let q : ℝ → ℝ := fun t => Real.exp (-(t ^ (2 : ℕ)) / 2)
      ∀ r : ℕ, ∃ P : Polynomial ℝ, ∀ t : ℝ,
        iteratedDeriv r q t = P.eval t * q t),
    let q : ℝ → ℝ := fun t => Real.exp (-(t ^ (2 : ℕ)) / 2)
    ∃ C : ℝ, 0 < C ∧
      let b : (Fin d → ℝ) → ℝ :=
        fun z => C * ∏ i : Fin d, Real.exp (-(z i ^ (2 : ℕ)) / 8)
      Integrable b (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) ∧
        (∀ z : Fin d → ℝ, 0 ≤ b z) ∧
        (∀ x z : Fin d → ℝ, ‖x‖ < R →
          |(∏ i : Fin d, iteratedDeriv (a i) q (z i - x i / sigma))| ≤ b z) := by
  /- @proof-region region.target-node.session.033da374631a0b0d begin -/
  classical
  intro d a sigma R hsigma hR hpoly
  change ∀ r : ℕ, ∃ P : Polynomial ℝ, ∀ t : ℝ,
    iteratedDeriv r (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) t =
      P.eval t * Real.exp (-(t ^ 2) / 2) at hpoly
  have hmon (n : ℕ) (t : ℝ) :
      |t| ^ n ≤ ((n.factorial : ℝ) * Real.exp 1) * Real.exp (t ^ 2 / 4) := by
    have ht : |t| ≤ 1 + t ^ 2 / 4 := by
      nlinarith [sq_nonneg (|t| - 2), sq_abs t]
    have hf : 0 < (n.factorial : ℝ) := by positivity
    calc
      |t| ^ n ≤ (1 + t ^ 2 / 4) ^ n := by gcongr <;> positivity
      _ ≤ Real.exp (1 + t ^ 2 / 4) * (n.factorial : ℝ) := by
        exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ (by positivity) n)
      _ = _ := by rw [Real.exp_add]; ring
  have hpol (P : Polynomial ℝ) :
      ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |P.eval t| ≤ M * Real.exp (t ^ 2 / 4) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      obtain ⟨M, hM, hMP⟩ := hP
      obtain ⟨N, hN, hNQ⟩ := hQ
      refine ⟨M + N, add_pos hM hN, fun t => ?_⟩
      rw [Polynomial.eval_add, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hMP t) (hNQ t))
    | monomial n c =>
      refine ⟨|c| * ((n.factorial : ℝ) * Real.exp 1) + 1, by positivity, fun t => ?_⟩
      rw [Polynomial.eval_monomial, abs_mul, abs_pow, add_mul, one_mul]
      calc
        |c| * |t| ^ n ≤ |c| * (((n.factorial : ℝ) * Real.exp 1) *
            Real.exp (t ^ 2 / 4)) := mul_le_mul_of_nonneg_left (hmon n t) (abs_nonneg _)
        _ ≤ _ := by
          rw [← mul_assoc]
          linarith [Real.exp_pos (t ^ 2 / 4)]
  have hderiv (i : Fin d) : ∃ M : ℝ, 0 < M ∧
      ∀ t : ℝ, |iteratedDeriv (a i) (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) t| ≤
        M * Real.exp (-(t ^ 2) / 4) := by
    obtain ⟨P, hP⟩ := hpoly (a i)
    obtain ⟨M, hM, hMP⟩ := hpol P
    refine ⟨M, hM, fun t => ?_⟩
    rw [hP, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |P.eval t| * Real.exp (-(t ^ 2) / 2) ≤
          (M * Real.exp (t ^ 2 / 4)) * Real.exp (-(t ^ 2) / 2) := by
            exact mul_le_mul_of_nonneg_right (hMP t) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  choose M hM using hderiv
  let K : Fin d → ℝ := fun i => M i * Real.exp ((R / sigma) ^ 2 / 4)
  let C : ℝ := ∏ i : Fin d, K i
  have hC : 0 < C := Finset.prod_pos fun i _ => mul_pos (hM i).1 (Real.exp_pos _)
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · have hg : Integrable (fun t : ℝ => Real.exp (-(t ^ 2) / 8)) (volume : Measure ℝ) := by
      convert integrable_exp_neg_mul_sq (b := 1 / 8) (by norm_num) using 2 <;> ring
    have hp : Integrable (fun z : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(z i ^ 2) / 8))
        (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) :=
      Integrable.fintype_prod (f := fun _ : Fin d => fun t : ℝ => Real.exp (-(t ^ 2) / 8))
        (fun _ => hg)
    exact hp.const_mul C
  · intro z
    exact mul_nonneg hC.le (Finset.prod_pos fun _ _ => Real.exp_pos _).le
  · intro x z hx
    dsimp only [C]
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    let u : ℝ := x i / sigma
    have hxi : |x i| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans hx.le
    have hu : |u| ≤ R / sigma := by
      dsimp [u]
      rw [abs_div, abs_of_pos hsigma]
      gcongr
    have hu2 : u ^ 2 ≤ (R / sigma) ^ 2 := by
      rw [← sq_abs u]
      gcongr <;> positivity
    have he : -((z i - u) ^ 2) / 4 ≤ (R / sigma) ^ 2 / 4 + -(z i ^ 2) / 8 := by
      nlinarith [sq_nonneg (z i - 2 * u)]
    calc
      _ ≤ M i * Real.exp (-((z i - u) ^ 2) / 4) := (hM i).2 _
      _ ≤ M i * Real.exp ((R / sigma) ^ 2 / 4 + -(z i ^ 2) / 8) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (hM i).1.le
      _ = _ := by rw [Real.exp_add]; exact (mul_assoc _ _ _).symm
  /- @proof-region region.target-node.session.033da374631a0b0d end -/

end Statlib.Imported

