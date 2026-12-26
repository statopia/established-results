import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open WishartD5

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open Statlib.RandomMatrix.Vocabulary (mpMeasure)

set_option autoImplicit false in
theorem nonnegative_resolvent_integral_derivative_04c76512 : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν]
    (h_nonneg : ν (Set.Iio (0 : ℝ)) = 0)
    (κ : ℝ) (hκ : 0 < κ),
    HasDerivAt (fun t : ℝ => ∫ x : ℝ, (x + t)⁻¹ ∂ν)
      (-(∫ x : ℝ, ((x + κ) ^ (2 : ℕ))⁻¹ ∂ν)) κ := by
  /- @proof-region region.target-node.session.9c7750c17510ee1d begin -/
  intro ν inst h_nonneg κ hκ
  have hae : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_le] using h_nonneg
  have hc : 0 < κ / 2 := by linarith
  have hmeas (t : ℝ) : Measurable (fun x : ℝ => x + t) := by fun_prop
  have hF (t : ℝ) : AEStronglyMeasurable (fun x : ℝ => (x + t)⁻¹) ν :=
    (hmeas t).inv.aestronglyMeasurable
  have h_int : Integrable (fun x : ℝ => (x + κ)⁻¹) ν := by
    refine (MeasureTheory.integrable_const (κ⁻¹ : ℝ)).mono (hF κ) ?_
    filter_upwards [hae] with x hx
    have hp : 0 < x + κ := by linarith
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (x + κ)⁻¹),
      Real.norm_of_nonneg (by positivity : 0 ≤ κ⁻¹)]
    exact (inv_le_inv₀ hp hκ).2 (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := fun t x : ℝ => (x + t)⁻¹)
    (s := Set.Ioi (κ / 2)) (x₀ := κ)
    (bound := fun _ => (((κ / 2) ^ 2)⁻¹ : ℝ))
    (Ioi_mem_nhds (show κ / 2 < κ by linarith))
    (Filter.Eventually.of_forall hF) h_int
    (F' := fun t x : ℝ => -(((x + t) ^ 2)⁻¹))
    (((hmeas κ).pow_const (2 : ℕ)).inv.neg.aestronglyMeasurable) (by
      filter_upwards [hae] with x hx t ht
      have ht' : κ / 2 < t := ht
      have hp : 0 < x + t := by linarith
      rw [norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (((x + t) ^ 2)⁻¹ : ℝ))]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith))
    (MeasureTheory.integrable_const _)
    (by
      filter_upwards [hae] with x hx t ht
      have ht' : κ / 2 < t := ht
      have hp : 0 < x + t := by linarith
      have hd := ((hasDerivAt_id t).const_add x).inv (show x + id t ≠ 0 from ne_of_gt hp)
      simpa [div_eq_mul_inv] using hd)
  simpa only [MeasureTheory.integral_neg] using h.2
  /- @proof-region region.target-node.session.9c7750c17510ee1d end -/

end Statlib.Imported

