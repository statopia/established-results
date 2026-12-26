import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_755786994_48b4b932_17dd9174

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open scoped Interval

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem absolutely_continuous_integral_deriv_eq_sub_b413c867 : ∀ (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b),
    (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), DifferentiableAt ℝ f t) ∧
      Integrable (deriv f) (volume.restrict (Set.Icc a b)) ∧
      ∫ t in a..b, deriv f t = f b - f a := by
  /- @proof-region region.target-node.session.f243671b61a916c1 begin -/
  intro f a b hab hf
  have hdiff0 := hf.ae_differentiableAt
  have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), DifferentiableAt ℝ f t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    simpa [Set.uIcc_of_le hab] using hdiff0
  have hint : Integrable (deriv f) (volume.restrict (Set.Icc a b)) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf.intervalIntegrable_deriv
  let G : ℝ → ℝ := fun x => ∫ t in a..x, deriv f t
  have hG_ac : AbsolutelyContinuousOnInterval G a b :=
    hf.intervalIntegrable_deriv.absolutelyContinuousOnInterval_intervalIntegral (by
      simpa [Set.uIcc_of_le hab, hab])
  have hG_deriv0 := hf.intervalIntegrable_deriv.ae_hasDerivAt_integral
  have hG_deriv : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), HasDerivAt G (deriv f x) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hG_deriv0] with x hx hxIcc
    have hxU : x ∈ Set.uIcc a b := by simpa [Set.uIcc_of_le hab] using hxIcc
    have haU : a ∈ Set.uIcc a b := by simpa [Set.uIcc_of_le hab, hab]
    simpa [G] using hx hxU a haU
  let h : ℝ → ℝ := f - G
  have hh_ac : AbsolutelyContinuousOnInterval h a b := by
    simpa [h] using hf.sub hG_ac
  have hh_deriv : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      DifferentiableAt ℝ h x ∧ deriv h x = 0 := by
    filter_upwards [hdiff, hG_deriv] with x hfx hGx
    have hsub : HasDerivAt h 0 x := by
      simpa [h] using hfx.hasDerivAt.sub hGx
    exact ⟨hsub.differentiableAt, hsub.deriv⟩
  have hconst : h b = h a :=
    absolutely_continuous_deriv_zero_ae_constant_48b4b932 h a b hab hh_ac hh_deriv
  have hGb : G b = f b - f a := by
    have hGa : G a = 0 := by simp [G]
    have : f b - G b = f a := by simpa [h, hGa] using hconst
    linarith
  refine ⟨hdiff, hint, ?_⟩
  simpa [G] using hGb
  /- @proof-region region.target-node.session.f243671b61a916c1 end -/

end Statlib.Imported

