import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1881216507_da050300_cfe5dd53

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ac_interval_deriv_integral_eq_sub_52c12056 : ∀ (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval f a b),
    (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), DifferentiableAt ℝ f t) ∧
      Integrable (deriv f) (volume.restrict (Set.Icc a b)) ∧
      ∫ t in a..b, deriv f t = f b - f a := by
  /- @proof-region region.target-node.session.badeaa9b42181478 begin -/
  intro f a b hab hac
  constructor
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hac.ae_differentiableAt] with x hx hxIcc
    exact hx (by simpa [Set.uIcc_of_le hab] using hxIcc)
  constructor
  · have hInt : IntervalIntegrable (deriv f) volume a b :=
      hac.intervalIntegrable_deriv
    rw [← MeasureTheory.IntegrableOn]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hab).1 hInt
  · have hInt : IntervalIntegrable (deriv f) volume a b := hac.intervalIntegrable_deriv
    have haeF := IntervalIntegrable.ae_hasDerivAt_integral hInt
    let F : ℝ → ℝ := fun x => ∫ t in a..x, deriv f t
    let G : ℝ → ℝ := fun x => f x - F x
    have hfdiff : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), DifferentiableAt ℝ f x := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hac.ae_differentiableAt] with x hx hxIcc
      exact hx (by simpa [Set.uIcc_of_le hab] using hxIcc)
    have hFdiff : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
        HasDerivAt F (deriv f x) x := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      filter_upwards [haeF] with x hx hxIcc
      have hxu : x ∈ Set.uIcc a b := by simpa [Set.uIcc_of_le hab] using hxIcc
      have hau : a ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]
        exact ⟨le_rfl, hab⟩
      simpa [F] using hx hxu a hau
    have hF_ac : AbsolutelyContinuousOnInterval F a b := by
      simpa [F] using
        (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
          (f := deriv f) (a := a) (b := b) (c := a) hInt
          (by
            rw [Set.uIcc_of_le hab]
            exact ⟨le_rfl, hab⟩))
    have hG_ac : AbsolutelyContinuousOnInterval G a b := by
      simpa [G] using hac.fun_sub hF_ac
    have hGdiff : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), DifferentiableAt ℝ G x := by
      filter_upwards [hfdiff, hFdiff] with x hfx hFx
      exact hfx.sub hFx.differentiableAt
    have hzero : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), deriv G x = 0 := by
      filter_upwards [hfdiff, hFdiff] with x hfx hFx
      have hG_has : HasDerivAt G 0 x := by
        simpa [G] using hfx.hasDerivAt.sub hFx
      simpa using hG_has.deriv
    have hG_eq : G b = G a :=
      ac_interval_eq_of_deriv_ae_zero_da050300 G a b hab hG_ac hGdiff hzero
    simp [G, F] at hG_eq
    linarith
  /- @proof-region region.target-node.session.badeaa9b42181478 end -/

end Statlib.Imported

