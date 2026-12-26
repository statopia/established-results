import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_174995498_8ca744cd_a3dd8c01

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
theorem absolutely_continuous_ftc_ae_deriv_d5df0d7b : ∀ (f g : ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval f 0 1)
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt f (g t) t),
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..x, g t = f x - f 0 := by
  /- @proof-region region.target-node.session.f78c4118fec70242 begin -/
  intro f g hAC hg hderiv x hx
  have hACx : AbsolutelyContinuousOnInterval f 0 x := by
    apply hAC.mono
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact ⟨ht.1, ht.2.trans hx.2⟩
  have hInt : IntervalIntegrable (deriv f) volume (0 : ℝ) x :=
    hACx.intervalIntegrable_deriv
  let F : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, deriv f t
  have hFAC : AbsolutelyContinuousOnInterval F (0 : ℝ) x := by
    apply IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hInt
    rw [Set.uIcc_of_le hx.1]
    exact ⟨le_rfl, hx.1⟩
  let H : ℝ → ℝ := fun y => f y - F y
  have hHAC : AbsolutelyContinuousOnInterval H (0 : ℝ) x := by
    simpa [H] using hACx.fun_sub hFAC
  have hDiff : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) x → DifferentiableAt ℝ f t :=
    hACx.ae_differentiableAt
  have hCont : ContinuousOn f (Set.uIcc (0 : ℝ) x) := hACx.continuousOn
  have hHderiv_zero :
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) x)), deriv H t = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine (hDiff.and hInt.ae_hasDerivAt_integral).mono ?_
    intro t ht htu
    have htU : t ∈ Set.uIcc (0 : ℝ) x := by
      rw [Set.uIcc_of_le hx.1]
      exact ⟨le_of_lt htu.1, htu.2.le⟩
    have hc0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) x := by
      rw [Set.uIcc_of_le hx.1]
      exact ⟨le_rfl, hx.1⟩
    have hf_at : HasDerivAt f (deriv f t) t := (ht.1 htU).hasDerivAt
    have hF_at : HasDerivAt F (deriv f t) t := by
      simpa [F] using ht.2 htU 0 hc0
    have hH_at : HasDerivAt H 0 t := by
      simpa [H] using hf_at.sub hF_at
    exact hH_at.deriv
  have hHconst : ∀ y ∈ Set.Icc (0 : ℝ) x, H y = H 0 :=
    absolutely_continuous_eq_const_of_ae_deriv_zero_8ca744cd 0 x hx.1 H hHAC hHderiv_zero
  have hFTC : ∫ t in (0 : ℝ)..x, deriv f t = f x - f 0 := by
    have hxH := hHconst x ⟨hx.1, le_rfl⟩
    simp only [H, F] at hxH
    rw [intervalIntegral.integral_same] at hxH
    linarith
  have hcongr : ∫ t in (0 : ℝ)..x, g t = ∫ t in (0 : ℝ)..x, deriv f t := by
    apply intervalIntegral.integral_congr_ae
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv
    refine hderiv.mono ?_
    intro t ht htu
    rw [Set.uIoc_of_le hx.1] at htu
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt htu.1, htu.2.trans hx.2⟩
    exact (ht htIcc).deriv.symm
  rw [hcongr, hFTC]
  /- @proof-region region.target-node.session.f78c4118fec70242 end -/

end Statlib.Imported

