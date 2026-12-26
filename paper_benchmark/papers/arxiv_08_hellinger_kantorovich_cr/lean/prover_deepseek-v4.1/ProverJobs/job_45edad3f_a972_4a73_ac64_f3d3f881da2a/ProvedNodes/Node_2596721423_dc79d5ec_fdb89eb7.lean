import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3048232568_2fa0eb82_5b75c360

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
theorem absolutely_continuous_ftc_of_ae_has_deriv_at_dc79d5ec : ∀ (f g : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt f (g t) t),
    MeasureTheory.Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f t - f 0 = ∫ s in (0 : ℝ)..t, g s := by
  /- @proof-region region.target-node.session.137184a49987b43c begin -/
  intro f g hf hg
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hdiff_global : ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) 1 → DifferentiableAt ℝ f t := by
    simpa [Set.uIcc_of_le h01] using hf.ae_differentiableAt
  have hdiff_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), DifferentiableAt ℝ f t := by
    filter_upwards [MeasureTheory.ae_restrict_of_ae hdiff_global,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact ht hmem
  have hfg : g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] deriv f := by
    filter_upwards [hg, hdiff_ae] with t hgt hdt
    exact (hdt.hasDerivAt.unique hgt).symm
  have h_int_deriv : IntervalIntegrable (deriv f) volume (0 : ℝ) 1 := hf.intervalIntegrable_deriv
  have h_ae_set : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Set.Ioc (0 : ℝ) 1 : Set ℝ) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    have hsub : {x : ℝ | ¬ (Set.Icc (0 : ℝ) 1 x = Set.Ioc (0 : ℝ) 1 x)} ⊆ {0} := by
      intro x hx
      by_contra hx0
      apply hx
      apply propext
      constructor
      · intro hmem
        have hxpos : 0 < x := lt_of_le_of_ne hmem.1 (Ne.symm hx0)
        exact ⟨hxpos, hmem.2⟩
      · intro hmem
        exact ⟨le_of_lt hmem.1, hmem.2⟩
    exact measure_mono_null hsub (Real.volume_singleton (a := 0))
  have h_meas : volume.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set h_ae_set
  constructor
  · have h_int_deriv_Ioc : Integrable (deriv f) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [intervalIntegrable_iff] at h_int_deriv
      simpa [Set.uIoc_of_le h01] using h_int_deriv
    have h_int_deriv_Icc : Integrable (deriv f) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      rw [h_meas]
      exact h_int_deriv_Ioc
    exact h_int_deriv_Icc.congr hfg.symm
  · intro t ht
    have hftc := absolutely_continuous_integral_deriv_eq_sub_2fa0eb82 f hf
    have hfg_global : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → g x = deriv f x :=
      (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hfg
    have h_integral_eq : ∫ s in (0 : ℝ)..t, deriv f s = ∫ s in (0 : ℝ)..t, g s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hfg_global] with x hx hmem
      have hxIoc : x ∈ Set.Ioc (0 : ℝ) t := by
        simpa [Set.uIoc_of_le ht.1] using hmem
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt hxIoc.1, le_trans hxIoc.2 ht.2⟩
      exact (hx hxIcc).symm
    exact (hftc.2.2 t ht).trans h_integral_eq
  /- @proof-region region.target-node.session.137184a49987b43c end -/

end Statlib.Imported

