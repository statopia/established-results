import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3737303861_52c12056_a2a84e6f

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
theorem ac_interval_derivative_ftc_a3d67c4d : ∀ (f g : ℝ → ℝ)
    (hac : AbsolutelyContinuousOnInterval f 0 1)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt f (g t) t),
    AEMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        (∫ t in a..b, g t) = f b - f a := by
  /- @proof-region region.target-node.session.1d43aec8f08723cd begin -/
  intro f g hac hderiv
  have heq_ae : g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] deriv f := by
    filter_upwards [hderiv] with t ht
    exact ht.deriv.symm
  constructor
  · have hderiv_int : IntervalIntegrable (deriv f) volume (0 : ℝ) 1 :=
      hac.intervalIntegrable_deriv
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simp
    have hset : Set.Ioc (0 : ℝ) 1 =ᶠ[ae volume] Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hne] with x hx
      apply propext
      change (0 < x ∧ x ≤ 1) ↔ (0 ≤ x ∧ x ≤ 1)
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨le_of_lt h0, h1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨lt_of_le_of_ne h0 (Ne.symm hx), h1⟩
    have hderiv_sm : AEStronglyMeasurable (deriv f)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      rw [← MeasureTheory.Measure.restrict_congr_set hset]
      exact hderiv_int.aestronglyMeasurable
    exact (aemeasurable_congr heq_ae).mpr hderiv_sm.aemeasurable
  · intro a b ha hab hb
    have hsub : Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 1 := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
    have hint_deriv : IntervalIntegrable (deriv f) volume a b :=
      hac.intervalIntegrable_deriv.mono_set hsub
    have heq_ae_full : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → g x = deriv f x :=
      (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp heq_ae
    have hcongr_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → g x = deriv f x := by
      filter_upwards [heq_ae_full] with x hx hxab
      apply hx
      rw [Set.uIoc_of_le hab] at hxab
      exact ⟨le_trans ha (le_of_lt hxab.1), le_trans hxab.2 hb⟩
    have h1 : (∫ t in a..b, g t) = ∫ t in a..b, deriv f t :=
      intervalIntegral.integral_congr_ae hcongr_ae
    have h2 : (∫ t in a..b, deriv f t) = f b - f a := by
      have hac_ab : AbsolutelyContinuousOnInterval f a b := by
        rw [absolutelyContinuousOnInterval_iff] at hac ⊢
        intro ε hε
        obtain ⟨δ, hδ, hE⟩ := hac ε hε
        refine ⟨δ, hδ, ?_⟩
        intro E hE_disj hlen
        exact hE E (AbsolutelyContinuousOnInterval.disjWithin_mono hsub hE_disj) hlen
      have hFTC := ac_interval_deriv_integral_eq_sub_52c12056 f a b hab hac_ab
      exact hFTC.2.2
    exact h1.trans h2
  /- @proof-region region.target-node.session.1d43aec8f08723cd end -/

end Statlib.Imported

