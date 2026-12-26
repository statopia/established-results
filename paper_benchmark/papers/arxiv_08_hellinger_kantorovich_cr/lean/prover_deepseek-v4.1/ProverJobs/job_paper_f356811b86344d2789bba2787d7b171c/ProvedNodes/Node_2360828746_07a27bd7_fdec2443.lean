import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_3617520569_9ec21683_53e1ca6a

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem absolutely_continuous_interval_integral_07a27bd7 : ∀ (F H : ℝ → ℝ)
    (hF : AbsolutelyContinuousOnInterval F 0 1)
    (hderiv : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt F (H r) r),
    IntervalIntegrable H volume 0 1 ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        ∫ r in s..t, H r = F t - F s := by
  /- @proof-region region.target-node.session.5b346d118f0d8a6d begin -/
  intro F H hF hderiv
  have hderivInt : IntervalIntegrable (deriv F) volume 0 1 :=
    hF.intervalIntegrable_deriv
  have hderiv_ae_u : deriv F =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] H := by
    have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc] using hx
      exact ⟨le_of_lt hx'.1, hx'.2⟩
    filter_upwards [hderiv.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with r hr
    exact hr.deriv
  have hHint : IntervalIntegrable H volume 0 1 := by
    exact hderivInt.congr_ae hderiv_ae_u
  refine ⟨hHint, ?_⟩
  intro s t hs hst ht
  have hFst : AbsolutelyContinuousOnInterval F s t := by
    refine hF.mono ?_
    intro x hx
    simp [Set.uIcc, hs, hst, ht] at hx ⊢
    exact ⟨le_trans hs hx.1, le_trans hx.2 ht⟩
  have hderivInt_st : IntervalIntegrable (deriv F) volume s t :=
    hFst.intervalIntegrable_deriv
  have hderiv_global :
      ∀ᵐ r ∂volume, r ∈ Set.Icc (0 : ℝ) 1 → HasDerivAt F (H r) r := by
    rwa [ae_restrict_iff' (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
      ] at hderiv
  have hcongr : ∫ r in s..t, H r = ∫ r in s..t, deriv F r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv_global] with r hr hmem
    simp only [Set.uIoc_of_le hst, Set.mem_Ioc] at hmem
    have hmemIcc : r ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩ <;> linarith [hs, hmem.1, hmem.2, ht]
    exact (hr hmemIcc).deriv.symm
  have hFTC : ∫ r in s..t, deriv F r = F t - F s :=
    (absolutely_continuous_interval_integral_deriv_9ec21683 F s t hst hFst).2.2
  exact hcongr.trans hFTC
  /- @proof-region region.target-node.session.5b346d118f0d8a6d end -/

end Statlib.Imported

