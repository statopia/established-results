import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_1352934264_6edc52c0_a49f86e7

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
theorem absolutely_continuous_interval_integral_deriv_9ec21683 : ∀ (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval f a b),
    (∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), HasDerivAt f (deriv f x) x) ∧
    IntervalIntegrable (deriv f) volume a b ∧
    (∫ x in a..b, deriv f x) = f b - f a := by
  /- @proof-region region.target-node.session.5056dfa71b99d05a begin -/
  intro f a b hab hac
  have h_deriv : ∀ᵐ x ∂volume, x ∈ Set.Ioo a b → HasDerivAt f (deriv f x) x := by
    filter_upwards [hac.ae_differentiableAt] with x hx hmem
    refine hx ?_ |>.hasDerivAt
    rw [Set.uIcc_of_le hab]
    exact ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 h_deriv
  · exact hac.intervalIntegrable_deriv
  · by_cases h : a = b
    · subst b
      simp
    · have hablt : a < b := lt_of_le_of_ne hab h
      let G : ℝ → ℝ := fun x => ∫ v in a..x, deriv f v
      have hGac : AbsolutelyContinuousOnInterval G a b := by
        simpa [G] using
          (hac.intervalIntegrable_deriv.absolutelyContinuousOnInterval_intervalIntegral
            (by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩))
      have hhac : AbsolutelyContinuousOnInterval (fun x => f x - G x) a b := hac.sub hGac
      have hGderiv : ∀ᵐ x ∂volume, x ∈ Set.Ioo a b → HasDerivAt G (deriv f x) x := by
        filter_upwards [hac.intervalIntegrable_deriv.ae_hasDerivAt_integral] with x hx hmem
        have hxu : x ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab]
          exact ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
        have hau : a ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab]
          exact ⟨le_rfl, hab⟩
        simpa [G] using hx hxu a hau
      have hhderiv : ∀ᵐ x ∂volume, x ∈ Set.Ioo a b → HasDerivAt (fun z => f z - G z) 0 x := by
        filter_upwards [h_deriv, hGderiv] with x hfx hGx hmem
        simpa using (hfx hmem).sub (hGx hmem)
      have hconst : (fun z => f z - G z) b = (fun z => f z - G z) a :=
        absolutely_continuous_constant_of_ae_deriv_zero_6edc52c0
          (fun z => f z - G z) a b hab hhac
          ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hhderiv)
      have hGa : G a = 0 := by simp [G]
      change G b = f b - f a
      have hconst' : f b - G b = f a - G a := hconst
      rw [hGa] at hconst'
      linarith
  /- @proof-region region.target-node.session.5056dfa71b99d05a end -/

end Statlib.Imported

