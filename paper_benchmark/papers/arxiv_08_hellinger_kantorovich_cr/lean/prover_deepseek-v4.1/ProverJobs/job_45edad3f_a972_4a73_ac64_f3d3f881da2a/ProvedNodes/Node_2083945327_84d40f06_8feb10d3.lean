import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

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
theorem interval_integrals_zero_implies_ae_zero_84d40f06 : ∀ (h : ℝ → ℝ)
    (hint : Integrable h (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hzero : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ t in a..b, h t = 0),
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), h t = 0 := by
  /- @proof-region region.target-node.session.de86afe56325e77c begin -/
  intro h hint hzero
  have hintOn : IntegrableOn h (Set.Icc (0 : ℝ) 1) volume := hint
  have hii : IntervalIntegrable h volume (0 : ℝ) 1 := by
    have hintU : IntegrableOn h (Set.uIcc (0 : ℝ) 1) volume := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hintOn
    exact MeasureTheory.IntegrableOn.intervalIntegrable hintU
  have hderiv := IntervalIntegrable.ae_hasDerivAt_integral hii
  have hderiv0 : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, h t) (h x) x := by
    filter_upwards [hderiv] with x hx hxI
    exact hx (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hxI)
      0 (by simp)
  have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (0 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    simpa using (MeasureTheory.NoAtoms.measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
  have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (1 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    simpa using (MeasureTheory.NoAtoms.measure_singleton (μ := (volume : Measure ℝ)) (1 : ℝ))
  have hae_global : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.Icc (0 : ℝ) 1 → h x = 0 := by
    filter_upwards [hderiv0, hne0, hne1] with x hdx hne0 hne1 hxI
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hxI.1 (Ne.symm hne0), lt_of_le_of_ne hxI.2 hne1⟩
    have hEq : (fun y : ℝ => ∫ t in (0 : ℝ)..y, h t) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
      exact hzero 0 y le_rfl (le_of_lt hy.1) (le_of_lt hy.2)
    have hconst : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, h t) (0 : ℝ) x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
    exact (hdx hxI).unique hconst
  have h_ae_restrict : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      x ∈ Set.Icc (0 : ℝ) 1 → h x = 0 :=
    hae_global.filter_mono (MeasureTheory.ae_restrict_le (s := Set.Icc (0 : ℝ) 1))
  filter_upwards [h_ae_restrict, MeasureTheory.self_mem_ae_restrict (μ := (volume : Measure ℝ))
    measurableSet_Icc] with x hx hxmem
  exact hx hxmem
  /- @proof-region region.target-node.session.de86afe56325e77c end -/

end Statlib.Imported

