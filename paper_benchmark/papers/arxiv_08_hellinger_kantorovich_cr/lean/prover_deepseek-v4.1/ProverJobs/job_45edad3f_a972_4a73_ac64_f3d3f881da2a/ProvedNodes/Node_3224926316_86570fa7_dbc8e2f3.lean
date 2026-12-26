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
theorem locally_lipschitz_ae_differentiable_86570fa7 : ∀ (d : ℕ) (μ : Measure (DataSpace d))
    (hμ : μ ≪ (volume : Measure (DataSpace d)))
    (g : DataSpace d → ℝ) (hg : LocallyLipschitz g),
    (volume {x : DataSpace d | ¬ DifferentiableAt ℝ g x} = 0) ∧
    (μ {x : DataSpace d | ¬ DifferentiableAt ℝ g x} = 0) ∧
    (∀ᵐ x ∂μ, DifferentiableAt ℝ g x) := by
  /- @proof-region region.target-node.session.cc5699636b7e4f0a begin -/
  intro d μ hμ g hg
  let bad : Set (DataSpace d) := {x : DataSpace d | ¬ DifferentiableAt ℝ g x}
  have hvol : (volume bad = 0) := by
    let U : ℕ → Set (DataSpace d) := fun n => Metric.ball (0 : DataSpace d) (n : ℝ)
    have hUmeas : ∀ n : ℕ, MeasurableSet (U n) := by
      intro n
      exact Metric.isOpen_ball.measurableSet
    have hzero : ∀ n : ℕ, volume (bad ∩ U n) = 0 := by
      intro n
      have hcompact : IsCompact (Metric.closedBall (0 : DataSpace d) (n : ℝ)) :=
        ProperSpace.isCompact_closedBall 0 (n : ℝ)
      have hloc : LocallyLipschitzOn (Metric.closedBall (0 : DataSpace d) (n : ℝ)) g :=
        hg.locallyLipschitzOn
      obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact hloc
      have hKU : LipschitzOnWith K g (U n) := by
        exact hK.mono Metric.ball_subset_closedBall
      have hR : ∀ᵐ x ∂(volume : Measure (DataSpace d)).restrict (U n),
          DifferentiableWithinAt ℝ g (U n) x := by
        exact hKU.ae_differentiableWithinAt (μ := (volume : Measure (DataSpace d))) (hUmeas n)
      have hzeroWithin : (volume : Measure (DataSpace d)).restrict (U n)
          {x : DataSpace d | ¬ DifferentiableWithinAt ℝ g (U n) x} = 0 := by
        exact MeasureTheory.ae_iff.mp hR
      have hsub : bad ∩ U n ⊆ {x : DataSpace d | ¬ DifferentiableWithinAt ℝ g (U n) x} := by
        intro x hx
        rcases hx with ⟨hxbad, hxU⟩
        exact fun hWithin => hxbad (hWithin.differentiableAt (Metric.isOpen_ball.mem_nhds hxU))
      have hzeroRestr : (volume : Measure (DataSpace d)).restrict (U n) (bad ∩ U n) = 0 := by
        exact measure_mono_null hsub hzeroWithin
      rw [MeasureTheory.Measure.restrict_apply' (hUmeas n)] at hzeroRestr
      simpa [Set.inter_assoc] using hzeroRestr
    have hcover : bad ⊆ ⋃ n : ℕ, bad ∩ U n := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_, ?_⟩
      · exact hx
      · have hlt : ‖x‖ < ((n : ℝ) + 1) := lt_of_le_of_lt hn (lt_add_one (n : ℝ))
        simpa [U, Metric.mem_ball, dist_eq_norm] using hlt
    have hunionLe : volume (⋃ n : ℕ, bad ∩ U n) ≤ 0 := by
      have hle := measure_iUnion_le (μ := (volume : Measure (DataSpace d)))
        (fun n : ℕ => bad ∩ U n)
      simpa [hzero] using hle
    have hunionZero : volume (⋃ n : ℕ, bad ∩ U n) = 0 :=
      le_antisymm hunionLe (zero_le _)
    exact measure_mono_null hcover hunionZero
  have hμ0 : μ bad = 0 := by
    exact hμ hvol
  have hae : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
    exact MeasureTheory.ae_iff.mpr hμ0
  exact ⟨hvol, hμ0, hae⟩
  /- @proof-region region.target-node.session.cc5699636b7e4f0a end -/

end Statlib.Imported

