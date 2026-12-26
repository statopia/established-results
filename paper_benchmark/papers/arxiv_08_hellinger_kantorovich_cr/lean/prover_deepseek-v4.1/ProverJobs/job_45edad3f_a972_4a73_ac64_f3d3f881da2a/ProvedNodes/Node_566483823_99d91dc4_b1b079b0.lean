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
theorem locally_lipschitz_ae_differentiable_99d91dc4 : ∀ {d n : ℕ} (hn : 0 < n)
    (ν : Measure (Fin n → DataSpace d))
    (hν : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (F : (Fin n → DataSpace d) → ℝ)
    (hF : LocallyLipschitz F),
    ν {x : Fin n → DataSpace d | ¬ DifferentiableAt ℝ F x} = 0 := by
  /- @proof-region region.target-node.session.8d5103521013f75e begin -/
  intro d n hn ν hν F hF
  have hvol : (volume : Measure (Fin n → DataSpace d)) {x | ¬ DifferentiableAt ℝ F x} = 0 := by
    rw [← MeasureTheory.ae_iff]
    have hex : ∀ m : ℕ, ∃ (K : NNReal) (g : (Fin n → DataSpace d) → ℝ),
        LipschitzWith K g ∧
        Set.EqOn F g (Metric.closedBall (0 : Fin n → DataSpace d) (m : ℝ)) := by
      intro m
      have hcompact : IsCompact (Metric.closedBall (0 : Fin n → DataSpace d) (m : ℝ)) :=
        isCompact_closedBall 0 (m : ℝ)
      obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn).exists_lipschitzOnWith_of_compact hcompact
      obtain ⟨g, hgL, hEq⟩ := hK.extend_real
      exact ⟨K, g, hgL, hEq⟩
    choose K g hgL hEq using hex
    have hgdiff : ∀ m : ℕ,
        ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)), DifferentiableAt ℝ (g m) x := by
      intro m
      exact (hgL m).ae_differentiableAt
    have hall : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        ∀ m : ℕ, DifferentiableAt ℝ (g m) x :=
      MeasureTheory.ae_all_iff.mpr hgdiff
    refine hall.mono ?_
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hxball : x ∈ Metric.ball (0 : Fin n → DataSpace d) (m : ℝ) := by
      simp [Metric.mem_ball, hm]
    have hneigh : Metric.ball (0 : Fin n → DataSpace d) (m : ℝ) ∈ nhds x :=
      Metric.isOpen_ball.mem_nhds hxball
    have hev : F =ᶠ[nhds x] g m := by
      filter_upwards [hneigh] with y hy
      exact (hEq m) (Metric.ball_subset_closedBall hy)
    exact (hx m).congr_of_eventuallyEq hev
  exact hν hvol
  /- @proof-region region.target-node.session.8d5103521013f75e end -/

end Statlib.Imported

