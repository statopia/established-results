import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1886611353_313a5bf3_a180b8e9
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3295166877_16c1c4a3_ec56d5dc
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_535114332_80d07bbc_e877d31b

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_support_measure_with_density_deriv_within_c19911c8 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x δ : ℝ) (m : ℕ)
    (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hδ_pos : 0 < δ)
    (hm : 2 ≤ m)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (h_smooth : ContDiffOn ℝ m
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ))),
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ 0 ≤ M ∧
      let W : Set ℝ :=
        MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ)
      (∀ t ∈ W,
        DifferentiableWithinAt ℝ (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) t ∧
        0 ≤ derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) t ∧
        |derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) t| ≤ M) ∧
      MeasureTheory.Measure.restrict ν W =
        MeasureTheory.Measure.withDensity volume
          (fun t => by
            classical
            exact if t ∈ W then
              ENNReal.ofReal
                (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
                  (MeasureTheory.Measure.support ν) t)
            else 0) := by
  /- @proof-region region.target-node.session.056ce110f260dc8d begin -/
  intro ν _ x δ m hx_support hδ_pos hm hF_cont h_ord h_smooth
  classical
  obtain ⟨M, hM_nonneg, hM⟩ :=
    derivative_exists_nonneg_bounded_on_shrunk_313a5bf3 ν hF_cont x hx_support δ
      hδ_pos m hm h_ord h_smooth
  refine ⟨δ / 2, M, ?_, ?_, hM_nonneg, ?_, ?_⟩
  · linarith
  · linarith
  · intro t ht
    obtain ⟨hderiv_nonneg, hderiv_bound, hdiff⟩ := hM t ht
    exact ⟨hdiff, hderiv_nonneg, hderiv_bound⟩
  · have hchild :=
      restrict_support_window_eq_with_density_deriv_16c1c4a3 ν hF_cont x hx_support
        δ hδ_pos m hm h_ord h_smooth
    rw [hchild]
    congr 1
    funext t
    by_cases ht : t ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ / 2) (x + δ / 2)
    · simp [Set.indicator, ht]
    · simp [Set.indicator, ht]
  /- @proof-region region.target-node.session.056ce110f260dc8d end -/

end Statlib.Imported

