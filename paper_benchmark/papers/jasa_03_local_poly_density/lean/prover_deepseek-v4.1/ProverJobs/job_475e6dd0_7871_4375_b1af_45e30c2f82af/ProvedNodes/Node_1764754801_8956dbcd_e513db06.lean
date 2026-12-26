import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1273534473_2c125a3b_b4af4154
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3451209743_cf5da8da_1ebe7ef5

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
theorem local_support_density_and_taylor_8956dbcd : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ)
    (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      Set.OrdConnected
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)))
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x),
    ∃ δ' : ℝ, 0 < δ' ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ (φ : ℝ → ℝ), Measurable φ →
          (∃ M : ℝ, ∀ y : ℝ, |φ y| ≤ M) →
          (∀ y : ℝ, y ∉ Set.Ioo (x - δ') (x + δ') → φ y = 0) →
          ∫ y : ℝ, φ y ∂ν =
            ∫ y : ℝ, φ y * densityAt ν y ∂(volume : Measure ℝ)) ∧
        (∀ y : ℝ,
          y ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ') (x + δ') →
          |Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν x -
              densityAt ν x * (y - x)| ≤ C * (y - x) ^ 2 ∧
          |densityAt ν y - densityAt ν x| ≤ C * |y - x|) := by
  /- @proof-region region.target-node.session.d38cc0c45ab5ebcc begin -/
  intro ν instν p hp x hx_support h_support_smooth hF_cont hf_pos
  obtain ⟨δA, hδApos, hA⟩ :=
    local_measure_density_identity_2c125a3b ν p hp x hx_support hF_cont hf_pos h_support_smooth
  obtain ⟨δB, hδBpos, C, hCnonneg, hB⟩ :=
    local_support_taylor_bounds_cf5da8da ν p hp x hx_support hF_cont hf_pos h_support_smooth
  refine ⟨min δA δB, lt_min hδApos hδBpos, C, hCnonneg, ?_, ?_⟩
  · intro φ hφ hφ_bound hvanish
    apply hA φ hφ hφ_bound
    intro y hy_not
    apply hvanish
    rintro ⟨hy1, hy2⟩
    have hle : min δA δB ≤ δA := min_le_left _ _
    exact hy_not ⟨by linarith, by linarith⟩
  · intro y hy
    have hle : min δA δB ≤ δB := min_le_right _ _
    have hyB : y ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δB) (x + δB) := by
      rcases hy with ⟨hyS, hy1, hy2⟩
      refine ⟨hyS, ?_, ?_⟩ <;> linarith
    rcases hB y hyB with ⟨hderiv, htaylor⟩
    exact ⟨htaylor, hderiv⟩
  /- @proof-region region.target-node.session.d38cc0c45ab5ebcc end -/

end Statlib.Imported

