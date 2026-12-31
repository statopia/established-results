import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

import Statlib.StatFoundation.Convergence.AnalysisTools.LevyContinuity

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3369883055_3356a3fa : ∀ (muSeq : ℕ → ProbabilityMeasure ℝ) (phi : ℝ → ℂ)
    (hPointwise : ∀ t : ℝ,
      Tendsto (fun n : ℕ => charFun (muSeq n).toMeasure t) atTop (𝓝 (phi t)))
    (hContinuous : ContinuousAt phi 0),
    IsTightMeasureSet (Set.range (fun n : ℕ => (muSeq n).toMeasure)) ∧
      ∃ mu : ProbabilityMeasure ℝ,
        (∀ t : ℝ, charFun mu.toMeasure t = phi t) ∧
          Tendsto muSeq atTop (𝓝 mu) := by
  /- @proof-region region.external.6901b58841c8342c1279e53cf4459c50 begin -/
  intro muSeq phi hPointwise hContinuous
  have hZero : phi 0 = 1 := by
    have hCharZero (n : ℕ) : charFun (muSeq n).toMeasure 0 = 1 := by
      simp [MeasureTheory.charFun_zero, MeasureTheory.probReal_univ]
    have hOne : Tendsto (fun n : ℕ => charFun (muSeq n).toMeasure 0) atTop
        (𝓝 (1 : ℂ)) := by
      simpa only [hCharZero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
    exact tendsto_nhds_unique (hPointwise 0) hOne
  exact ⟨Statlib.StatFoundation.Convergence.isTight_of_charFun_tendsto
      hPointwise hZero hContinuous,
    Statlib.StatFoundation.Convergence.levy_continuity hPointwise hZero hContinuous⟩
  /- @proof-region region.external.6901b58841c8342c1279e53cf4459c50 end -/

end

end Statlib.Imported

