import Lean
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Vocabulary
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Base

import Mathlib.Probability.Martingale.Convergence

namespace PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ScorePartitions then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ScorePartitions))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions
open ScorePartitions

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ScorePartitions then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ScorePartitions))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions

set_option autoImplicit false in
theorem statopia_math_node_3036236313_3df8132f : ∀ {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (X : Ω → ℝ) (hX : Measurable X) (hXi : Integrable X P),
    let mInf : MeasurableSpace Ω := ⨆ n : ℕ, F n
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => condExp (F n) P X ω) atTop
      (𝓝 (condExp mInf P X ω))) ∧
    Tendsto (fun n : ℕ => eLpNorm (condExp (F n) P X - condExp mInf P X) 1 P)
      atTop (𝓝 0) := by
  /- @proof-region region.external.9af926f0da7d7614bab2a3844faf3028 begin -/
  intro Ω m P hP F X _ hXi
  dsimp only
  have hnorm := tendsto_eLpNorm_condExp (μ := P) (ℱ := F) X
  refine ⟨?_, hnorm⟩
  have hmart := martingale_condExp X F P
  have hui : UniformIntegrable (fun n : ℕ => condExp (F n) P X) 1 P :=
    hXi.uniformIntegrable_condExp (fun n => F.le n)
  have hae := hmart.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui
  have hmeasure : TendstoInMeasure P (fun n : ℕ => condExp (F n) P X) atTop
      (condExp (⨆ n : ℕ, F n) P X) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by simp)
      (fun n => (integrable_condExp (μ := P) (f := X)
        (m := F n)).aestronglyMeasurable)
      (integrable_condExp (μ := P) (f := X)
        (m := ⨆ n : ℕ, F n)).aestronglyMeasurable hnorm
  obtain ⟨ns, hns, hsub⟩ := hmeasure.exists_seq_tendsto_ae'
  filter_upwards [hae, hsub] with ω hω hωsub
  have heq := tendsto_nhds_unique (hω.comp hns) hωsub
  rwa [heq] at hω
  /- @proof-region region.external.9af926f0da7d7614bab2a3844faf3028 end -/

end Statlib.Imported

