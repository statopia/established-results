import Lean
import ProverJobs.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Vocabulary
import ProverJobs.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.ProvedNodes
import ProverJobs.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Base

namespace PaperProofTasks.job_paper_81ad8f93bab54ac6a8ddb5694bb51922

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.RemovalAtInfinity then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.RemovalAtInfinity))
open _root_.PaperProofTasks.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Statlib.Imported.RemovalAtInfinity

theorem paper_81ad8f93bab54ac6a8ddb5694bb51922
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (Kbar : Kernel E (CompactOutput m)) (hKbar : HasPrivacyProfile kappa Kbar) :
    HasPrivacyProfile kappa (Kbar.map (removeInfinity m)) ∧
      ∀ (muSeq : ℕ → ProbabilityMeasure (CompactOutput m))
        (mu : ProbabilityMeasure (CompactOutput m)),
        (∀ j : ℕ, (muSeq j : Measure (CompactOutput m)) {OnePoint.infty} = 0) →
        Tendsto muSeq atTop (𝓝 mu) →
        (mu : Measure (CompactOutput m)) {OnePoint.infty} = 0 →
        Tendsto (fun j : ℕ => (muSeq j).map (measurable_removeInfinity m).aemeasurable)
          atTop (𝓝 (mu.map (measurable_removeInfinity m).aemeasurable))
:= by
  /- @proof-region region.root.4674404ec318 begin -/
  have hT := measurable_removeInfinity m
  haveI : IsMarkovKernel Kbar := hKbar.1
  constructor
  · refine ⟨Kernel.IsMarkovKernel.map Kbar hT, ?_⟩
    intro f g A hA
    rw [Kernel.map_apply Kbar hT f, Kernel.map_apply Kbar hT g,
      Measure.map_apply hT hA, Measure.map_apply hT hA]
    exact hKbar.2 f g _ (hT hA)
  · intro muSeq mu _ hweak hinf
    have hcoe : Topology.IsOpenEmbedding (OnePoint.some : Output m → CompactOutput m) :=
      OnePoint.isOpenEmbedding_coe
    have hcomp : removeInfinity m ∘ (OnePoint.some : Output m → CompactOutput m) =
        (fun x => x) := by
      funext x
      exact Function.Injective.extend_apply hcoe.isEmbedding.injective
        (fun y : Output m => y) (fun _ : CompactOutput m => 0) x
    have hfinite (x : Output m) : ContinuousAt (removeInfinity m) (OnePoint.some x) := by
      apply hcoe.continuousAt_iff.mp
      rw [hcomp]
      exact continuous_id.continuousAt
    have hnull : (mu : Measure (CompactOutput m))
        {x | ¬ ContinuousAt (removeInfinity m) x} = 0 := by
      apply le_antisymm _ (zero_le _)
      rw [← hinf]
      apply measure_mono
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_singleton _
      · exact (hx (hfinite _)).elim
    letI : TopologicalSpace.MetrizableSpace (CompactOutput m) := by
      have hdim : Module.finrank ℝ (Output m) + 1 = Fintype.card (Fin (m + 1)) := by
        simp [Output]
      let e := onePointEquivSphereOfFinrankEq hdim
      exact e.isEmbedding.metrizableSpace
    letI : MetricSpace (CompactOutput m) := TopologicalSpace.metrizableSpaceMetric _
    exact statopia_math_node_1609230639_f606a8c3 _ hT muSeq mu hweak hnull
  /- @proof-region region.root.4674404ec318 end -/

end

end Statlib.Imported

