import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_4110840354_27b06e4f : ∀ {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν],
    Measure.map (fun (ab : (ι → α) × (ι → α)) (q : ι) => (ab.1 q, ab.2 q))
        ((Measure.pi (fun _ : ι => ν)).prod (Measure.pi (fun _ : ι => ν)))
      = Measure.pi (fun _ : ι => ν.prod ν) := by
  /- @proof-region region.target-node.session.ecd5695554dbb993 begin -/
  intro ι _ α _ ν _
  let e : (ι → α × α) ≃ᵐ (ι → α) × (ι → α) := MeasurableEquiv.arrowProdEquivProdArrow α α ι
  have h : MeasurePreserving (⇑e) (Measure.pi (fun _ : ι => ν.prod ν))
      ((Measure.pi (fun _ : ι => ν)).prod (Measure.pi (fun _ : ι => ν))) :=
    measurePreserving_arrowProdEquivProdArrow α α ι (fun _ : ι => ν) (fun _ : ι => ν)
  have hmap : Measure.map (fun (ab : (ι → α) × (ι → α)) (q : ι) => (ab.1 q, ab.2 q))
      ((Measure.pi (fun _ : ι => ν)).prod (Measure.pi (fun _ : ι => ν)))
      = Measure.pi (fun _ : ι => ν.prod ν) := by
    have hfg : (fun (ab : (ι → α) × (ι → α)) (q : ι) => (ab.1 q, ab.2 q)) = ⇑e.symm := rfl
    rw [hfg, ← h.map_eq, Measure.map_map e.symm.measurable e.measurable]
    rw [show (⇑e.symm ∘ ⇑e) = id from by funext x; simp, Measure.map_id]
  exact hmap
  /- @proof-region region.target-node.session.ecd5695554dbb993 end -/

end
end Statlib.Imported

