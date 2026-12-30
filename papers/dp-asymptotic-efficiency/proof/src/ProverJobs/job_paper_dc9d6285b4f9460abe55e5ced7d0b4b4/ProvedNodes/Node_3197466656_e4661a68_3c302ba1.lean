import Lean
import ProverJobs.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Vocabulary
import ProverJobs.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Base

namespace PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4

open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem reconstruction_bind_frozen_product_e4661a68 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    (P0 : ProbabilityMeasure X) (part : PositivePartition (P0 : Measure X))
    (Ptheta : ProbabilityMeasure X)
    (hCell : ∀ j : Fin part.size, IsProbabilityMeasure (referenceCellLaw part j)),
    Measure.bind
      (Measure.pi (fun _i : Fin n => Measure.map part.label (Ptheta : Measure X)))
      (fun a : Fin n → Fin part.size => reconstructionKernel part n a) =
    Measure.pi (fun _i : Fin n => frozenPartitionLaw part (Ptheta : Measure X)) := by
  /- @proof-region region.target-node.session.d841ddaebd532bea begin -/
  classical
  intro X _ _ n P0 part Ptheta hCell
  let q : Measure (Fin part.size) := Measure.map part.label (Ptheta : Measure X)
  let F : Measure X := frozenPartitionLaw part (Ptheta : Measure X)
  let L : Measure (Fin n → Fin part.size) := Measure.pi (fun _ : Fin n => q)
  letI : IsProbabilityMeasure q := Measure.isProbabilityMeasure_map
    part.measurable_label.aemeasurable
  letI (j : Fin part.size) : IsProbabilityMeasure (referenceCellLaw part j) := hCell j
  have hF (s : Set X) (hs : MeasurableSet s) :
      F s = ∑ j : Fin part.size, q {j} * referenceCellLaw part j s := by
    unfold F frozenPartitionLaw
    rw [Measure.sum_apply _ hs, tsum_fintype]
    simp only [Measure.smul_apply, smul_eq_mul, q,
      Measure.map_apply part.measurable_label (measurableSet_singleton _)]
  have hq : ∑ j : Fin part.size, q {j} = 1 := by
    simpa using (lintegral_fintype (μ := q) (fun _ => (1 : ENNReal))).symm
  letI : IsProbabilityMeasure F := by
    rw [isProbabilityMeasure_iff, hF Set.univ MeasurableSet.univ]
    simpa only [measure_univ, mul_one] using hq
  have hL (a : Fin n → Fin part.size) : L {a} = ∏ i, q {a i} := by
    have hs : (Set.univ.pi (fun i => ({a i} : Set (Fin part.size)))) = {a} := by
      ext b
      simp [Set.mem_pi, funext_iff]
    rw [← hs]
    exact Measure.pi_pi _ _
  change Measure.bind L (fun a => reconstructionKernel part n a) =
    Measure.pi (fun _ : Fin n => F)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.bind_apply (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))
    (measurable_of_countable _).aemeasurable, lintegral_fintype]
  simp only [hF _ (hs _)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hR : reconstructionKernel part n a (Set.univ.pi s) =
      ∏ i, referenceCellLaw part (a i) (s i) := by
    exact Measure.pi_pi _ _
  rw [hR, hL, Finset.prod_mul_distrib, mul_comm]
  /- @proof-region region.target-node.session.d841ddaebd532bea end -/

end Statlib.Imported

