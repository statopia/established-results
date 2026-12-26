import Lean
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Vocabulary
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Base

namespace PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem label14_fiber_disintegration_2b88ebc4 : ∀ {X : Type*} [MeasurableSpace X] {K : ℕ} (hK : 0 < K)
    (P : Measure (X × Fin K)) [IsProbabilityMeasure P]
    (hPrior : ∀ y : Fin K, 0 < P.real (label14Fiber y)),
    (∀ y : Fin K, IsProbabilityMeasure (label14Conditional P y)) ∧
    (∀ E : Set (X × Fin K), MeasurableSet E →
      let sectionAt : Fin K → Set X := fun y => {x : X | (x, y) ∈ E}
      (∀ y : Fin K,
        P.real (E ∩ label14Fiber y) =
          P.real (label14Fiber y) * (label14Conditional P y).real (sectionAt y)) ∧
      P.real E = ∑ y : Fin K,
        P.real (label14Fiber y) * (label14Conditional P y).real (sectionAt y)) := by
  /- @proof-region region.target-node.session.154e738743ca2083 begin -/
  classical
  intro X _ K hK P _ hPrior
  have hFiber (y : Fin K) : MeasurableSet (label14Fiber (A := X) y) :=
    (MeasurableSingletonClass.measurableSet_singleton y).preimage measurable_snd
  have hnz (y : Fin K) : P (label14Fiber y) ≠ 0 := by
    intro hy
    have hp := hPrior y
    change 0 < (P (label14Fiber y)).toReal at hp
    simp [hy] at hp
  have hmap (y : Fin K) (E : Set (X × Fin K)) (hE : MeasurableSet E) :
      (P.restrict (label14Fiber y)).map Prod.fst {x : X | (x, y) ∈ E} =
        P (E ∩ label14Fiber y) := by
    have hs : MeasurableSet {x : X | (x, y) ∈ E} :=
      hE.preimage (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (hs.preimage measurable_fst)]
    congr 1
    ext z
    rcases z with ⟨x, j⟩
    change ((x, y) ∈ E ∧ j = y) ↔ ((x, j) ∈ E ∧ j = y)
    by_cases hj : j = y <;> simp [hj]
  constructor
  · intro y
    constructor
    have hu := hmap y Set.univ MeasurableSet.univ
    simp at hu
    unfold label14Conditional
    rw [Measure.smul_apply, hu]
    change (P (label14Fiber y))⁻¹ * P (label14Fiber y) = 1
    exact ENNReal.inv_mul_cancel (hnz y) (measure_ne_top P _)
  · intro E hE
    dsimp only
    have hpiece (y : Fin K) : P.real (E ∩ label14Fiber y) =
        P.real (label14Fiber y) * (label14Conditional P y).real {x : X | (x, y) ∈ E} := by
      have he : P (label14Fiber y) * label14Conditional P y {x : X | (x, y) ∈ E} =
          P (E ∩ label14Fiber y) := by
        unfold label14Conditional
        rw [Measure.smul_apply, hmap y E hE]
        change P (label14Fiber y) * ((P (label14Fiber y))⁻¹ * P (E ∩ label14Fiber y)) = _
        rw [← mul_assoc, ENNReal.mul_inv_cancel (hnz y) (measure_ne_top P _), one_mul]
      change (P (E ∩ label14Fiber y)).toReal =
        (P (label14Fiber y)).toReal * (label14Conditional P y {x : X | (x, y) ∈ E}).toReal
      rw [← ENNReal.toReal_mul, he]
    refine ⟨hpiece, ?_⟩
    have hd : Pairwise (fun i j : Fin K => Disjoint (E ∩ label14Fiber i) (E ∩ label14Fiber j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      exact hij (hi.2.symm.trans hj.2)
    have hUnion : (⋃ y : Fin K, E ∩ label14Fiber y) = E := by
      ext z
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨_, hz⟩ => hz.1, fun hz => ⟨z.2, hz, rfl⟩⟩
    have hsum := measure_iUnion (μ := P) hd (fun y => hE.inter (hFiber y))
    rw [hUnion, tsum_fintype] at hsum
    calc
      P.real E = ∑ y : Fin K, P.real (E ∩ label14Fiber y) := by
        change (P E).toReal = ∑ y : Fin K, (P (E ∩ label14Fiber y)).toReal
        rw [hsum, ENNReal.toReal_sum (fun _ _ => measure_ne_top P _)]
      _ = _ := Finset.sum_congr rfl (fun y _ => hpiece y)
  /- @proof-region region.target-node.session.154e738743ca2083 end -/

end Statlib.Imported

