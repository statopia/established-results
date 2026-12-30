import Lean
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Vocabulary
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Base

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
theorem positive_exhaustive_partitions_081482fd : ∀ {X : Type*} [F : MeasurableSpace X] [StandardBorelSpace X] {p : ℕ}
    (P0 : ProbabilityMeasure X) (s : X → Vec p)
    (hs : Integrable s (P0 : Measure X)),
    ∃ (G : ℕ → MeasurableSpace X) (parts : ℕ → PositivePartition (P0 : Measure X)),
      Monotone G ∧
      (∀ j : ℕ, G j ≤ F) ∧
      (⨆ j : ℕ, G j) = F ∧
      (∀ j : ℕ, RefinesAE (parts (j + 1)) (parts j)) ∧
      (∀ j : ℕ, partitionScore (parts j) s =ᵐ[(P0 : Measure X)]
        condExp (G j) (P0 : Measure X) s) := by
  /- @proof-region region.target-node.session.43943ea5ce950c49 begin -/
  classical
  intro X F _ p P0 s hs
  let A := MeasurableSpace.natGeneratingSequence X
  let r (j : ℕ) (x : X) (i : Fin j) : Bool := decide (x ∈ A i)
  let trunc (j : ℕ) (b : Fin (j + 1) → Bool) (i : Fin j) : Bool := b i.castSucc
  let G (j : ℕ) := MeasurableSpace.comap (r j) (inferInstance : MeasurableSpace (Fin j → Bool))
  have hr (j : ℕ) : Measurable (r j) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    have he : (fun x => r j x i) ⁻¹' {true} = A i := by
      ext x
      simp [r]
    rw [he]
    exact MeasurableSpace.measurableSet_natGeneratingSequence i
  have hGF (j : ℕ) : G j ≤ F := measurable_iff_comap_le.mp (hr j)
  have hmono : Monotone G := by
    apply monotone_nat_of_le_succ
    intro j t ht
    obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp ht
    exact MeasurableSpace.measurableSet_comap.mpr ⟨trunc j ⁻¹' B,
      MeasurableSet.of_discrete, rfl⟩
  have hexhaust : (⨆ j, G j) = F := by
    refine le_antisymm (iSup_le hGF) ?_
    rw [← MeasurableSpace.generateFrom_natGeneratingSequence X]
    apply MeasurableSpace.generateFrom_le
    rintro t ⟨k, rfl⟩
    have hk : @MeasurableSet X (G (k + 1)) (A k) := by
      refine MeasurableSpace.measurableSet_comap.mpr ⟨{b | b (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = true},
        MeasurableSet.of_discrete, ?_⟩
      ext x
      simp [r]
    exact (le_iSup G (k + 1)) _ hk
  let μ : Measure X := P0
  let good (j : ℕ) (b : Fin j → Bool) : Prop := μ (r j ⁻¹' {b}) ≠ 0
  have hae (j : ℕ) : ∀ᵐ x ∂μ, good j (r j x) := by
    let bad (b : Fin j → Bool) : Set X := if good j b then ∅ else r j ⁻¹' {b}
    have hnull : μ (⋃ b, bad b) = 0 := by
      apply measure_iUnion_null_iff.mpr
      intro b
      by_cases hb : good j b
      · simp [bad, hb]
      · have hz : μ (r j ⁻¹' {b}) = 0 := not_ne_iff.mp hb
        simp [bad, hb, hz]
    apply ae_iff.mpr
    apply le_antisymm _ bot_le
    calc
      μ {x | ¬ good j (r j x)} ≤ μ (⋃ b, bad b) := by
        apply measure_mono
        intro x hx
        change ¬ good j (r j x) at hx
        exact Set.mem_iUnion.mpr ⟨r j x, by simp [bad, hx]⟩
      _ = 0 := hnull
  let S (j : ℕ) := {b : Fin j → Bool // good j b}
  have hnonempty (j : ℕ) : Nonempty (S j) := by
    by_contra h
    have hbad (x : X) : ¬ good j (r j x) := fun hx => h ⟨⟨r j x, hx⟩⟩
    have he : {x | ¬ good j (r j x)} = (Set.univ : Set X) := by
      ext x
      simp [hbad x]
    have hz := ae_iff.mp (hae j)
    rw [he, IsProbabilityMeasure.measure_univ] at hz
    exact one_ne_zero hz
  let merge (j : ℕ) (b : Fin j → Bool) : S j :=
    if hb : good j b then ⟨b, hb⟩ else Classical.choice (hnonempty j)
  have hmerge (j : ℕ) (b : Fin j → Bool) (hb : good j b) : merge j b = ⟨b, hb⟩ := by
    simp [merge, hb]
  let e (j : ℕ) := Fintype.equivFin (S j)
  let parts (j : ℕ) : PositivePartition μ :=
    { size := Fintype.card (S j)
      label := fun x => e j (merge j (r j x))
      measurable_label := (Measurable.of_discrete (f := fun b => e j (merge j b))).comp (hr j)
      positive := by
        intro i
        let b := (e j).symm i
        rw [measureReal_def]
        apply ENNReal.toReal_pos _ (measure_ne_top μ _)
        have hsub : r j ⁻¹' {b.val} ⊆ (fun x => e j (merge j (r j x))) ⁻¹' {i} := by
          intro x hx
          have heq : r j x = b.val := hx
          change e j (merge j (r j x)) = i
          rw [heq, hmerge j b.val b.property]
          exact (e j).apply_symm_apply i
        intro hz
        exact b.property (le_antisymm ((measure_mono hsub).trans_eq hz) bot_le) }
  have htrunc (j : ℕ) (b : S (j + 1)) : good j (trunc j b.val) := by
    have hsub : r (j + 1) ⁻¹' {b.val} ⊆ r j ⁻¹' {trunc j b.val} := by
      intro x hx
      exact congrArg (trunc j) (show r (j + 1) x = b.val from hx)
    intro hz
    exact b.property (le_antisymm ((measure_mono hsub).trans_eq hz) bot_le)
  refine ⟨G, parts, hmono, hGF, hexhaust, ?_, ?_⟩
  · intro j
    let down (b : S (j + 1)) : S j := ⟨trunc j b.val, htrunc j b⟩
    refine ⟨fun i => e j (down ((e (j + 1)).symm i)), ?_⟩
    filter_upwards [hae (j + 1)] with x hx
    let b : S (j + 1) := ⟨r (j + 1) x, hx⟩
    have hcoarse : good j (r j x) := htrunc j b
    change e j (merge j (r j x)) = e j (down ((e (j + 1)).symm (e (j + 1) (merge (j + 1) (r (j + 1) x)))))
    rw [hmerge j _ hcoarse, hmerge (j + 1) _ hx]
    rw [(e (j + 1)).symm_apply_apply]
    rfl
  · intro j
    let H := MeasurableSpace.comap (parts j).label (inferInstance : MeasurableSpace (Fin (parts j).size))
    have hHG : H ≤ G j := by
      intro t ht
      obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp ht
      exact MeasurableSpace.measurableSet_comap.mpr ⟨(fun b => e j (merge j b)) ⁻¹' B,
        MeasurableSet.of_discrete, rfl⟩
    have hHF : H ≤ F := hHG.trans (hGF j)
    change condExp H μ s =ᵐ[μ] condExp (G j) μ s
    refine ae_eq_condExp_of_forall_setIntegral_eq (hGF j) hs (fun t _ _ => ?_) ?_ ?_
    · exact integrable_condExp.integrableOn
    · intro t ht _
      obtain ⟨B, _, hB⟩ := (MeasurableSpace.measurableSet_comap
        (f := r j) (m := (inferInstance : MeasurableSpace (Fin j → Bool)))).mp ht
      let C : Set (Fin (Fintype.card (S j))) := {i | ((e j).symm i).val ∈ B}
      let D : Set X := (fun x : X => e j (merge j (r j x))) ⁻¹' C
      have hD : @MeasurableSet X H D :=
        MeasurableSpace.measurableSet_comap.mpr ⟨C, MeasurableSet.of_discrete, rfl⟩
      have heq : r j ⁻¹' B =ᶠ[ae μ] D := by
        filter_upwards [hae j] with x hx
        change (r j x ∈ B) = (((e j).symm (e j (merge j (r j x)))).val ∈ B)
        rw [(e j).symm_apply_apply, hmerge j _ hx]
      rw [← hB]
      calc
        (∫ x in r j ⁻¹' B, condExp H μ s x ∂μ) = ∫ x in D, condExp H μ s x ∂μ :=
          setIntegral_congr_set heq
        _ = ∫ x in D, s x ∂μ := setIntegral_condExp hHF hs hD
        _ = ∫ x in r j ⁻¹' B, s x ∂μ := setIntegral_congr_set heq.symm
    · exact (stronglyMeasurable_condExp.mono hHG).aestronglyMeasurable
  /- @proof-region region.target-node.session.43943ea5ce950c49 end -/

end Statlib.Imported

