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
theorem partition_information_moments_42ecb88d : ∀ {X : Type*} [MeasurableSpace X] {P0 : Measure X} [IsProbabilityMeasure P0]
    (part : PositivePartition P0) {p : ℕ} (s : X → Vec p)
    (hs : Integrable s P0),
    partitionInformation part s = fisher P0 (partitionScore part s) := by
  /- @proof-region region.target-node.session.e62dbd949b4b0828 begin -/
  classical
  intro X mX P0 hP part p s hs
  let m := MeasurableSpace.comap part.label (inferInstance : MeasurableSpace (Fin part.size))
  letI : MeasurableSpace X := mX
  have hm : m ≤ mX := part.measurable_label.comap_le
  let A : Fin part.size → Set X := fun j => part.label ⁻¹' {j}
  have hAm (j) : @MeasurableSet X m (A j) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨{j}, by simp, rfl⟩
  have hA (j) : MeasurableSet (A j) := hm _ (hAm j)
  have hpos (j) : 0 < P0.real (A j) := part.positive j
  let C := partitionScore part s
  have hCm : @Measurable X (Vec p) m _ C := stronglyMeasurable_condExp.measurable
  have hconstant {x y : X} (hxy : part.label x = part.label y) : C x = C y := by
    have hset : @MeasurableSet X m (C ⁻¹' {C y}) := (measurableSet_singleton _).preimage hCm
    obtain ⟨t, _, ht⟩ := MeasurableSpace.measurableSet_comap.mp hset
    have hy : part.label y ∈ t := by
      change y ∈ part.label ⁻¹' t
      rw [ht]
      simp
    have hx : x ∈ part.label ⁻¹' t := by
      change part.label x ∈ t
      rwa [hxy]
    rw [ht] at hx
    simpa using hx
  have hne (j) : (A j).Nonempty := by
    by_contra hn
    have he : A j = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hx => hn ⟨x, hx⟩
    simpa [he] using hpos j
  choose z hz using hne
  have hlabel (j) {x : X} (hx : x ∈ A j) : part.label x = j := by
    simpa [A] using hx
  have hcell (j) {x : X} (hx : x ∈ A j) : C x = C (z j) :=
    hconstant ((hlabel j hx).trans (hlabel j (hz j)).symm)
  have hvec (j) : P0.real (A j) • C (z j) = ∫ x in A j, s x ∂P0 := by
    calc
      _ = ∫ _ in A j, C (z j) ∂P0 := (setIntegral_const _).symm
      _ = ∫ x in A j, C x ∂P0 :=
        setIntegral_congr_fun (hA j) (fun _ hx => (hcell j hx).symm)
      _ = _ := setIntegral_condExp hm hs (hAm j)
  have hcoord (j : Fin part.size) (i : Fin p) :
      P0.real (A j) * C (z j) i = cellDerivative part s j i := by
    let L : Vec p →L[ℝ] ℝ := EuclideanSpace.proj i
    have hL := congrArg L (hvec j)
    have hcomm := L.integral_comp_comm (hs.integrableOn (s := A j))
    rw [← hcomm] at hL
    exact hL
  have hcover : (⋃ j, A j) = Set.univ := by
    ext x
    simp [A]
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hjk
    change Disjoint (A j) (A k)
    exact Set.disjoint_left.mpr (fun _ hx hy => hjk ((hlabel j hx).symm.trans (hlabel k hy)))
  ext i k
  let f : X → ℝ := fun x => C x i * C x k
  have hfeq (j) : Set.EqOn f (fun _ => C (z j) i * C (z j) k) (A j) := by
    intro x hx
    change C x i * C x k = C (z j) i * C (z j) k
    rw [hcell j hx]
  have hf (j) : IntegrableOn f (A j) P0 := by
    refine (integrable_const (C (z j) i * C (z j) k)).congr ?_
    filter_upwards [ae_restrict_mem (μ := P0) (hA j)] with x hx
    exact (hfeq j hx).symm
  have hsplit : (∫ x, f x ∂P0) = ∑ j, ∫ x in A j, f x ∂P0 := by
    simpa [hcover] using integral_iUnion_fintype hA hdisj hf
  change partitionInformation part s i k = ∫ x, f x ∂P0
  rw [hsplit, partitionInformation, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [setIntegral_congr_fun (hA j) (hfeq j), setIntegral_const, ← hcoord j i, ← hcoord j k]
  change (P0.real (A j) * C (z j) i) * (P0.real (A j))⁻¹ *
      (P0.real (A j) * C (z j) k) = P0.real (A j) * (C (z j) i * C (z j) k)
  field_simp [ne_of_gt (hpos j)] <;> ring
  /- @proof-region region.target-node.session.e62dbd949b4b0828 end -/

end Statlib.Imported

