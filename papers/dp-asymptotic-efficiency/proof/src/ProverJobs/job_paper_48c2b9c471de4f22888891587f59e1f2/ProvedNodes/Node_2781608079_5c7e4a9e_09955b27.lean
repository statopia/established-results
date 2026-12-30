import Lean
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Vocabulary
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Base

namespace PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyTangentExtraction then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyTangentExtraction))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction
open PrivacyTangentExtraction

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyTangentExtraction then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyTangentExtraction))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction

set_option autoImplicit false in
theorem simultaneous_weak_subsequence_5c7e4a9e : ∀ {A : Type*} (I : Set A) (hNonempty : I.Nonempty) (hCountable : I.Countable)
    {m : ℕ} (Q : ℕ → I → ProbabilityMeasure (CompactOutput m)),
    ∃ (r : ℕ → ℕ) (L : I → ProbabilityMeasure (CompactOutput m)),
      StrictMono r ∧
        ∀ i : I, Tendsto (fun j : ℕ => Q (r j) i) atTop (𝓝 (L i)) := by
  /- @proof-region region.target-node.session.b8fb307398dcfcff begin -/
  classical
  intro A I hNonempty hCountable m Q
  letI : Countable I := hCountable
  letI : CompactSpace (ProbabilityMeasure (CompactOutput m)) :=
    instCompactSpaceProbabilityMeasure
  have hFirst : FirstCountableTopology (I → ProbabilityMeasure (CompactOutput m)) := by
    let e : Vec m → CompactOutput m := OnePoint.some
    let U : ℕ → Set (CompactOutput m) := fun n =>
      e '' (Metric.closedBall (0 : Vec m) (n : ℝ))ᶜ ∪ {OnePoint.infty}
    let B : Set (Set (CompactOutput m)) :=
      (fun s : Set (Vec m) => e '' s) '' TopologicalSpace.countableBasis (Vec m) ∪ Set.range U
    have hChart : Topology.IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe
    have hBallClosed (n : ℕ) : IsClosed (Metric.closedBall (0 : Vec m) (n : ℝ)) :=
      Metric.isClosed_closedBall
    have hBallCompact (n : ℕ) : IsCompact (Metric.closedBall (0 : Vec m) (n : ℝ)) :=
      isCompact_closedBall 0 n
    have hBasis : TopologicalSpace.IsTopologicalBasis B := by
      apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      · intro v hv
        rcases hv with ⟨s, hs, rfl⟩ | ⟨n, rfl⟩
        · exact hChart.isOpenMap s (TopologicalSpace.isOpen_of_mem_countableBasis hs)
        · have hEq : U n = (e '' Metric.closedBall (0 : Vec m) (n : ℝ))ᶜ := by
            ext y
            induction y using OnePoint.rec <;> simp [U, e]
          rw [hEq]
          exact OnePoint.isOpen_compl_image_coe.mpr ⟨hBallClosed n, hBallCompact n⟩
      · intro a v ha hv
        induction a using OnePoint.rec with
        | infty =>
          obtain ⟨s, ⟨_, hs⟩, hsv⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hv.mem_nhds ha)
          obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Vec m)).mp hs.isBounded
          obtain ⟨n, hn⟩ := exists_nat_ge R
          refine ⟨U n, Or.inr ⟨n, rfl⟩, Or.inr (by simp), ?_⟩
          apply Set.Subset.trans _ hsv
          rintro y (⟨x, hx, rfl⟩ | hy)
          · refine Or.inl ⟨x, ?_, rfl⟩
            intro hxs
            have hxr : dist x (0 : Vec m) ≤ R := hR hxs
            exact hx (hxr.trans hn)
          · exact Or.inr hy
        | coe x =>
          have hx : x ∈ e ⁻¹' v := ha
          have ho : IsOpen (e ⁻¹' v) := hv.preimage OnePoint.continuous_coe
          obtain ⟨s, ⟨hs, hxs⟩, hsv⟩ :=
            (TopologicalSpace.isBasis_countableBasis (Vec m)).nhds_hasBasis.mem_iff.mp
              (ho.mem_nhds hx)
          exact ⟨e '' s, Or.inl ⟨s, hs, rfl⟩, ⟨x, hxs, rfl⟩,
            fun _ ⟨z, hz, hez⟩ => hez ▸ hsv hz⟩
    letI : SecondCountableTopology (CompactOutput m) :=
      hBasis.secondCountableTopology
        (((TopologicalSpace.countable_countableBasis (Vec m)).image _).union (Set.countable_range U))
    letI : TopologicalSpace.PseudoMetrizableSpace (CompactOutput m) := by
      infer_instance
    letI : TopologicalSpace.PseudoMetrizableSpace (ProbabilityMeasure (CompactOutput m)) :=
      MeasureTheory.instPseudoMetrizableSpaceProbabilityMeasureOfSeparableSpace _
    infer_instance
  letI := hFirst
  obtain ⟨L, r, hr, hL⟩ := CompactSpace.tendsto_subseq Q
  exact ⟨r, L, hr, tendsto_pi_nhds.mp hL⟩
  /- @proof-region region.target-node.session.b8fb307398dcfcff end -/

end Statlib.Imported

