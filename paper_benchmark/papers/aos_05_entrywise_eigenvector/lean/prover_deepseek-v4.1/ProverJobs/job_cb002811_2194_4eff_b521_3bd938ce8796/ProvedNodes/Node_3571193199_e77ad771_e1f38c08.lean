import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3921012619_bff06a07_42d3e30d

namespace PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem measurable_selection_closed_compact_sections_e77ad771 : ∀ {X : Type*} {ι : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι]
    (S : Set (X × (ι → ℝ)))
    (hS_closed : IsClosed S)
    (hS_nonempty : ∀ x : X, ({y : ι → ℝ | (x, y) ∈ S}).Nonempty)
    (hS_compact : ∀ x : X, IsCompact {y : ι → ℝ | (x, y) ∈ S}),
    ∃ f : X → (ι → ℝ), Measurable f ∧ ∀ x : X, (x, f x) ∈ S := by
  /- @proof-region region.target-node.session.311559f509857f98 begin -/
  classical
  intro X ι _ _ _ _ _ S hS_closed hS_nonempty hS_compact
  let K : X → Set (ι → ℝ) := fun x => {y | (x, y) ∈ S}
  have hK_values : ∀ x : X, (K x).Nonempty ∧ IsCompact (K x) :=
    fun x => ⟨hS_nonempty x, hS_compact x⟩
  have hclosed_proj : ∀ C : Set (ι → ℝ), IsCompact C →
      IsClosed {x : X | (K x ∩ C).Nonempty} := by
    intro C hC
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
    let T : Set (X × C) := {p | (p.1, p.2.1) ∈ S}
    have hTclosed : IsClosed T := by
      apply hS_closed.preimage
      exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have himg : IsClosed (Prod.fst '' T) :=
      isClosedMap_fst_of_compactSpace T hTclosed
    have hset : (Prod.fst '' T) = {x : X | (K x ∩ C).Nonempty} := by
      ext x
      constructor
      · rintro ⟨p, hp, hpx⟩
        rw [← hpx]
        exact ⟨p.2.1, hp, p.2.2⟩
      · rintro ⟨y, hyK, hyC⟩
        refine ⟨(x, ⟨y, hyC⟩), ?_, rfl⟩
        exact hyK
    rw [hset] at himg
    exact himg
  have hK_weak : ∀ U : Set (ι → ℝ), IsOpen U →
      MeasurableSet {x : X | (K x ∩ U).Nonempty} := by
    intro U hU
    by_cases h_univ : U = Set.univ
    · subst U
      have hset : {x : X | (K x ∩ Set.univ).Nonempty} = Set.univ := by
        ext x
        simp [K]
        exact hS_nonempty x
      rw [hset]
      exact MeasurableSet.univ
    · have hDclosed : IsClosed (Uᶜ) := hU.isClosed_compl
      have hDne : (Uᶜ).Nonempty := (Set.nonempty_compl).2 h_univ
      let E : CompactExhaustion (ι → ℝ) := default
      let C : ℕ × ℕ → Set (ι → ℝ) := fun p =>
        E p.1 ∩ {y | (1 : ℝ) / ((p.2 : ℝ) + 1) ≤ Metric.infDist y (Uᶜ)}
      have hthr : ∀ p : ℕ × ℕ,
          IsClosed {y : ι → ℝ | (1 : ℝ) / ((p.2 : ℝ) + 1) ≤ Metric.infDist y (Uᶜ)} := by
        intro p
        exact isClosed_Ici.preimage (Metric.continuous_infDist_pt (Uᶜ))
      have hCcompact : ∀ p : ℕ × ℕ, IsCompact (C p) := by
        intro p
        dsimp [C]
        exact (E.isCompact p.1).inter_right (hthr p)
      have hCsub : ∀ p : ℕ × ℕ, C p ⊆ U := by
        intro p y hy
        have hdpos : 0 < Metric.infDist y (Uᶜ) := by
          have hcpos : 0 < (1 : ℝ) / ((p.2 : ℝ) + 1) := by positivity
          exact hcpos.trans_le hy.2
        have hy_not : y ∉ Uᶜ := by
          intro hyc
          have hzero : Metric.infDist y (Uᶜ) = 0 := Metric.infDist_zero_of_mem_closure (by simpa [hDclosed.closure_eq] using hyc)
          linarith
        simpa using hy_not
      have hUcover : U = ⋃ p : ℕ × ℕ, C p := by
        ext y
        constructor
        · intro hyU
          have hy_not : y ∉ Uᶜ := by simpa using hyU
          have hdpos : 0 < Metric.infDist y (Uᶜ) :=
            (hDclosed.notMem_iff_infDist_pos hDne).1 hy_not
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hdpos
          have hyEunion : y ∈ ⋃ n, E n := by
            rw [E.iUnion_eq]
            trivial
          rw [Set.mem_iUnion] at hyEunion
          obtain ⟨n, hyn⟩ := hyEunion
          rw [Set.mem_iUnion]
          refine ⟨(n, m), hyn, ?_⟩
          exact le_of_lt hm
        · intro hy
          rw [Set.mem_iUnion] at hy
          obtain ⟨p, hp⟩ := hy
          exact hCsub p hp
      have hEq : {x : X | (K x ∩ U).Nonempty}
          = ⋃ p : ℕ × ℕ, {x : X | (K x ∩ C p).Nonempty} := by
        rw [hUcover]
        ext x
        constructor
        · rintro ⟨y, hyK, hyU⟩
          rw [Set.mem_iUnion] at hyU
          obtain ⟨p, hp⟩ := hyU
          rw [Set.mem_iUnion]
          exact ⟨p, y, hyK, hp⟩
        · rintro hx
          rw [Set.mem_iUnion] at hx
          obtain ⟨p, y, hyK, hp⟩ := hx
          exact ⟨y, hyK, Set.mem_iUnion.2 ⟨p, hp⟩⟩
      rw [hEq]
      exact MeasurableSet.iUnion (fun p =>
        (hclosed_proj (C p) (hCcompact p)).measurableSet)
  exact weakly_measurable_compact_correspondence_has_bff06a07 K hK_values hK_weak
  /- @proof-region region.target-node.session.311559f509857f98 end -/

end Statlib.Imported

