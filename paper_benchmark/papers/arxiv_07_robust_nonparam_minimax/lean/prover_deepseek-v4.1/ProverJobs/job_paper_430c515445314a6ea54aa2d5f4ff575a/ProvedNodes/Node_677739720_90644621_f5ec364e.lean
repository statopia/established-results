import Lean
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Vocabulary
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Base

namespace PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib
noncomputable section

set_option autoImplicit false in
theorem finite_factor_of_probability_pi_90644621 : ∀ {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (n : ℕ) (hn : 1 ≤ n) (ν : Measure Ω)
    (hP : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => ν)))
    (f : Ω → S) (hf : Measurable f),
    ν Set.univ = 1 ∧ IsProbabilityMeasure ν ∧ IsFiniteMeasure ν ∧ SigmaFinite ν ∧
      IsProbabilityMeasure (Measure.map f ν) ∧
      IsFiniteMeasure (Measure.map f ν) ∧
      SigmaFinite (Measure.map f ν) := by
  /- @proof-region region.target-node.session.210c00b3927bc734 begin -/
  intro Ω S _ _ n hn ν hP f hf
  have hpi_one : Measure.pi (fun _ : Fin n => ν) Set.univ = 1 := hP.measure_univ
  have houter : OuterMeasure.pi (fun _ : Fin n => ν.toOuterMeasure) Set.univ = 1 := by
    rw [Measure.pi_def, MeasureTheory.toMeasure_apply _ _ MeasurableSet.univ] at hpi_one
    exact hpi_one
  haveI hν_sf : SigmaFinite ν := by
    let g : Set (Fin n → Ω) → ENNReal := fun s =>
      ⨆ (_ : s.Nonempty), ∏ i : Fin n, ν (Function.eval i '' s)
    have hg_empty : g ∅ = 0 := by
      simp [g]
    unfold OuterMeasure.pi OuterMeasure.boundedBy piPremeasure at houter
    change (OuterMeasure.ofFunction g hg_empty) Set.univ = 1 at houter
    rw [OuterMeasure.ofFunction_apply] at houter
    have houter_lt :
        (⨅ t : ℕ → Set (Fin n → Ω),
          ⨅ (_ : Set.univ ⊆ ⋃ k, t k), ∑' k, g (t k)) < (2 : ENNReal) := by
      rw [houter]
      norm_num
    obtain ⟨E, hElt⟩ := iInf_lt_iff.mp houter_lt
    obtain ⟨hEcover, hEsum⟩ := iInf_lt_iff.mp hElt
    have hE_term_lt : ∀ k, g (E k) < ⊤ := by
      intro k
      have hle : g (E k) ≤ ∑' j, g (E j) := ENNReal.le_tsum k
      have hsum_top : ∑' j, g (E j) < ⊤ :=
        lt_of_lt_of_le hEsum (by norm_num)
      exact lt_of_le_of_lt hle hsum_top
    have exists_zero_of_prod_lt_top :
        ∀ (s : Finset (Fin n)) (f : Fin n → ENNReal) (j : Fin n),
          j ∈ s → f j = ⊤ → (∏ i ∈ s, f i) < ⊤ → ∃ i ∈ s, f i = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro f j hj
          simp at hj
      | insert a s ha ih =>
          intro f j hj hfj hlt
          rw [Finset.prod_insert ha] at hlt
          by_cases hfa : f a = 0
          · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
          · by_cases hja : j = a
            · subst j
              by_cases hz : ∏ i ∈ s, f i = 0
              · obtain ⟨i, hi, hiz⟩ := Finset.prod_eq_zero_iff.mp hz
                exact ⟨i, Finset.mem_insert_of_mem hi, hiz⟩
              · have htop : f a * ∏ i ∈ s, f i = ⊤ :=
                  ENNReal.mul_eq_top.mpr (Or.inr ⟨hfj, hz⟩)
                rw [htop] at hlt
                exact absurd hlt (lt_irrefl ⊤)
            · have hj' : j ∈ s := by
                rcases Finset.mem_insert.mp hj with rfl | hmem
                · exact absurd rfl hja
                · exact hmem
              have hps_ne_top : ∏ i ∈ s, f i ≠ ⊤ := by
                intro htop_s
                have htop : f a * ∏ i ∈ s, f i = ⊤ :=
                  ENNReal.mul_eq_top.mpr (Or.inl ⟨hfa, htop_s⟩)
                rw [htop] at hlt
                exact absurd hlt (lt_irrefl ⊤)
              have hps_lt : ∏ i ∈ s, f i < ⊤ :=
                lt_top_iff_ne_top.mpr hps_ne_top
              obtain ⟨i, hi, hiz⟩ := ih f j hj' hfj hps_lt
              exact ⟨i, Finset.mem_insert_of_mem hi, hiz⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let N : Set Ω :=
      ⋃ k, ⋃ i : Fin n,
        if ν (Function.eval i '' E k) = 0 then Function.eval i '' E k else ∅
    have hN : ν N = 0 := by
      simp only [N]
      rw [measure_iUnion_null_iff]
      intro k
      rw [measure_iUnion_null_iff]
      intro i
      by_cases h : ν (Function.eval i '' E k) = 0 <;> simp [h]
    have hdiag_cover :
        ∀ x, x ∉ N →
          ∃ k, (∀ i : Fin n, ν (Function.eval i '' E k) < ⊤) ∧
            x ∈ Function.eval i0 '' E k := by
      intro x hxN
      have hdx_cover : (fun _ : Fin n => x) ∈ ⋃ k, E k := by
        exact hEcover (Set.mem_univ _)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hdx_cover
      have hnonempty : (E k).Nonempty := ⟨fun _ => x, hk⟩
      have hgk : g (E k) = ∏ i : Fin n, ν (Function.eval i '' E k) := by
        simp [g, hnonempty]
      have hprod_lt : (∏ i : Fin n, ν (Function.eval i '' E k)) < ⊤ := by
        rw [← hgk]
        exact hE_term_lt k
      have hfinite_all : ∀ i : Fin n, ν (Function.eval i '' E k) < ⊤ := by
        intro i
        by_contra hi
        have hitop : ν (Function.eval i '' E k) = ⊤ :=
          le_antisymm le_top (not_lt.mp hi)
        obtain ⟨j, _, hjzero⟩ :=
          exists_zero_of_prod_lt_top Finset.univ
            (fun j => ν (Function.eval j '' E k)) i
            (Finset.mem_univ _) hitop (by simpa using hprod_lt)
        have hxmem_proj : x ∈ Function.eval j '' E k :=
          ⟨fun _ => x, hk, rfl⟩
        have hsubsetN : Function.eval j '' E k ⊆ N := by
          intro y hy
          simp only [N, Set.mem_iUnion]
          refine ⟨k, j, ?_⟩
          simp [hjzero, hy]
        exact hxN (hsubsetN hxmem_proj)
      refine ⟨k, hfinite_all, ?_⟩
      exact ⟨fun _ => x, hk, rfl⟩
    obtain ⟨M, hNM, _, hMmeasure⟩ := exists_measurable_superset ν N
    have hMzero : ν M = 0 := by simpa [hN] using hMmeasure
    classical
    let B : ℕ → Set Ω := fun k =>
      if hk : ∀ i : Fin n, ν (Function.eval i '' E k) < ⊤ then
        Classical.choose (exists_measurable_superset ν (Function.eval i0 '' E k))
      else ∅
    have hBsup : ∀ k, (∀ i : Fin n, ν (Function.eval i '' E k) < ⊤) →
        Function.eval i0 '' E k ⊆ B k := by
      intro k hk
      simp only [B, dif_pos hk]
      exact (Classical.choose_spec
        (exists_measurable_superset ν (Function.eval i0 '' E k))).1
    have hBlt : ∀ k, ν (B k) < ⊤ := by
      intro k
      by_cases hk : ∀ i : Fin n, ν (Function.eval i '' E k) < ⊤
      · simp only [B, dif_pos hk]
        have hspec := (Classical.choose_spec
          (exists_measurable_superset ν (Function.eval i0 '' E k))).2.2
        rw [hspec]
        exact hk i0
      · simp [B, hk]
    let C : ℕ → Set Ω := fun m => match m with
      | 0 => M
      | k + 1 => B k
    have hCfinite : ∀ m, ν (C m) < ⊤ := by
      intro m
      cases m with
      | zero => simp [C, hMzero]
      | succ k => simp [C, hBlt k]
    have hCspan : ⋃ m, C m = Set.univ := by
      ext x
      constructor
      · intro _
        exact Set.mem_univ x
      · intro _
        by_cases hxN : x ∈ N
        · exact Set.mem_iUnion.mpr ⟨0, by simpa [C] using hNM hxN⟩
        · obtain ⟨k, hkF, hx⟩ := hdiag_cover x hxN
          exact Set.mem_iUnion.mpr ⟨k + 1, by simpa [C] using hBsup k hkF hx⟩
    let fs : ν.FiniteSpanningSetsIn Set.univ :=
      { set := C
        set_mem := fun _ => Set.mem_univ _
        finite := fun m => hCfinite m
        spanning := hCspan }
    exact fs.sigmaFinite
  have hprod : ∏ _ : Fin n, ν Set.univ = 1 := by
    rw [← Measure.pi_univ (fun _ : Fin n => ν)]
    exact hP.measure_univ
  have hpow : (ν Set.univ) ^ n = 1 := by
    simpa using hprod
  have hνone : ν Set.univ = 1 := by
    have hn0 : n ≠ 0 := by omega
    have hx_le : ν Set.univ ≤ 1 := by
      apply le_of_not_gt
      intro hgt
      have hgt_pow : (1 : ENNReal) < (ν Set.univ) ^ n :=
        (one_lt_pow_iff hn0).mpr hgt
      rw [hpow] at hgt_pow
      exact (lt_irrefl (1 : ENNReal)) hgt_pow
    have hx_ge : 1 ≤ ν Set.univ := by
      apply (one_le_pow_iff hn0).mp
      rw [hpow]
    exact le_antisymm hx_le hx_ge
  haveI hν_prob : IsProbabilityMeasure ν := ⟨hνone⟩
  have hmap_one : Measure.map f ν Set.univ = 1 := by
    rw [Measure.map_apply hf MeasurableSet.univ]
    simp [hνone]
  haveI hmap_prob : IsProbabilityMeasure (Measure.map f ν) := ⟨hmap_one⟩
  refine ⟨hνone, hν_prob, inferInstance, hν_sf, hmap_prob, inferInstance, inferInstance⟩
  /- @proof-region region.target-node.session.210c00b3927bc734 end -/

end

end Statlib.Imported

