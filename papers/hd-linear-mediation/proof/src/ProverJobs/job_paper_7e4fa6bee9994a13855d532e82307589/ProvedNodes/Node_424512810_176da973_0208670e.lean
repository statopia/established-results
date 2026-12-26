import Lean
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Vocabulary
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Base

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

namespace PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianWishartD2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianWishartD2))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_424512810_176da973 : ∀ {Ω : ℕ → Type*} [m : ∀ n : ℕ, MeasurableSpace (Ω n)]
    {Ωlim : Type*} [MeasurableSpace Ωlim]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ωlim)
    (Xn Yn : (n : ℕ) → Ω n → ℝ) (X : Ωlim → ℝ) (a : ℝ)
    (hXn : ∀ n : ℕ, AEMeasurable (Xn n) (μ n : Measure (Ω n)))
    (hYn : ∀ n : ℕ, AEMeasurable (Yn n) (μ n : Measure (Ω n)))
    (hX : AEMeasurable X (ν : Measure Ωlim)),
    let inProbability : Prop := ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (μ n : Measure (Ω n)) {ω : Ω n | ε ≤ |Yn n ω - a|})
        atTop (𝓝 0)
    (inProbability ↔
      Tendsto (fun n : ℕ => (μ n).map (hYn n)) atTop
        (𝓝 (⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure ℝ))) ∧
    (Tendsto (fun n : ℕ => (μ n).map (hXn n)) atTop (𝓝 (ν.map hX)) →
      inProbability →
        Tendsto (fun n : ℕ => (μ n).map ((hXn n).add (hYn n))) atTop
          (𝓝 (ν.map (hX.add (aemeasurable_const (b := a))))) ∧
        Tendsto (fun n : ℕ => (μ n).map ((hYn n).mul (hXn n))) atTop
          (𝓝 (ν.map ((aemeasurable_const (b := a)).mul hX))) ∧
        (a ≠ 0 → (∀ n : ℕ, ∀ᵐ ω ∂(μ n : Measure (Ω n)), Yn n ω ≠ 0) →
          Tendsto (fun n : ℕ => (μ n).map ((hXn n).div (hYn n))) atTop
            (𝓝 (ν.map (hX.div (aemeasurable_const (b := a))))))) := by
  /- @proof-region region.external.80f6052af5046776ce3249163da87122 begin -/
  intro Ω m Ωlim ml μ ν Xn Yn X a hXn hYn hX
  dsimp only
  have sl : ∀ (g : ℝ × ℝ → ℝ) (hg : Measurable g),
      (∀ x : ℝ, ContinuousAt g (x, a)) →
      Tendsto (fun n => (μ n).map (hXn n)) atTop (𝓝 (ν.map hX)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n : Measure (Ω n))
        {ω | ε ≤ |Yn n ω - a|}) atTop (𝓝 0)) →
      Tendsto (fun n => (μ n).map (hg.comp_aemeasurable ((hXn n).prodMk (hYn n))))
        atTop (𝓝 (ν.map (hg.comp_aemeasurable (hX.prodMk (aemeasurable_const (b := a)))))) := by
    intro g hg hcont hx hy
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    let S (k : ℕ) : Set ℝ := {x | ∀ y ∈ Metric.ball a (r k), g (x, y) ∈ G}
    let O (k : ℕ) : Set ℝ := interior (S k)
    have hm : Monotone O := by
      intro i j hij
      apply interior_mono
      have hrij : r j ≤ r i := by
        apply one_div_le_one_div_of_le (by positivity)
        exact add_le_add_left (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) 1
      intro x hx' y hy'
      exact hx' y (lt_of_lt_of_le hy' hrij)
    have hO : (⋃ k, O k) = (fun x : ℝ => g (x, a)) ⁻¹' G := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        exact (interior_subset hk) a (by simp [hr k])
      · intro hx'
        have hmem : g (x, a) ∈ G := hx'
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
          ((hcont x).preimage_mem_nhds (hG.mem_nhds hmem))
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
        refine ⟨k, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
          ⟨δ, hδ, ?_⟩)⟩
        intro z hz y hy'
        apply hsub
        change dist (z, y) (x, a) < δ
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hz, lt_trans hy' hk⟩
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable
      (hg.comp_aemeasurable (hX.prodMk (aemeasurable_const (b := a)))) hG.measurableSet]
    change (ν : Measure Ωlim) (X ⁻¹' ((fun x : ℝ => g (x, a)) ⁻¹' G)) ≤ _
    rw [← hO, Set.preimage_iUnion]
    have hm' : Monotone (fun k => X ⁻¹' O k) := fun _ _ hij _ hw => hm hij hw
    rw [hm'.measure_iUnion]
    apply iSup_le
    intro k
    have hOk : IsOpen (O k) := isOpen_interior
    have hxk := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx hOk
    simp only [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply_of_aemeasurable hX hOk.measurableSet,
      Measure.map_apply_of_aemeasurable (hXn _) hOk.measurableSet] at hxk
    rw [le_liminf_iff] at hxk ⊢
    intro b hb
    obtain ⟨c, hbc, hc⟩ := exists_between hb
    have hct : c ≠ ⊤ := (hc.trans_le le_top).ne
    have hd := (hy (r k) (hr k)).eventually_lt_const (tsub_pos_of_lt hbc)
    filter_upwards [hxk c hc, hd] with n hn hdn
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable
      (hg.comp_aemeasurable ((hXn n).prodMk (hYn n))) hG.measurableSet]
    let A : Set (Ω n) := {ω | g (Xn n ω, Yn n ω) ∈ G}
    let B : Set (Ω n) := {ω | r k ≤ |Yn n ω - a|}
    have hs : Xn n ⁻¹' O k ⊆ A ∪ B := by
      intro ω hω
      by_cases hbad : ω ∈ B
      · exact Or.inr hbad
      · have hball : Yn n ω ∈ Metric.ball a (r k) := by
          change ¬ r k ≤ |Yn n ω - a| at hbad
          simpa [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge hbad
        exact Or.inl ((interior_subset hω) (Yn n ω) hball)
    have hle : (μ n : Measure (Ω n)) (Xn n ⁻¹' O k) ≤
        (μ n : Measure (Ω n)) A + (μ n : Measure (Ω n)) B :=
      (measure_mono hs).trans (measure_union_le A B)
    change b < (μ n : Measure (Ω n)) A
    by_contra! hnb
    have hbt : b ≠ ⊤ := (hbc.trans_le le_top).ne
    have hlt := (add_le_add_left hnb ((μ n : Measure (Ω n)) B)).trans_lt
      (ENNReal.add_lt_add_left hbt hdn)
    rw [add_comm b, tsub_add_cancel_of_le hbc.le] at hlt
    exact (not_lt_of_ge (hn.le.trans hle)) hlt
  refine ⟨?_, ?_⟩
  · let D : ProbabilityMeasure ℝ := ⟨Measure.dirac a, inferInstance⟩
    change _ ↔ Tendsto (fun n => (μ n).map (hYn n)) atTop (𝓝 D)
    constructor
    · intro hp
      apply tendsto_of_forall_isOpen_le_liminf_nat'
      intro G hG
      change Measure.dirac a G ≤ _
      rw [Measure.dirac_apply' _ hG.measurableSet]
      by_cases ha : a ∈ G
      · have h₁ : G.indicator (1 : ℝ → ENNReal) a = 1 := by simp [ha]
        rw [h₁, le_liminf_iff]
        intro b hb
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds ha)
        have ht := hp ε hε
        have he := ht.eventually_lt_const (tsub_pos_of_lt hb)
        filter_upwards [he] with n hn
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable (hYn n) hG.measurableSet]
        have hs : (Set.univ : Set (Ω n)) ⊆
            (Yn n ⁻¹' G) ∪ {ω | ε ≤ |Yn n ω - a|} := by
          intro ω _
          by_cases hω : ε ≤ |Yn n ω - a|
          · exact Or.inr hω
          · exact Or.inl (hball (by simpa [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge hω))
        have hle : 1 ≤ (μ n : Measure (Ω n)) (Yn n ⁻¹' G) +
            (μ n : Measure (Ω n)) {ω | ε ≤ |Yn n ω - a|} := by
          simpa using (measure_mono (μ := (μ n : Measure (Ω n))) hs).trans (measure_union_le _ _)
        by_contra! hnb
        have hbt : b ≠ ⊤ := (hb.trans_le le_top).ne
        have hlt := (add_le_add_left hnb _).trans_lt (ENNReal.add_lt_add_left hbt hn)
        rw [add_comm b, tsub_add_cancel_of_le hb.le] at hlt
        exact (not_lt_of_ge hle) hlt
      · simp [ha]
    · intro ht ε hε
      let F : Set ℝ := (Metric.ball a ε)ᶜ
      have hF : IsClosed F := Metric.isOpen_ball.isClosed_compl
      have ha : a ∉ F := by simp [F, hε]
      have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hF
      change _ ≤ Measure.dirac a F at hb
      rw [Measure.dirac_apply' _ hF.measurableSet] at hb
      simp only [Set.indicator_of_notMem ha] at hb
      have heq (n : ℕ) : ((μ n).map (hYn n) : Measure ℝ) F =
          (μ n : Measure (Ω n)) {ω | ε ≤ |Yn n ω - a|} := by
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable (hYn n) hF.measurableSet]
        simp [F, Metric.mem_ball, Real.dist_eq, not_lt, Set.preimage]
      simp only [heq] at hb
      apply tendsto_order.2
      refine ⟨fun b hb' => (not_lt_zero hb').elim, ?_⟩
      rw [limsup_le_iff] at hb
      exact hb
  · intro hx hy
    have ha : Continuous (fun p : ℝ × ℝ => p.1 + p.2) := continuous_fst.add continuous_snd
    have hm : Continuous (fun p : ℝ × ℝ => p.2 * p.1) := continuous_snd.mul continuous_fst
    refine ⟨sl _ ha.measurable (fun _ => ha.continuousAt) hx hy,
      sl _ hm.measurable (fun _ => hm.continuousAt) hx hy, ?_⟩
    intro hne _
    have hd : ∀ x : ℝ, ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (x, a) :=
      fun _ => continuous_fst.continuousAt.div continuous_snd.continuousAt hne
    exact sl _ (measurable_fst.div measurable_snd) hd hx hy
  /- @proof-region region.external.80f6052af5046776ce3249163da87122 end -/

end

end Statlib.Imported

