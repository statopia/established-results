import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem probability_uniform_event_complete_aefc2db0 : ∀ {Z : Type*} [MeasurableSpace Z] (p : ℕ → ProbabilityMeasure Z)
    (hCauchy : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        ∀ A : Set Z, MeasurableSet A →
          |(p m : Measure Z).real A - (p n : Measure Z).real A| ≤ epsilon),
    ∃ q : ProbabilityMeasure Z,
      (∀ A : Set Z, MeasurableSet A →
        Tendsto (fun n : ℕ => (p n : Measure Z).real A) atTop
          (𝓝 ((q : Measure Z).real A))) ∧
      (∀ epsilon : ℝ, 0 < epsilon →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ A : Set Z, MeasurableSet A →
            |(p n : Measure Z).real A - (q : Measure Z).real A| ≤ epsilon) := by
  /- @proof-region region.target-node.session.d1434c5039289d99 begin -/
  classical
  intro Z _ p hCauchy
  have hpoint : ∀ A : Set Z, MeasurableSet A →
      ∃ x : ℝ, Tendsto (fun n : ℕ => (p n : Measure Z).real A) atTop (𝓝 x) := by
    intro A hA
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy (ε / 2) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hN m n hm hn A hA).trans_lt (by linarith)
  choose r hr using hpoint
  have hnonneg (A : Set Z) (hA : MeasurableSet A) : 0 ≤ r A hA :=
    tendsto_le_of_eventuallyLE tendsto_const_nhds (hr A hA)
      (Eventually.of_forall fun _ => measureReal_nonneg)
  have hunif (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Set Z, ∀ hA : MeasurableSet A,
        |(p n : Measure Z).real A - r A hA| ≤ ε := by
    obtain ⟨N, hN⟩ := hCauchy ε hε
    refine ⟨N, fun n hn A hA => ?_⟩
    have ht : Tendsto (fun m : ℕ => |(p n : Measure Z).real A - (p m : Measure Z).real A|)
        atTop (𝓝 |(p n : Measure Z).real A - r A hA|) :=
      (tendsto_const_nhds.sub (hr A hA)).abs
    apply tendsto_le_of_eventuallyLE ht tendsto_const_nhds
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hN n m hn hm A hA
  have hempty : r ∅ MeasurableSet.empty = 0 :=
    tendsto_nhds_unique (hr ∅ MeasurableSet.empty) (by simpa only [measureReal_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have huniv : r Set.univ MeasurableSet.univ = 1 :=
    tendsto_nhds_unique (hr Set.univ MeasurableSet.univ) (by simpa only [probReal_univ] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hcount : ∀ ⦃f : ℕ → Set Z⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) →
        ENNReal.ofReal (r (⋃ i, f i) (MeasurableSet.iUnion hf)) =
          ∑' i, ENNReal.ofReal (r (f i) (hf i)) := by
    intro f hf hd
    let U : ℕ → Set Z := fun k => ⋃ i ∈ (↑(Finset.range k) : Set ℕ), f i
    have hU (k : ℕ) : MeasurableSet (U k) :=
      MeasurableSet.biUnion (Finset.range k).finite_toSet.countable (fun i _ => hf i)
    have hmono : Monotone U := by
      intro j k hjk x hx
      simp only [U, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range] at hx ⊢
      obtain ⟨i, hi, hxi⟩ := hx
      exact ⟨i, hi.trans_le hjk, hxi⟩
    have hUnion : (⋃ k, U k) = ⋃ i, f i := by
      ext x
      simp only [U, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range]
      constructor
      · rintro ⟨k, i, hi, hxi⟩
        exact ⟨i, hxi⟩
      · rintro ⟨i, hxi⟩
        exact ⟨i + 1, i, Nat.lt_succ_self i, hxi⟩
    have hp (n : ℕ) : Tendsto (fun k => (p n : Measure Z).real (U k)) atTop
        (𝓝 ((p n : Measure Z).real (⋃ i, f i))) := by
      have ht : Tendsto (fun k => (p n : Measure Z) (U k)) atTop
          (𝓝 ((p n : Measure Z) (⋃ i, f i))) := by
        rw [← hUnion]
        exact tendsto_measure_iUnion_atTop hmono
      exact (ENNReal.tendsto_toReal (measure_ne_top (p n : Measure Z) _)).comp ht
    have hlim : Tendsto (fun k => r (U k) (hU k)) atTop
        (𝓝 (r (⋃ i, f i) (MeasurableSet.iUnion hf))) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨n, hn⟩ := hunif (ε / 3) (by linarith)
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hp n) (ε / 3) (by linarith)
      refine ⟨k, fun j hj => ?_⟩
      have h₁ := hn n le_rfl (U j) (hU j)
      have h₂ := hk j hj
      have h₃ := hn n le_rfl (⋃ i, f i) (MeasurableSet.iUnion hf)
      rw [Real.dist_eq] at h₂ ⊢
      rw [abs_le] at h₁ h₃
      rw [abs_lt] at h₂ ⊢
      constructor <;> linarith
    have hfin (n k : ℕ) : (p n : Measure Z).real (U k) =
        ∑ i ∈ Finset.range k, (p n : Measure Z).real (f i) := by
      exact measureReal_biUnion_finset (s := Finset.range k) (fun i _ j _ hij => hd hij)
        (fun i _ => hf i) (fun i _ => measure_ne_top (p n : Measure Z) (f i))
    have hsum (s : Finset ℕ) : Tendsto
        (fun n : ℕ => ∑ i ∈ s, (p n : Measure Z).real (f i)) atTop
        (𝓝 (∑ i ∈ s, r (f i) (hf i))) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      | insert i s hi ih =>
          simpa only [Finset.sum_insert hi] using (hr (f i) (hf i)).add ih
    have hprefix (k : ℕ) : r (U k) (hU k) = ∑ i ∈ Finset.range k, r (f i) (hf i) := by
      apply tendsto_nhds_unique (hr (U k) (hU k))
      exact (hsum (Finset.range k)).congr' (Eventually.of_forall fun n => (hfin n k).symm)
    have hprefix' (k : ℕ) : ENNReal.ofReal (r (U k) (hU k)) =
        ∑ i ∈ Finset.range k, ENNReal.ofReal (r (f i) (hf i)) := by
      rw [hprefix k, ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg (f i) (hf i))]
    have ht : Tendsto (fun k => ENNReal.ofReal (r (U k) (hU k))) atTop
        (𝓝 (ENNReal.ofReal (r (⋃ i, f i) (MeasurableSet.iUnion hf)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim
    apply tendsto_nhds_unique ht
    simpa only [hprefix'] using ENNReal.tendsto_nat_tsum (fun i => ENNReal.ofReal (r (f i) (hf i)))
  let μ : Measure Z := Measure.ofMeasurable (fun A hA => ENNReal.ofReal (r A hA))
    (by change ENNReal.ofReal (r ∅ MeasurableSet.empty) = 0; rw [hempty]; simp) hcount
  have hμ (A : Set Z) (hA : MeasurableSet A) : μ A = ENNReal.ofReal (r A hA) :=
    Measure.ofMeasurable_apply A hA
  let q : ProbabilityMeasure Z := ⟨μ, ⟨by rw [hμ _ MeasurableSet.univ, huniv]; simp⟩⟩
  have hq (A : Set Z) (hA : MeasurableSet A) : (q : Measure Z).real A = r A hA := by
    change (μ A).toReal = r A hA
    rw [hμ A hA, ENNReal.toReal_ofReal (hnonneg A hA)]
  refine ⟨q, fun A hA => ?_, fun ε hε => ?_⟩
  · rw [hq A hA]
    exact hr A hA
  · obtain ⟨N, hN⟩ := hunif ε hε
    exact ⟨N, fun n hn A hA => by simpa only [hq A hA] using hN n hn A hA⟩
  /- @proof-region region.target-node.session.d1434c5039289d99 end -/

end Statlib.Imported

