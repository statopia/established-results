import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base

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
theorem weakly_measurable_compact_correspondence_has_bff06a07 : ∀ {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (K : X → Set (ι → ℝ))
    (hK_nonempty_compact : ∀ x : X, (K x).Nonempty ∧ IsCompact (K x))
    (hK_weak : ∀ U : Set (ι → ℝ), IsOpen U →
      MeasurableSet {x : X | (K x ∩ U).Nonempty}),
    ∃ f : X → (ι → ℝ), Measurable f ∧ ∀ x : X, f x ∈ K x := by
  /- @proof-region region.target-node.session.95fb6c8049a0dcef begin -/
  intro X _ ι _ K hK_nonempty_compact hK_weak
  classical
  let minVal : (X → Set (ι → ℝ)) → ι → X → ℝ := fun Kcur j x =>
    if h : ∃ z ∈ Kcur x, ∀ y ∈ Kcur x, z j ≤ y j then (Classical.choose h) j else 0
  have h_closed_hit : ∀ (Kcur : X → Set (ι → ℝ)),
      (∀ x : X, (Kcur x).Nonempty) → (∀ x : X, IsCompact (Kcur x)) →
      (∀ U : Set (ι → ℝ), IsOpen U →
        MeasurableSet {x : X | (Kcur x ∩ U).Nonempty}) →
      ∀ D : Set (ι → ℝ), IsClosed D →
        MeasurableSet {x : X | (Kcur x ∩ D).Nonempty} := by
    intro Kcur hKcur_ne hKcur_compact hKcur_weak D hD
    let U : ℕ → Set (ι → ℝ) := fun n =>
      ⋃ z ∈ D, Metric.ball z (1 / ((n : ℝ) + 1))
    have hU_open : ∀ n, IsOpen (U n) := by
      intro n
      exact isOpen_biUnion (fun z _ => Metric.isOpen_ball)
    have hU_sub : ∀ n, U (n + 1) ⊆ U n := by
      intro n y hy
      simp only [U, Set.mem_iUnion, exists_prop, Nat.cast_add, Nat.cast_one] at hy ⊢
      rcases hy with ⟨z, hzD, hz⟩
      refine ⟨z, hzD, ?_⟩
      rw [Metric.mem_ball] at hz ⊢
      have hdenpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1) := by
        exact one_div_le_one_div_of_le hdenpos (by linarith)
      exact lt_of_lt_of_le hz hle
    have h_eq : {x : X | (Kcur x ∩ D).Nonempty} =
        ⋂ n, {x : X | (Kcur x ∩ U n).Nonempty} := by
      ext x
      constructor
      · rintro ⟨y, hyK, hyD⟩
        refine Set.mem_iInter.2 fun n => ?_
        refine ⟨y, hyK, ?_⟩
        refine Set.mem_iUnion₂.2 ⟨y, hyD, ?_⟩
        rw [Metric.mem_ball, dist_self]
        positivity
      · intro hx
        have hhit : ∀ n, (Kcur x ∩ U n).Nonempty := fun n => Set.mem_iInter.1 hx n
        let t : ℕ → Set (ι → ℝ) := fun n => Kcur x ∩ closure (U n)
        have ht_sub : ∀ n, t (n + 1) ⊆ t n := by
          intro n y hy
          exact ⟨hy.1, closure_mono (hU_sub n) hy.2⟩
        have ht_ne : ∀ n, (t n).Nonempty := by
          intro n
          rcases hhit n with ⟨y, hyK, hyU⟩
          exact ⟨y, hyK, subset_closure hyU⟩
        have ht_comp : IsCompact (t 0) :=
          (hKcur_compact x).inter_right isClosed_closure
        have ht_closed : ∀ n, IsClosed (t n) := by
          intro n
          exact (hKcur_compact x).isClosed.inter isClosed_closure
        have hti : (⋂ n, t n).Nonempty :=
          IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
            t ht_sub ht_ne ht_comp ht_closed
        rcases hti with ⟨y, hy⟩
        refine ⟨y, (Set.mem_iInter.1 hy 0).1, ?_⟩
        rw [← hD.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by positivity)
        have hy_cl : y ∈ closure (U n) := (Set.mem_iInter.1 hy n).2
        obtain ⟨w, hwU, hyw⟩ :=
          (Metric.mem_closure_iff.1 hy_cl) (ε / 2) (by positivity)
        simp only [U, Set.mem_iUnion, exists_prop] at hwU
        rcases hwU with ⟨z, hzD, hwz⟩
        rw [Metric.mem_ball] at hwz
        refine ⟨z, hzD, ?_⟩
        calc
          dist y z ≤ dist y w + dist w z := dist_triangle y w z
          _ < ε / 2 + 1 / ((n : ℝ) + 1) := add_lt_add hyw hwz
          _ < ε / 2 + ε / 2 := add_lt_add_right hn (ε / 2)
          _ = ε := add_halves ε
    rw [h_eq]
    exact MeasurableSet.iInter fun n => hKcur_weak (U n) (hU_open n)
  have minVal_spec : ∀ (Kcur : X → Set (ι → ℝ)) (j : ι) (x : X),
      (Kcur x).Nonempty → IsCompact (Kcur x) →
      ((∀ y ∈ Kcur x, minVal Kcur j x ≤ y j) ∧
        ∃ y ∈ Kcur x, y j = minVal Kcur j x) := by
    intro Kcur j x hne hcomp
    have hex : ∃ z ∈ Kcur x, ∀ y ∈ Kcur x, z j ≤ y j := by
      obtain ⟨z, hz, hzmin⟩ :=
        hcomp.exists_isMinOn hne (continuous_apply j).continuousOn
      exact ⟨z, hz, fun y hy => hzmin hy⟩
    have hval : minVal Kcur j x = (Classical.choose hex) j := by
      simp [minVal, dif_pos hex]
    have hspec := Classical.choose_spec hex
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [hval]
      exact hspec.2 y hy
    · refine ⟨Classical.choose hex, hspec.1, ?_⟩
      exact hval.symm
  have hmin_meas : ∀ (Kcur : X → Set (ι → ℝ)) (j : ι),
      (∀ x : X, (Kcur x).Nonempty) → (∀ x : X, IsCompact (Kcur x)) →
      (∀ U : Set (ι → ℝ), IsOpen U →
        MeasurableSet {x : X | (Kcur x ∩ U).Nonempty}) →
      Measurable (fun x : X => minVal Kcur j x) := by
    intro Kcur j hne hcomp hweak
    apply measurable_of_Iio
    intro a
    change MeasurableSet {x : X | minVal Kcur j x < a}
    have hset : {x : X | minVal Kcur j x < a} =
        {x : X | (Kcur x ∩ {y : ι → ℝ | y j < a}).Nonempty} := by
      ext x
      constructor
      · intro hx
        rcases (minVal_spec Kcur j x (hne x) (hcomp x)).2 with ⟨y, hyK, hyj⟩
        exact ⟨y, hyK, by simpa [hyj] using hx⟩
      · rintro ⟨y, hyK, hyjlt⟩
        exact lt_of_le_of_lt ((minVal_spec Kcur j x (hne x) (hcomp x)).1 y hyK) hyjlt
    rw [hset]
    exact hweak _ (isOpen_lt (continuous_apply j) continuous_const)
  have hKnext_weak : ∀ (Kcur : X → Set (ι → ℝ)) (j : ι),
      (∀ x : X, (Kcur x).Nonempty) → (∀ x : X, IsCompact (Kcur x)) →
      (∀ U : Set (ι → ℝ), IsOpen U →
        MeasurableSet {x : X | (Kcur x ∩ U).Nonempty}) →
      ∀ U : Set (ι → ℝ), IsOpen U →
        MeasurableSet {x : X |
          ({y : ι → ℝ | y ∈ Kcur x ∧ y j = minVal Kcur j x} ∩ U).Nonempty} := by
    intro Kcur j hne hcomp hweak
    have hm_meas : Measurable (fun x : X => minVal Kcur j x) :=
      hmin_meas Kcur j hne hcomp hweak
    have hclosed := h_closed_hit Kcur hne hcomp hweak
    have hstrict : ∀ (C : Set (ι → ℝ)), IsClosed C → ∀ c : ℝ,
        MeasurableSet {x : X | ∃ y : ι → ℝ,
          y ∈ Kcur x ∧ y ∈ C ∧ y j < minVal Kcur j x + c} := by
      intro C hC c
      have heq : {x : X | ∃ y : ι → ℝ,
            y ∈ Kcur x ∧ y ∈ C ∧ y j < minVal Kcur j x + c} =
          ⋃ q : ℚ, ({x : X | (q : ℝ) < minVal Kcur j x + c} ∩
            {x : X | (Kcur x ∩
              (C ∩ {y : ι → ℝ | y j ≤ (q : ℝ)})).Nonempty}) := by
        ext x
        constructor
        · rintro ⟨y, hyK, hyC, hylt⟩
          obtain ⟨q, hyq, hq⟩ := exists_rat_btwn hylt
          refine Set.mem_iUnion.2 ⟨q, ?_⟩
          refine ⟨hq, ?_⟩
          refine ⟨y, ?_⟩
          exact ⟨hyK, ⟨hyC, le_of_lt hyq⟩⟩
        · intro hx
          rw [Set.mem_iUnion] at hx
          rcases hx with ⟨q, hqlt, hb⟩
          rcases hb with ⟨y, hyK, hy⟩
          rcases hy with ⟨hyC, hyq⟩
          exact ⟨y, hyK, hyC, lt_of_le_of_lt hyq hqlt⟩
      rw [heq]
      exact MeasurableSet.iUnion fun q => by
        refine MeasurableSet.inter ?_ ?_
        · exact measurableSet_lt (measurable_const : Measurable fun _ : X => (q : ℝ))
            (hm_meas.add measurable_const)
        · exact hclosed (C ∩ {y : ι → ℝ | y j ≤ (q : ℝ)})
            (hC.inter (isClosed_le (continuous_apply j) continuous_const))
    have hnonstrict : ∀ (C : Set (ι → ℝ)), IsCompact C → ∀ c : ℝ,
        MeasurableSet {x : X | ∃ y : ι → ℝ,
          y ∈ Kcur x ∧ y ∈ C ∧ y j ≤ minVal Kcur j x + c} := by
      intro C hC c
      have heq : {x : X | ∃ y : ι → ℝ,
            y ∈ Kcur x ∧ y ∈ C ∧ y j ≤ minVal Kcur j x + c} =
          ⋂ k : ℕ, {x : X | ∃ y : ι → ℝ,
            y ∈ Kcur x ∧ y ∈ C ∧
              y j < minVal Kcur j x + (c + 1 / ((k : ℝ) + 1))} := by
        ext x
        constructor
        · rintro ⟨y, hyK, hyC, hyle⟩
          refine Set.mem_iInter.2 fun k => ?_
          refine ⟨y, hyK, hyC, ?_⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        · intro hx
          have hhit : ∀ k : ℕ, ∃ y ∈ Kcur x ∩ C,
              y j < minVal Kcur j x + (c + 1 / ((k : ℝ) + 1)) := by
            intro k
            rcases Set.mem_iInter.1 hx k with ⟨y, hyK, hyC, hylt⟩
            exact ⟨y, ⟨hyK, hyC⟩, hylt⟩
          let S : Set (ι → ℝ) := Kcur x ∩ C
          let t : ℕ → Set (ι → ℝ) := fun k =>
            S ∩ {y : ι → ℝ |
              y j ≤ minVal Kcur j x + (c + 1 / ((k : ℝ) + 1))}
          have ht_sub : ∀ k : ℕ, t (k + 1) ⊆ t k := by
            intro k y hy
            refine ⟨hy.1, ?_⟩
            have hinv : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity)
              push_cast
              linarith
            calc
              y j ≤ minVal Kcur j x +
                  (c + 1 / (((k + 1 : ℕ) : ℝ) + 1)) := hy.2
              _ ≤ minVal Kcur j x + (c + 1 / ((k : ℝ) + 1)) := by
                gcongr
          have ht_ne : ∀ k : ℕ, (t k).Nonempty := by
            intro k
            rcases hhit k with ⟨y, hyS, hylt⟩
            exact ⟨y, hyS, le_of_lt hylt⟩
          have hS_comp : IsCompact S :=
            (hcomp x).inter_right hC.isClosed
          have ht_comp : IsCompact (t 0) :=
            hS_comp.inter_right (isClosed_le (continuous_apply j) continuous_const)
          have ht_closed : ∀ k : ℕ, IsClosed (t k) := by
            intro k
            exact hS_comp.isClosed.inter
              (isClosed_le (continuous_apply j) continuous_const)
          have hti : (⋂ k, t k).Nonempty :=
            IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
              t ht_sub ht_ne ht_comp ht_closed
          rcases hti with ⟨y, hy⟩
          have hyS : y ∈ S := (Set.mem_iInter.1 hy 0).1
          have hy_le : y j ≤ minVal Kcur j x + c := by
            by_contra hnot
            have hgt : minVal Kcur j x + c < y j := lt_of_not_ge hnot
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
            have hk_le : y j ≤
                minVal Kcur j x + (c + 1 / ((k : ℝ) + 1)) :=
              (Set.mem_iInter.1 hy k).2
            have : y j < y j := by
              calc
                y j ≤ minVal Kcur j x + (c + 1 / ((k : ℝ) + 1)) := hk_le
                _ = (minVal Kcur j x + c) + 1 / ((k : ℝ) + 1) := by ring
                _ < (minVal Kcur j x + c) + (y j - (minVal Kcur j x + c)) :=
                  add_lt_add_right hk (minVal Kcur j x + c)
                _ = y j := by ring
            exact lt_irrefl (y j) this
          exact ⟨y, hyS.1, hyS.2, hy_le⟩
      rw [heq]
      exact MeasurableSet.iInter fun k =>
        hstrict C hC.isClosed (c + 1 / ((k : ℝ) + 1))
    have hcompact_hit : ∀ (C : Set (ι → ℝ)), IsCompact C →
        MeasurableSet {x : X | ∃ y : ι → ℝ,
          y ∈ Kcur x ∧ y ∈ C ∧ y j = minVal Kcur j x} := by
      intro C hC
      have heq : {x : X | ∃ y : ι → ℝ,
            y ∈ Kcur x ∧ y ∈ C ∧ y j = minVal Kcur j x} =
          ⋂ n : ℕ, {x : X | ∃ y : ι → ℝ,
            y ∈ Kcur x ∧ y ∈ C ∧
              y j ≤ minVal Kcur j x + 1 / ((n : ℝ) + 1)} := by
        ext x
        constructor
        · rintro ⟨y, hyK, hyC, hyEq⟩
          refine Set.mem_iInter.2 fun n => ?_
          refine ⟨y, hyK, hyC, ?_⟩
          rw [hyEq]
          exact le_add_of_nonneg_right
            (le_of_lt (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
        · intro hx
          have hhit : ∀ n : ℕ, ∃ y ∈ Kcur x ∩ C,
              y j ≤ minVal Kcur j x + 1 / ((n : ℝ) + 1) := by
            intro n
            rcases Set.mem_iInter.1 hx n with ⟨y, hyK, hyC, hyle⟩
            exact ⟨y, ⟨hyK, hyC⟩, hyle⟩
          let S : Set (ι → ℝ) := Kcur x ∩ C
          let t : ℕ → Set (ι → ℝ) := fun n =>
            S ∩ {y : ι → ℝ |
              y j ≤ minVal Kcur j x + 1 / ((n : ℝ) + 1)}
          have ht_sub : ∀ n : ℕ, t (n + 1) ⊆ t n := by
            intro n y hy
            refine ⟨hy.1, ?_⟩
            have hinv : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity)
              push_cast
              linarith
            calc
              y j ≤ minVal Kcur j x +
                  1 / (((n + 1 : ℕ) : ℝ) + 1) := hy.2
              _ ≤ minVal Kcur j x + 1 / ((n : ℝ) + 1) := by
                gcongr
          have ht_ne : ∀ n : ℕ, (t n).Nonempty := by
            intro n
            rcases hhit n with ⟨y, hyS, hyle⟩
            exact ⟨y, hyS, hyle⟩
          have hS_comp : IsCompact S :=
            (hcomp x).inter_right hC.isClosed
          have ht_comp : IsCompact (t 0) :=
            hS_comp.inter_right (isClosed_le (continuous_apply j) continuous_const)
          have ht_closed : ∀ n : ℕ, IsClosed (t n) := by
            intro n
            exact hS_comp.isClosed.inter
              (isClosed_le (continuous_apply j) continuous_const)
          have hti : (⋂ n, t n).Nonempty :=
            IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
              t ht_sub ht_ne ht_comp ht_closed
          rcases hti with ⟨y, hy⟩
          have hyS : y ∈ S := (Set.mem_iInter.1 hy 0).1
          have hy_le : y j ≤ minVal Kcur j x := by
            by_contra hnot
            have hgt : minVal Kcur j x < y j := lt_of_not_ge hnot
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
            have hn_le : y j ≤
                minVal Kcur j x + 1 / ((n : ℝ) + 1) :=
              (Set.mem_iInter.1 hy n).2
            have : y j < y j := by
              calc
                y j ≤ minVal Kcur j x + 1 / ((n : ℝ) + 1) := hn_le
                _ < minVal Kcur j x + (y j - minVal Kcur j x) :=
                  add_lt_add_right hn (minVal Kcur j x)
                _ = y j := by ring
            exact lt_irrefl (y j) this
          have hmin_le : minVal Kcur j x ≤ y j :=
            (minVal_spec Kcur j x (hne x) (hcomp x)).1 y hyS.1
          exact ⟨y, hyS.1, hyS.2, le_antisymm hy_le hmin_le⟩
      rw [heq]
      exact MeasurableSet.iInter fun n =>
        hnonstrict C hC (1 / ((n : ℝ) + 1))
    intro U hU
    let Idx := {p : (ι → ℝ) × ℝ // 0 < p.2 ∧
      Metric.closedBall p.1 p.2 ⊆ U}
    let V : Idx → Set (ι → ℝ) := fun p => Metric.ball p.1.1 p.1.2
    have hV_open : ∀ p : Idx, IsOpen (V p) := by
      intro p
      exact Metric.isOpen_ball
    have hV_union : ⋃ p : Idx, V p = U := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_iUnion] at hy
        rcases hy with ⟨p, hyp⟩
        exact p.2.2 (Metric.ball_subset_closedBall hyp)
      · intro hyU
        obtain ⟨ε, hεpos, hεsub⟩ := (Metric.isOpen_iff.1 hU) y hyU
        have hεhalf : (0 : ℝ) < ε / 2 := by positivity
        have hclosedsub : Metric.closedBall y (ε / 2) ⊆ U := by
          intro z hz
          exact hεsub (Metric.closedBall_subset_ball (by linarith) hz)
        refine Set.mem_iUnion.2 ⟨⟨(y, ε / 2), hεhalf, hclosedsub⟩, ?_⟩
        change y ∈ Metric.ball y (ε / 2)
        rw [Metric.mem_ball, dist_self]
        positivity
    obtain ⟨T, hTcount, hTunion⟩ :=
      TopologicalSpace.isOpen_iUnion_countable V hV_open
    have hEq : {x : X |
          ({y : ι → ℝ | y ∈ Kcur x ∧ y j = minVal Kcur j x} ∩ U).Nonempty} =
        ⋃ p ∈ T, {x : X | ∃ y : ι → ℝ,
          y ∈ Kcur x ∧ y ∈ Metric.closedBall p.1.1 p.1.2 ∧
            y j = minVal Kcur j x} := by
      ext x
      constructor
      · rintro ⟨y, hy⟩
        have hyK : y ∈ Kcur x := hy.1.1
        have hyj : y j = minVal Kcur j x := hy.1.2
        have hyU : y ∈ U := hy.2
        have hyAll : y ∈ ⋃ p : Idx, V p := by
          rw [hV_union]
          exact hyU
        have hySub : y ∈ ⋃ p ∈ T, V p := by
          rw [hTunion]
          exact hyAll
        simp only [Set.mem_iUnion, exists_prop] at hySub
        rcases hySub with ⟨p, hpT, hypV⟩
        refine Set.mem_iUnion₂.2 ⟨p, hpT, ?_⟩
        exact ⟨y, hyK, Metric.ball_subset_closedBall hypV, hyj⟩
      · intro hx
        simp only [Set.mem_iUnion, exists_prop] at hx
        rcases hx with ⟨p, hpT, y, hyK, hyClosed, hyj⟩
        have hyU : y ∈ U := p.2.2 hyClosed
        exact ⟨y, ⟨⟨hyK, hyj⟩, hyU⟩⟩
    rw [hEq]
    exact MeasurableSet.biUnion hTcount fun p _ =>
      hcompact_hit (Metric.closedBall p.1.1 p.1.2)
        (ProperSpace.isCompact_closedBall p.1.1 p.1.2)
  let d : ℕ := Fintype.card ι
  let e : ι ≃ Fin d := Fintype.equivFin ι
  let step : ℕ → (X → Set (ι → ℝ)) → (X → Set (ι → ℝ)) := fun n prev =>
    if h : n < d then
      let j : ι := e.symm ⟨n, h⟩
      fun x => {y : ι → ℝ | y ∈ prev x ∧ y j = minVal prev j x}
    else prev
  let Kseq : ℕ → X → Set (ι → ℝ) := fun n =>
    Nat.rec K (fun n prev => step n prev) n
  let Good : ℕ → Prop := fun n =>
    (∀ x : X, (Kseq n x).Nonempty) ∧
    (∀ x : X, IsCompact (Kseq n x)) ∧
    (∀ U : Set (ι → ℝ), IsOpen U →
      MeasurableSet {x : X | (Kseq n x ∩ U).Nonempty})
  have hgood : ∀ n : ℕ, n ≤ d → Good n := by
    intro n
    induction n with
    | zero =>
        intro _
        dsimp [Good, Kseq]
        exact ⟨fun x => (hK_nonempty_compact x).1,
          fun x => (hK_nonempty_compact x).2, hK_weak⟩
    | succ n ih =>
        intro hn
        have hnle : n ≤ d := Nat.le_of_succ_le hn
        have hprev := ih hnle
        rcases hprev with ⟨hnePrev, hcompPrev, hweakPrev⟩
        have hlt : n < d := Nat.lt_of_succ_le hn
        let j : ι := e.symm ⟨n, hlt⟩
        have hstep : Kseq (n + 1) =
            fun x => {y : ι → ℝ | y ∈ Kseq n x ∧
              y j = minVal (Kseq n) j x} := by
          funext x
          dsimp [Kseq, step, j]
          simp [dif_pos hlt]
        dsimp [Good]
        rw [hstep]
        refine ⟨?_, ?_, ?_⟩
        · intro x
          rcases (minVal_spec (Kseq n) j x
              (hnePrev x) (hcompPrev x)).2 with ⟨y, hyK, hyj⟩
          exact ⟨y, hyK, hyj⟩
        · intro x
          exact (hcompPrev x).inter_right
            (isClosed_eq (continuous_apply j) continuous_const)
        · intro U hU
          exact hKnext_weak (Kseq n) j hnePrev hcompPrev hweakPrev U hU
  have hstep_subset : ∀ (n : ℕ) (x : X), Kseq (n + 1) x ⊆ Kseq n x := by
    intro n x y hy
    dsimp [Kseq, step] at hy
    split_ifs at hy with hlt
    · exact hy.1
    · exact hy
  have hKseq_subset : ∀ (n : ℕ) (x : X), Kseq n x ⊆ K x := by
    intro n x y hy
    induction n with
    | zero => exact hy
    | succ n ih => exact ih (hstep_subset n x hy)
  let f : X → (ι → ℝ) := fun x i =>
    minVal (Kseq (e i).val) i x
  have hf_meas : Measurable f := by
    apply measurable_pi_lambda
    intro i
    have hnle : (e i).val ≤ d := Nat.le_of_lt (e i).isLt
    rcases hgood (e i).val hnle with ⟨hneN, hcompN, hweakN⟩
    have hcoordmeas : Measurable fun x : X =>
        minVal (Kseq (e i).val) i x :=
      hmin_meas (Kseq (e i).val) i hneN hcompN hweakN
    simpa [f] using hcoordmeas
  have hcoords : ∀ (n : ℕ), n ≤ d → ∀ (x : X) (y : ι → ℝ),
      y ∈ Kseq n x → ∀ i : ι, (e i).val < n →
        y i = minVal (Kseq (e i).val) i x := by
    intro n
    induction n with
    | zero =>
        intro _ x y _ i hi
        exact False.elim (Nat.not_lt_zero _ hi)
    | succ n ih =>
        intro hn x y hy i hi
        have hnle : n ≤ d := Nat.le_of_succ_le hn
        have hnlt : n < d := Nat.lt_of_succ_le hn
        let j : ι := e.symm ⟨n, hnlt⟩
        have hstep : Kseq (n + 1) =
            fun x => {z : ι → ℝ | z ∈ Kseq n x ∧
              z j = minVal (Kseq n) j x} := by
          funext x'
          dsimp [Kseq, step, j]
          simp [dif_pos hnlt]
        rw [hstep] at hy
        have hyPrev : y ∈ Kseq n x := hy.1
        have hyj : y j = minVal (Kseq n) j x := hy.2
        by_cases hlt : (e i).val < n
        · exact ih hnle x y hyPrev i hlt
        · have hval : (e i).val = n := by omega
          have hei : e i = ⟨n, hnlt⟩ := by
            apply Fin.ext
            exact hval
          have hij : i = j := by
            dsimp [j]
            rw [← hei]
            exact (e.symm_apply_apply i).symm
          calc
            y i = y j := by rw [hij]
            _ = minVal (Kseq n) j x := hyj
            _ = minVal (Kseq (e i).val) i x := by
              rw [hval, hij]
  have hf_mem : ∀ x : X, f x ∈ K x := by
    intro x
    rcases (hgood d le_rfl).1 x with ⟨y, hy⟩
    have hcoll : y = f x := by
      funext i
      have hi : (e i).val < d := (e i).isLt
      have hcoord := hcoords d le_rfl x y hy i hi
      simpa [f] using hcoord
    have hfxseq : f x ∈ Kseq d x := by
      simpa [hcoll] using hy
    exact hKseq_subset d x hfxseq
  exact ⟨f, hf_meas, hf_mem⟩
  /- @proof-region region.target-node.session.95fb6c8049a0dcef end -/

end Statlib.Imported

