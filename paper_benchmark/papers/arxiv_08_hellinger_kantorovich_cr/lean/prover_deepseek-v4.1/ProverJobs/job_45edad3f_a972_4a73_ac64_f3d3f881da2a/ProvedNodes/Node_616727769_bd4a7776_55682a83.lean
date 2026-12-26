import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem finite_disjoint_covering_of_ae_zero_derivative_bd4a7776 : ∀ (h : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hzero : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      DifferentiableAt ℝ h x ∧ deriv h x = 0)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ),
    ∃ (n : ℕ) (l r : Fin n → ℝ),
      (∀ i : Fin n, a ≤ l i ∧ l i ≤ r i ∧ r i ≤ b) ∧
      (∀ i j : Fin n, i ≠ j →
        Disjoint (Set.Icc (l i) (r i)) (Set.Icc (l j) (r j))) ∧
      (volume (Set.Icc a b \ (⋃ i : Fin n, Set.Icc (l i) (r i)))
        < ENNReal.ofReal δ) ∧
      (∑ i : Fin n, |h (r i) - h (l i)| ≤ ε * (b - a)) := by
  /- @proof-region region.target-node.session.683fc9adae964b3b begin -/
  classical
  intro h a b hab hzero ε δ hε hδ
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let s : Set ℝ := {x | x ∈ Set.Ioo a b ∧ DifferentiableAt ℝ h x ∧ deriv h x = 0}
  let f : ℝ → Set ℝ := fun x =>
    {r : ℝ | 0 < r ∧ r ≤ x - a ∧ r ≤ b - x ∧
      |h (x + r) - h (x - r)| ≤ ε * (2 * r)}
  have hf : ∀ x ∈ s, ∀ d > 0, (f x ∩ Set.Ioo 0 d).Nonempty := by
    intro x hx d hd
    rcases hx with ⟨hxab, hxdiff, hxder⟩
    have hxleft : 0 < x - a := sub_pos.mpr hxab.1
    have hxright : 0 < b - x := sub_pos.mpr hxab.2
    have hderiv : HasDerivAt h 0 x := by
      have h1 := hxdiff.hasDerivAt
      rwa [hxder] at h1
    have hio := hasDerivAt_iff_isLittleO.mp hderiv
    have hev : ∀ᶠ y in nhds x, |h y - h x| ≤ ε * |y - x| := by
      filter_upwards [hio.bound hε] with y hy
      simpa using hy
    rcases Metric.eventually_nhds_iff.mp hev with ⟨η, hηpos, hηbound⟩
    set M : ℝ := min d (min η (min (x - a) (b - x))) with hM
    have hMpos : 0 < M := lt_min hd (lt_min hηpos (lt_min hxleft hxright))
    set r : ℝ := M / 2 with hr
    have hrpos : 0 < r := by rw [hr]; positivity
    have hrM : r < M := by rw [hr]; linarith
    have hr_d : r < d := lt_of_lt_of_le hrM (min_le_left _ _)
    have hr_eta : r < η := lt_of_lt_of_le hrM (min_le_right _ _ |>.trans (min_le_left _ _))
    have hr_left : r ≤ x - a :=
      le_of_lt (lt_of_lt_of_le hrM ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hr_right : r ≤ b - x :=
      le_of_lt (lt_of_lt_of_le hrM ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hdist1 : dist (x + r) x < η := by
      rw [Real.dist_eq]
      have : x + r - x = r := by ring
      rw [this, abs_of_pos hrpos]
      exact hr_eta
    have hdist2 : dist (x - r) x < η := by
      rw [Real.dist_eq]
      have : x - r - x = -r := by ring
      rw [this, abs_neg, abs_of_pos hrpos]
      exact hr_eta
    have hb1 := hηbound (y := x + r) hdist1
    have hb2 := hηbound (y := x - r) hdist2
    have hb1' : |h (x + r) - h x| ≤ ε * r := by
      simpa [abs_of_pos hrpos] using hb1
    have hb2' : |h (x - r) - h x| ≤ ε * r := by
      simpa [abs_of_pos hrpos] using hb2
    have hest : |h (x + r) - h (x - r)| ≤ ε * (2 * r) := by
      calc
        |h (x + r) - h (x - r)|
            = |(h (x + r) - h x) - (h (x - r) - h x)| := by ring_nf
        _ ≤ |h (x + r) - h x| + |h (x - r) - h x| := abs_sub _ _
        _ ≤ ε * r + ε * r := add_le_add hb1' hb2'
        _ = ε * (2 * r) := by ring
    refine ⟨r, ?_, ?_⟩
    · exact ⟨hrpos, hr_left, hr_right, hest⟩
    · exact ⟨hrpos, hr_d⟩
  haveI : IsFiniteMeasure μ := by
    constructor
    rw [show μ Set.univ = volume (Set.Icc a b) by simp [μ]]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨t, htc, hts, htf, htcover, htpw⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae_of_finiteMeasure_aux μ f s hf
  have hμ_notP : μ {x : ℝ | ¬ (DifferentiableAt ℝ h x ∧ deriv h x = 0)} = 0 := by
    simpa [μ] using (MeasureTheory.ae_iff.mp hzero)
  have hsingleton : ∀ x : ℝ, μ {x} = 0 := by
    intro x
    change volume.restrict (Set.Icc a b) {x} = 0
    rw [MeasureTheory.Measure.restrict_apply (MeasurableSet.singleton x)]
    exact MeasureTheory.measure_mono_null Set.inter_subset_left (by simp)
  have hend : μ (Set.Icc a b \ Set.Ioo a b) = 0 := by
    have hsub : Set.Icc a b \ Set.Ioo a b ⊆ ({a, b} : Set ℝ) := by
      intro x hx
      rw [Set.mem_diff, Set.mem_Icc, Set.mem_Ioo] at hx
      have hxab : a ≤ x ∧ x ≤ b := hx.1
      have hxnot : ¬ (a < x ∧ x < b) := hx.2
      by_cases hxa : x = a
      · simp [hxa]
      · have hax : a < x := lt_of_le_of_ne hxab.1 (Ne.symm hxa)
        by_cases hxb : x = b
        · simp [hxb]
        · have hxb' : x < b := lt_of_le_of_ne hxab.2 hxb
          exact False.elim (hxnot ⟨hax, hxb'⟩)
    have hpair : μ ({a, b} : Set ℝ) = 0 := by
      change μ ({a} ∪ {b} : Set ℝ) = 0
      exact MeasureTheory.measure_union_null (hsingleton a) (hsingleton b)
    exact MeasureTheory.measure_mono_null hsub hpair
  have hIcc_s : μ (Set.Icc a b \ s) = 0 := by
    have hsub : Set.Icc a b \ s ⊆
        {x : ℝ | ¬ (DifferentiableAt ℝ h x ∧ deriv h x = 0)} ∪
          (Set.Icc a b \ Set.Ioo a b) := by
      intro x hx
      rw [Set.mem_diff] at hx
      by_cases hxP : DifferentiableAt ℝ h x ∧ deriv h x = 0
      · apply Set.mem_union_right
        refine ⟨hx.1, ?_⟩
        intro hxioo
        apply hx.2
        exact ⟨hxioo, hxP⟩
      · exact Set.mem_union_left _ hxP
    exact MeasureTheory.measure_mono_null hsub
      (MeasureTheory.measure_union_null hμ_notP hend)
  have hcover_Icc : μ (Set.Icc a b \
      ⋃ p ∈ t, Metric.closedBall p.1 p.2) = 0 := by
    refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.measure_union_null hIcc_s htcover)
    intro x hx
    rw [Set.mem_diff] at hx
    by_cases hxs : x ∈ s
    · exact Set.mem_union_right _ ⟨hxs, hx.2⟩
    · exact Set.mem_union_left _ ⟨hx.1, hxs⟩
  obtain ⟨g, hginj⟩ := (Set.countable_iff_exists_injective.mp htc)
  let idx : ℕ → Option t := fun n =>
    if h : ∃ p : t, g p = n then some (Classical.choose h) else none
  let B : ℕ → Set ℝ := fun n =>
    match idx n with
    | some p => Metric.closedBall (p.1.1) (p.1.2)
    | none => ∅
  let len : ℕ → ℝ := fun n =>
    match idx n with
    | some p => 2 * (p.1.2)
    | none => 0
  have h_idx_g : ∀ {n : ℕ} {p : t}, idx n = some p → g p = n := by
    intro n p hp
    dsimp [idx] at hp
    split_ifs at hp with h
    · have hcp : Classical.choose h = p := Option.some.inj hp
      rw [← hcp]
      exact Classical.choose_spec h
  have h_idx_at : ∀ p : t, idx (g p) = some p := by
    intro p
    dsimp [idx]
    have h : ∃ q : t, g q = g p := ⟨p, rfl⟩
    rw [dif_pos h]
    have hcp : Classical.choose h = p := hginj (Classical.choose_spec h)
    rw [hcp]
  have hp_props : ∀ p : t, 0 < p.1.2 ∧ p.1.2 ≤ p.1.1 - a ∧ p.1.2 ≤ b - p.1.1 := by
    intro p
    have hp := htf p.1 p.2
    dsimp [f] at hp
    rcases hp with ⟨hrpos, hrleft, hrright, _⟩
    exact ⟨hrpos, hrleft, hrright⟩
  have hball_sub : ∀ p : t,
      Metric.closedBall (p.1.1) (p.1.2) ⊆ Set.Icc a b := by
    intro p
    have hpp := hp_props p
    rw [Real.closedBall_eq_Icc]
    intro y hy
    rw [Set.mem_Icc] at hy ⊢
    constructor <;> linarith [hy.1, hy.2, hpp.1, hpp.2.1, hpp.2.2]
  have hlen_nonneg : ∀ n : ℕ, 0 ≤ len n := by
    intro n
    dsimp [len]
    cases hn : idx n with
    | none => simp [hn]
    | some p =>
      simp only [hn]
      have hpp := hp_props p
      linarith [hpp.1]
  have hB_subset : ∀ n : ℕ, B n ⊆ Set.Icc a b := by
    intro n
    dsimp [B]
    cases hn : idx n with
    | none => simp [hn]
    | some p =>
      simp only [hn]
      exact hball_sub p
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := by
    intro n
    dsimp [B]
    cases hn : idx n with
    | none => simp [hn]
    | some p =>
      simp only [hn]
      rw [Real.closedBall_eq_Icc]
      exact measurableSet_Icc
  have hB_vol : ∀ n : ℕ, μ (B n) = ENNReal.ofReal (len n) := by
    intro n
    dsimp [B, len]
    cases hn : idx n with
    | none => simp [hn]
    | some p =>
      simp only [hn]
      have hsub := hball_sub p
      have hmeas : MeasurableSet (Metric.closedBall (p.1.1) (p.1.2)) := by
        rw [Real.closedBall_eq_Icc]
        exact measurableSet_Icc
      have hμeq : μ (Metric.closedBall (p.1.1) (p.1.2)) =
          volume (Metric.closedBall (p.1.1) (p.1.2)) := by
        change volume.restrict (Set.Icc a b) (Metric.closedBall (p.1.1) (p.1.2)) = _
        rw [MeasureTheory.Measure.restrict_apply hmeas, Set.inter_eq_left.mpr hsub]
      rw [hμeq, Real.closedBall_eq_Icc, Real.volume_Icc]
      congr 1
      ring
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro n m hnm
    dsimp [Function.onFun]
    cases hn : idx n with
    | none =>
      simp [B, hn]
    | some p =>
      cases hm : idx m with
      | none =>
        simp [B, hm]
      | some q =>
        simp only [B, hn, hm]
        have hgp : g p = n := h_idx_g hn
        have hgq : g q = m := h_idx_g hm
        have hpq : p ≠ q := by
          intro hpq
          apply hnm
          calc
            n = g p := hgp.symm
            _ = g q := congrArg g hpq
            _ = m := hgq
        have hvalneq : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        exact htpw p.2 q.2 hvalneq
  have hba_nonneg : 0 ≤ b - a := le_of_lt (sub_pos.mpr hab)
  have hμIcc : μ (Set.Icc a b) = ENNReal.ofReal (b - a) := by
    change volume.restrict (Set.Icc a b) (Set.Icc a b) = _
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Icc, Set.inter_self,
      Real.volume_Icc]
  have hpartial_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, len n ≤ b - a := by
    intro N
    have hpwN : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint B := by
      intro i hi j hj hij
      exact hB_disj hij
    have hmeas_union := MeasureTheory.measure_biUnion_finset (μ := μ)
      (s := Finset.range N) (f := B) hpwN (fun n hn => hB_meas n)
    have hUN_subset : (⋃ n ∈ Finset.range N, B n) ⊆ Set.Icc a b := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨n, hn, hxn⟩
      exact hB_subset n hxn
    have hsumOfReal : ∑ n ∈ Finset.range N, μ (B n) =
        ENNReal.ofReal (∑ n ∈ Finset.range N, len n) := by
      simp_rw [hB_vol]
      rw [ENNReal.ofReal_sum_of_nonneg (fun n hn => hlen_nonneg n)]
    have hofle : ENNReal.ofReal (∑ n ∈ Finset.range N, len n) ≤
        ENNReal.ofReal (b - a) := by
      calc
        ENNReal.ofReal (∑ n ∈ Finset.range N, len n)
            = ∑ n ∈ Finset.range N, μ (B n) := hsumOfReal.symm
        _ = μ (⋃ n ∈ Finset.range N, B n) := hmeas_union.symm
        _ ≤ μ (Set.Icc a b) := MeasureTheory.measure_mono hUN_subset
        _ = ENNReal.ofReal (b - a) := hμIcc
    exact (ENNReal.ofReal_le_ofReal_iff hba_nonneg).mp hofle
  have hsummable : Summable len :=
    summable_of_sum_range_le hlen_nonneg hpartial_le
  let P : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, len n
  let T : ℝ := ∑' n : ℕ, len n
  have hTend : Filter.Tendsto P Filter.atTop (nhds T) := by
    simpa [P, T] using hsummable.hasSum.tendsto_sum_nat
  have htail_tend : Filter.Tendsto (fun N => T - P N) Filter.atTop (nhds 0) := by
    have hconst : Filter.Tendsto (fun _ : ℕ => T) Filter.atTop (nhds T) :=
      tendsto_const_nhds
    simpa using hconst.sub hTend
  have hevent : ∀ᶠ N in Filter.atTop, T - P N < δ :=
    Filter.Tendsto.eventually_lt_const hδ htail_tend
  obtain ⟨N, hN⟩ := Filter.Eventually.exists_forall_of_atTop hevent
  have hPNlt : T - P N < δ := hN N le_rfl
  have hshift_summable : Summable (fun k : ℕ => len (k + N)) := by
    exact (summable_nat_add_iff N).mpr hsummable
  have hsplit := hsummable.sum_add_tsum_nat_add N
  have htail_real_lt : ∑' k : ℕ, len (k + N) < δ := by
    linarith [hsplit, hPNlt]
  have hshift_disj :
      Pairwise (Function.onFun Disjoint (fun k : ℕ => B (k + N))) := by
    intro i j hij
    dsimp [Function.onFun]
    exact hB_disj (fun h => hij (Nat.add_right_cancel h))
  have htail_meas : μ (⋃ k : ℕ, B (k + N)) =
      ∑' k : ℕ, ENNReal.ofReal (len (k + N)) := by
    calc
      μ (⋃ k : ℕ, B (k + N)) = ∑' k : ℕ, μ (B (k + N)) :=
        MeasureTheory.measure_iUnion (μ := μ) hshift_disj (fun k => hB_meas (k + N))
      _ = ∑' k : ℕ, ENNReal.ofReal (len (k + N)) := by
        simp_rw [hB_vol]
  have hofreal_tail : ENNReal.ofReal (∑' k : ℕ, len (k + N)) =
      ∑' k : ℕ, ENNReal.ofReal (len (k + N)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun k => hlen_nonneg (k + N)) hshift_summable
  have htail_lt : μ (⋃ k : ℕ, B (k + N)) < ENNReal.ofReal δ := by
    rw [htail_meas, ← hofreal_tail]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr htail_real_lt
  have hUall_eq : (⋃ p ∈ t, Metric.closedBall p.1 p.2) = ⋃ n : ℕ, B n := by
    ext x
    constructor
    · intro hx
      simp only [Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨p, hpt, hxp⟩
      let q : t := ⟨p, hpt⟩
      refine ⟨g q, ?_⟩
      dsimp [B]
      rw [h_idx_at q]
      simpa [q] using hxp
    · intro hx
      simp only [Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨n, hxn⟩
      dsimp [B] at hxn
      cases hn : idx n with
      | none => simp [hn] at hxn
      | some q =>
        refine ⟨q.1, q.2, ?_⟩
        simpa [hn] using hxn
  have hcomp_sub : Set.Icc a b \ (⋃ n ∈ Finset.range N, B n) ⊆
      (Set.Icc a b \ (⋃ p ∈ t, Metric.closedBall p.1 p.2)) ∪
        (⋃ k : ℕ, B (k + N)) := by
    intro x hx
    rw [Set.mem_diff] at hx
    by_cases hxU : x ∈ (⋃ p ∈ t, Metric.closedBall p.1 p.2)
    · right
      have hxAllN : x ∈ ⋃ n : ℕ, B n := by
        rw [← hUall_eq]
        exact hxU
      simp only [Set.mem_iUnion] at hxAllN
      rcases hxAllN with ⟨n, hxn⟩
      have hnge : N ≤ n := by
        by_contra hnot
        have hnlt : n < N := Nat.lt_of_not_ge hnot
        apply hx.2
        simp only [Set.mem_iUnion]
        exact ⟨n, Finset.mem_range.mpr hnlt, hxn⟩
      simp only [Set.mem_iUnion]
      refine ⟨n - N, ?_⟩
      have hn_eq : (n - N) + N = n := Nat.sub_add_cancel hnge
      simpa [hn_eq] using hxn
    · exact Set.mem_union_left _ ⟨hx.1, hxU⟩
  have hcomp_μ : μ (Set.Icc a b \ ⋃ n ∈ Finset.range N, B n) <
      ENNReal.ofReal δ := by
    calc
      μ (Set.Icc a b \ ⋃ n ∈ Finset.range N, B n)
          ≤ μ ((Set.Icc a b \ (⋃ p ∈ t, Metric.closedBall p.1 p.2)) ∪
              (⋃ k : ℕ, B (k + N))) := MeasureTheory.measure_mono hcomp_sub
      _ ≤ μ (Set.Icc a b \ (⋃ p ∈ t, Metric.closedBall p.1 p.2)) +
            μ (⋃ k : ℕ, B (k + N)) := MeasureTheory.measure_union_le _ _
      _ = μ (⋃ k : ℕ, B (k + N)) := by
        rw [hcover_Icc, zero_add]
      _ < ENNReal.ofReal δ := htail_lt
  let K := {m : Fin N // (idx m.1).isSome}
  let n : ℕ := Fintype.card K
  let e : K ≃ Fin n := Fintype.equivFin K
  have hpOf_exists : ∀ k : K, ∃ p : t, idx k.1.1 = some p := by
    intro k
    cases h : idx k.1.1 with
    | none =>
      have hk := k.2
      simp [h] at hk
    | some p => exact ⟨p, rfl⟩
  let pOf : K → t := fun k => Classical.choose (hpOf_exists k)
  have hpOf_idx : ∀ k : K, idx k.1.1 = some (pOf k) := by
    intro k
    exact Classical.choose_spec (hpOf_exists k)
  let mOf : Fin n → ℕ := fun i => (e.symm i).1.1
  let pFin : Fin n → t := fun i => pOf (e.symm i)
  let l : Fin n → ℝ := fun i => (pFin i).1.1 - (pFin i).1.2
  let r : Fin n → ℝ := fun i => (pFin i).1.1 + (pFin i).1.2
  have hB_m_eq_interval : ∀ i : Fin n,
      B (mOf i) = Set.Icc (l i) (r i) := by
    intro i
    dsimp [B, mOf, l, r, pFin]
    rw [hpOf_idx (e.symm i)]
    change Metric.closedBall ((pOf (e.symm i) : t).1.1) ((pOf (e.symm i) : t).1.2) = _
    rw [Real.closedBall_eq_Icc]
  have hfinal_union : (⋃ i : Fin n, Set.Icc (l i) (r i)) =
      ⋃ m ∈ Finset.range N, B m := by
    ext x
    constructor
    · intro hx
      simp only [Set.mem_iUnion] at hx ⊢
      rcases hx with ⟨i, hxi⟩
      refine ⟨mOf i, ?_, ?_⟩
      · exact Finset.mem_range.mpr (e.symm i).1.2
      · rw [hB_m_eq_interval i]
        exact hxi
    · intro hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨m, hm, hxm⟩
      have hmN : m < N := Finset.mem_range.mp hm
      cases hm_idx : idx m with
      | none =>
        simp [B, hm_idx] at hxm
      | some p =>
        let finm : Fin N := ⟨m, hmN⟩
        have hisSome : (idx m).isSome := by simp [hm_idx]
        let k : K := ⟨finm, hisSome⟩
        let i : Fin n := e k
        simp only [Set.mem_iUnion]
        refine ⟨i, ?_⟩
        have hsymm : e.symm i = k := by
          simp [i]
        have hmOf_eq : mOf i = m := by
          dsimp [mOf]
          rw [hsymm]
        rw [← hB_m_eq_interval i, hmOf_eq]
        exact hxm
  have hterm_bound : ∀ i : Fin n,
      |h (r i) - h (l i)| ≤ ε * len (mOf i) := by
    intro i
    let p := pOf (e.symm i)
    have hmem := htf p.1 p.2
    dsimp [f] at hmem
    rcases hmem with ⟨_, _, _, hest⟩
    have hlen_eq : len (mOf i) = 2 * p.1.2 := by
      dsimp [mOf, len]
      rw [hpOf_idx (e.symm i)]
    rw [hlen_eq]
    dsimp [l, r, pFin, p]
    exact hest
  have hmOf_inj : Function.Injective mOf := by
    intro i j hij
    have hfin : (e.symm i).1 = (e.symm j).1 := Fin.ext hij
    have hK : e.symm i = e.symm j := Subtype.ext hfin
    exact e.symm.injective hK
  have hsel_len_le : ∑ i : Fin n, len (mOf i) ≤ b - a := by
    let S := Finset.image mOf (Finset.univ : Finset (Fin n))
    have hSsub : S ⊆ Finset.range N := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (e.symm i).1.2
    have hSsum : ∑ m ∈ S, len m = ∑ i : Fin n, len (mOf i) := by
      dsimp [S]
      exact Finset.sum_image (s := (Finset.univ : Finset (Fin n)))
        (f := len) (g := mOf) (fun x hx y hy hxy => hmOf_inj hxy)
    have hSle : ∑ m ∈ S, len m ≤ ∑ m ∈ Finset.range N, len m :=
      Finset.sum_le_sum_of_subset_of_nonneg hSsub (by
        intro m hm hnot
        exact hlen_nonneg m)
    calc
      ∑ i : Fin n, len (mOf i) = ∑ m ∈ S, len m := hSsum.symm
      _ ≤ ∑ m ∈ Finset.range N, len m := hSle
      _ = P N := rfl
      _ ≤ b - a := hpartial_le N
  have hsum_le : ∑ i : Fin n, |h (r i) - h (l i)| ≤ ε * (b - a) := by
    calc
      ∑ i : Fin n, |h (r i) - h (l i)|
          ≤ ∑ i : Fin n, ε * len (mOf i) := by
            exact Finset.sum_le_sum (fun i hi => hterm_bound i)
      _ = ε * ∑ i : Fin n, len (mOf i) := by
            rw [Finset.mul_sum]
      _ ≤ ε * (b - a) :=
            mul_le_mul_of_nonneg_left hsel_len_le (le_of_lt hε)
  have hcomp_volume : volume (Set.Icc a b \
      (⋃ i : Fin n, Set.Icc (l i) (r i))) =
      μ (Set.Icc a b \ ⋃ m ∈ Finset.range N, B m) := by
    rw [hfinal_union]
    change volume (Set.Icc a b \ ⋃ m ∈ Finset.range N, B m) =
      volume.restrict (Set.Icc a b) (Set.Icc a b \ ⋃ m ∈ Finset.range N, B m)
    rw [MeasureTheory.Measure.restrict_apply' measurableSet_Icc]
    rw [Set.inter_eq_left.mpr Set.diff_subset]
  refine ⟨n, l, r, ?_, ?_, ?_, ?_⟩
  · intro i
    have hpp := hp_props (pFin i)
    dsimp [l, r]
    constructor
    · linarith [hpp.2.1]
    constructor
    · linarith [hpp.1]
    · linarith [hpp.2.2]
  · intro i j hij
    let ki := e.symm i
    let kj := e.symm j
    have hki_ne : ki ≠ kj := by
      intro h
      apply hij
      exact e.symm.injective h
    have hm_ne : ki.1.1 ≠ kj.1.1 := by
      intro hval
      have hfin : ki.1 = kj.1 := Fin.ext hval
      exact hki_ne (Subtype.ext hfin)
    have hBi : B ki.1.1 =
        Metric.closedBall (pOf ki).1.1 (pOf ki).1.2 := by
      dsimp [B]
      rw [hpOf_idx ki]
    have hBj : B kj.1.1 =
        Metric.closedBall (pOf kj).1.1 (pOf kj).1.2 := by
      dsimp [B]
      rw [hpOf_idx kj]
    have hdisj := hB_disj hm_ne
    change Disjoint (B ki.1.1) (B kj.1.1) at hdisj
    rw [hBi, hBj] at hdisj
    dsimp [l, r, pFin]
    simpa [ki, kj, Real.closedBall_eq_Icc] using hdisj
  · rw [hcomp_volume]
    exact hcomp_μ
  · exact hsum_le
  /- @proof-region region.target-node.session.683fc9adae964b3b end -/

end Statlib.Imported

