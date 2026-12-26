import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem ordered_disjoint_interval_cover_from_full_75ae156d : ∀ (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (E : Set ℝ)
    (hE_sub : ∀ x ∈ E, x ∈ Set.Ioo a b)
    (hE_meas : (volume : Measure ℝ) (Set.Ioo a b \ E) = 0)
    (R : ℝ → ℝ) (hR : ∀ x ∈ E, 0 < R x),
    ∃ (n : ℕ) (x u v : Fin n → ℝ),
      (∀ i, x i ∈ E ∧ a ≤ u i ∧ u i < x i ∧ x i < v i ∧ v i ≤ b) ∧
      (∀ i, x i - u i < R (x i) ∧ v i - x i < R (x i)) ∧
      (∀ i j, i < j → v i < u j) ∧
      b - a - δ < ∑ i : Fin n, (v i - u i) := by
  /- @proof-region region.target-node.session.649212637f2403c7 begin -/
  intro a b δ hab hδ E hE_sub hE_meas R hR
  classical
  let v : VitaliFamily (volume : Measure ℝ) :=
    IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) (1 : ℝ)
  let f : ℝ → Set (Set ℝ) := fun x =>
    {s | ∃ r : ℝ, 0 < r ∧ r < R x ∧ r < x - a ∧ r < b - x ∧
      s = Metric.closedBall x r}
  have hfine : v.FineSubfamilyOn f E := by
    apply v.fineSubfamilyOn_of_frequently
    intro x hx
    rw [Filter.frequently_iff]
    intro U hU
    rw [VitaliFamily.mem_filterAt_iff] at hU
    obtain ⟨ε, hε, hU⟩ := hU
    have hx' := hE_sub x hx
    have hRx : 0 < R x := hR x hx
    have hxma : 0 < x - a := sub_pos.mpr hx'.1
    have hbmx : 0 < b - x := sub_pos.mpr hx'.2
    let m := min (R x) (min (x - a) (b - x))
    have hm : 0 < m := lt_min hRx (lt_min hxma hbmx)
    let r := min (ε / 2) (m / 2)
    have hr0 : 0 < r := lt_min (half_pos hε) (half_pos hm)
    have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hrm : r < m := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hrR : r < R x := lt_of_lt_of_le hrm (min_le_left _ _)
    have hrxa : r < x - a :=
      lt_of_lt_of_le (lt_of_lt_of_le hrm (min_le_right _ _)) (min_le_left _ _)
    have hrbx : r < b - x :=
      lt_of_lt_of_le (lt_of_lt_of_le hrm (min_le_right _ _)) (min_le_right _ _)
    let B : Set ℝ := Metric.closedBall x r
    have hBv : B ∈ v.setsAt x := by
      have hmem := IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul
        (μ := (volume : Measure ℝ)) (K := (1 : ℝ)) (x := x) (y := x) (r := r)
        (by simpa using mul_nonneg zero_le_one (le_of_lt hr0)) hr0
      simpa [v, B] using hmem
    have hBsub : B ⊆ Metric.closedBall x ε := by
      intro y hy
      rw [Metric.mem_closedBall] at hy ⊢
      exact le_trans hy (le_of_lt hrε)
    have hBU : B ∈ U := hU B hBv hBsub
    exact ⟨B, hBU, r, hr0, hrR, hrxa, hrbx, rfl⟩
  obtain ⟨t, htE, htdisj, htmem, htnull⟩ := hfine.exists_disjoint_covering_ae
  let U : Set ℝ := ⋃ p ∈ t, p.2
  have hU_sub : U ⊆ Set.Ioo a b := by
    intro y hy
    simp only [U, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨p, hp, hyp⟩ := hy
    obtain ⟨r, _, _, hrxa, hrbx, hball⟩ := (htmem p hp).2
    rw [hball, Metric.mem_closedBall, Real.dist_eq] at hyp
    have habs := abs_le.mp hyp
    constructor <;> linarith
  have hnullU : volume (Set.Ioo a b \ U) = 0 := by
    have hsub : Set.Ioo a b \ U ⊆ (Set.Ioo a b \ E) ∪ (E \ U) := by
      intro y hy
      by_cases hyE : y ∈ E
      · exact Or.inr ⟨hyE, hy.2⟩
      · exact Or.inl ⟨hy.1, hyE⟩
    exact measure_mono_null hsub (measure_union_null hE_meas htnull)
  have hvolU : volume U = volume (Set.Ioo a b) := by
    apply le_antisymm
    · exact measure_mono hU_sub
    · have hsub : Set.Ioo a b ⊆ U ∪ (Set.Ioo a b \ U) := by
        intro y hy
        by_cases hyU : y ∈ U
        · exact Or.inl hyU
        · exact Or.inr ⟨hy, hyU⟩
      calc
        volume (Set.Ioo a b) ≤ volume (U ∪ (Set.Ioo a b \ U)) := measure_mono hsub
        _ ≤ volume U + volume (Set.Ioo a b \ U) := measure_union_le _ _
        _ = volume U := by rw [hnullU, add_zero]
  let ρ : t → ℝ := fun p => Classical.choose ((htmem p.1 p.2).2)
  have hρspec : ∀ p : t, 0 < ρ p ∧ ρ p < R p.1.1 ∧
      ρ p < p.1.1 - a ∧ ρ p < b - p.1.1 ∧
      p.1.2 = Metric.closedBall p.1.1 (ρ p) := by
    intro p
    exact Classical.choose_spec ((htmem p.1 p.2).2)
  have hρ0 : ∀ p : t, 0 < ρ p := fun p => (hρspec p).1
  have hρball : ∀ p : t, p.1.2 = Metric.closedBall p.1.1 (ρ p) :=
    fun p => (hρspec p).2.2.2.2
  have hball_pair : Pairwise (Function.onFun Disjoint fun p : t => Metric.ball p.1.1 (ρ p)) := by
    intro p q hpq
    have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    have hdis := htdisj p.2 q.2 hpq'
    have hp : Metric.ball p.1.1 (ρ p) ⊆ p.1.2 := by
      rw [hρball p]
      exact Metric.ball_subset_closedBall
    have hq : Metric.ball q.1.1 (ρ q) ⊆ q.1.2 := by
      rw [hρball q]
      exact Metric.ball_subset_closedBall
    exact hdis.mono hp hq
  have hcount : t.Countable :=
    Pairwise.countable_of_isOpen_disjoint hball_pair
      (fun p => Metric.isOpen_ball)
      (fun p => ⟨p.1.1, Metric.mem_ball_self (hρ0 p)⟩)
  have ht_nonempty : t.Nonempty := by
    by_contra hne
    push_neg at hne
    have hUempty : U = ∅ := by
      ext y
      simp [U, hne]
    have hpos : (0 : ENNReal) < volume U := by
      rw [hvolU, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    simpa [hUempty] using hpos
  obtain ⟨e, he_surj⟩ := (Set.countable_iff_exists_surjective ht_nonempty).mp hcount
  let F : ℕ → Finset t := fun N => (Finset.range N).image e
  let s : ℕ → Set ℝ := fun N => ⋃ p ∈ F N, p.1.2
  have hs_mono : Monotone s := by
    intro m n hmn y hy
    simp only [s, Set.mem_iUnion, exists_prop] at hy ⊢
    obtain ⟨p, hpF, hyp⟩ := hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hpF
    refine ⟨e k, ?_, hyp⟩
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hmn)
  have hs_union : (⋃ N, s N) = U := by
    ext y
    constructor
    · intro hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨N, hyN⟩ := hy
      simp only [s, Set.mem_iUnion, exists_prop] at hyN
      obtain ⟨p, hpF, hyp⟩ := hyN
      simp only [U, Set.mem_iUnion, exists_prop]
      exact ⟨p.1, p.2, hyp⟩
    · intro hy
      simp only [U, Set.mem_iUnion, exists_prop] at hy
      obtain ⟨q, hqt, hyq⟩ := hy
      obtain ⟨N, hN⟩ := he_surj ⟨q, hqt⟩
      have hmemF : (⟨q, hqt⟩ : t) ∈ F (N + 1) := by
        refine Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), hN⟩
      simp only [Set.mem_iUnion]
      refine ⟨N + 1, ?_⟩
      simp only [s, Set.mem_iUnion, exists_prop]
      exact ⟨⟨q, hqt⟩, hmemF, hyq⟩
  have hmeasure_s (N : ℕ) :
      volume (s N) = ∑ p ∈ F N, ENNReal.ofReal (2 * ρ p) := by
    simp only [s]
    rw [measure_biUnion_finset]
    · refine Finset.sum_congr rfl ?_
      intro p hp
      have hball : p.1.2 = Set.Icc (p.1.1 - ρ p) (p.1.1 + ρ p) := by
        rw [hρball p, Real.closedBall_eq_Icc]
      rw [hball, Real.volume_Icc]
      congr 1
      ring
    · intro p hp q hq hpq
      have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      exact htdisj p.2 q.2 hpq'
    · intro p hp
      rw [hρball p]
      exact measurableSet_closedBall
  let θ : ℝ := max (b - a - δ) 0
  have hθ_nonneg : 0 ≤ θ := le_max_right _ _
  have hθ_lt : θ < b - a := by
    have h1 : b - a - δ < b - a := by linarith
    have h2 : (0 : ℝ) < b - a := sub_pos.mpr hab
    exact max_lt h1 h2
  have hθenn : ENNReal.ofReal θ < volume U := by
    rw [hvolU, Real.volume_Ioo]
    exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hab)).mpr hθ_lt
  have hTend : Tendsto (fun N => volume (s N)) atTop (nhds (volume U)) := by
    have hT := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ)) hs_mono
    simpa [hs_union] using hT
  have hev : ∀ᶠ N in atTop, ENNReal.ofReal θ < volume (s N) :=
    hTend (Ioi_mem_nhds hθenn)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hsumENN : ENNReal.ofReal θ < ∑ p ∈ F N, ENNReal.ofReal (2 * ρ p) := by
    rw [← hmeasure_s N]
    exact hN N le_rfl
  have hsumEq : (∑ p ∈ F N, ENNReal.ofReal (2 * ρ p)) =
      ENNReal.ofReal (∑ p ∈ F N, 2 * ρ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro p hp
    exact mul_nonneg zero_le_two (le_of_lt (hρ0 p))
  have hsumReal : θ < ∑ p ∈ F N, 2 * ρ p := by
    by_contra hle
    have hle' : (∑ p ∈ F N, 2 * ρ p) ≤ θ := le_of_not_gt hle
    rw [hsumEq] at hsumENN
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle')) hsumENN
  let Fs : Finset t := F N
  let C : Finset ℝ := Fs.image (fun q : t => q.1.1)
  have hcenter_inj : Set.InjOn (fun q : t => q.1.1) (Fs : Set t) := by
    intro p hp q hq hEq
    have hEq' : p.1.1 = q.1.1 := hEq
    by_contra hne
    have hpq' : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
    have hdis := htdisj p.2 q.2 hpq'
    have hmem_p : p.1.1 ∈ p.1.2 := by
      rw [hρball p]
      exact Metric.mem_closedBall_self (le_of_lt (hρ0 p))
    have hmem_q : p.1.1 ∈ q.1.2 := by
      rw [hEq', hρball q]
      exact Metric.mem_closedBall_self (le_of_lt (hρ0 q))
    exact (Set.disjoint_left.mp hdis hmem_p) hmem_q
  have hCcard : C.card = Fs.card :=
    Finset.card_image_of_injOn hcenter_inj
  let n : ℕ := Fs.card
  let x : Fin n → ℝ := fun i => C.orderEmbOfFin hCcard i
  have hp_exists : ∀ i : Fin n, ∃ q : t, q ∈ Fs ∧ q.1.1 = x i := by
    intro i
    have hmem : x i ∈ C := by
      simpa [x] using Finset.orderEmbOfFin_mem C hCcard i
    simpa [C] using Finset.mem_image.mp hmem
  let p : Fin n → t := fun i => Classical.choose (hp_exists i)
  have hp_mem : ∀ i, p i ∈ Fs :=
    fun i => (Classical.choose_spec (hp_exists i)).1
  have hp_center : ∀ i, (p i).1.1 = x i :=
    fun i => (Classical.choose_spec (hp_exists i)).2
  let rad : Fin n → ℝ := fun i => ρ (p i)
  let u : Fin n → ℝ := fun i => x i - rad i
  let v : Fin n → ℝ := fun i => x i + rad i
  have hsqrt : ∀ {x₁ x₂ r₁ r₂ : ℝ}, x₁ < x₂ → 0 < r₁ → 0 < r₂ →
      Disjoint (Metric.closedBall x₁ r₁) (Metric.closedBall x₂ r₂) →
      x₁ + r₁ < x₂ - r₂ := by
    intro x₁ x₂ r₁ r₂ hxx hr₁ hr₂ hdis
    by_contra hnot
    have hle : x₂ - r₂ ≤ x₁ + r₁ := le_of_not_gt hnot
    let z := max (x₁ - r₁) (x₂ - r₂)
    have hz₁ : z ∈ Metric.closedBall x₁ r₁ := by
      rw [Real.closedBall_eq_Icc]
      exact ⟨le_max_left _ _, max_le (by linarith) hle⟩
    have hz₂ : z ∈ Metric.closedBall x₂ r₂ := by
      rw [Real.closedBall_eq_Icc]
      exact ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
    exact (Set.disjoint_left.mp hdis hz₁) hz₂
  have hpart1 : ∀ i, x i ∈ E ∧ a ≤ u i ∧ u i < x i ∧ x i < v i ∧ v i ≤ b := by
    intro i
    have hxE : x i ∈ E := by
      simpa [hp_center i] using htE (p i).1 (p i).2
    have hri0 : 0 < rad i := hρ0 (p i)
    have hriR : rad i < R (x i) := by
      simpa [rad, hp_center i] using (hρspec (p i)).2.1
    have hrixa : rad i < x i - a := by
      simpa [rad, hp_center i] using (hρspec (p i)).2.2.1
    have hrib : rad i < b - x i := by
      simpa [rad, hp_center i] using (hρspec (p i)).2.2.2.1
    refine ⟨hxE, ?_, ?_, ?_, ?_⟩
    · simp only [u]
      linarith
    · simp only [u]
      linarith
    · simp only [v]
      linarith
    · simp only [v]
      linarith
  have hpart2 : ∀ i, x i - u i < R (x i) ∧ v i - x i < R (x i) := by
    intro i
    have hriR : rad i < R (x i) := by
      simpa [rad, hp_center i] using (hρspec (p i)).2.1
    constructor <;> simp only [u, v] <;> linarith
  have hpart3 : ∀ i j, i < j → v i < u j := by
    intro i j hij
    have hxij : x i < x j := (C.orderEmbOfFin hCcard).strictMono hij
    have hp_ne : p i ≠ p j := by
      intro h
      have hxeq : x i = x j := by
        rw [← hp_center i, ← hp_center j, h]
      linarith
    have hpvalne : (p i).1 ≠ (p j).1 := fun h => hp_ne (Subtype.ext h)
    have hdis := htdisj (p i).2 (p j).2 hpvalne
    dsimp only [Function.onFun] at hdis
    rw [hρball (p i), hρball (p j)] at hdis
    have hdis' : Disjoint (Metric.closedBall (x i) (rad i))
        (Metric.closedBall (x j) (rad j)) := by
      simpa [hp_center i, hp_center j, rad] using hdis
    have hlt := hsqrt hxij (hρ0 (p i)) (hρ0 (p j)) hdis'
    simpa [v, u, rad] using hlt
  have hp_inj : Function.Injective p := by
    intro i j hij
    apply (C.orderEmbOfFin hCcard).injective
    have hc : (p i).1.1 = (p j).1.1 := by rw [hij]
    rw [hp_center i, hp_center j] at hc
    exact hc
  have hp_surj : ∀ q ∈ Fs, ∃ i : Fin n, p i = q := by
    intro q hq
    have hqC : q.1.1 ∈ C := Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have hqrange : q.1.1 ∈ Set.range (C.orderEmbOfFin hCcard) := by
      rw [Finset.range_orderEmbOfFin C hCcard]
      exact hqC
    obtain ⟨i, hi⟩ := hqrange
    refine ⟨i, ?_⟩
    apply hcenter_inj (hp_mem i) hq
    change (p i).1.1 = q.1.1
    rw [hp_center i]
    exact hi
  have himage : Finset.univ.image p = Fs := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact hp_mem i
    · intro hq
      obtain ⟨i, hi⟩ := hp_surj q hq
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hsum_fin : (∑ i : Fin n, (v i - u i)) = ∑ q ∈ Fs, 2 * ρ q := by
    have hvu : ∀ i : Fin n, v i - u i = 2 * ρ (p i) := by
      intro i
      simp only [v, u, rad]
      ring
    calc
      (∑ i : Fin n, (v i - u i)) = ∑ i : Fin n, 2 * ρ (p i) := by
        exact Finset.sum_congr rfl (fun i _ => hvu i)
      _ = ∑ q ∈ Finset.univ.image p, 2 * ρ q := by
        rw [Finset.sum_image (fun i _ j _ h => hp_inj h)]
      _ = ∑ q ∈ Fs, 2 * ρ q := by rw [himage]
  refine ⟨n, x, u, v, hpart1, hpart2, hpart3, ?_⟩
  rw [hsum_fin]
  exact lt_of_le_of_lt (le_max_left (b - a - δ) 0) hsumReal
  /- @proof-region region.target-node.session.649212637f2403c7 end -/

end Statlib.Imported

