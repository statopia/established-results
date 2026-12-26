import Mathlib

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators NNReal

noncomputable section
namespace RobustRegression

variable {F : Type*} [PseudoMetricSpace F]
local instance : DecidableEq F := Classical.decEq F
attribute [local instance] Classical.propDecidable

/-- Local packing number, with infinity allowed. The class is the entire subtype F. -/
def packing (s : Finset F) (r : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y

def localPacking (r c : ℝ) : ℝ≥0∞ :=
  ⨆ (u : F) (s : Finset F) (_ : packing s (r/c) ∧ ∀ v ∈ s, dist v u ≤ r),
    (s.card : ℝ≥0∞)

theorem card_le_localPacking {s : Finset F} {u : F} {r c : ℝ}
    (hp : packing s (r/c)) (hb : ∀ v ∈ s, dist v u ≤ r) :
    (s.card : ℝ≥0∞) ≤ (localPacking (F := F) r c : ℝ≥0∞) := by
  unfold localPacking
  exact le_iSup_of_le u (le_iSup_of_le s (le_iSup_of_le ⟨hp,hb⟩ le_rfl))

/-- Metric formulation of a contraction towards a star center. -/
def StarContract (F : Type*) [PseudoMetricSpace F] : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ T : F → F, ∀ x y, dist (T x) (T y) = t * dist x y

/-- Lemma 1.4 (also Lemma 1.4 of Prasadan and Neykov 2026).
The homothety towards the star center carries packings to packings. -/
theorem localPacking_anti (hs : StarContract F) {r R c : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hc : 0 < c) :
    (localPacking (F := F) R c : ℝ≥0∞) ≤ localPacking (F := F) r c := by
  classical
  have hRp : 0 < R := hr.trans_le hR
  obtain ⟨T,hT⟩ := hs (r/R) (div_pos hr hRp) ((div_le_one hRp).2 hR)
  unfold localPacking at ⊢
  refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
  have hinj : Set.InjOn T (↑s : Set F) := by
    intro x hx y hy he
    by_contra hn
    have hxy := h.1 x hx y hy hn
    have hpos : 0 < dist x y := (div_pos hRp hc).trans_le hxy
    have hh := hT x y
    rw [he, dist_self] at hh
    exact (mul_pos (div_pos hr hRp) hpos).ne' hh.symm
  have hcard : (s.image T).card = s.card := Finset.card_image_of_injOn hinj
  have hpack : packing (s.image T) (r/c) := by
    intro x hx y hy hne
    obtain ⟨x,hxs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hys,rfl⟩ := Finset.mem_image.mp hy
    rw [hT]
    calc
      r/c = (r/R)*(R/c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.1 x hxs y hys (fun he => hne (congrArg T he)))
        (div_nonneg hr.le hRp.le)
  have hball : ∀ v ∈ s.image T, dist v (T u) ≤ r := by
    intro v hv
    obtain ⟨v,hvs,rfl⟩ := Finset.mem_image.mp hv
    rw [hT]
    calc
      _ ≤ (r/R)*R := mul_le_mul_of_nonneg_left (h.2 v hvs) (div_nonneg hr.le hRp.le)
      _ = r := by field_simp
  rw [← hcard]
  exact le_iSup_of_le (T u) (le_iSup_of_le (s.image T) (le_iSup_of_le ⟨hpack,hball⟩ le_rfl))

theorem localPacking_one [Nonempty F] {r c : ℝ} (hr : 0 ≤ r) :
    1 ≤ (localPacking (F := F) r c : ℝ≥0∞) := by
  classical
  let u : F := Classical.choice inferInstance
  simpa using (card_le_localPacking (s := {u}) (u := u) (r := r) (c := c)
    (by simp [packing]) (by simp [hr]))

/-- A finite maximal packing in a ball. -/
structure BallPacking (u : F) (r p : ℝ) where
  nodes : Finset F
  separated : packing nodes p
  inBall : ∀ v ∈ nodes, dist v u ≤ r
  covers : ∀ v : F, dist v u ≤ r → ∃ w ∈ nodes, dist v w ≤ p

theorem exists_ballPacking (u : F) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (hfin : (localPacking (F := F) r c : ℝ≥0∞) ≠ ∞) :
    Nonempty (BallPacking u r (r/c)) := by
  classical
  let P : Finset F → Prop := fun s => packing s (r/c) ∧ ∀ v ∈ s, dist v u ≤ r
  have hn : ∃ N : ℕ, ∀ s, P s → s.card ≤ N := by
    obtain ⟨N,hN⟩ := exists_nat_ge (localPacking (F := F) r c : ℝ≥0∞).toReal
    refine ⟨N,fun s hs => ?_⟩
    have hh := ENNReal.toReal_mono hfin (card_le_localPacking hs.1 hs.2)
    exact_mod_cast hh.trans hN
  obtain ⟨N,hN⟩ := hn
  let Q : ℕ → Prop := fun n => ∃ s, P s ∧ s.card = n
  have hQ : ∃ n, Q n := ⟨0,∅,by simp [P,packing]⟩
  have hb : ∀ n, Q n → n ≤ N := by
    rintro n ⟨s,hs,rfl⟩
    exact hN s hs
  obtain ⟨s,hs,hcard⟩ : Q (Nat.findGreatest Q N) := by
    obtain ⟨n,hn⟩ := hQ
    exact Nat.findGreatest_spec (hb n hn) hn
  refine ⟨⟨s,hs.1,hs.2,?_⟩⟩
  intro v hv
  by_contra! h
  have hnot : v ∉ s := by
    intro hvs
    have hh := h v hvs
    rw [dist_self] at hh
    exact (not_lt_of_ge (div_nonneg hr hc.le)) hh
  have hnew : P (insert v s) := by
    constructor
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · contradiction
        · exact (h y hy).le
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · rw [dist_comm]; exact (h x hxs).le
        · exact hs.1 x hxs y hy hxy
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact hs.2 x hx
  have hmax := Nat.le_findGreatest (P := Q) (hb _ ⟨_,hnew,rfl⟩) ⟨_,hnew,rfl⟩
  rw [Finset.card_insert_of_notMem hnot, hcard] at hmax
  omega


/-- Prune preliminary labels by retaining a maximal strictly separated set.
Listing its elements first and merging into the first nearby retained label
is one of the fixed orderings permitted by Algorithm 1. -/
structure Pruning (U : Finset F) (p : ℝ) where
  kept : Finset F
  subset : kept ⊆ U
  separated : ∀ x ∈ kept, ∀ y ∈ kept, x ≠ y → p < dist x y
  rep : F → F
  rep_mem : ∀ x ∈ U, rep x ∈ kept
  rep_close : ∀ x ∈ U, dist x (rep x) ≤ p
  rep_fixed : ∀ x ∈ kept, rep x = x

theorem exists_pruning (U : Finset F) {p : ℝ} (hp : 0 ≤ p) :
    Nonempty (Pruning U p) := by
  classical
  let P : Finset F → Prop := fun s =>
    s ⊆ U ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → p < dist x y
  let Q : ℕ → Prop := fun n => ∃ s, P s ∧ s.card = n
  have hQ : Q 0 := ⟨∅,by simp [P]⟩
  obtain ⟨s,hs,hcard⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le U.card) hQ
  have hcover : ∀ v ∈ U, ∃ w ∈ s, dist v w ≤ p := by
    intro v hv
    by_contra! h
    have hnot : v ∉ s := by
      intro hvs
      have hh := h v hvs
      rw [dist_self] at hh
      exact (not_lt_of_ge hp) hh
    have hnew : P (insert v s) := by
      constructor
      · exact Finset.insert_subset hv hs.1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · rcases Finset.mem_insert.mp hy with rfl | hys
          · contradiction
          · exact h y hys
        · rcases Finset.mem_insert.mp hy with rfl | hys
          · rw [dist_comm]; exact h x hxs
          · exact hs.2 x hxs y hys hxy
    have hmax := Nat.le_findGreatest (P := Q) (Finset.card_le_card hnew.1) ⟨_,hnew,rfl⟩
    rw [Finset.card_insert_of_notMem hnot,hcard] at hmax
    omega
  letI : LinearOrder F := linearOrderOfSTO WellOrderingRel
  let near : F → Finset F := fun x => s.filter (fun y => dist x y ≤ p)
  have hn : ∀ x ∈ U, (near x).Nonempty := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hcover x hx
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,hxy⟩⟩
  let rep : F → F := fun x => if hx : x ∈ U then (near x).min' (hn x hx) else x
  have hspec : ∀ x ∈ U, rep x ∈ near x := by
    intro x hx
    simp only [rep,dif_pos hx]
    exact Finset.min'_mem _ _
  refine ⟨⟨s,hs.1,hs.2,rep,?_,?_,?_⟩⟩
  · intro x hx
    exact (Finset.mem_filter.mp (hspec x hx)).1
  · intro x hx
    exact (Finset.mem_filter.mp (hspec x hx)).2
  · intro x hx
    by_contra hne
    have h := Finset.mem_filter.mp (hspec x (hs.1 hx))
    exact (not_lt_of_ge h.2) (hs.2 x hx _ h.1 (Ne.symm hne))

/-- One step of the packing and pruning construction, with the second level
unpruned. The preliminary copies with equal labels may be identified because
all copies are merged into the same representative. -/
structure TreeStep (parents : Finset F) (r c : ℝ) (first : Bool) where
  packings : ∀ u : parents, BallPacking (u : F) r (r / (if first then c else 2*c))
  retained : Finset F
  representative : F → F
  first_nodes : first = true → retained = parents.attach.biUnion (fun u => (packings u).nodes)
  first_rep : first = true → ∀ x, representative x = x
  pruned : first = false →
    ∃ P : Pruning (parents.attach.biUnion (fun u => (packings u).nodes)) (r/(2*c)),
      retained = P.kept ∧ representative = P.rep

def TreeStep.children {parents : Finset F} {r c : ℝ} {first : Bool}
    (T : TreeStep parents r c first) (u : parents) : Finset F :=
  (T.packings u).nodes.image T.representative

theorem exists_step (parents : Finset F) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (first : Bool) (hfin : (localPacking (F := F) r (if first then c else 2*c)) ≠ ∞) :
    Nonempty (TreeStep parents r c first) := by
  classical
  let P : ∀ u : parents, BallPacking (u : F) r (r/(if first then c else 2*c)) :=
    fun u => Classical.choice (exists_ballPacking (u : F) hr (by split <;> positivity) hfin)
  let U := parents.attach.biUnion (fun u => (P u).nodes)
  cases first
  · let Q := Classical.choice (exists_pruning U (p := r/(2*c)) (by positivity))
    exact ⟨⟨P,Q.kept,Q.rep,by simp,by simp,fun _ => ⟨Q,rfl,rfl⟩⟩⟩
  · exact ⟨⟨P,U,id,fun _ => rfl,fun _ _ => rfl,by simp⟩⟩

theorem TreeStep.child_mem {parents : Finset F} {r c : ℝ} {first : Bool}
    (T : TreeStep parents r c first) (u : parents) {v : F} (hv : v ∈ T.children u) :
    v ∈ T.retained := by
  classical
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have hU : w ∈ parents.attach.biUnion (fun u => (T.packings u).nodes) :=
    Finset.mem_biUnion.mpr ⟨u,Finset.mem_attach _ _,hw⟩
  cases first
  · obtain ⟨P,h₁,h₂⟩ := T.pruned rfl
    rw [h₁,h₂]
    exact P.rep_mem w hU
  · rw [T.first_nodes rfl,T.first_rep rfl]
    exact hU

theorem TreeStep.cover {parents : Finset F} {r c : ℝ} {first : Bool}
    (T : TreeStep parents r c first) (u : parents) {v : F} (hv : dist v u ≤ r) :
    ∃ w ∈ T.children u, dist v w ≤ r/c := by
  classical
  obtain ⟨w,hw,hd⟩ := (T.packings u).covers v hv
  refine ⟨T.representative w,Finset.mem_image.mpr ⟨w,hw,rfl⟩,?_⟩
  cases first
  · obtain ⟨P,_,h₂⟩ := T.pruned rfl
    rw [h₂]
    have hc := P.rep_close w (Finset.mem_biUnion.mpr ⟨u,Finset.mem_attach _ _,hw⟩)
    simp only [Bool.false_eq_true, if_false] at hd
    calc
      _ ≤ dist v w + dist w (P.rep w) := dist_triangle _ _ _
      _ ≤ r/(2*c)+r/(2*c) := add_le_add hd hc
      _ = r/c := by ring
  · rw [T.first_rep rfl]
    simpa using hd

theorem TreeStep.edge {parents : Finset F} {r c : ℝ} {first : Bool}
    (T : TreeStep parents r c first) (hr : 0 ≤ r) (hc : 0 < c)
    (u : parents) {v : F} (hv : v ∈ T.children u) :
    dist (u : F) v ≤ r*(1+1/(2*c)) := by
  classical
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have hwu := (T.packings u).inBall w hw
  rw [dist_comm] at hwu
  cases first
  · obtain ⟨P,_,h₂⟩ := T.pruned rfl
    rw [h₂]
    have hh := P.rep_close w (Finset.mem_biUnion.mpr ⟨u,Finset.mem_attach _ _,hw⟩)
    calc
      _ ≤ dist (u : F) w + dist w (P.rep w) := dist_triangle _ _ _
      _ ≤ r + r/(2*c) := add_le_add hwu hh
      _ = _ := by ring
  · rw [T.first_rep rfl]
    calc
      _ ≤ r := hwu
      _ ≤ _ := by nlinarith [mul_nonneg hr (by positivity : 0 ≤ 1/(2*c))]

theorem TreeStep.card_children {parents : Finset F} {r c : ℝ} {first : Bool}
    (T : TreeStep parents r c first) (hr : 0 ≤ r) (hc : 0 < c) (u : parents) :
    ((T.children u).card : ℝ≥0∞) ≤ localPacking (F := F) r (2*c) := by
  classical
  refine (Nat.cast_le.mpr (Finset.card_image_le (s := (T.packings u).nodes) (f := T.representative))).trans ?_
  apply card_le_localPacking (u := (u : F)) ?_ (T.packings u).inBall
  intro x hx y hy hxy
  have hh := (T.packings u).separated x hx y hy hxy
  cases first
  · simpa using hh
  · simp at hh
    exact (by gcongr; linarith : r/(2*c) ≤ r/c).trans hh

theorem TreeStep.separated {parents : Finset F} {r c : ℝ} {first : Bool}
    (T : TreeStep parents r c first) (hfirst : first = true → parents.card = 1) :
    packing T.retained (r/(if first then c else 2*c)) := by
  classical
  cases first
  · obtain ⟨P,h₁,_⟩ := T.pruned rfl
    rw [h₁]
    intro x hx y hy hn
    exact (P.separated x hx y hy hn).le
  · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (hfirst rfl)
    rw [T.first_nodes rfl]
    intro x hx y hy hn
    obtain ⟨ux,_,hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨uy,_,hy'⟩ := Finset.mem_biUnion.mp hy
    have he : ux = uy := by
      apply Subtype.ext
      have hux := ux.property
      have huy := uy.property
      have hux' : (ux : F) ∈ ({u} : Finset F) := hu ▸ hux
      have huy' : (uy : F) ∈ ({u} : Finset F) := hu ▸ huy
      simp only [Finset.mem_singleton] at hux' huy'
      exact hux'.trans huy'.symm
    rw [← he] at hy'
    exact (T.packings ux).separated x hx' y hy' hn


/-- Zero-based level index: radius 0 corresponds to the paper's level 1. -/
def radius (d : ℝ) (k : ℕ) : ℝ := d / 2^k

theorem radius_nonneg {d : ℝ} (hd : 0 ≤ d) (k : ℕ) : 0 ≤ radius d k := by
  unfold radius; positivity

theorem radius_pos {d : ℝ} (hd : 0 < d) (k : ℕ) : 0 < radius d k := by
  unfold radius; positivity

theorem radius_succ (d : ℝ) (k : ℕ) : radius d (k+1) = radius d k / 2 := by
  simp [radius,pow_succ,div_div,mul_comm]

theorem radius_antitone {d : ℝ} (hd : 0 ≤ d) : Antitone (radius d) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [radius_succ]
  linarith [radius_nonneg hd k]

def etaSq (d q : ℝ) (k : ℕ) : ℝ := q * (radius d k)^2

theorem etaSq_succ (d q : ℝ) (k : ℕ) :
    etaSq d q (k+1) = etaSq d q k / 4 := by
  rw [etaSq, radius_succ, etaSq]; ring

theorem etaSq_antitone {d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) :
    Antitone (etaSq d q) := by
  intro i j hij
  unfold etaSq
  gcongr
  · exact radius_nonneg hd j
  · exact radius_antitone hd hij

/-- The condition (3.12) for the step from k to k+1. -/
def entropyOK (F : Type*) [PseudoMetricSpace F] (d c q n : ℝ) (k : ℕ) : Prop :=
  let M := localPacking (F := F) (radius d k) (2*c)
  M ≠ ∞ ∧ 4 * Real.log M.toReal < n * etaSq d q (k+1) ∧
    Real.log 2 < n * etaSq d q (k+1)

theorem entropyOK_prefix [Nonempty F] (hs : StarContract F) {d c q n : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hq : 0 ≤ q) (hn : 0 ≤ n)
    {i j : ℕ} (hij : i ≤ j) (hj : entropyOK F d c q n j) :
    entropyOK F d c q n i := by
  let Mi := localPacking (F := F) (radius d i) (2*c)
  let Mj := localPacking (F := F) (radius d j) (2*c)
  have hh : Mi ≤ Mj := localPacking_anti hs (radius_pos hd j)
    (radius_antitone hd.le hij) (by positivity)
  have hi : Mi ≠ ∞ := ne_top_of_le_ne_top hj.1 hh
  have hη : n * etaSq d q (j+1) ≤ n * etaSq d q (i+1) :=
    mul_le_mul_of_nonneg_left (etaSq_antitone hd.le hq (Nat.succ_le_succ hij)) hn
  have hp : 0 < Mi.toReal := ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (localPacking_one (radius_nonneg hd.le i)))) hi
  refine ⟨hi,?_,hj.2.2.trans_le hη⟩
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp (ENNReal.toReal_mono hj.1 hh))
    (by norm_num)).trans_lt (hj.2.1.trans_le hη)

theorem exists_entropy_failure (F : Type*) [PseudoMetricSpace F] (d c q n : ℝ) :
    ∃ k, ¬ entropyOK F d c q n k := by
  have hlim : Filter.Tendsto (fun k : ℕ => n * etaSq d q (k+1)) Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num : (1/4:ℝ) < 1)
    have heq : ∀ k : ℕ, n * etaSq d q (k+1) = (n*etaSq d q 1)*(1/4)^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [etaSq_succ, pow_succ]; linarith [show (n * etaSq d q (k+1))/4 = (n*etaSq d q 1)*(1/4)^k/4 by rw [ih]]
    have hh : Filter.Tendsto (fun k : ℕ => (n*etaSq d q 1)*(1/4)^k) Filter.atTop (nhds 0) := by
      simpa using hpow.const_mul (n*etaSq d q 1)
    convert hh using 1
    ext k; exact heq k
  have hev := hlim.eventually_lt_const (Real.log_pos (by norm_num : (1:ℝ) < 2))
  obtain ⟨k,hk⟩ := hev.exists
  exact ⟨k,fun h => (not_lt_of_ge hk.le) h.2.2⟩

/-- Number of iterations of Algorithm 2, i.e. J* - 1. -/
def stop (F : Type*) [PseudoMetricSpace F] (d c q n : ℝ) : ℕ :=
  by classical exact Nat.find (exists_entropy_failure F d c q n)

theorem stop_good {d c q n : ℝ} {k : ℕ} (hk : k < stop F d c q n) :
    entropyOK F d c q n k := by
  classical
  by_contra hn
  exact (not_le_of_gt hk) (Nat.find_min' _ hn)

theorem stop_bad (F : Type*) [PseudoMetricSpace F] (d c q n : ℝ) :
    ¬ entropyOK F d c q n (stop F d c q n) := by classical exact Nat.find_spec (exists_entropy_failure F d c q n)


theorem localPacking_mono_c {r c C : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hC : c ≤ C) :
    (localPacking (F := F) r c) ≤ localPacking (F := F) r C := by
  unfold localPacking
  refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
  apply card_le_localPacking (u := u) ?_ h.2
  intro x hx y hy hn
  exact (div_le_div_of_nonneg_left hr hc hC).trans (h.1 x hx y hy hn)

section Graph

variable (root : F) (d c : ℝ) (hd : 0 ≤ d) (hc : 0 < c)

/-- Scale parameter for a maximal packing before pruning. -/
def packingConstant (c : ℝ) (k : ℕ) : ℝ := if k = 0 then c else 2*c

def stepFinite (F : Type*) [PseudoMetricSpace F] (d c : ℝ) (k : ℕ) : Prop :=
  localPacking (F := F) (radius d k) (packingConstant c k) ≠ ∞

def chosenStep (parents : Finset F) (k : ℕ) (h : stepFinite F d c k) :
    TreeStep parents (radius d k) c (decide (k = 0)) :=
  Classical.choice (exists_step parents (radius_nonneg hd k) hc _
    (by simpa [stepFinite,packingConstant] using h))

/-- Only levels whose packings are finite are used. -/
def layers : ℕ → Finset F
  | 0 => {root}
  | k+1 => if h : stepFinite F d c k then
      (chosenStep d c hd hc (layers k) k h).retained else {root}

theorem layer_succ {k : ℕ} (h : stepFinite F d c k) :
    layers root d c hd hc (k+1) =
      (chosenStep d c hd hc (layers root d c hd hc k) k h).retained := by
  simp [layers,h]

def offspring (k : ℕ) (u : F) : Finset F :=
  if h : stepFinite F d c k then
    if hu : u ∈ layers root d c hd hc k then
      (chosenStep d c hd hc _ k h).children ⟨u,hu⟩ else {root}
  else {root}

theorem offspring_eq {k : ℕ} {u : F} (h : stepFinite F d c k)
    (hu : u ∈ layers root d c hd hc k) :
    offspring root d c hd hc k u =
      (chosenStep d c hd hc _ k h).children ⟨u,hu⟩ := by
  simp [offspring,h,hu]

theorem offspring_nonempty {k : ℕ} {u : F} :
    (offspring root d c hd hc k u).Nonempty := by
  classical
  by_cases h : stepFinite F d c k
  · by_cases hu : u ∈ layers root d c hd hc k
    · rw [offspring_eq root d c hd hc h hu]
      obtain ⟨v,hv,_⟩ := (chosenStep d c hd hc _ k h).cover ⟨u,hu⟩
        (v := u) (by simpa using radius_nonneg hd k)
      exact ⟨v,hv⟩
    · simp [offspring,h,hu]
  · simp [offspring,h]

theorem offspring_cover {k : ℕ} {u v : F} (h : stepFinite F d c k)
    (hu : u ∈ layers root d c hd hc k) (hv : dist v u ≤ radius d k) :
    ∃ w ∈ offspring root d c hd hc k u, dist v w ≤ radius d k/c := by
  rw [offspring_eq root d c hd hc h hu]
  exact (chosenStep d c hd hc _ k h).cover ⟨u,hu⟩ hv

theorem offspring_mem {k : ℕ} {u v : F} (h : stepFinite F d c k)
    (hu : u ∈ layers root d c hd hc k) (hv : v ∈ offspring root d c hd hc k u) :
    v ∈ layers root d c hd hc (k+1) := by
  rw [offspring_eq root d c hd hc h hu] at hv
  rw [layer_succ root d c hd hc h]
  exact (chosenStep d c hd hc _ k h).child_mem ⟨u,hu⟩ hv

theorem offspring_edge {k : ℕ} {u v : F} (h : stepFinite F d c k)
    (hu : u ∈ layers root d c hd hc k) (hv : v ∈ offspring root d c hd hc k u) :
    dist u v ≤ radius d k * (1+1/(2*c)) := by
  rw [offspring_eq root d c hd hc h hu] at hv
  exact (chosenStep d c hd hc _ k h).edge (radius_nonneg hd k) hc ⟨u,hu⟩ hv

theorem offspring_card {k : ℕ} {u : F} (h : stepFinite F d c k)
    (hu : u ∈ layers root d c hd hc k) :
    ((offspring root d c hd hc k u).card : ℝ≥0∞) ≤
      localPacking (F := F) (radius d k) (2*c) := by
  rw [offspring_eq root d c hd hc h hu]
  exact (chosenStep d c hd hc _ k h).card_children (radius_nonneg hd k) hc ⟨u,hu⟩

theorem layer_separated {k : ℕ} (h : stepFinite F d c k) :
    packing (layers root d c hd hc (k+1)) (radius d (k+1)/c) := by
  rw [layer_succ root d c hd hc h]
  have hp := (chosenStep d c hd hc (layers root d c hd hc k) k h).separated (by
    intro hk
    have hk' : k = 0 := of_decide_eq_true hk
    subst k
    change ({root} : Finset F).card = 1
    simp)
  intro x hx y hy hn
  have hh := hp x hx y hy hn
  rw [radius_succ]
  by_cases hk : k = 0
  · simp only [hk,decide_true,if_true] at hh
    calc
      _ ≤ radius d k / c := by gcongr; linarith [radius_nonneg hd k]
      _ ≤ _ := by simpa [hk] using hh
  · simp [hk] at hh
    convert hh using 1 <;> ring

theorem parent_card {k : ℕ} {truth : F}
    (h : ∀ i < k, stepFinite F d c i) :
    (((layers root d c hd hc k).filter (fun u => dist u truth ≤ radius d k)).card : ℝ≥0∞) ≤
      localPacking (F := F) (radius d k) (2*c) := by
  classical
  apply card_le_localPacking (u := truth) ?_ (fun v hv => (Finset.mem_filter.mp hv).2)
  intro x hx y hy hn
  have hx' := (Finset.mem_filter.mp hx).1
  have hy' := (Finset.mem_filter.mp hy).1
  cases k with
  | zero =>
    simp [layers] at hx' hy'
    exact (hn (hx'.trans hy'.symm)).elim
  | succ k =>
    have hh := layer_separated root d c hd hc (h k (Nat.lt_succ_self _)) x hx' y hy' hn
    exact (div_le_div_of_nonneg_left (radius_nonneg hd _) hc (by linarith)).trans hh

end Graph

theorem good_step_finite {d c q n : ℝ} (hd : 0 ≤ d) (hc : 0 < c) {k : ℕ}
    (h : entropyOK F d c q n k) : stepFinite F d c k := by
  apply ne_top_of_le_ne_top h.1
  apply localPacking_mono_c (radius_nonneg hd k)
  · unfold packingConstant; split <;> positivity
  · unfold packingConstant; split <;> linarith


section Tournament

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Finite union bound in real-valued probabilities. -/
theorem prob_biUnion_le {ι : Type*} (S : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, μ.real (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    exact (measureReal_union_le _ _).trans (add_le_add (le_refl _) ih)

/-- A finite score table is the pairwise test, restricted to the candidate set.
The first minimizer is implemented by a fixed choice on the set of minimizers. -/
def discrepancy (S : Finset F) (threshold : ℝ) (p : S → S → Bool) (f : S) : ℝ≥0 :=
  (S.attach.filter (fun g => p f g = true ∧ threshold ≤ dist (f : F) g)).sup
    (fun g => nndist (f : F) g)

def minimizerSet (S : Finset F) (threshold : ℝ) (p : S → S → Bool) : Finset S :=
  S.attach.filter (fun f => ∀ g : S, discrepancy S threshold p f ≤ discrepancy S threshold p g)

theorem minimizerSet_nonempty (S : Finset F) (hS : S.Nonempty)
    (threshold : ℝ) (p : S → S → Bool) : (minimizerSet S threshold p).Nonempty := by
  obtain ⟨f,hf,hmin⟩ := Finset.exists_min_image S.attach (discrepancy S threshold p)
    (by simpa using hS)
  exact ⟨f,Finset.mem_filter.mpr ⟨hf,fun g => hmin g (Finset.mem_attach _ _)⟩⟩

def chooseCandidate (S : Finset F) (hS : S.Nonempty) (threshold : ℝ)
    (p : S → S → Bool) : S :=
  letI : LinearOrder F := linearOrderOfSTO WellOrderingRel
  letI : LinearOrder S := LinearOrder.lift' (Subtype.val : S → F) Subtype.val_injective
  (minimizerSet S threshold p).min' (minimizerSet_nonempty S hS threshold p)

theorem chooseCandidate_min (S : Finset F) (hS : S.Nonempty) (threshold : ℝ)
    (p : S → S → Bool) (g : S) :
    discrepancy S threshold p (chooseCandidate S hS threshold p) ≤ discrepancy S threshold p g :=
  by
    letI : LinearOrder F := linearOrderOfSTO WellOrderingRel
    letI : LinearOrder S := LinearOrder.lift' (Subtype.val : S → F) Subtype.val_injective
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (minimizerSet_nonempty S hS threshold p))).2 g

def tournament (S : Finset F) (hS : S.Nonempty) (threshold : ℝ)
    (beats : F → F → Ω → Prop) (ω : Ω) : F :=
  chooseCandidate S hS threshold (fun f g => decide (beats f g ω))

theorem tournament_mem (S : Finset F) (hS : S.Nonempty) (threshold : ℝ)
    (beats : F → F → Ω → Prop) (ω : Ω) :
    tournament S hS threshold beats ω ∈ S :=
  (chooseCandidate S hS threshold (fun f g => decide (beats f g ω))).property

/-- The tournament selection is measurable for the discrete sigma algebra on labels.
This follows because it uses only finitely many measurable test outcomes. -/
theorem tournament_measurable (S : Finset F) (hS : S.Nonempty) (threshold : ℝ)
    (beats : F → F → Ω → Prop)
    (hm : ∀ f g, MeasurableSet {ω | beats f g ω}) :
    @Measurable Ω F _ ⊤ (tournament S hS threshold beats) := by
  classical
  let tbl : Ω → (S → S → Bool) := fun ω f g => decide (beats f g ω)
  have ht : Measurable tbl := by
    apply measurable_pi_lambda
    intro f
    apply measurable_pi_lambda
    intro g
    exact Measurable.ite (hm f g) measurable_const measurable_const
  letI : MeasurableSpace F := ⊤
  let out : (S → S → Bool) → F := fun p => chooseCandidate S hS threshold p
  have hout : @Measurable _ F _ ⊤ out := measurable_of_finite out
  exact hout.comp ht

/-- Lemma 3.9, deterministic tournament argument. A nearby candidate which
dominates every distant competitor has zero discrepancy. -/
theorem tournament_close (S : Finset F) (hS : S.Nonempty) (δ C : ℝ)
    (hδ : 0 < δ) (hC : 0 < C) (truth g : F) (hg : g ∈ S)
    (hnear : dist g truth ≤ δ)
    (beats : F → F → Ω → Prop) (ω : Ω)
    (hasym : ∀ x y, beats x y ω → ¬ beats y x ω)
    (hgood : ∀ f ∈ S, C*δ ≤ dist f g → beats f g ω) :
    dist (tournament S hS (C*δ) beats ω) truth < (C+1)*δ := by
  classical
  let p : S → S → Bool := fun f h => decide (beats f h ω)
  let g' : S := ⟨g,hg⟩
  let f' := chooseCandidate S hS (C*δ) p
  have hz : discrepancy S (C*δ) p g' = 0 := by
    apply le_antisymm ?_ (zero_le _)
    apply Finset.sup_le
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    have hh : beats (x : F) g ω := hgood x x.property (by rw [dist_comm]; exact h.2)
    have hn : beats g x ω := of_decide_eq_true h.1
    exact (hasym _ _ hn hh).elim
  have hmin := chooseCandidate_min S hS (C*δ) p g'
  rw [hz] at hmin
  change dist (f' : F) truth < _
  by_contra! hfar
  have hd : C*δ ≤ dist (f' : F) g := by
    linarith [dist_triangle (f' : F) g truth]
  have hbeat := hgood f' f'.property hd
  have hmem : g' ∈ S.attach.filter (fun h => p f' h = true ∧ C*δ ≤ dist (f' : F) h) :=
    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,by simpa [p,g'] using And.intro hbeat hd⟩
  have hle : nndist (f' : F) g' ≤ discrepancy S (C*δ) p f' := by
    unfold discrepancy
    exact Finset.le_sup (f := fun g : S => nndist (f' : F) g) hmem
  have hh : dist (f' : F) g ≤ 0 := by exact_mod_cast hle.trans hmin
  exact (not_le_of_gt (mul_pos hC hδ)) (hd.trans hh)

/-- Lemma 3.9, probability form. -/
theorem tournament_bound (S : Finset F) (hS : S.Nonempty) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (truth g : F) (hg : g ∈ S)
    (hnear : dist g truth ≤ δ) (beats : F → F → Ω → Prop)
    (hasym : ∀ ω x y, beats x y ω → ¬ beats y x ω)
    {p : ℝ} (hp : 0 ≤ p)
    (htest : ∀ f ∈ S, C*δ ≤ dist f g → μ.real {ω | ¬ beats f g ω} ≤ p) :
    μ.real {ω | (C+1)*δ ≤ dist (tournament S hS (C*δ) beats ω) truth} ≤ S.card * p := by
  classical
  let A := fun f : F => if C*δ ≤ dist f g then {ω : Ω | ¬ beats f g ω} else ∅
  have hsub : {ω | (C+1)*δ ≤ dist (tournament S hS (C*δ) beats ω) truth} ⊆
      ⋃ f ∈ S, A f := by
    intro ω hω
    by_contra hn
    change (C+1)*δ ≤ dist (tournament S hS (C*δ) beats ω) truth at hω
    apply (not_lt_of_ge hω)
    apply tournament_close S hS δ C hδ hC truth g hg hnear beats ω (hasym ω)
    intro f hf hd
    by_contra hfail
    apply hn
    exact Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hf,by simpa [A,hd] using hfail⟩⟩
  calc
    _ ≤ μ.real (⋃ f ∈ S, A f) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ f ∈ S, μ.real (A f) := prob_biUnion_le μ S A
    _ ≤ ∑ _f ∈ S, p := by
      apply Finset.sum_le_sum
      intro f hf
      by_cases h : C*δ ≤ dist f g
      · simpa [A,h] using htest f hf h
      · simpa [A,h] using hp
    _ = _ := by simp

end Tournament

section Traversal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (root : F) (d c : ℝ) (hd : 0 ≤ d) (hc : 0 < c)
variable (beats : ℕ → F → F → Ω → Prop)

/-- C=c/2-1, δ for iteration k is r_k/c. -/
def Cparam (c : ℝ) := c/2-1
def delta (d c : ℝ) (k : ℕ) := radius d k / c

theorem scale_relation (d c : ℝ) (hc : 0 < c) (k : ℕ) :
    (Cparam c + 1)*delta d c k = radius d (k+1) := by
  rw [radius_succ]
  unfold Cparam delta
  field_simp
  <;> ring

def traversal : ℕ → Ω → F
  | 0 => fun _ => root
  | k+1 => fun ω =>
    tournament (offspring root d c hd hc k (traversal k ω))
      (offspring_nonempty root d c hd hc) (Cparam c * delta d c k) (beats k) ω

theorem traversal_mem {J : ℕ} (hfinite : ∀ k < J, stepFinite F d c k) :
    ∀ k ≤ J, ∀ ω, traversal root d c hd hc beats k ω ∈ layers root d c hd hc k := by
  intro k
  induction k with
  | zero => intro _ ω; simp [traversal,layers]
  | succ k ih =>
    intro hk ω
    apply offspring_mem root d c hd hc (hfinite k (by omega)) (ih (by omega) ω)
    exact tournament_mem _ _ _ _ _

theorem traversal_measurable
    (hm : ∀ k f g, MeasurableSet {ω | beats k f g ω}) (J : ℕ)
    (hfinite : ∀ k < J, stepFinite F d c k) :
    ∀ k ≤ J, @Measurable Ω F _ ⊤ (traversal root d c hd hc beats k) := by
  letI : MeasurableSpace F := ⊤
  intro k
  induction k with
  | zero => intro _; exact measurable_const
  | succ k ih =>
    intro hk
    intro s hs
    have hEq : (traversal root d c hd hc beats (k+1)) ⁻¹' s =
        ⋃ u ∈ layers root d c hd hc k,
          (traversal root d c hd hc beats k ⁻¹' {u}) ∩
          (tournament (offspring root d c hd hc k u) (offspring_nonempty root d c hd hc)
            (Cparam c * delta d c k) (beats k) ⁻¹' s) := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
      constructor
      · intro hω
        refine ⟨_,traversal_mem root d c hd hc beats hfinite k (by omega) ω,rfl,?_⟩
        exact hω
      · rintro ⟨u,hu,he,hω⟩
        simpa only [traversal,he] using hω
    rw [hEq]
    apply MeasurableSet.biUnion (Finset.countable_toSet _)
    intro u hu
    apply MeasurableSet.inter
    · exact ih (by omega) (by trivial : MeasurableSet ({u} : Set F))
    · exact tournament_measurable _ _ _ _ (hm k) hs

/-- Failure events (3.11). -/
def failure (truth : F) (k : ℕ) : Set Ω :=
  {ω | radius d k < dist (traversal root d c hd hc beats k ω) truth}

theorem failure_zero (truth : F) (hdiam : ∀ f g : F, dist f g ≤ d) :
    failure root d c hd hc beats truth 0 = ∅ := by
  ext ω
  simp [failure,traversal,radius,not_lt_of_ge (hdiam root truth)]

/-- Corollary 3.10: union over possible parents, with no independence
assumption on comparisons made along the selected path. -/
theorem oneStep (truth : F) (hD : 8 ≤ c)
    {J k : ℕ} (hk : k < J) (hfinite : ∀ i < J, stepFinite F d c i)
    (hfin : localPacking (F := F) (radius d k) (2*c) ≠ ∞)
    (hdpos : 0 < d) (t : ℝ)
    (hasym : ∀ ω f g, beats k f g ω → ¬ beats k g f ω)
    (htest : ∀ f g, dist g truth ≤ delta d c k →
      Cparam c * delta d c k ≤ dist f g →
      μ.real {ω | ¬ beats k f g ω} ≤ 4*Real.exp (-t)) :
    μ.real ((failure root d c hd hc beats truth k)ᶜ ∩
      failure root d c hd hc beats truth (k+1)) ≤
      4*(localPacking (F := F) (radius d k) (2*c)).toReal^2*Real.exp (-t) := by
  classical
  let P := (layers root d c hd hc k).filter (fun u => dist u truth ≤ radius d k)
  let M := (localPacking (F := F) (radius d k) (2*c)).toReal
  let A : F → Set Ω := fun u => {ω | radius d (k+1) ≤
    dist (tournament (offspring root d c hd hc k u) (offspring_nonempty root d c hd hc)
      (Cparam c * delta d c k) (beats k) ω) truth}
  have hsub : (failure root d c hd hc beats truth k)ᶜ ∩
      failure root d c hd hc beats truth (k+1) ⊆ ⋃ u ∈ P, A u := by
    intro ω hω
    have hnear : dist (traversal root d c hd hc beats k ω) truth ≤ radius d k := by
      exact le_of_not_gt hω.1
    have hparent := traversal_mem root d c hd hc beats hfinite k hk.le ω
    refine Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hparent,hnear⟩,?_⟩⟩
    exact (show radius d (k+1) < dist (traversal root d c hd hc beats (k+1) ω) truth from hω.2).le
  have hsingle : ∀ u ∈ P, μ.real (A u) ≤ M * (4*Real.exp (-t)) := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).1
    have hnear := (Finset.mem_filter.mp hu).2
    rw [dist_comm] at hnear
    obtain ⟨g,hg,hgnear⟩ := offspring_cover root d c hd hc (hfinite k hk) hu' hnear
    have hδ : 0 < delta d c k := div_pos (radius_pos hdpos k) hc
    have hC : 0 < Cparam c := by unfold Cparam; linarith
    have htest' : ∀ f ∈ offspring root d c hd hc k u, Cparam c * delta d c k ≤ dist f g →
        μ.real {ω | ¬ beats k f g ω} ≤ 4*Real.exp (-t) :=
      fun f _ hf => htest f g (by rw [dist_comm]; exact hgnear) hf
    have hbound := tournament_bound μ _ (offspring_nonempty root d c hd hc) hδ hC truth g hg
      (by rw [dist_comm]; exact hgnear) (beats k) hasym (by positivity) htest'
    have hcard := ENNReal.toReal_mono hfin (offspring_card root d c hd hc (hfinite k hk) hu')
    simp only [ENNReal.toReal_natCast] at hcard
    have hA : A u = {ω | (Cparam c+1)*delta d c k ≤ dist
      (tournament (offspring root d c hd hc k u) (offspring_nonempty root d c hd hc)
        (Cparam c * delta d c k) (beats k) ω) truth} := by
      simp [A,scale_relation d c hc k]
    rw [hA]
    exact hbound.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hP := ENNReal.toReal_mono hfin
    (parent_card root d c hd hc (truth := truth) (fun i hi => hfinite i (hi.trans hk)))
  simp only [ENNReal.toReal_natCast] at hP
  calc
    _ ≤ μ.real (⋃ u ∈ P, A u) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ u ∈ P, μ.real (A u) := prob_biUnion_le μ P A
    _ ≤ ∑ _u ∈ P, M*(4*Real.exp (-t)) := Finset.sum_le_sum hsingle
    _ = P.card * (M*(4*Real.exp (-t))) := by simp
    _ ≤ M*(M*(4*Real.exp (-t))) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by simp [M]; ring

/-- Lemma 3.5, the geometric sum of edge lengths. -/
theorem path_bound {J : ℕ} (hfinite : ∀ i < J, stepFinite F d c i)
    (i : ℕ) (hi : i ≤ J) (ω : Ω) :
    dist (traversal root d c hd hc beats i ω) (traversal root d c hd hc beats J ω) ≤
      (2+1/c)*(radius d i - radius d J) := by
  induction J with
  | zero =>
    have hi' : i = 0 := by omega
    subst i
    simp
  | succ J ih =>
    by_cases he : i = J+1
    · subst i; simp
    · have hij : i ≤ J := by omega
      have hprev := ih (fun k hk => hfinite k (by omega)) hij
      have hedge := offspring_edge root d c hd hc (hfinite J (by omega))
        (traversal_mem root d c hd hc beats hfinite J (by omega) ω)
        (tournament_mem _ (offspring_nonempty root d c hd hc) (Cparam c * delta d c J) (beats J) ω)
      calc
        _ ≤ dist (traversal root d c hd hc beats i ω) (traversal root d c hd hc beats J ω) +
            dist (traversal root d c hd hc beats J ω) (traversal root d c hd hc beats (J+1) ω) :=
          dist_triangle _ _ _
        _ ≤ (2+1/c)*(radius d i - radius d J) + radius d J*(1+1/(2*c)) :=
          add_le_add hprev hedge
        _ = _ := by rw [radius_succ]; ring

end Traversal

section Risk

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Equation (B.1), obtained by union-bounding the first transition to failure. -/
theorem first_failure_bound (A : ℕ → Set Ω) (h0 : A 0 = ∅) (J : ℕ) :
    μ.real (A J) ≤ ∑ k ∈ Finset.range J, μ.real ((A k)ᶜ ∩ A (k+1)) := by
  induction J with
  | zero => simp [h0]
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hsub : A (J+1) ⊆ A J ∪ ((A J)ᶜ ∩ A (J+1)) := by
      intro ω hω
      by_cases h : ω ∈ A J
      · exact Or.inl h
      · exact Or.inr ⟨h,hω⟩
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add ih le_rfl))

/-- The entropy inequality absorbs the squared local packing number in B.2. -/
theorem entropy_absorb {M t : ℝ} (hM : 0 < M) (ht : 4*Real.log M < t) :
    4*M^2*Real.exp (-t) ≤ 4*Real.exp (-t/2) := by
  have hh : M^2 ≤ Real.exp (t/2) := by
    calc
      M^2 = Real.exp (2*Real.log M) := by rw [two_mul,Real.exp_add,Real.exp_log hM]; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 4*Real.exp (t/2)*Real.exp (-t) := by gcongr
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2 <;> ring

/-- The geometric-series estimate in (B.2), expressed by induction on the
number of transitions. The exponent quadruples at each preceding level. -/
theorem geometric_failure (A : ℕ → Set Ω) (h0 : A 0 = ∅)
    (t : ℕ → ℝ) (ht : ∀ k, t k = 4*t (k+1)) (K : ℕ)
    (hlog : ∀ k ≤ K, 0 < k → Real.log 2 < t k)
    (hstep : ∀ k < K, μ.real ((A k)ᶜ ∩ A (k+1)) ≤ 4*Real.exp (-t (k+1)/2)) :
    μ.real (A K) ≤ 8*Real.exp (-t K/2) := by
  induction K with
  | zero => rw [h0,measureReal_empty]; positivity
  | succ K ih =>
    have hsub : A (K+1) ⊆ A K ∪ ((A K)ᶜ ∩ A (K+1)) := by
      intro ω hω
      by_cases h : ω ∈ A K
      · exact Or.inl h
      · exact Or.inr ⟨h,hω⟩
    have hprev := ih (fun k hk hpos => hlog k (by omega) hpos)
      (fun k hk => hstep k (by omega))
    have htpos := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans
      (hlog (K+1) le_rfl (by omega))
    have hexp : Real.exp (-t K/2) ≤ (1/2)*Real.exp (-t (K+1)/2) := by
      have hhalf : Real.exp (-Real.log 2) = 1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
      rw [← hhalf,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [ht K,hlog (K+1) le_rfl (by omega)]
    calc
      _ ≤ μ.real (A K) + μ.real ((A K)ᶜ ∩ A (K+1)) :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      _ ≤ 8*Real.exp (-t K/2)+4*Real.exp (-t (K+1)/2) :=
        add_le_add hprev (hstep K (by omega))
      _ ≤ _ := by linarith

/-- For x above the final safe radius, choose a dyadic level between x/2
and x. This is the interpolation step of (B.3). -/
theorem dyadic_bracket {d x : ℝ} (hd : 0 < d) (K : ℕ)
    (hx : radius d K ≤ x) (hxd : x < d) :
    ∃ j, 0 < j ∧ j ≤ K ∧ radius d j ≤ x ∧ x < 2*radius d j := by
  induction K with
  | zero => simp [radius] at hx; linarith
  | succ K ih =>
    by_cases h : radius d K ≤ x
    · obtain ⟨j,hj,hjK,hjle,hjlt⟩ := ih h
      exact ⟨j,hj,by omega,hjle,hjlt⟩
    · refine ⟨K+1,by omega,le_rfl,hx,?_⟩
      rw [radius_succ]
      linarith

/-- Integrate the exponential tail of a bounded nonnegative loss.
This is the layer-cake step (B.4), in the squared-loss variable. -/
theorem integrate_tail (loss : Ω → ℝ) (hm : Measurable loss)
    {B s b : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (hb : 0 < b)
    (hbound : ∀ ω, 0 ≤ loss ω ∧ loss ω ≤ B)
    (htail : ∀ t > s, μ.real {ω | t < loss ω} ≤ 8*Real.exp (-b*t)) :
    (∫ ω, loss ω ∂μ) ≤ s + 8/b := by
  let G : ℝ → ℝ := fun t => if t ≤ s then 1 else 8*Real.exp (-b*t)
  have hGm : Measurable G := Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const (measurable_const.mul ((measurable_const.mul measurable_id).exp))
  have hGpos : ∀ t, 0 ≤ G t := by intro t; unfold G; split <;> positivity
  have hI : Integrable loss μ := (integrable_const B).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hbound ω).1]; exact (hbound ω).2)
  have htail' : ∀ t : ℝ, μ {ω | t < loss ω} ≤ ENNReal.ofReal (G t) := by
    intro t
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    unfold G
    split
    · exact measureReal_le_one
    · exact htail t (by linarith)
  have hsplit : (Ioi (0:ℝ)) = Ioc 0 s ∪ Ioi s := by
    ext x
    simp only [Set.mem_Ioi,Set.mem_Ioc,Set.mem_union]
    constructor
    · intro hx
      by_cases hxs : x ≤ s
      · exact Or.inl ⟨hx,hxs⟩
      · exact Or.inr (lt_of_not_ge hxs)
    · rintro (⟨hx,_⟩ | hx)
      · exact hx
      · exact hs.trans_lt hx
  have hlin : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (G t)) ≤ ENNReal.ofReal (s+8/b) := by
    rw [hsplit,lintegral_union measurableSet_Ioi (by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (not_lt_of_ge hx.2) hy)]
    have h1 : (∫⁻ t in Ioc (0:ℝ) s, ENNReal.ofReal (G t)) = ENNReal.ofReal s := by
      calc
        _ = ∫⁻ _t in Ioc (0:ℝ) s, (1 : ℝ≥0∞) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp [G,ht.2]
        _ = _ := by simp [Real.volume_Ioc,sub_zero]
    have h2 : (∫⁻ t in Ioi s, ENNReal.ofReal (G t)) ≤ ENNReal.ofReal (8/b) := by
      calc
        _ = ∫⁻ t in Ioi s, ENNReal.ofReal (8*Real.exp (-b*t)) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          change s < t at ht
          simp [G,not_le_of_gt ht]
        _ = ENNReal.ofReal (∫ t in Ioi s, 8*Real.exp (-b*t)) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal ((exp_neg_integrableOn_Ioi s hb).const_mul 8)
            (Filter.Eventually.of_forall fun _ => by positivity)
        _ ≤ _ := by
          rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hb)]
          apply ENNReal.ofReal_le_ofReal
          have hexp : Real.exp (-b*s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hpos : 0 ≤ 8/b := by positivity
          calc
            _ = (8/b)*Real.exp (-b*s) := by field_simp
            _ ≤ 8/b := by nlinarith
    rw [h1, ENNReal.ofReal_add hs (by positivity : 0 ≤ 8/b)]
    exact add_le_add le_rfl h2
  have hh : ENNReal.ofReal (∫ ω, loss ω ∂μ) ≤ ENNReal.ofReal (s+8/b) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun ω => (hbound ω).1),
      lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall fun ω => (hbound ω).1) hm.aemeasurable]
    exact (lintegral_mono htail').trans hlin
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ s+8/b)).mp hh

end Risk

section TrimmedMean

/-- The order statistic with zero-based index. -/
def orderStat {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ℝ := v (Tuple.sort v i)

theorem orderStat_mono {m : ℕ} (v : Fin m → ℝ) : Monotone (orderStat v) :=
  Tuple.monotone_sort v

theorem orderStat_neg {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    orderStat (fun j => -v j) i = -orderStat v i.rev := by
  let p : Equiv.Perm (Fin m) := Fin.revPerm.trans (Tuple.sort v)
  have hp : Monotone ((fun j => -v j) ∘ p) := by
    intro x y hxy
    change - orderStat v x.rev ≤ - orderStat v y.rev
    exact neg_le_neg (orderStat_mono v (Fin.rev_le_rev.mpr hxy))
  have he := Tuple.comp_sort_eq_comp_iff_monotone.mpr hp
  have hh := congrFun he i
  exact hh.symm

theorem orderStat_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (v : Fin m → Ω → ℝ) (hv : ∀ i, Measurable (v i)) (i : Fin m) :
    Measurable (fun ω => orderStat (fun j => v j ω) i) := by
  classical
  intro s hs
  let SortedBy : Equiv.Perm (Fin m) → Set Ω :=
    fun p => {ω | Monotone (fun j => v (p j) ω)}
  have hsorted : ∀ p, MeasurableSet (SortedBy p) := by
    intro p
    have he : SortedBy p = ⋂ x : Fin m, ⋂ y : Fin m, ⋂ _ : x ≤ y,
        {ω | v (p x) ω ≤ v (p y) ω} := by
      ext ω
      simp [SortedBy,Monotone]
    rw [he]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
      MeasurableSet.iInter fun _ => measurableSet_le (hv _) (hv _)
  have hEq : (fun ω => orderStat (fun j => v j ω) i) ⁻¹' s =
      ⋃ p : Equiv.Perm (Fin m), SortedBy p ∩ (v (p i) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨Tuple.sort (fun j => v j ω),?_,h⟩
      change Monotone ((fun j => v j ω) ∘ Tuple.sort (fun j => v j ω))
      exact Tuple.monotone_sort _
    · rintro ⟨p,hp,h⟩
      have he := Tuple.comp_sort_eq_comp_iff_monotone.mpr
        (show Monotone ((fun j => v j ω) ∘ p) from hp)
      have hh := congrFun he i
      change v (p i) ω = orderStat (fun j => v j ω) i at hh
      change v (p i) ω ∈ s at h
      rwa [hh] at h
  rw [hEq]
  exact MeasurableSet.iUnion fun p => (hsorted p).inter (hv _ hs)

def clip (lo hi x : ℝ) : ℝ := min hi (max lo x)

theorem clip_neg {lo hi x : ℝ} (h : lo ≤ hi) :
    clip (-hi) (-lo) (-x) = -clip lo hi x := by
  unfold clip
  by_cases hxl : x ≤ lo
  · rw [max_eq_left hxl, min_eq_right h, max_eq_right (by linarith : -hi ≤ -x), min_eq_left (by linarith : -lo ≤ -x)]
  · by_cases hxh : hi ≤ x
    · rw [max_eq_right (by linarith : lo ≤ x),min_eq_left hxh,max_eq_left (by linarith : -x ≤ -hi),min_eq_right (by linarith : -hi ≤ -lo)]
    · rw [max_eq_right (by linarith : lo ≤ x),min_eq_right (by linarith : x ≤ hi),max_eq_right (by linarith : -hi ≤ -x),min_eq_right (by linarith : -x ≤ -lo)]

theorem clip_mono_endpoints {l₁ l₂ h₁ h₂ x : ℝ} (hl : l₁ ≤ l₂) (hh : h₁ ≤ h₂) :
    clip l₁ h₁ x ≤ clip l₂ h₂ x := min_le_min hh (max_le_max hl le_rfl)

/-- Modified trimmed mean (Lemma 3.6). The split is indexed by the disjoint
union of two m-element sets, and k = ceil(ζ*m). Invalid quantile indices
are assigned the constant zero, which is never used in a nonvacuous test. -/
def trimmedMean {m : ℕ} (ζ : ℝ) (v : Fin m ⊕ Fin m → ℝ) : ℝ :=
  let k := ⌈ζ*(m:ℝ)⌉₊
  if h : 0 < k ∧ 2*k ≤ m then
    let lo := orderStat (fun i => v (Sum.inl i)) ⟨k-1,by omega⟩
    let hi := orderStat (fun i => v (Sum.inl i)) ⟨m-k-1,by omega⟩
    (∑ i : Fin m, clip lo hi (v (Sum.inr i))) / m
  else 0

theorem trimmedMean_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (ζ : ℝ) (v : (Fin m ⊕ Fin m) → Ω → ℝ) (hv : ∀ i, Measurable (v i)) :
    Measurable (fun ω => trimmedMean ζ (fun i => v i ω)) := by
  classical
  unfold trimmedMean
  dsimp only
  split
  · rename_i h
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro i _
    exact (orderStat_measurable (fun j => v (Sum.inl j)) (fun j => hv _) _).min
      ((orderStat_measurable (fun j => v (Sum.inl j)) (fun j => hv _) _).max (hv _))
  · exact measurable_const

/-- The sign comparison cannot select both orientations, including ties. -/
theorem trimmedMean_antisymmetric {m : ℕ} (ζ : ℝ) (v : Fin m ⊕ Fin m → ℝ) :
    trimmedMean ζ (fun i => -v i) ≤ -trimmedMean ζ v := by
  classical
  unfold trimmedMean
  dsimp only
  split <;> rename_i h
  · let k := ⌈ζ*(m:ℝ)⌉₊
    change 0 < k ∧ 2*k ≤ m at h
    let a : Fin m := ⟨k-1,by omega⟩
    let b : Fin m := ⟨m-k-1,by omega⟩
    let u : Fin m → ℝ := fun i => v (Sum.inl i)
    change (∑ i : Fin m, clip (orderStat (fun j => -u j) a)
      (orderStat (fun j => -u j) b) (-v (Sum.inr i)))/m ≤
      -((∑ i : Fin m, clip (orderStat u a) (orderStat u b) (v (Sum.inr i)))/m)
    simp_rw [orderStat_neg]
    rw [← neg_div,← Finset.sum_neg_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have hab : a.rev ≥ b.rev := Fin.rev_le_rev.mpr (by change k-1 ≤ m-k-1; omega)
    rw [clip_neg (orderStat_mono u hab)]
    apply neg_le_neg
    apply clip_mono_endpoints
    · apply orderStat_mono
      change k-1 ≤ (b.rev : Fin m).val
      simp [Fin.val_rev,b]; omega
    · apply orderStat_mono
      change m-k-1 ≤ (a.rev : Fin m).val
      simp [Fin.val_rev,a]; omega
  · norm_num

/-- Lemma 3.6, equation (3.6), Lugosi and Mendelson (2021),
"Robust multivariate mean estimation: the optimality of trimmed mean".
The cited result is stated for independent identically distributed scalar
observations and strong adversarial replacement. We use the standard
deviation upper bound v, which may exceed the true standard deviation. -/
axiom lugosi_mendelson_trimmedMean
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A) [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m)
    (Z : A → ℝ) (hZ : Measurable Z) (hZ2 : MemLp Z 2 ν)
    (clean observed : (Fin m ⊕ Fin m) → Ω → ℝ)
    (hclean : iIndepFun clean μ)
    (hident : ∀ i, IdentDistrib (clean i) Z μ ν)
    (hobs : ∀ i, Measurable (observed i))
    (ε ρ ζ v : ℝ) (hε : 0 ≤ ε)
    (hρ : 0 < ρ ∧ ρ < 1) (hρlo : Real.exp (-(2*(m:ℝ))/2)/4 ≤ ρ)
    (hζ : ζ = 8*ε + 24*Real.log (4/ρ)/(2*(m:ℝ))) (hζlt : ζ < 1/4)
    (hk : 0 < ⌈ζ*(m:ℝ)⌉₊ ∧ 2*⌈ζ*(m:ℝ)⌉₊ ≤ m)
    (hcorrupt : ∀ᵐ ω ∂μ, (((Finset.univ : Finset (Fin m ⊕ Fin m)).filter
      (fun i => observed i ω ≠ clean i ω)).card : ℝ) ≤ ε*(2*(m:ℝ)))
    (hv : 0 ≤ v) (hvar : (∫ a, (Z a - ∫ z, Z z ∂ν)^2 ∂ν) ≤ v^2) :
    μ.real {ω | 10*Real.sqrt ζ*v <
      |trimmedMean ζ (fun i => observed i ω) - ∫ a, Z a ∂ν|} ≤
      4*Real.exp (-ζ*(2*(m:ℝ))/24)

end TrimmedMean

section MainRisk

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def safeLevel (d q ε : ℝ) (J : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k = 0 ∨ ε ≤ etaSq d q k) J

theorem safeLevel_le (d q ε : ℝ) (J : ℕ) : safeLevel d q ε J ≤ J :=
  Nat.findGreatest_le _

theorem safeLevel_spec (d q ε : ℝ) (J : ℕ) :
    safeLevel d q ε J = 0 ∨ ε ≤ etaSq d q (safeLevel d q ε J) :=
  Nat.findGreatest_spec (P := fun k => k = 0 ∨ ε ≤ etaSq d q k) (Nat.zero_le J) (Or.inl rfl)

theorem safeLevel_rate (d q ε : ℝ) (J : ℕ) (hε : 0 ≤ ε) :
    etaSq d q (safeLevel d q ε J) ≤ 4*max (etaSq d q J) ε := by
  let K := safeLevel d q ε J
  by_cases he : K = J
  · change etaSq d q K ≤ _
    rw [he]
    have hle := le_max_left (etaSq d q J) ε
    linarith [hε.trans (le_max_right (etaSq d q J) ε)]
  · have hK := safeLevel_le d q ε J
    have hlt : K < J := lt_of_le_of_ne hK he
    have hfail : ¬ ε ≤ etaSq d q (K+1) := by
      intro h
      have hh := Nat.le_findGreatest (P := fun k => k = 0 ∨ ε ≤ etaSq d q k)
        (show K+1 ≤ J by omega) (Or.inr h)
      change K+1 ≤ K at hh
      omega
    change etaSq d q K ≤ _
    have hη := etaSq_succ d q K
    linarith [lt_of_not_ge hfail,le_max_right (etaSq d q J) ε]

set_option maxHeartbeats 1000000 in
/-- The abstract probabilistic part of Theorem 3.11, discharged below
by the normalized regression loss and the trimmed-mean test. -/
theorem traversal_risk (root truth : F) (d c q n ε : ℝ)
    (hd : 0 < d) (hc : 8 ≤ c) (hq : 0 < q) (hn : 0 < n)
    (hε : 0 ≤ ε) (hdiam : ∀ f g : F, dist f g ≤ d)
    (beats : ℕ → F → F → Ω → Prop)
    (hmeas : ∀ k f g, MeasurableSet {ω | beats k f g ω})
    (hasym : ∀ k ω f g, beats k f g ω → ¬ beats k g f ω)
    (htest : ∀ k f g, ε ≤ etaSq d q (k+1) →
      dist g truth ≤ delta d c k → Cparam c * delta d c k ≤ dist f g →
      μ.real {ω | ¬ beats k f g ω} ≤ 4*Real.exp (-n*etaSq d q (k+1))) :
    (∫ ω, dist (traversal root d c hd.le (by linarith : 0 < c) beats
      (stop F d c q n) ω) truth ^ 2 ∂μ) ≤
      max 1 (4*(3+1/c)^2*(1+64/Real.log 2)/q) *
        min (max (etaSq d q (stop F d c q n)) ε) (d^2) := by
  classical
  have hp : 0 < c := by linarith
  let J := stop F d c q n
  let K := safeLevel d q ε J
  let e : Ω → ℝ := fun ω => dist (traversal root d c hd.le hp beats J ω) truth
  let B : ℝ := 3+1/c
  let R : ℝ := max (etaSq d q J) ε
  let D : ℝ := 4*B^2*(1+64/Real.log 2)/q
  have hB : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ 1/c by positivity]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJfinite : ∀ k < J, stepFinite F d c k :=
    fun k hk => good_step_finite hd.le hp (stop_good hk)
  have hKJ : K ≤ J := safeLevel_le d q ε J
  have hKsafe : ∀ k < K, ε ≤ etaSq d q (k+1) := by
    intro k hk
    rcases safeLevel_spec d q ε J with hz | he
    · change K = 0 at hz; omega
    · exact he.trans (etaSq_antitone hd.le hq.le (show k+1 ≤ K by omega))
  have hA : ∀ j ≤ K,
      μ.real (failure root d c hd.le hp beats truth j) ≤
        8*Real.exp (-n*etaSq d q j/2) := by
    intro j hj
    rw [neg_mul]
    apply geometric_failure μ (failure root d c hd.le hp beats truth)
      (failure_zero root d c hd.le hp beats truth hdiam) (fun i => n*etaSq d q i)
    · intro i
      rw [etaSq_succ]; ring
    · intro i hi hip
      obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
      exact (stop_good (F := F) (d := d) (c := c) (q := q) (n := n)
        (show k < J by omega)).2.2
    · intro k hk
      have hgood := stop_good (F := F) (d := d) (c := c) (q := q) (n := n)
        (show k < J by omega)
      have hstep := oneStep μ root d c hd.le hp beats truth hc (show k < J by omega)
        hJfinite hgood.1 hd (n*etaSq d q (k+1)) (hasym k)
        (fun f g hg hf => by simpa [neg_mul] using htest k f g (hKsafe k (by omega)) hg hf)
      haveI : Nonempty F := ⟨root⟩
      have hM : 0 < (localPacking (F := F) (radius d k) (2*c)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one
          (localPacking_one (radius_nonneg hd.le k)))) hgood.1
      exact hstep.trans (entropy_absorb hM hgood.2.1)
  have htail : ∀ x ≥ radius d K, μ.real {ω | B*x < e ω} ≤
      8*Real.exp (-(n*q*x^2)/8) := by
    intro x hx
    by_cases hxd : d ≤ x
    · have hempty : {ω | B*x < e ω} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_lt]
        calc
          e ω ≤ d := hdiam _ _
          _ ≤ x := hxd
          _ ≤ B*x := by nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith) (show 0 ≤ x by linarith)]
      rw [hempty,measureReal_empty]; positivity
    · obtain ⟨j,hj,hjK,hjx,hxj⟩ := dyadic_bracket hd K hx (lt_of_not_ge hxd)
      have hsub : {ω | B*x < e ω} ⊆ failure root d c hd.le hp beats truth j := by
        intro ω hω
        by_contra hfail
        have hnear : dist (traversal root d c hd.le hp beats j ω) truth ≤ radius d j :=
          le_of_not_gt hfail
        have hpath := path_bound root d c hd.le hp beats hJfinite j (hjK.trans hKJ) ω
        have htriangle : e ω ≤
          dist (traversal root d c hd.le hp beats j ω) (traversal root d c hd.le hp beats J ω) +
          dist (traversal root d c hd.le hp beats j ω) truth := by
          dsimp [e]
          rw [dist_comm (traversal root d c hd.le hp beats j ω)]
          exact dist_triangle _ _ _
        have hh : e ω ≤ B * radius d j := by
          dsimp [B]
          nlinarith [radius_nonneg hd.le J,mul_nonneg (show 0 ≤ 2+1/c by positivity) (radius_nonneg hd.le J)]
        have hω' : B*x < e ω := hω
        exact (not_lt_of_ge (hh.trans (mul_le_mul_of_nonneg_left hjx (by linarith)))) hω'
      calc
        _ ≤ μ.real (failure root d c hd.le hp beats truth j) := measureReal_mono hsub (measure_ne_top μ _)
        _ ≤ 8*Real.exp (-n*etaSq d q j/2) := hA j hjK
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          have hr := radius_pos hd j
          have hxpos := (radius_pos hd K).le.trans hx
          have hsq : x^2 ≤ 4*(radius d j)^2 := by nlinarith
          unfold etaSq
          nlinarith [mul_nonneg (mul_nonneg hn.le hq.le) (show 0 ≤ 4*(radius d j)^2-x^2 by linarith)]
  letI : MeasurableSpace F := ⊤
  have hem : Measurable e := by
    have hmeas' := traversal_measurable root d c hd.le hp beats hmeas J hJfinite J le_rfl
    exact (Measurable.of_discrete : Measurable (fun f : F => dist f truth)).comp hmeas'
  have hbound : ∀ ω, 0 ≤ e ω^2 ∧ e ω^2 ≤ d^2 := fun ω =>
    ⟨sq_nonneg _,by have hh : 0 ≤ e ω := dist_nonneg; have hh' : e ω ≤ d := hdiam _ _; nlinarith⟩
  have hint : Integrable (fun ω => e ω^2) μ :=
    (integrable_const (d^2)).mono' (hem.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hbound ω).1]; exact (hbound ω).2)
  have hdiamrisk : (∫ ω, e ω^2 ∂μ) ≤ d^2 := by
    have hh := integral_mono hint (integrable_const (d^2)) (fun ω => (hbound ω).2)
    simpa [integral_const,probReal_univ] using hh
  have hcut : etaSq d q K ≤ 4*R := safeLevel_rate d q ε J hε
  have hrisk : (∫ ω, e ω^2 ∂μ) ≤ D*R := by
    have hqrel : etaSq d q K = q*(radius d K)^2 := rfl
    have hDpos : 0 ≤ B^2*(1+64/Real.log 2) := by positivity
    have hcr : (radius d K)^2 ≤ 4*R/q := by
      apply (le_div_iff₀ hq).2
      rw [hqrel] at hcut
      linarith
    have hresult : (∫ ω, e ω^2 ∂μ) ≤ B^2*(1+64/Real.log 2)*(radius d K)^2 := by
      by_cases hz : K = 0
      · have hr : radius d K = d := by simp [hz,radius]
        rw [hr]
        calc
          _ ≤ d^2 := hdiamrisk
          _ ≤ _ := by
            have h1 : 1 ≤ B^2 := by nlinarith
            have h2 : 1 ≤ 1+64/Real.log 2 := by linarith [show 0 ≤ 64/Real.log 2 by positivity]
            have hh : 1 ≤ B^2*(1+64/Real.log 2) := by nlinarith [mul_nonneg (show 0 ≤ B^2-1 by linarith) (show 0 ≤ 64/Real.log 2 by positivity)]
            nlinarith [mul_nonneg (show 0 ≤ B^2*(1+64/Real.log 2)-1 by linarith) (sq_nonneg d)]
      · have hKpos : 0 < K := Nat.pos_of_ne_zero hz
        have ht := (stop_good (F := F) (d := d) (c := c) (q := q) (n := n)
          (show K-1 < J by omega)).2.2
        have ht' : Real.log 2 < n*q*(radius d K)^2 := by
          have he : K-1+1 = K := by omega
          rw [he,etaSq] at ht
          nlinarith
        have hx : ∀ t > (B*radius d K)^2,
            μ.real {ω | t < e ω^2} ≤ 8*Real.exp (-(n*q/(8*B^2))*t) := by
          intro t ht
          have htp : 0 < t := (sq_nonneg _).trans_lt ht
          let x := Real.sqrt t / B
          have hBp : 0 < B := by linarith
          have hxsq : (B*x)^2 = t := by
            dsimp [x]
            rw [show B*(Real.sqrt t/B) = Real.sqrt t by field_simp,Real.sq_sqrt htp.le]
          have hxpos : 0 ≤ x := by dsimp [x]; positivity
          have hxle : radius d K ≤ x := by
            by_contra! h
            have hh : B*x < B*radius d K := mul_lt_mul_of_pos_left h hBp
            nlinarith [mul_nonneg hBp.le hxpos,mul_nonneg hBp.le (radius_nonneg hd.le K)]
          have hset : {ω | t < e ω^2} ⊆ {ω | B*x < e ω} := by
            intro ω hw
            change t < e ω^2 at hw
            change B*x < e ω
            by_contra! h
            nlinarith [show 0 ≤ e ω from dist_nonneg,mul_nonneg hBp.le hxpos]
          calc
            _ ≤ μ.real {ω | B*x < e ω} := measureReal_mono hset (measure_ne_top μ _)
            _ ≤ 8*Real.exp (-(n*q*x^2)/8) := htail x hxle
            _ = _ := by
              rw [← hxsq]
              congr 2
              field_simp
              <;> ring
        have hInt := integrate_tail μ (fun ω => e ω^2) (hem.pow_const 2)
          (sq_nonneg d) (sq_nonneg (B*radius d K)) (by positivity : 0 < n*q/(8*B^2))
          hbound hx
        calc
          _ ≤ (B*radius d K)^2+8/(n*q/(8*B^2)) := hInt
          _ = B^2*((radius d K)^2+64/(n*q)) := by field_simp; ring
          _ ≤ _ := by
            have hh : 64/(n*q) ≤ 64/Real.log 2*(radius d K)^2 := by
              apply (div_le_iff₀ (mul_pos hn hq)).2
              have hdiv : Real.log 2 * (64/Real.log 2) = 64 := by field_simp
              nlinarith [mul_nonneg (show 0 ≤ 64/Real.log 2 by positivity) (show 0 ≤ n*q*(radius d K)^2-Real.log 2 by linarith)]
            nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ 64/Real.log 2*(radius d K)^2-64/(n*q) by linarith)]
    calc
      _ ≤ B^2*(1+64/Real.log 2)*(radius d K)^2 := hresult
      _ ≤ B^2*(1+64/Real.log 2)*(4*R/q) := mul_le_mul_of_nonneg_left hcr hDpos
      _ = D*R := by dsimp [D]; ring
  change (∫ ω, e ω^2 ∂μ) ≤ max 1 D * min R (d^2)
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ max 1 D)]
  exact le_min (hrisk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hε.trans (le_max_right _ _))))
    (hdiamrisk.trans (by nlinarith [mul_nonneg (show 0 ≤ max 1 D-1 by linarith [le_max_left (1:ℝ) D]) (sq_nonneg d)]))

end MainRisk

section Regression

variable {X : Type*} [MeasurableSpace X]

/-- A class of measurable L² functions with the pseudometric (1.2).
Labels can also be distinct representatives of the same a.e. function. -/
structure RegressionClass (P : Measure X) (F : Type*) [PseudoMetricSpace F] where
  eval : F → X → ℝ
  measurable_eval : ∀ f, Measurable (eval f)
  square_integrable : ∀ f, MemLp (eval f) 2 P
  distance_sq : ∀ f g, dist f g ^ 2 = ∫ x, (eval f x - eval g x)^2 ∂P
  star : ∃ center : F, ∀ f : F, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ h : F, ∀ x, eval h x = (1-t)*eval center x + t*eval f x

/-- Canonical pseudometric and regression class for an actual set of
pointwise measurable square-integrable functions. Thus the metric identity
in RegressionClass is a representation of (1.2). -/
def classMetric (P : Measure X) (A : Set (X → ℝ)) (hLp : ∀ f ∈ A, MemLp f 2 P) :
    PseudoMetricSpace A :=
  PseudoMetricSpace.induced (fun f : A => (hLp f f.property).toLp (f : X → ℝ)) inferInstance

theorem classMetric_distance_sq (P : Measure X) (A : Set (X → ℝ))
    (hLp : ∀ f ∈ A, MemLp f 2 P) (f g : A) :
    letI := classMetric P A hLp
    dist f g ^2 = ∫ x, ((f : X → ℝ) x-(g : X → ℝ) x)^2 ∂P := by
  letI := classMetric P A hLp
  let hf := hLp f f.property
  let hg := hLp g g.property
  change dist (hf.toLp (f : X → ℝ)) (hg.toLp (g : X → ℝ))^2 = _
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,← MemLp.toLp_sub hf hg,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (hf.sub hg)] with x hx
  rw [hx]
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; rfl

def classOfSet (P : Measure X) (A : Set (X → ℝ))
    (hM : ∀ f ∈ A, Measurable f) (hLp : ∀ f ∈ A, MemLp f 2 P)
    (hstar : ∃ center ∈ A, ∀ f ∈ A, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun x => (1-t)*center x+t*f x) ∈ A) :
    letI := classMetric P A hLp
    RegressionClass P A := by
  letI := classMetric P A hLp
  refine ⟨Subtype.val,fun f => hM f f.property,fun f => hLp f f.property,
    classMetric_distance_sq P A hLp,?_⟩
  obtain ⟨center,hcenter,hs⟩ := hstar
  exact ⟨⟨center,hcenter⟩,fun f t ht ht1 =>
    ⟨⟨_,hs f f.property t ht ht1⟩,fun _ => rfl⟩⟩

/-- Condition (3.1), including finiteness of the stated moments. -/
def Bernstein {P : Measure X} (G : RegressionClass P F) (L : ℝ) : Prop :=
  ∀ f g : F, ∀ q : ℕ, 2 ≤ q →
    Integrable (fun x => |G.eval f x - G.eval g x|^(2*q)) P ∧
    (∫ x, |G.eval f x - G.eval g x|^(2*q) ∂P) ≤
      ((q.factorial : ℝ)/2)*L^(q-1)*dist f g^2

theorem RegressionClass.starContract {P : Measure X} (G : RegressionClass P F) :
    StarContract F := by
  classical
  intro t ht ht1
  obtain ⟨center,hcenter⟩ := G.star
  let T : F → F := fun f => Classical.choose (hcenter f t ht.le ht1)
  refine ⟨T,fun f g => ?_⟩
  have he : ∀ f x, G.eval (T f) x = (1-t)*G.eval center x+t*G.eval f x :=
    fun f => Classical.choose_spec (hcenter f t ht.le ht1)
  have hs : dist (T f) (T g)^2 = (t*dist f g)^2 := by
    rw [G.distance_sq (T f) (T g)]
    have he' : (fun x => (G.eval (T f) x-G.eval (T g) x)^2) =
      fun x => t^2*(G.eval f x-G.eval g x)^2 := by
      funext x
      rw [he f x, he g x]; ring
    rw [he',integral_const_mul,← G.distance_sq]
    ring
  nlinarith [dist_nonneg (x := T f) (y := T g),mul_nonneg ht.le (dist_nonneg (x := f) (y := g))]

theorem fourth_moment {P : Measure X} (G : RegressionClass P F) {L : ℝ}
    (h : Bernstein G L) (f g : F) :
    Integrable (fun x => (G.eval f x-G.eval g x)^4) P ∧
      (∫ x, (G.eval f x-G.eval g x)^4 ∂P) ≤ L*dist f g^2 := by
  have hh := h f g 2 (by omega)
  have he : ∀ x : ℝ, |x|^4 = x^4 := by
    intro x; rcases le_total 0 x with hx | hx
    · simp [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]; ring
  norm_num [he] at hh
  exact hh

/-- Cauchy--Schwarz in the form used in Appendix B.2. -/
theorem cauchy_squares {A : Type*} [MeasurableSpace A] {P : Measure A}
    (u v : A → ℝ) (hu : Measurable u) (hv : Measurable v)
    (hu4 : Integrable (fun a => u a^4) P) (hv4 : Integrable (fun a => v a^4) P) :
    Integrable (fun a => u a^2*v a^2) P ∧
    (∫ a, u a^2*v a^2 ∂P) ≤
      Real.sqrt (∫ a, u a^4 ∂P) * Real.sqrt (∫ a, v a^4 ∂P) := by
  have hu2 : MemLp (fun a => u a^2) 2 P :=
    (memLp_two_iff_integrable_sq (hu.pow_const 2).aestronglyMeasurable).2
      (hu4.congr (Filter.Eventually.of_forall fun a => by ring))
  have hv2 : MemLp (fun a => v a^2) 2 P :=
    (memLp_two_iff_integrable_sq (hv.pow_const 2).aestronglyMeasurable).2
      (hv4.congr (Filter.Eventually.of_forall fun a => by ring))
  refine ⟨hu2.integrable_mul hv2,?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun a => u a^2) (g := fun a => v a^2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (by simpa using hu2) (by simpa using hv2)
  have hu' : (fun a => (u a^2)^((2:ℝ))) = fun a => u a^4 := by
    funext a; rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast]; ring
  have hv' : (fun a => (v a^2)^((2:ℝ))) = fun a => v a^4 := by
    funext a; rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast]; ring
  rw [hu',hv',← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at h
  exact h

theorem fourth_sqrt_le {P : Measure X} (G : RegressionClass P F) {L : ℝ}
    (hL : 0 ≤ L) (h : Bernstein G L) (f g : F) :
    Real.sqrt (∫ x, (G.eval f x-G.eval g x)^4 ∂P) ≤ Real.sqrt L*dist f g := by
  calc
    _ ≤ Real.sqrt (L*dist f g^2) := Real.sqrt_le_sqrt (fourth_moment G h f g).2
    _ = _ := by rw [Real.sqrt_mul hL,Real.sqrt_sq_eq_abs,abs_of_nonneg dist_nonneg]

theorem distance_le_L {P : Measure X} [IsProbabilityMeasure P] (G : RegressionClass P F)
    {L : ℝ} (hL : 0 ≤ L) (h : Bernstein G L) (f g : F) :
    dist f g ^ 2 ≤ L := by
  have hcs := (cauchy_squares (fun x => G.eval f x-G.eval g x) (fun _ => 1)
    ((G.measurable_eval f).sub (G.measurable_eval g)) measurable_const
    (fourth_moment G h f g).1 (by simpa using (integrable_const (μ := P) (1:ℝ)))).2
  simp only [one_pow,mul_one,integral_const,probReal_univ,one_smul,Real.sqrt_one,mul_one] at hcs
  rw [← G.distance_sq] at hcs
  have hh := hcs.trans (fourth_sqrt_le G hL h f g)
  by_cases hz : dist f g = 0
  · simp [hz,hL]
  · have hd : 0 < dist f g := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
    have hle : dist f g ≤ Real.sqrt L := by
      by_contra! hn
      have hh' := mul_pos (sub_pos.mpr hn) hd
      nlinarith
    nlinarith [Real.sq_sqrt hL,Real.sqrt_nonneg L]

/-- The sigma algebra generated by the design coordinate. -/
def designSigma (X : Type*) [MeasurableSpace X] : MeasurableSpace (X × ℝ) :=
  MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›

theorem designSigma_le : designSigma X ≤ (inferInstance : MeasurableSpace (X × ℝ)) :=
  measurable_fst.comap_le

/-- Conditional mean zero and conditional second moment at most σ² (3.2).
The joint measure is on the uncontaminated covariate and noise. -/
structure NoiseCondition (ν : Measure (X × ℝ)) (σ : ℝ) : Prop where
  square_integrable : MemLp Prod.snd 2 ν
  mean_zero : ν[Prod.snd | designSigma X] =ᵐ[ν] 0
  second_le : ∀ᵐ z ∂ν, ν[(fun z => z.2^2) | designSigma X] z ≤ σ^2

/-- Conditional mean zero kills an integrable design multiplier. -/
theorem noise_mul_mean_zero (ν : Measure (X × ℝ)) [IsProbabilityMeasure ν]
    {σ : ℝ} (hnoise : NoiseCondition ν σ) (w : X → ℝ) (hw : Measurable w)
    (hint : Integrable (fun z : X × ℝ => w z.1*z.2) ν) :
    (∫ z, w z.1*z.2 ∂ν) = 0 := by
  have hm : StronglyMeasurable[designSigma X] (fun z : X × ℝ => w z.1) :=
    (hw.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hf : Integrable (Prod.snd : X × ℝ → ℝ) ν :=
    hnoise.square_integrable.integrable (by norm_num)
  have he := condExp_mul_of_stronglyMeasurable_left (μ := ν) (g := Prod.snd) hm hint hf
  rw [← integral_condExp (f := fun z : X × ℝ => w z.1*z.2) (designSigma_le (X := X))]
  calc
    _ = ∫ z : X × ℝ, w z.1 * ν[Prod.snd | designSigma X] z ∂ν :=
      integral_congr_ae he
    _ = 0 := by
      have hh : (fun z : X × ℝ => w z.1 * ν[Prod.snd | designSigma X] z) =ᵐ[ν] (fun _ => 0) := by
        filter_upwards [hnoise.mean_zero] with z hz
        simp [hz]
      rw [integral_congr_ae hh,integral_zero]

/-- (3.2) gives domination of the noise-square weighted design law. -/
theorem noise_weighted_measure (ν : Measure (X × ℝ)) [IsProbabilityMeasure ν]
    {σ : ℝ} (hnoise : NoiseCondition ν σ) :
    (ν.withDensity (fun z => ENNReal.ofReal (z.2^2))).map Prod.fst ≤
      ENNReal.ofReal (σ^2) • ν.map Prod.fst := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),
    Measure.smul_apply,Measure.map_apply measurable_fst hs]
  let t : Set (X × ℝ) := Prod.fst ⁻¹' s
  have ht : MeasurableSet[designSigma X] t := (comap_measurable Prod.fst) hs
  have hi := hnoise.square_integrable.integrable_sq
  have hcond := setIntegral_condExp (designSigma_le (X := X)) hi ht
  have hh : (∫ z in t, (z.2)^2 ∂ν) ≤ ∫ _z in t, σ^2 ∂ν := by
    rw [← hcond]
    apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
    exact ae_restrict_of_ae hnoise.second_le
  have hh' := ENNReal.ofReal_le_ofReal hh
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),integral_const,smul_eq_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (ν.restrict t).real univ)] at hh'
  rw [Measure.real,Measure.restrict_apply_univ,ENNReal.ofReal_toReal (measure_ne_top ν t),mul_comm] at hh'
  exact hh'

/-- The product second moment from (3.2), with integrability proved as well. -/
theorem noise_product_sq (ν : Measure (X × ℝ)) [IsProbabilityMeasure ν]
    {P : Measure X} (hP : ν.map Prod.fst = P) {σ : ℝ}
    (hnoise : NoiseCondition ν σ) (u : X → ℝ) (hu : Measurable u) (hu2 : MemLp u 2 P) :
    MemLp (fun z : X × ℝ => u z.1*z.2) 2 ν ∧
      (∫ z : X × ℝ, (u z.1*z.2)^2 ∂ν) ≤ σ^2*(∫ x, u x^2 ∂P) := by
  let D : X × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (z.2^2)
  let W : X → ℝ≥0∞ := fun x => ENNReal.ofReal (u x^2)
  have hDm : Measurable D := (measurable_snd.pow_const 2).ennreal_ofReal
  have hWm : Measurable W := (hu.pow_const 2).ennreal_ofReal
  have hdom := noise_weighted_measure ν hnoise
  rw [hP] at hdom
  have hlin : (∫⁻ z : X × ℝ, ENNReal.ofReal ((u z.1*z.2)^2) ∂ν) ≤
      ENNReal.ofReal (σ^2*(∫ x, u x^2 ∂P)) := by
    calc
      _ = ∫⁻ z, (D z)*(W z.1) ∂ν := by
        apply lintegral_congr
        intro z
        simp only [D,W,← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
      _ = ∫⁻ z, W z.1 ∂ν.withDensity D := by
        symm
        exact lintegral_withDensity_eq_lintegral_mul ν hDm (hWm.comp measurable_fst)
      _ = ∫⁻ x, W x ∂(ν.withDensity D).map Prod.fst := by rw [lintegral_map hWm measurable_fst]
      _ ≤ ∫⁻ x, W x ∂(ENNReal.ofReal (σ^2) • P) := lintegral_mono' hdom le_rfl
      _ = _ := by
        rw [lintegral_smul_measure]
        change ENNReal.ofReal (σ^2) * (∫⁻ x, ENNReal.ofReal (u x^2) ∂P) = _
        rw [← ofReal_integral_eq_lintegral_ofReal hu2.integrable_sq
          (Filter.Eventually.of_forall fun _ => sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)]
  have hm : Measurable (fun z : X × ℝ => u z.1*z.2) :=
    (hu.comp measurable_fst).mul measurable_snd
  have hi : Integrable (fun z : X × ℝ => (u z.1*z.2)^2) ν := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    have he : ∀ z : X × ℝ, |(u z.1*z.2)^2| = (u z.1*z.2)^2 :=
      fun z => abs_of_nonneg (sq_nonneg _)
    simp_rw [he]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))).mp hlin

end Regression

section NormalizedLoss

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
variable (G : RegressionClass P F) (ν : Measure (X × ℝ)) [IsProbabilityMeasure ν]

/-- Equation (3.7) on a covariate--response pair. -/
def normalizedLoss (f g : F) (z : X × ℝ) : ℝ :=
  ((z.2-G.eval f z.1)^2-(z.2-G.eval g z.1)^2)/dist f g

theorem normalizedLoss_measurable (f g : F) : Measurable (normalizedLoss G f g) := by
  unfold normalizedLoss
  exact (((measurable_snd.sub ((G.measurable_eval f).comp measurable_fst)).pow_const 2).sub
    ((measurable_snd.sub ((G.measurable_eval g).comp measurable_fst)).pow_const 2)).div_const _

theorem normalizedLoss_neg (f g : F) (z : X × ℝ) :
    normalizedLoss G g f z = -normalizedLoss G f g z := by
  unfold normalizedLoss
  rw [dist_comm g f]; ring

def cleanResponse (truth : F) (z : X × ℝ) : X × ℝ := (z.1,G.eval truth z.1+z.2)

theorem cleanResponse_measurable (truth : F) : Measurable (cleanResponse G truth) :=
  measurable_fst.prodMk ((G.measurable_eval truth).comp measurable_fst |>.add measurable_snd)

def cleanLoss (truth f g : F) (z : X × ℝ) : ℝ := normalizedLoss G f g (cleanResponse G truth z)

theorem cleanLoss_measurable (truth f g : F) : Measurable (cleanLoss G truth f g) :=
  (normalizedLoss_measurable G f g).comp (cleanResponse_measurable G truth)

/-- Cauchy-Schwarz and the fourth moment part of (3.1), applied to two
increments. -/
theorem increment_product (L : ℝ) (hL : 0 ≤ L) (hBern : Bernstein G L)
    (f₁ g₁ f₂ g₂ : F) :
    Integrable (fun x => (G.eval f₁ x-G.eval g₁ x)^2*(G.eval f₂ x-G.eval g₂ x)^2) P ∧
      (∫ x, (G.eval f₁ x-G.eval g₁ x)^2*(G.eval f₂ x-G.eval g₂ x)^2 ∂P) ≤
      L*dist f₁ g₁*dist f₂ g₂ := by
  have hh := cauchy_squares _ _ ((G.measurable_eval f₁).sub (G.measurable_eval g₁))
    ((G.measurable_eval f₂).sub (G.measurable_eval g₂))
    (fourth_moment G hBern f₁ g₁).1 (fourth_moment G hBern f₂ g₂).1
  refine ⟨hh.1,hh.2.trans ?_⟩
  calc
    _ ≤ (Real.sqrt L*dist f₁ g₁)*(Real.sqrt L*dist f₂ g₂) :=
      mul_le_mul (fourth_sqrt_le G hL hBern _ _) (fourth_sqrt_le G hL hBern _ _)
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      have hs := Real.sq_sqrt hL
      calc
        _ = (Real.sqrt L)^2*dist f₁ g₁*dist f₂ g₂ := by ring
        _ = _ := by rw [hs]

/-- The design part of the loss difference. -/
def designPart (truth f g : F) (x : X) : ℝ :=
  (G.eval g x-G.eval f x) * ((G.eval truth x-G.eval f x)+(G.eval truth x-G.eval g x))

theorem designPart_measurable (truth f g : F) : Measurable (designPart G truth f g) := by
  unfold designPart
  exact ((G.measurable_eval g).sub (G.measurable_eval f)).mul
    (((G.measurable_eval truth).sub (G.measurable_eval f)).add
      ((G.measurable_eval truth).sub (G.measurable_eval g)))

theorem designPart_sq (L : ℝ) (hL : 0 ≤ L) (hBern : Bernstein G L) (truth f g : F) :
    MemLp (designPart G truth f g) 2 P ∧
      (∫ x, (designPart G truth f g x)^2 ∂P) ≤
        2*L*dist f g*(dist truth f+dist truth g) := by
  let u : X → ℝ := fun x => G.eval g x-G.eval f x
  let v : X → ℝ := fun x => G.eval truth x-G.eval f x
  let w : X → ℝ := fun x => G.eval truth x-G.eval g x
  have h₁ := increment_product G L hL hBern g f truth f
  have h₂ := increment_product G L hL hBern g f truth g
  have hupper : ∀ x : X, (designPart G truth f g x)^2 ≤ 2*(u x)^2*(v x)^2+2*(u x)^2*(w x)^2 := by
    intro x
    dsimp [designPart,u,v,w]
    nlinarith [sq_nonneg ((G.eval g x-G.eval f x)*((G.eval truth x-G.eval f x)-(G.eval truth x-G.eval g x)))]
  have hupperI : Integrable (fun x => 2*(u x)^2*(v x)^2+2*(u x)^2*(w x)^2) P := by
    convert (h₁.1.const_mul 2).add (h₂.1.const_mul 2) using 1
    funext x; dsimp [u,v,w]; ring
  have hI : Integrable (fun x => (designPart G truth f g x)^2) P :=
    hupperI.mono' ((designPart_measurable G truth f g).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hupper x)
  refine ⟨(memLp_two_iff_integrable_sq (designPart_measurable G truth f g).aestronglyMeasurable).2 hI,?_⟩
  calc
    _ ≤ ∫ x, 2*(u x)^2*(v x)^2+2*(u x)^2*(w x)^2 ∂P := integral_mono hI hupperI hupper
    _ = 2*(∫ x, (u x)^2*(v x)^2 ∂P)+2*(∫ x, (u x)^2*(w x)^2 ∂P) := by
      have he : (fun x => 2*(u x)^2*(v x)^2+2*(u x)^2*(w x)^2) =
        fun x => 2*((u x)^2*(v x)^2)+2*((u x)^2*(w x)^2) := by funext x; ring
      rw [he,integral_add (h₁.1.const_mul 2) (h₂.1.const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ _ := by
      have hh₁ := h₁.2
      have hh₂ := h₂.2
      change (∫ x, (u x)^2*(v x)^2 ∂P) ≤ L*dist g f*dist truth f at hh₁
      change (∫ x, (u x)^2*(w x)^2 ∂P) ≤ L*dist g f*dist truth g at hh₂
      rw [dist_comm g f] at hh₁ hh₂
      nlinarith

set_option maxHeartbeats 1000000 in
/-- Lemma 3.7's mean and variance computation, Appendix B.2.
The cross term vanishes because the noise has conditional mean zero. -/
theorem normalized_moments (hP : ν.map Prod.fst = P) (L σ : ℝ)
    (hL : 0 ≤ L) (hBern : Bernstein G L) (hnoise : NoiseCondition ν σ)
    (truth f g : F) {δ C : ℝ} (hδ : 0 < δ) (hC : 3 ≤ C)
    (hnear : dist g truth ≤ δ) (hfar : C*δ ≤ dist f g) :
    MemLp (cleanLoss G truth f g) 2 ν ∧
    (∫ z, cleanLoss G truth f g z ∂ν) =
      (dist truth f^2-dist truth g^2)/dist f g ∧
    (∫ z, (cleanLoss G truth f g z-∫ a, cleanLoss G truth f g a ∂ν)^2 ∂ν) ≤
      4*(L+σ^2) := by
  let D := dist f g
  have hD : 0 < D := (mul_pos (by linarith : 0 < C) hδ).trans_le hfar
  let u : X → ℝ := fun x => G.eval g x-G.eval f x
  let A : X × ℝ → ℝ := designPart G truth f g ∘ Prod.fst
  let B : X × ℝ → ℝ := fun z => 2*(u z.1*z.2)
  let Z := cleanLoss G truth f g
  have hu : Measurable u := (G.measurable_eval g).sub (G.measurable_eval f)
  have hu2 : MemLp u 2 P := (G.square_integrable g).sub (G.square_integrable f)
  have hA' := designPart_sq G L hL hBern truth f g
  have hAm : MemLp (designPart G truth f g) 2 (ν.map Prod.fst) := by
    simpa only [hP] using hA'.1
  have hA : MemLp A 2 ν := hAm.comp_of_map measurable_fst.aemeasurable
  have hB' := noise_product_sq ν hP hnoise u hu hu2
  have hB : MemLp B 2 ν := hB'.1.const_mul 2
  have hZeq : Z = fun z => (A z+B z)/D := by
    funext z
    dsimp [Z,cleanLoss,normalizedLoss,cleanResponse,A,B,designPart,u,D]
    ring
  have hZ : MemLp Z 2 ν := by
    rw [hZeq]
    convert (hA.add hB).const_mul D⁻¹ using 1
    funext z; simp [div_eq_mul_inv,mul_comm]
  have hAmean : (∫ z, A z ∂ν) = dist truth f^2-dist truth g^2 := by
    have he : designPart G truth f g = fun x =>
        (G.eval truth x-G.eval f x)^2-(G.eval truth x-G.eval g x)^2 := by
      funext x; unfold designPart; ring
    calc
      _ = ∫ x, designPart G truth f g x ∂P := by
        have hh := integral_map (μ := ν) measurable_fst.aemeasurable (designPart_measurable G truth f g).aestronglyMeasurable
        rw [hP] at hh
        exact hh.symm
      _ = _ := by
        have hf : Integrable (fun x => (G.eval truth x-G.eval f x)^2) P :=
          ((G.square_integrable truth).sub (G.square_integrable f)).integrable_sq
        have hg : Integrable (fun x => (G.eval truth x-G.eval g x)^2) P :=
          ((G.square_integrable truth).sub (G.square_integrable g)).integrable_sq
        rw [he,integral_sub hf hg,← G.distance_sq,← G.distance_sq]
  have hBmean : (∫ z, B z ∂ν) = 0 := by
    have he : B = fun z : X × ℝ => (2*u z.1)*z.2 := by funext z; dsimp [B]; ring
    rw [he]
    exact noise_mul_mean_zero ν hnoise (fun x => 2*u x) (measurable_const.mul hu)
      (he ▸ hB.integrable (by norm_num))
  have hAB : Integrable (fun z => A z*B z) ν := hA.integrable_mul hB
  have hcross : (∫ z, A z*B z ∂ν) = 0 := by
    have he : (fun z => A z*B z) = fun z : X × ℝ => (2*designPart G truth f g z.1*u z.1)*z.2 := by
      funext z; dsimp [A,B]; ring
    rw [he]
    exact noise_mul_mean_zero ν hnoise _ ((measurable_const.mul (designPart_measurable G truth f g)).mul hu)
      (he ▸ hAB)
  have hA2 : (∫ z, A z^2 ∂ν) ≤ 2*L*D*(dist truth f+dist truth g) := by
    have he : (∫ z, A z^2 ∂ν) = ∫ x, designPart G truth f g x^2 ∂P := by
      have hh := integral_map (μ := ν) measurable_fst.aemeasurable
        ((designPart_measurable G truth f g).pow_const 2).aestronglyMeasurable
      rw [hP] at hh
      exact hh.symm
    rw [he]; exact hA'.2
  have hB2 : (∫ z, B z^2 ∂ν) ≤ 4*σ^2*D^2 := by
    have he : (fun z => B z^2) = fun z : X × ℝ => 4*((u z.1*z.2)^2) := by
      funext z; dsimp [B]; ring
    rw [he,integral_const_mul]
    have hh := hB'.2
    change (∫ z : X × ℝ, (u z.1*z.2)^2 ∂ν) ≤ σ^2*(∫ x, (G.eval g x-G.eval f x)^2 ∂P) at hh
    rw [← G.distance_sq,dist_comm g f] at hh
    dsimp [D]; linarith
  have hZmean : (∫ z, Z z ∂ν) = (dist truth f^2-dist truth g^2)/D := by
    rw [hZeq,integral_div,integral_add (hA.integrable (by norm_num)) (hB.integrable (by norm_num)),
      hAmean,hBmean,add_zero]
  have hZ2 : (∫ z, Z z^2 ∂ν) = ((∫ z, A z^2 ∂ν)+(∫ z, B z^2 ∂ν))/D^2 := by
    rw [hZeq]
    have he : (fun z => ((A z+B z)/D)^2) =
      fun z => (A z^2+2*(A z*B z)+B z^2)/D^2 := by funext z; ring
    have hA2i : Integrable (fun z => A z^2) ν := hA.integrable_sq
    have hB2i : Integrable (fun z => B z^2) ν := hB.integrable_sq
    have hABi : Integrable (fun z => 2*(A z*B z)) ν := hAB.const_mul 2
    have hsum : Integrable (fun z => A z^2+2*(A z*B z)) ν := hA2i.add hABi
    rw [he,integral_div,integral_add hsum hB2i,integral_add hA2i hABi,integral_const_mul,hcross]
    ring
  have ht : dist truth f+dist truth g ≤ D+2*δ := by
    have h := dist_triangle truth g f
    rw [dist_comm g f,dist_comm truth g] at h
    rw [dist_comm truth g]
    linarith
  have hδD : 3*δ ≤ D := (mul_le_mul_of_nonneg_right hC hδ.le).trans hfar
  have hsum : dist truth f+dist truth g ≤ 2*D := by linarith
  have hZ2bound : (∫ z, Z z^2 ∂ν) ≤ 4*(L+σ^2) := by
    rw [hZ2]
    apply (div_le_iff₀ (sq_pos_of_pos hD)).2
    have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*L*D by positivity)
    nlinarith
  refine ⟨hZ,hZmean,?_⟩
  rw [← variance_eq_integral (cleanLoss_measurable G truth f g).aemeasurable]
  exact (variance_le_expectation_sq hZ.aestronglyMeasurable).trans hZ2bound

theorem normalized_signal (truth f g : F) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 3 ≤ C) (hnear : dist g truth ≤ δ)
    (hfar : C*δ ≤ dist f g) :
    δ ≤ (dist truth f^2-dist truth g^2)/dist f g := by
  have hD : 0 < dist f g := (mul_pos (by linarith : 0 < C) hδ).trans_le hfar
  have htri : dist f g ≤ dist truth f+dist truth g := by
    simpa [dist_comm f truth] using dist_triangle f truth g
  rw [dist_comm g truth] at hnear
  have h3 : 3*δ ≤ dist f g := (mul_le_mul_of_nonneg_right hC hδ.le).trans hfar
  apply (le_div_iff₀ hD).2
  have h : (dist f g-dist truth g)^2 ≤ dist truth f^2 := by
    have hh : 0 ≤ dist f g-dist truth g := by linarith
    have hh' : dist f g-dist truth g ≤ dist truth f := by linarith
    nlinarith [mul_nonneg (show 0 ≤ dist truth f-(dist f g-dist truth g) by linarith)
      (show 0 ≤ dist truth f+(dist f g-dist truth g) by linarith [dist_nonneg (x := truth) (y := f)])]
  nlinarith [mul_nonneg hD.le (show 0 ≤ dist f g-2*dist truth g-δ by linarith)]

end NormalizedLoss

section Pairwise

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Measure X} [IsProbabilityMeasure P]
variable (G : RegressionClass P F)
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure (X × ℝ)) [IsProbabilityMeasure ν]

/-- Universal constant chosen sufficiently small in Corollary 3.8. -/
def aConst : ℝ := 1/1000000

def momentScale (L σ : ℝ) := L+σ^2

def testRate (L σ δ : ℝ) := aConst*δ^2/momentScale L σ

def trimming (L σ δ ε : ℝ) := 8*ε+24*testRate L σ δ

def qparam (L σ c : ℝ) := 4*aConst/(momentScale L σ*c^2)

theorem rate_eq (L σ c d : ℝ) (hS : 0 < momentScale L σ) (hc : 0 < c) (k : ℕ) :
    testRate L σ (delta d c k) = etaSq d (qparam L σ c) (k+1) := by
  rw [etaSq,radius_succ]
  unfold testRate qparam delta
  field_simp
  <;> ring

/-- The sample split is even, as required by Lemma 3.6. -/
abbrev SampleIndex (m : ℕ) := Fin m ⊕ Fin m

/-- Strongly contaminated data, permitting arbitrary dependence on the whole
clean sample and on additional randomness in Ω. -/
structure ObservationModel (μ : Measure Ω) (ν : Measure (X × ℝ))
    (G : RegressionClass P F) (truth : F) (m : ℕ) (ε : ℝ) where
  clean : SampleIndex m → Ω → X × ℝ
  independent : iIndepFun clean μ
  ident : ∀ i, IdentDistrib (clean i) id μ ν
  observed : SampleIndex m → Ω → X × ℝ
  measurable_observed : ∀ i, Measurable (observed i)
  corrupt : ∀ᵐ ω ∂μ, (((Finset.univ : Finset (SampleIndex m)).filter
    (fun i => observed i ω ≠ cleanResponse G truth (clean i ω))).card : ℝ) ≤ ε*(2*(m:ℝ))

/-- The test (3.8) at the scale δ. The first argument is the dominated label. -/
def comparison {m : ℕ} (L σ δ ε : ℝ) (observed : SampleIndex m → Ω → X × ℝ)
    (f g : F) (ω : Ω) : Prop :=
  0 < trimmedMean (trimming L σ δ ε) (fun i => normalizedLoss G f g (observed i ω))

theorem comparison_measurable {m : ℕ} (L σ δ ε : ℝ)
    (observed : SampleIndex m → Ω → X × ℝ) (hm : ∀ i, Measurable (observed i)) (f g : F) :
    MeasurableSet {ω | comparison G L σ δ ε observed f g ω} :=
  measurableSet_lt measurable_const
    (trimmedMean_measurable _ _ (fun i => (normalizedLoss_measurable G f g).comp (hm i)))

theorem comparison_asym {m : ℕ} (L σ δ ε : ℝ)
    (observed : SampleIndex m → Ω → X × ℝ) (f g : F) (ω : Ω) :
    comparison G L σ δ ε observed f g ω → ¬ comparison G L σ δ ε observed g f ω := by
  intro h₁ h₂
  have h := trimmedMean_antisymmetric (trimming L σ δ ε)
    (fun i => normalizedLoss G f g (observed i ω))
  simp_rw [← normalizedLoss_neg G f g] at h
  exact (not_lt_of_ge h) (show -trimmedMean (trimming L σ δ ε)
      (fun i => normalizedLoss G f g (observed i ω)) <
      trimmedMean (trimming L σ δ ε) (fun i => normalizedLoss G g f (observed i ω)) by
    unfold comparison at h₁ h₂; linarith)

set_option maxHeartbeats 1000000 in
/-- Lemma 3.7 (3.9), explicit deviation bound before absorbing numerical
constants. The general confidence parameter is the one in Lemma 3.6. -/
theorem normalized_trimmed_concentration (hP : ν.map Prod.fst = P) {m : ℕ} (hm : 0 < m)
    (L σ : ℝ) (hL : 0 ≤ L) (hσ : 0 < σ)
    (hBern : Bernstein G L) (hnoise : NoiseCondition ν σ)
    (truth f g : F) (ε δ C ρ ζ : ℝ) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hC : 3 ≤ C)
    (hnear : dist g truth ≤ δ) (hfar : C*δ ≤ dist f g)
    (hρ : 0 < ρ ∧ ρ < 1) (hρlo : Real.exp (-(2*(m:ℝ))/2)/4 ≤ ρ)
    (hζ : ζ = 8*ε+24*Real.log (4/ρ)/(2*(m:ℝ))) (hζlt : ζ < 1/4)
    (D : ObservationModel μ ν G truth m ε) :
    μ.real {ω | 10*Real.sqrt ζ*(2*Real.sqrt (momentScale L σ)) <
      |trimmedMean ζ (fun i => normalizedLoss G f g (D.observed i ω))-
        (∫ z, cleanLoss G truth f g z ∂ν)|} ≤ ρ := by
  let S := momentScale L σ
  have hS : 0 < S := by dsimp [S,momentScale]; positivity
  let n : ℝ := 2*(m:ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  let t := Real.log (4/ρ)
  have htpos : 0 < t := by
    apply Real.log_pos
    exact (lt_div_iff₀ hρ.1).2 (by linarith [hρ.2])
  have hζ' : ζ = 8*ε+24*t/n := hζ
  have hζpos : 0 < ζ := by rw [hζ']; positivity
  have htlog : (1/2:ℝ) < t := by
    have hlog4 : (1/2:ℝ) < Real.log 4 := by
      have hh := Real.log_two_gt_d9
      rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have h4 : (4:ℝ) ≤ 4/ρ := (le_div_iff₀ hρ.1).2 (by linarith [hρ.2])
    exact hlog4.trans_le (Real.log_le_log (by norm_num) h4)
  have hm4 : 4 ≤ m := by
    by_contra! hh
    have hmreal : (m:ℝ) < 4 := by exact_mod_cast hh
    have hfrac : 24*t/n < 1/4 := by linarith [hζ']
    have hmul := (div_lt_iff₀ hn).1 hfrac
    dsimp [n] at hmul
    linarith
  have hk : 0 < ⌈ζ*(m:ℝ)⌉₊ ∧ 2*⌈ζ*(m:ℝ)⌉₊ ≤ m := by
    refine ⟨Nat.ceil_pos.mpr (mul_pos hζpos (by positivity)),?_⟩
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ ζ*(m:ℝ) by positivity)
    have hm4' : (4:ℝ) ≤ m := by exact_mod_cast hm4
    have hh : (2:ℝ)*((⌈ζ*(m:ℝ)⌉₊ : ℕ) : ℝ) ≤ m := by
      nlinarith [mul_pos (show 0 < 1/4-ζ by linarith) (show 0 < (m:ℝ) by positivity)]
    exact_mod_cast hh
  have hmom := normalized_moments G ν hP L σ hL hBern hnoise truth f g hδ hC hnear hfar
  let Z := cleanLoss G truth f g
  let clean : SampleIndex m → Ω → ℝ := fun i => Z ∘ D.clean i
  let obs : SampleIndex m → Ω → ℝ := fun i ω => normalizedLoss G f g (D.observed i ω)
  have hZ := cleanLoss_measurable G truth f g
  have hId : ∀ i, IdentDistrib (clean i) Z μ ν := fun i => (D.ident i).comp hZ
  have hInd : iIndepFun clean μ := D.independent.comp (fun _ => Z) (fun _ => hZ)
  have hObs : ∀ i, Measurable (obs i) := fun i =>
    (normalizedLoss_measurable G f g).comp (D.measurable_observed i)
  have hcorrupt : ∀ᵐ ω ∂μ, (((Finset.univ : Finset (SampleIndex m)).filter
      (fun i => obs i ω ≠ clean i ω)).card : ℝ) ≤ ε*n := by
    filter_upwards [D.corrupt] with ω hω
    apply le_trans _ hω
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    intro he
    exact hi (congrArg (normalizedLoss G f g) he)
  let v := 2*Real.sqrt S
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv2 : v^2 = 4*S := by dsimp [v]; nlinarith [Real.sq_sqrt hS.le]
  have hvar : (∫ a, (Z a-∫ z, Z z ∂ν)^2 ∂ν) ≤ v^2 := by
    rw [hv2]; exact hmom.2.2
  have hcon := lugosi_mendelson_trimmedMean μ ν hm Z hZ hmom.1 clean obs hInd hId hObs
    ε ρ ζ v hε hρ hρlo hζ hζlt hk hcorrupt hv hvar
  refine hcon.trans ?_
  change 4*Real.exp (-ζ*n/24) ≤ ρ
  have hh : -ζ*n/24 ≤ -t := by
    rw [hζ']
    have hcancel : (24*t/n)*n = 24*t := by field_simp
    nlinarith [mul_nonneg hε hn.le]
  calc
    _ ≤ 4*Real.exp (-t) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by norm_num)
    _ = ρ := by
      dsimp [t]
      rw [Real.exp_neg,Real.exp_log (div_pos (by norm_num) hρ.1)]
      field_simp [hρ.1.ne']

set_option maxHeartbeats 1000000 in
/-- Corollary 3.8: the probability of the pairwise test failing to choose
the nearby candidate. The constants are chosen with strict slack. -/
theorem pairwise_bound (hP : ν.map Prod.fst = P) {m : ℕ} (hm : 0 < m)
    (L σ : ℝ) (hL : 0 ≤ L) (hσ : 0 < σ)
    (hBern : Bernstein G L) (hnoise : NoiseCondition ν σ)
    (truth f g : F) (ε δ C : ℝ) (hε : 0 ≤ ε) (hε64 : ε ≤ 1/64)
    (hδ : 0 < δ) (hC : 3 ≤ C)
    (hnear : dist g truth ≤ δ) (hfar : C*δ ≤ dist f g)
    (hsmall : ε ≤ testRate L σ δ)
    (D : ObservationModel μ ν G truth m ε) :
    μ.real {ω | ¬ comparison G L σ δ ε D.observed f g ω} ≤
      4*Real.exp (-(2*(m:ℝ))*testRate L σ δ) := by
  let S := momentScale L σ
  have hS : 0 < S := by dsimp [S,momentScale]; positivity
  let n : ℝ := 2*(m:ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  let r := testRate L σ δ
  have hr : 0 < r := by unfold r testRate aConst; change 0 < (1/1000000)*δ^2/S; positivity
  let ρ := 4*Real.exp (-n*r)
  let ζ := trimming L σ δ ε
  change μ.real _ ≤ ρ
  by_cases hρ : 1 ≤ ρ
  · exact measureReal_le_one.trans hρ
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have hρlt : ρ < 1 := lt_of_not_ge hρ
  have hδ2 : δ^2 ≤ L := by
    have hD := distance_le_L G hL hBern f g
    have hδD : δ ≤ dist f g := by
      have hh := mul_le_mul_of_nonneg_right (show 1 ≤ C by linarith) hδ.le
      linarith
    nlinarith [mul_nonneg (show 0 ≤ dist f g-δ by linarith) (show 0 ≤ dist f g+δ by linarith)]
  have hra : r ≤ aConst := by
    unfold r testRate
    apply (div_le_iff₀ hS).2
    have h : δ^2 ≤ S := by dsimp [S,momentScale]; nlinarith [sq_nonneg σ]
    exact mul_le_mul_of_nonneg_left h (by norm_num [aConst])
  have hρlo : Real.exp (-n/2)/4 ≤ ρ := by
    have h : Real.exp (-n/2) ≤ Real.exp (-n*r) := by
      apply Real.exp_le_exp.mpr
      have hrhalf : r ≤ 1/2 := hra.trans (by norm_num [aConst])
      nlinarith [mul_nonneg hn.le (show 0 ≤ 1/2-r by linarith)]
    dsimp [ρ]; linarith [Real.exp_pos (-n*r)]
  have hlog : Real.log (4/ρ) = n*r := by
    have heq : 4/ρ = Real.exp (n*r) := by
      dsimp [ρ]
      rw [neg_mul,Real.exp_neg]
      field_simp
    rw [heq,Real.log_exp]
  have hζ : ζ = 8*ε+24*Real.log (4/ρ)/n := by
    change 8*ε+24*r = _
    rw [hlog]
    field_simp
  have hζpos : 0 < ζ := by
    change 0 < 8*ε+24*r
    linarith
  have hζlt : ζ < 1/4 := by
    change 8*ε+24*r < 1/4
    have ha : aConst = (1/1000000:ℝ) := rfl
    linarith
  have hmom := normalized_moments G ν hP L σ hL hBern hnoise truth f g hδ hC hnear hfar
  let Z := cleanLoss G truth f g
  let obs : SampleIndex m → Ω → ℝ := fun i ω => normalizedLoss G f g (D.observed i ω)
  let v := 2*Real.sqrt S
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv2 : v^2 = 4*S := by dsimp [v]; nlinarith [Real.sq_sqrt hS.le]
  have hcon := normalized_trimmed_concentration G μ ν hP hm L σ hL hσ hBern hnoise
    truth f g ε δ C ρ ζ hε hδ hC hnear hfar ⟨hρpos,hρlt⟩ hρlo hζ hζlt D
  have hζr : ζ ≤ 32*r := by change 8*ε+24*r ≤ _; linarith
  have hsqr : (10*Real.sqrt ζ*v)^2 < δ^2 := by
    have hζS : ζ*S ≤ 32*aConst*δ^2 := by
      have hh := mul_le_mul_of_nonneg_right hζr hS.le
      have he : r*S = aConst*δ^2 := by
        change (aConst*δ^2/S)*S = _
        field_simp
      nlinarith
    calc
      _ = 400*ζ*S := by
        rw [mul_pow, mul_pow, hv2,Real.sq_sqrt hζpos.le]
        ring
      _ ≤ 12800*aConst*δ^2 := by nlinarith
      _ < _ := by norm_num [aConst]; nlinarith [sq_pos_of_pos hδ]
  have hdev : 10*Real.sqrt ζ*v < δ := by
    have hnn : 0 ≤ 10*Real.sqrt ζ*v := by positivity
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 10*Real.sqrt ζ*v-δ by linarith) (show 0 ≤ 10*Real.sqrt ζ*v+δ by linarith)]
  have hmean : δ ≤ ∫ z, Z z ∂ν := by
    rw [hmom.2.1]
    exact normalized_signal truth f g hδ hC hnear hfar
  have hsub : {ω | ¬ comparison G L σ δ ε D.observed f g ω} ⊆
      {ω | 10*Real.sqrt ζ*v < |trimmedMean ζ (fun i => obs i ω)-(∫ a, Z a ∂ν)|} := by
    intro ω hw
    have hnon : trimmedMean ζ (fun i => obs i ω) ≤ 0 := le_of_not_gt hw
    have hh : trimmedMean ζ (fun i => obs i ω)-(∫ a, Z a ∂ν) ≤ 0 := by linarith
    change 10*Real.sqrt ζ*v < |trimmedMean ζ (fun i => obs i ω)-(∫ a, Z a ∂ν)|
    rw [abs_of_nonpos hh]
    linarith
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans hcon

end Pairwise

section Theorem311

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Measure X} [IsProbabilityMeasure P]
variable (G : RegressionClass P F)

def diameter (F : Type*) [PseudoMetricSpace F] : ℝ := Metric.diam (Set.univ : Set F)

def riskConstant (L σ c : ℝ) : ℝ :=
  max 1 (4*(3+1/c)^2*(1+64/Real.log 2)/qparam L σ c)

theorem riskConstant_pos (L σ c : ℝ) : 0 < riskConstant L σ c :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The stopping level in the paper is one plus the number of iterations. -/
def Jstar (F : Type*) [PseudoMetricSpace F] (L σ c : ℝ) (m : ℕ) : ℕ :=
  stop F (diameter F) c (qparam L σ c) (2*(m:ℝ)) + 1

/-- The entropy stopping index is maximal because local packing entropy
increases when the radius decreases. -/
theorem stop_maximal [Nonempty F] (hs : StarContract F) {d c q n : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hq : 0 ≤ q) (hn : 0 ≤ n) :
    ∀ k, entropyOK F d c q n k ↔ k < stop F d c q n := by
  intro k
  constructor
  · intro hk
    by_contra! h
    exact stop_bad F d c q n (entropyOK_prefix hs hd hc hq hn h hk)
  · exact stop_good

/-- This is (3.12) at all levels other than the fallback root.
For j=k+2, etaSq at k+1 is the paper's eta_j². -/
theorem Jstar_spec (G : RegressionClass P F) (root : F) (L σ c : ℝ) (m : ℕ)
    (hL : 0 ≤ L) (hσ : 0 < σ) (hc : 8 ≤ c)
    (hd : 0 < diameter F) :
    ∀ k, entropyOK F (diameter F) c (qparam L σ c) (2*(m:ℝ)) k ↔
      k+2 ≤ Jstar F L σ c m := by
  haveI : Nonempty F := ⟨root⟩
  have hp : 0 < c := by linarith
  have hq : 0 < qparam L σ c := by unfold qparam aConst momentScale; positivity
  intro k
  rw [stop_maximal G.starContract hd hp hq.le (by positivity)]
  unfold Jstar
  omega

/-- Algorithm 2 using only the observed sample, model class, known scale
parameters, and the fixed root. -/
def algorithm2 {m : ℕ} (root : F) (L σ c ε : ℝ) (hc : 8 ≤ c)
    (observed : SampleIndex m → Ω → X × ℝ) : Ω → F :=
  traversal root (diameter F) c Metric.diam_nonneg (by linarith : 0 < c)
    (fun k => comparison G L σ (delta (diameter F) c k) ε observed)
    (stop F (diameter F) c (qparam L σ c) (2*(m:ℝ)))

theorem algorithm2_measurable {m : ℕ} (root : F) (L σ c ε : ℝ) (hc : 8 ≤ c)
    (observed : SampleIndex m → Ω → X × ℝ) (hm : ∀ i, Measurable (observed i)) :
    @Measurable Ω F _ ⊤ (algorithm2 G root L σ c ε hc observed) := by
  let d := diameter F
  let q := qparam L σ c
  let n : ℝ := 2*(m:ℝ)
  have hd : 0 ≤ d := Metric.diam_nonneg
  have hp : 0 < c := by linarith
  let beats := fun k => comparison G L σ (delta d c k) ε observed
  let J := stop F d c q n
  exact traversal_measurable root d c hd hp beats
    (fun k f g => comparison_measurable G L σ (delta d c k) ε observed hm f g) J
    (fun k hk => good_step_finite hd hp (stop_good hk)) J le_rfl

/-- An estimator on the sample space itself. -/
def estimator {m : ℕ} (root : F) (L σ c ε : ℝ) (hc : 8 ≤ c)
    (sample : SampleIndex m → X × ℝ) : F :=
  algorithm2 (Ω := Unit) G root L σ c ε hc (fun i _ => sample i) ()

theorem algorithm2_is_estimator {m : ℕ} (root : F) (L σ c ε : ℝ) (hc : 8 ≤ c)
    (observed : SampleIndex m → Ω → X × ℝ) (ω : Ω) :
    algorithm2 G root L σ c ε hc observed ω =
      estimator G root L σ c ε hc (fun i => observed i ω) := by
  unfold algorithm2 estimator
  let d := diameter F
  have hd : 0 ≤ d := Metric.diam_nonneg
  have hp : 0 < c := by linarith
  let beats₁ := fun k => comparison G L σ (delta d c k) ε observed
  let beats₂ := fun k => comparison G L σ (delta d c k) ε (Ω := Unit) (fun i _ => observed i ω)
  change traversal root d c hd hp beats₁ _ ω = traversal root d c hd hp beats₂ _ ()
  generalize stop F d c (qparam L σ c) (2*(m:ℝ)) = J
  induction J with
  | zero => rfl
  | succ k ih =>
    let step : F → F := fun u => tournament (offspring root d c hd hp k u)
      (offspring_nonempty root d c hd hp) (Cparam c*delta d c k) (beats₁ k) ω
    change step (traversal root d c hd hp beats₁ k ω) = step (traversal root d c hd hp beats₂ k ())
    exact congrArg step ih

theorem estimator_measurable {m : ℕ} (root : F) (L σ c ε : ℝ) (hc : 8 ≤ c) :
    @Measurable (SampleIndex m → X × ℝ) F _ ⊤ (estimator G root L σ c ε hc) := by
  have h := algorithm2_measurable G root L σ c ε hc
    (Ω := SampleIndex m → X × ℝ) (fun i sample => sample i)
    (fun i => measurable_pi_apply i)
  have he : algorithm2 G root L σ c ε hc (fun i (sample : SampleIndex m → X × ℝ) => sample i) =
      estimator G root L σ c ε hc := by
    funext sample
    exact algorithm2_is_estimator G root L σ c ε hc _ sample
  rwa [he] at h

set_option maxHeartbeats 1000000 in
/-- Theorem 3.11 in pointwise uniform form, including the diameter cap. -/
theorem Theorem3_11_uniform
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (X × ℝ)) [IsProbabilityMeasure ν]
    (hP : ν.map Prod.fst = P) (L σ c ε : ℝ) (hL : 0 < L) (hσ : 0 < σ)
    (hc : 8 ≤ c) (hε : 0 ≤ ε) (hε64 : ε ≤ 1/64)
    (hBern : Bernstein G L) (hnoise : NoiseCondition ν σ)
    (hbounded : Bornology.IsBounded (Set.univ : Set F))
    (root truth : F) {m : ℕ} (hm : 0 < m)
    (D : ObservationModel μ ν G truth m ε) :
    (∫ ω, dist (algorithm2 G root L σ c ε hc D.observed ω) truth^2 ∂μ) ≤
      riskConstant L σ c *
        min (max (etaSq (diameter F) (qparam L σ c) (Jstar F L σ c m-1)) ε)
          ((diameter F)^2) := by
  let d := diameter F
  let q := qparam L σ c
  let n : ℝ := 2*(m:ℝ)
  have hd : 0 ≤ d := Metric.diam_nonneg
  have hp : 0 < c := by linarith
  have hS : 0 < momentScale L σ := by unfold momentScale; positivity
  have hq : 0 < q := by dsimp [q,qparam,aConst]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hdiam : ∀ f g : F, dist f g ≤ d := fun f g =>
    Metric.dist_le_diam_of_mem hbounded (Set.mem_univ f) (Set.mem_univ g)
  have hrate : etaSq d q (Jstar F L σ c m-1) = etaSq d q (stop F d c q n) := by simp [Jstar,d,q,n]
  rw [show diameter F = d by rfl,show qparam L σ c = q by rfl,hrate]
  by_cases hz : d = 0
  · have he : ∀ ω, dist (algorithm2 G root L σ c ε hc D.observed ω) truth ^2 = 0 := by
      intro ω
      have hh := hdiam (algorithm2 G root L σ c ε hc D.observed ω) truth
      rw [hz] at hh
      rw [le_antisymm hh dist_nonneg]; norm_num
    simp [he,hz,etaSq,radius,hε]
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
    let beats := fun k => comparison G L σ (delta d c k) ε D.observed
    have htest : ∀ k f g, ε ≤ etaSq d q (k+1) →
        dist g truth ≤ delta d c k → Cparam c * delta d c k ≤ dist f g →
        μ.real {ω | ¬ beats k f g ω} ≤ 4*Real.exp (-n*etaSq d q (k+1)) := by
      intro k f g hsmall hnear hfar
      have hr := rate_eq L σ c d hS hp k
      change testRate L σ (delta d c k) = etaSq d q (k+1) at hr
      rw [← hr] at hsmall ⊢
      exact pairwise_bound G μ ν hP hm L σ hL.le hσ hBern hnoise truth f g ε
        (delta d c k) (Cparam c) hε hε64 (div_pos (radius_pos hdpos k) hp)
        (by unfold Cparam; linarith) hnear hfar hsmall D
    simpa only [algorithm2,riskConstant,beats,d,q,n] using traversal_risk μ root truth d c q n ε hdpos hc hq hn hε hdiam beats
      (fun k f g => comparison_measurable G L σ (delta d c k) ε D.observed D.measurable_observed f g)
      (fun k ω f g => comparison_asym G L σ (delta d c k) ε D.observed f g ω) htest

/-- The supremum over truth, all admissible joint covariate--noise laws
and all strong contamination maps, as in (3.13). It is written in
extended nonnegative reals so that the supremum is always defined. -/
theorem Theorem3_11
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L σ c ε : ℝ) (hL : 0 < L) (hσ : 0 < σ)
    (hc : 8 ≤ c) (hε : 0 ≤ ε) (hε64 : ε ≤ 1/64)
    (hBern : Bernstein G L)
    (hbounded : Bornology.IsBounded (Set.univ : Set F))
    (root : F) {m : ℕ} (hm : 0 < m) :
    (⨆ (truth : F) (ν : Measure (X × ℝ)) (_ : IsProbabilityMeasure ν)
      (_ : ν.map Prod.fst = P) (_ : NoiseCondition ν σ)
      (D : ObservationModel μ ν G truth m ε),
        ENNReal.ofReal (∫ ω, dist (algorithm2 G root L σ c ε hc D.observed ω) truth^2 ∂μ)) ≤
      ENNReal.ofReal (riskConstant L σ c *
        min (max (etaSq (diameter F) (qparam L σ c) (Jstar F L σ c m-1)) ε)
          ((diameter F)^2)) := by
  refine iSup_le fun truth => iSup_le fun ν => iSup_le fun hν =>
    iSup_le fun hP => iSup_le fun hnoise => iSup_le fun D => ?_
  letI := hν
  exact ENNReal.ofReal_le_ofReal
    (Theorem3_11_uniform G μ ν hP L σ c ε hL hσ hc hε hε64 hBern hnoise hbounded root truth hm D)

end Theorem311

#print axioms Theorem3_11

end RobustRegression
