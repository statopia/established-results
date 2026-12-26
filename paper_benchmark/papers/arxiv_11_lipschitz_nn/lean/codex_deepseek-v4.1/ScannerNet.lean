import CrossScan
import FactorChain
import AtBridge

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

lemma card_parity (m : ℕ) : Fintype.card (Parity m) = 2 ^ m := by
  simp [Parity]

lemma card_crossIdx (m : ℕ) :
    Fintype.card (CrossIdx m) = 2 ^ (m + 1) + 3 * m + 1 := by
  simp [CrossIdx, card_parity]
  ring

lemma depth_tentSig {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) : (tentSig s c hsc c0 t h).depth = 2 := by
  classical
  unfold tentSig SigBlock.depth
  change (tentBlock (α := {u : CrossIdx d // u ≠ s ∧ u ≠ c}) c0 t h).hidden.depth = 2
  exact tentBlock_depth c0 t h

lemma depth_vecResetSig {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) :
    (vecResetSig s coords hinj hnot R β).depth = 2 := by
  classical
  unfold vecResetSig SigBlock.depth
  change (vecResetBlock (ι := ι) (α := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u})
    R β).hidden.depth = 2
  exact vecResetBlock_depth R β

lemma depth_maskedSig {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ) :
    (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).depth = 2 := by
  classical
  unfold maskedSig SigBlock.depth
  change (maskedBlock (ι := ι)
    (α := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u})
    c0 t h M β).hidden.depth = 2
  exact maskedBlock_depth c0 t h M β

lemma width_tentSig_le {d : ℕ} (s c : CrossIdx d) (hsc : s ≠ c)
    (c0 t h : ℝ) :
    (tentSig s c hsc c0 t h).width ≤ 3 * Fintype.card (CrossIdx d) + 5 := by
  classical
  unfold tentSig SigBlock.width
  change (embedBlock (splitTwoEquiv s c hsc)
    (tentBlock (α := {u : CrossIdx d // u ≠ s ∧ u ≠ c}) c0 t h)).hidden.width ≤ _
  have hle := width_embedBlock_le (splitTwoEquiv s c hsc)
    (tentBlock (α := {u : CrossIdx d // u ≠ s ∧ u ≠ c}) c0 t h)
  have hw := tentBlock_width (α := {u : CrossIdx d // u ≠ s ∧ u ≠ c}) c0 t h
  have hcard : Fintype.card {u : CrossIdx d // u ≠ s ∧ u ≠ c} ≤ Fintype.card (CrossIdx d) :=
    Fintype.card_subtype_le _
  have hmax : max (Fintype.card (CrossIdx d))
      (tentBlock (α := {u : CrossIdx d // u ≠ s ∧ u ≠ c}) c0 t h).hidden.width ≤
      3 * Fintype.card (CrossIdx d) + 5 := by
    apply max_le (by omega)
    omega
  exact hle.trans hmax

lemma width_vecResetSig_le {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) :
    (vecResetSig s coords hinj hnot R β).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
  classical
  unfold vecResetSig SigBlock.width
  change (embedBlock (splitVecEquiv s coords hinj hnot)
    (vecResetBlock (ι := ι) (α := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u})
      R β)).hidden.width ≤ _
  have hle := width_embedBlock_le (splitVecEquiv s coords hinj hnot)
    (vecResetBlock (ι := ι) (α := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}) R β)
  have hw := vecResetBlock_width (ι := ι)
    (α := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}) R β
  have hι : Fintype.card ι ≤ Fintype.card (CrossIdx m) :=
    Fintype.card_le_of_injective coords hinj
  have hcard : Fintype.card {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u} ≤
      Fintype.card (CrossIdx m) := Fintype.card_subtype_le _
  have hmax : max (Fintype.card (CrossIdx m))
      (vecResetBlock (ι := ι) (α := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}) R β).hidden.width ≤
      3 * Fintype.card (CrossIdx m) + 5 := by
    apply max_le (by omega)
    rw [hw]
    simp only [max_le_iff]
    constructor <;> omega
  exact hle.trans hmax

lemma width_maskedSig_le {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ) :
    (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β).width ≤
      3 * Fintype.card (CrossIdx m) + 5 := by
  classical
  unfold maskedSig SigBlock.width
  change (embedBlock (splitMaskEquiv s c hsc coords hinj hnotS hnotC)
    (maskedBlock (ι := ι)
      (α := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u})
      c0 t h M β)).hidden.width ≤ _
  have hle := width_embedBlock_le (splitMaskEquiv s c hsc coords hinj hnotS hnotC)
    (maskedBlock (ι := ι)
      (α := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u})
      c0 t h M β)
  have hw := maskedBlock_width (ι := ι)
    (α := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}) c0 t h M β
  have hι : Fintype.card ι ≤ Fintype.card (CrossIdx m) :=
    Fintype.card_le_of_injective coords hinj
  have hcard : Fintype.card
      {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u} ≤
      Fintype.card (CrossIdx m) := Fintype.card_subtype_le _
  have hmax : max (Fintype.card (CrossIdx m))
      (maskedBlock (ι := ι)
        (α := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u})
        c0 t h M β).hidden.width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
    apply max_le (by omega)
    rw [hw]
    simp only [max_le_iff]
    constructor <;> omega
  exact hle.trans hmax

lemma depth_geomStep {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) : (geomStep lev q a).depth = 2 := by
  unfold geomStep
  exact depth_tentSig _ _ _ _ _ _

lemma depth_geomBlock {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (geomBlock lev q).depth = 2 * (2 ^ lev q.succ) := by
  classical
  unfold geomBlock
  have hP : ∀ N (h : N ≤ 2 ^ lev q.succ),
      (geomRun lev q N h).depth = 2 * N := by
    intro N
    induction N with
    | zero =>
        intro h
        change (idSig (CrossIdx m)).depth = 0
        exact idSig_depth (CrossIdx m)
    | succ N ih =>
        intro h
        change ((geomRun lev q N (Nat.le_of_succ_le h)).chain
          (geomStep lev q ⟨N, Nat.lt_of_succ_le h⟩)).depth = 2 * (N + 1)
        have hpos : 0 < (geomStep lev q ⟨N, Nat.lt_of_succ_le h⟩).depth := by
          rw [depth_geomStep]
          omega
        rw [SigBlock.depth_chain _ _ hpos, ih (Nat.le_of_succ_le h), depth_geomStep]
        ring
  exact hP (2 ^ lev q.succ) (le_refl _)

lemma depth_resetP {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : (resetP lev A η a).depth = 2 := by
  unfold resetP
  exact depth_vecResetSig (idxP η) (outerX (m := m)) outerX_injective _ _ _

lemma depth_resetN {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : (resetN lev A η a).depth = 2 := by
  unfold resetN
  exact depth_vecResetSig (idxN η) (outerX (m := m)) outerX_injective _ _ _

lemma depth_resetBlock {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) : (resetBlock lev A a).depth = 4 := by
  unfold resetBlock
  have hpos : 0 < (resetN lev A (cellParity a) a).depth := by
    rw [depth_resetN]
    norm_num
  rw [SigBlock.depth_chain _ _ hpos, depth_resetP, depth_resetN]

lemma depth_insertBlock {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev)
    (a0 : InnerCell lev) : (insertBlock lev e a a0).depth = 2 := by
  unfold insertBlock
  exact depth_maskedSig _ _ _ _ _ _ _ _ _ _ _ _

lemma width_geomStep_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) :
    (geomStep lev q a).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
  unfold geomStep
  exact width_tentSig_le _ _ _ _ _ _

lemma width_geomBlock_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (geomBlock lev q).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
  classical
  unfold geomBlock
  have hP : ∀ N (h : N ≤ 2 ^ lev q.succ),
      (geomRun lev q N h).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
    intro N
    induction N with
    | zero =>
        intro h
        change (idSig (CrossIdx m)).width ≤ _
        rw [idSig_width]
        omega
    | succ N ih =>
        intro h
        change ((geomRun lev q N (Nat.le_of_succ_le h)).chain
          (geomStep lev q ⟨N, Nat.lt_of_succ_le h⟩)).width ≤ _
        have hc := SigBlock.width_chain
          (geomRun lev q N (Nat.le_of_succ_le h))
          (geomStep lev q ⟨N, Nat.lt_of_succ_le h⟩)
        exact hc.trans (max_le (ih (Nat.le_of_succ_le h))
          (width_geomStep_le lev q ⟨N, Nat.lt_of_succ_le h⟩))
  exact hP _ _
lemma width_resetP_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) :
    (resetP lev A η a).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
  unfold resetP
  exact width_vecResetSig_le (idxP η) (outerX (m := m)) outerX_injective _ _ _

lemma width_resetN_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) :
    (resetN lev A η a).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
  unfold resetN
  exact width_vecResetSig_le (idxN η) (outerX (m := m)) outerX_injective _ _ _

lemma width_resetBlock_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) : (resetBlock lev A a).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
  unfold resetBlock
  have hc := SigBlock.width_chain (resetP lev A (cellParity a) a)
    (resetN lev A (cellParity a) a)
  exact hc.trans (max_le (width_resetP_le lev A _ _) (width_resetN_le lev A _ _))

lemma width_insertBlock_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev)
    (a0 : InnerCell lev) :
    (insertBlock lev e a a0).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
  unfold insertBlock
  exact width_maskedSig_le _ _ _ _ _ _ _ _ _ _ _ _

lemma length_geomSteps {m : ℕ} (lev : Fin (m + 1) → ℕ) :
    (geomSteps lev).length = m := by
  simp [geomSteps]

lemma length_lexCells : ∀ (m : ℕ) (K : Fin m → ℕ),
    (lexCells m K).length = ∏ q : Fin m, K q := by
  intro m
  induction m with
  | zero => intro K; simp [lexCells]
  | succ n ih =>
      intro K
      unfold lexCells
      rw [List.length_flatMap]
      simp only [List.length_map]
      have hconst : ((List.finRange (K 0)).map
          (fun _ => (lexCells n (fun i => K i.succ)).length)).sum =
          K 0 * (lexCells n (fun i => K i.succ)).length := by
        simp [List.length_finRange]
      rw [hconst, ih (fun i => K i.succ)]
      rw [Fin.prod_univ_succ]

lemma length_coeffSteps {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    (coeffSteps lev e A).length =
      (2 ^ lev 0 + 1) * (∏ q : Fin m, 2 ^ lev q.succ) := by
  classical
  unfold coeffSteps
  rw [List.length_flatMap]
  have hlen : ∀ a : OuterCell lev,
      (outerStep lev e A a).length = 2 ^ lev 0 + 1 := by
    intro a
    simp [outerStep]
  simp only [hlen]
  have hsumconst : ∀ (l : List (OuterCell lev)) (c : ℕ),
      (l.map (fun _ => c)).sum = l.length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih]; ring
  rw [hsumconst, length_lexCells m (fun q => 2 ^ lev q.succ)]
  ring

lemma fullScan_depth {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    (fullScan lev e A).depth =
      2 * (∑ q : Fin m, 2 ^ lev q.succ) +
        2 * (2 ^ lev 0 + 2) * (∏ q : Fin m, 2 ^ lev q.succ) := by
  classical
  unfold fullScan
  have hpos : ∀ C ∈ geomSteps lev ++ coeffSteps lev e A, 0 < C.depth := by
    intro C hC
    rcases List.mem_append.mp hC with hG | hC
    · rcases List.mem_map.mp hG with ⟨q, _, rfl⟩
      rw [depth_geomBlock]
      positivity
    · unfold coeffSteps at hC
      rcases List.mem_flatMap.mp hC with ⟨a, _, ha⟩
      unfold outerStep at ha
      rcases List.mem_cons.mp ha with rfl | hins
      · rw [depth_resetBlock]
        norm_num
      · rcases List.mem_map.mp hins with ⟨a0, _, rfl⟩
        rw [depth_insertBlock]
        omega
  rw [depth_chainList (idSig (CrossIdx m)) _ hpos, idSig_depth, zero_add]
  simp only [List.map_append, List.sum_append]
  have hsumhelper : ∀ (f : Fin m → ℕ),
      ((List.finRange m).map f).sum = ∑ q : Fin m, f q := by
    intro f
    rw [← List.sum_toFinset f (List.nodup_finRange m)]
    simp
  have hgeom : (List.map SigBlock.depth (geomSteps lev)).sum =
      2 * ∑ q : Fin m, 2 ^ lev q.succ := by
    have hgmap : (List.map SigBlock.depth (geomSteps lev)) =
        (List.finRange m).map (fun q : Fin m => 2 * 2 ^ lev q.succ) := by
      unfold geomSteps
      rw [List.map_map]
      apply List.map_congr_left
      intro q _
      exact depth_geomBlock lev q
    rw [hgmap, hsumhelper]
    rw [Finset.mul_sum]
  have hcoef : (List.map SigBlock.depth (coeffSteps lev e A)).sum =
      2 * (2 ^ lev 0 + 2) * (∏ q : Fin m, 2 ^ lev q.succ) := by
    have houter : ∀ a : OuterCell lev,
        ((outerStep lev e A a).map SigBlock.depth).sum =
          2 * (2 ^ lev 0 + 2) := by
      intro a
      unfold outerStep
      rw [List.map_cons, List.map_map]
      have htail : (List.map (SigBlock.depth ∘ insertBlock lev e a)
          (List.finRange (2 ^ lev 0))) =
          (List.finRange (2 ^ lev 0)).map (fun _ => (2 : ℕ)) := by
        refine List.map_congr_left ?_
        intro a0 _
        change (insertBlock lev e a a0).depth = 2
        exact depth_insertBlock lev e a a0
      rw [htail, depth_resetBlock]
      simp [List.map_const', List.sum_replicate]
      ring
    have hflat : ∀ (L : List (OuterCell lev)),
        ((L.flatMap (outerStep lev e A)).map SigBlock.depth).sum =
          L.length * (2 * (2 ^ lev 0 + 2)) := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.length_cons]
          rw [houter a, ih]
          ring
    unfold coeffSteps
    rw [hflat, length_lexCells]
    ring
  rw [hgeom, hcoef]

lemma fullScan_width_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    (fullScan lev e A).width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
  classical
  unfold fullScan
  have h := width_chainList (idSig (CrossIdx m)) (geomSteps lev ++ coeffSteps lev e A)
  have hid : (idSig (CrossIdx m)).width = Fintype.card (CrossIdx m) := by
    simp [idSig, SigBlock.width]
  rw [hid] at h
  have hmem : ∀ C ∈ geomSteps lev ++ coeffSteps lev e A,
      C.width ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
    intro C hC
    rcases List.mem_append.mp hC with hG | hC
    · rcases List.mem_map.mp hG with ⟨q, _, rfl⟩
      exact width_geomBlock_le lev q
    · unfold coeffSteps at hC
      rcases List.mem_flatMap.mp hC with ⟨a, _, ha⟩
      unfold outerStep at ha
      rcases List.mem_cons.mp ha with rfl | hins
      · exact width_resetBlock_le lev A a
      · rcases List.mem_map.mp hins with ⟨a0, _, rfl⟩
        exact width_insertBlock_le lev e a a0
  have hfold : ∀ (l : List (SigBlock (CrossIdx m))),
      (∀ C ∈ l, C.width ≤ 3 * Fintype.card (CrossIdx m) + 5) →
      listWidth SigBlock.width l ≤ 3 * Fintype.card (CrossIdx m) + 5 := by
    intro l
    induction l with
    | nil => intro _; exact Nat.zero_le _
    | cons C Cs ih =>
        intro hl
        change max C.width (listWidth SigBlock.width Cs) ≤ _
        exact max_le (hl C (by simp)) (ih (fun D hD => hl D (by simp [hD])))
  exact h.trans (max_le (by omega) (hfold _ hmem))

lemma tentV_eq_zero_of_le' {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz : z ≤ (a : ℝ) * h) : tentV h a z = 0 := by
  unfold tentV
  rw [max_eq_right (tentRaw_nonpos_of_le hh a hz)]

lemma tentV_eq_zero_of_ge' {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz : ((a : ℝ) + 1) * h ≤ z) : tentV h a z = 0 := by
  unfold tentV
  rw [max_eq_right (tentRaw_nonpos_of_ge hh a hz)]

lemma tentV_eq_of_between {h : ℝ} (hh : 0 ≤ h) (a : ℕ) {z : ℝ}
    (hz0 : (a : ℝ) * h ≤ z) (hz1 : z ≤ ((a : ℝ) + 1) * h) :
    tentV h a z = tentRaw h a z := by
  unfold tentV
  rw [max_eq_left (tentRaw_nonneg_of_between hh a hz0 hz1)]

lemma parity_sum_tentV_eq {N a : ℕ} {h z : ℝ} (hh : 0 ≤ h)
    (ha : a < N) (hz0 : (a : ℝ) * h ≤ z) (hz1 : z ≤ ((a : ℝ) + 1) * h)
    (γ : Bool) :
    (∑ b ∈ Finset.range N,
        if decide (b % 2 = 1) = γ then tentV h b z else 0) =
      if decide (a % 2 = 1) = γ then tentV h a z else 0 := by
  classical
  refine Finset.sum_eq_single (s := Finset.range N)
    (f := fun b => if decide (b % 2 = 1) = γ then tentV h b z else 0) a ?_ ?_
  · intro b _ hba
    have hzero : tentV h b z = 0 := by
      rcases lt_or_gt_of_ne hba with hlt | hgt
      · have hle : ((b : ℝ) + 1) * h ≤ (a : ℝ) * h := by
          have : b + 1 ≤ a := Nat.succ_le_of_lt hlt
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hh
        exact tentV_eq_zero_of_ge' hh b (hle.trans hz0)
      · have hle : ((a : ℝ) + 1) * h ≤ (b : ℝ) * h := by
          have : a + 1 ≤ b := Nat.succ_le_of_lt hgt
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hh
        exact tentV_eq_zero_of_le' hh b (hz1.trans hle)
    simp [hzero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr ha))

lemma coeffP_sub_coeffN {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ) :
    coeffP lev e a x1 - coeffN lev e a x1 =
      (2 / coordH lev 0) * ∑ a0 : InnerCell lev,
        e a a0 * tentV (coordH lev 0) a0.val x1 := by
  classical
  let fP : InnerCell lev → ℝ := fun a0 => max (innerCandP lev e a x1 a0) 0
  let fN : InnerCell lev → ℝ := fun a0 => max (innerCandN lev e a x1 a0) 0
  have hP : coeffP lev e a x1 = ∑ a0 : InnerCell lev, fP a0 := by
    unfold coeffP
    rw [← List.sum_toFinset fP (List.nodup_finRange (2 ^ lev 0))]
    simp [fP]
  have hN : coeffN lev e a x1 = ∑ a0 : InnerCell lev, fN a0 := by
    unfold coeffN
    rw [← List.sum_toFinset fN (List.nodup_finRange (2 ^ lev 0))]
    simp [fN]
  rw [hP, hN, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [fP, fN]
  refine Finset.sum_congr rfl ?_
  intro a0 _
  unfold innerCandP innerCandN insertC
  have hmulpos : ∀ c : ℝ, 0 ≤ c →
      max (c * tentRaw (coordH lev 0) a0.val x1) 0 =
        c * tentV (coordH lev 0) a0.val x1 := by
    intro c hc
    unfold tentV
    rw [mul_max_of_nonneg _ 0 hc]
    simp
  have hcpos : 0 ≤ 2 * |e a a0| / coordH lev 0 :=
    div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (coordH_pos lev 0).le
  have hc := coordH_pos lev 0
  by_cases he : 0 ≤ e a a0
  · have hnotneg : ¬ e a a0 < 0 := by linarith
    have habs : |e a a0| = e a a0 := abs_of_nonneg he
    simp only [if_pos he, if_neg hnotneg, zero_mul, max_self, sub_zero]
    rw [hmulpos _ hcpos, habs]
    field_simp [ne_of_gt hc]
  · have hneg : e a a0 < 0 := lt_of_not_ge he
    have habs : |e a a0| = -e a a0 := abs_of_neg hneg
    simp only [if_neg he, if_pos hneg, zero_mul, max_self, sub_zero]
    rw [hmulpos _ hcpos, habs]
    field_simp [ne_of_gt hc]
    ring

end Scan

end LipschitzNN
