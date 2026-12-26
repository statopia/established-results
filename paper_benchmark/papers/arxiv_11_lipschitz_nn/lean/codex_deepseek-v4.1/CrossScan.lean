import CrossDetail

set_option maxHeartbeats 1000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

namespace Scan

/-! ## Lexicographic enumeration of outer cells -/

lemma mem_lexCells {n : ℕ} (K : Fin n → ℕ) :
    ∀ a : (i : Fin n) → Fin (K i), a ∈ lexCells n K := by
  induction n with
  | zero =>
      intro a
      have ha : a = fun i => i.elim0 := by
        funext i
        exact i.elim0
      simp [lexCells, ha]
  | succ n ih =>
      intro a
      rw [lexCells]
      refine List.mem_flatMap.mpr ⟨a 0, List.mem_finRange _, ?_⟩
      refine List.mem_map.mpr ⟨fun i : Fin n => a i.succ, ?_, ?_⟩
      · exact ih (fun i : Fin n => K i.succ) (fun i => a i.succ)
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl

/-- Lexicographic order on bounded cells, with the first coordinate most significant. -/
def lexLess : (n : ℕ) → {K : Fin n → ℕ} →
    ((i : Fin n) → Fin (K i)) → ((i : Fin n) → Fin (K i)) → Prop
  | 0, _, _, _ => False
  | n + 1, K, b, a =>
      (b 0).val < (a 0).val ∨
        ((b 0).val = (a 0).val ∧
          lexLess n (K := fun i : Fin n => K i.succ)
            (fun i => b i.succ) (fun i => a i.succ))

lemma lexLess_irrefl : ∀ {n : ℕ} {K : Fin n → ℕ} {a}, ¬ lexLess n (K := K) a a
  | 0, _, _, h => h
  | _ + 1, _, _, h => by
      rcases h with h | ⟨_, ht⟩
      · exact Nat.lt_irrefl _ h
      · exact lexLess_irrefl ht

lemma lexLess_gap : ∀ {n : ℕ} {K : Fin n → ℕ} {b a},
    lexLess n (K := K) b a →
    (∀ i, (b i).val % 2 = (a i).val % 2) →
    ∃ r : Fin n, (b r).val + 2 ≤ (a r).val
  | 0, _, _, _, h, _ => False.elim h
  | n + 1, K, b, a, h, hpar => by
      rcases h with hlt | ⟨_heq, ht⟩
      · refine ⟨0, ?_⟩
        have hp := hpar 0
        have hlt' : (b 0).val < (a 0).val := hlt
        omega
      · have htail : ∃ r : Fin n,
            ((fun i : Fin n => b i.succ) r).val + 2 ≤
              ((fun i : Fin n => a i.succ) r).val := by
          apply lexLess_gap (K := fun i : Fin n => K i.succ) ht
          intro i
          exact hpar i.succ
        rcases htail with ⟨r, hr⟩
        exact ⟨r.succ, hr⟩

lemma lexCells_pairwise : ∀ {n : ℕ} (K : Fin n → ℕ),
    (lexCells n K).Pairwise (lexLess (K := K)) := by
  intro n
  induction n with
  | zero => intro K; simp [lexCells]
  | succ n ih =>
      intro K
      rw [show lexCells (n + 1) K = (List.finRange (K 0)).flatMap
        (fun a0 => (lexCells n (fun i : Fin n => K i.succ)).map fun tail i =>
          Fin.cases a0 tail i) from rfl]
      simp only [List.flatMap, List.pairwise_flatten, List.pairwise_map]
      constructor
      · intro l hl
        rcases List.mem_map.mp hl with ⟨a0, _, rfl⟩
        rw [List.pairwise_map]
        apply (ih (fun i : Fin n => K i.succ)).imp
        intro b a hba
        right
        exact ⟨rfl, by simpa using hba⟩
      · apply (List.pairwise_lt_finRange (K 0)).imp
        intro a0 b0 hlt x hx y hy
        rcases List.mem_map.mp hx with ⟨tx, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨ty, _, rfl⟩
        exact Or.inl hlt

lemma lexCells_nodup {n : ℕ} (K : Fin n → ℕ) : (lexCells n K).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact (lexCells_pairwise (n := n) K).imp
    (fun {a b} h heq => by
      subst heq
      exact lexLess_irrefl (K := K) h)

/-! ## Generic coordinate-cell predicates -/

abbrev OuterCell {m : ℕ} (lev : Fin (m + 1) → ℕ) :=
  (q : Fin m) → Fin (2 ^ lev q.succ)

abbrev InnerCell (lev : Fin (m + 1) → ℕ) := Fin (2 ^ lev 0)

noncomputable def cellH (lev : Fin (m + 1) → ℕ) (i : Fin (m + 1)) : ℝ :=
  coordH lev i

noncomputable def inInterval (h x : ℝ) (a : ℕ) : Prop :=
  (a : ℝ) * h ≤ x ∧ x ≤ ((a : ℝ) + 1) * h

def inOuterCell {m : ℕ} (lev : Fin (m + 1) → ℕ) (a : OuterCell lev)
    (x : Fin (m + 1) → ℝ) : Prop :=
  ∀ q : Fin m, (a q : ℝ) * coordH lev q.succ ≤ x q.succ ∧
    x q.succ ≤ ((a q : ℝ) + 1) * coordH lev q.succ

noncomputable def cellParity {m : ℕ} {lev : Fin (m + 1) → ℕ}
    (a : OuterCell lev) : Parity m :=
  fun q => decide ((a q).val % 2 = 1)

lemma cellParity_apply {m : ℕ} {lev : Fin (m + 1) → ℕ}
    (a : OuterCell lev) (q : Fin m) :
    cellParity a q = decide ((a q).val % 2 = 1) := rfl

/-- The coefficient-scan state envelope and parameters for a fixed cell. -/
noncomputable def resetR {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    Fin m → ℝ :=
  fun q => A / coordH lev q.succ

noncomputable def resetBeta {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (a : OuterCell lev) : Fin m → ℝ :=
  fun q => (a q : ℝ) * coordH lev q.succ

noncomputable def insertM {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (a : OuterCell lev) (e0 : ℝ) : Fin m → ℝ :=
  fun q => |e0| / coordH lev q.succ

noncomputable def insertT {m : ℕ} (lev : Fin (m + 1) → ℕ) (a0 : InnerCell lev) : ℝ :=
  ((a0 : ℝ) + (1 / 2 : ℝ)) * coordH lev 0

noncomputable def insertC {m : ℕ} (lev : Fin (m + 1) → ℕ) (e0 : ℝ) : ℝ :=
  2 * |e0| / coordH lev 0

lemma idxP_ne_idxX0 {m : ℕ} (η : Parity m) : idxP (m := m) η ≠ idxX 0 :=
  (idxX_ne_idxP 0 η).symm

lemma idxN_ne_idxX0 {m : ℕ} (η : Parity m) : idxN (m := m) η ≠ idxX 0 :=
  (idxX_ne_idxN 0 η).symm

lemma tentV_pos_bounds {h : ℝ} (hh : 0 < h) {a : ℕ} {x : ℝ}
    (hpos : 0 < tentV h a x) : (a : ℝ) * h < x ∧ x < ((a : ℝ) + 1) * h := by
  constructor
  · by_contra hle
    have hzero := tentV_eq_zero_of_le hh.le a (le_of_not_gt hle)
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hge
    have hzero := tentV_eq_zero_of_ge hh.le a (le_of_not_gt hge)
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos

lemma tentV_eq_zero_of_ne {h : ℝ} (hh : 0 < h) {a b : ℕ} {x : ℝ}
    (hab : a ≠ b) (hpos : 0 < tentV h a x) : tentV h b x = 0 := by
  have habd := tentV_pos_bounds hh hpos
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : ((a : ℝ) + 1) * h ≤ (b : ℝ) * h := by
      have : a + 1 ≤ b := Nat.succ_le_of_lt hlt
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hh.le
    exact tentV_eq_zero_of_le hh.le b (habd.2.le.trans hle)
  · have hle : ((b : ℝ) + 1) * h ≤ (a : ℝ) * h := by
      have : b + 1 ≤ a := Nat.succ_le_of_lt hgt
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hh.le
    exact tentV_eq_zero_of_ge hh.le b (hle.trans habd.1.le)

noncomputable def resetArm {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) (z : CrossIdx m → ℝ) : ℝ :=
  ∑ q : Fin m, resetR lev A q * max (resetBeta lev a q - z (outerX q)) 0

lemma resetArm_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) (z : CrossIdx m → ℝ) : 0 ≤ resetArm lev A a z := by
  unfold resetArm
  exact Finset.sum_nonneg (fun q _ => mul_nonneg (by
    unfold resetR
    exact div_nonneg hA (coordH_pos lev q.succ).le)
      (le_max_right _ _))

lemma resetArm_eq_zero_of_inCell {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) {z : CrossIdx m → ℝ}
    (hz : ∀ q, inInterval (coordH lev q.succ) (z (outerX q)) (a q).val) :
    resetArm lev A a z = 0 := by
  unfold resetArm
  apply Finset.sum_eq_zero
  intro q _
  have hzq := hz q
  have hzero : max (resetBeta lev a q - z (outerX q)) 0 = 0 := by
    have hle : resetBeta lev a q - z (outerX q) ≤ 0 := by
      unfold resetBeta
      have hlow := hzq.1
      linarith
    exact max_eq_right hle
  simp [hzero]

lemma resetArm_ge_of_prior {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    {a b : OuterCell lev} {z : CrossIdx m → ℝ}
    (hz : ∀ q, inInterval (coordH lev q.succ) (z (outerX q)) (b q).val)
    {r : Fin m} (hr : (b r).val + 2 ≤ (a r).val) :
    A ≤ resetArm lev A a z := by
  unfold resetArm
  let f : Fin m → ℝ := fun q => resetR lev A q * max (resetBeta lev a q - z (outerX q)) 0
  have hfnn : ∀ q ∈ Finset.univ, 0 ≤ f q := by
    intro q _
    exact mul_nonneg (by
      unfold resetR
      exact div_nonneg hA (coordH_pos lev q.succ).le) (le_max_right _ _)
  have hsum : f r ≤ ∑ q : Fin m, f q :=
    Finset.single_le_sum hfnn (Finset.mem_univ r)
  have hzr := hz r
  have hrcast : ((b r).val : ℝ) + 2 ≤ (a r).val := by exact_mod_cast hr
  have hgap : coordH lev r.succ ≤ resetBeta lev a r - z (outerX r) := by
    unfold resetBeta
    have hb1 : z (outerX r) ≤ ((b r).val : ℝ) * coordH lev r.succ +
        coordH lev r.succ := by
      simpa [add_mul, one_mul, mul_comm] using hzr.2
    have hcast2 : ((b r).val : ℝ) + 2 ≤ (a r).val := by
      have := hrcast
      exact this
    have hdiff : ((a r).val : ℝ) - ((b r).val : ℝ) ≥ 2 := by linarith
    nlinarith [coordH_pos lev r.succ]
  have hmax : coordH lev r.succ ≤ max (resetBeta lev a r - z (outerX r)) 0 :=
    le_max_of_le_left hgap
  have hrpos : 0 < coordH lev r.succ := coordH_pos lev r.succ
  have hfr : A ≤ f r := by
    dsimp [f]
    have hmul : resetR lev A r * coordH lev r.succ = A := by
      unfold resetR
      field_simp [ne_of_gt hrpos]
    calc
      A = resetR lev A r * coordH lev r.succ := hmul.symm
      _ ≤ resetR lev A r * max (resetBeta lev a r - z (outerX r)) 0 := by
        exact mul_le_mul_of_nonneg_left hmax (div_nonneg hA hrpos.le)
  exact hfr.trans hsum

noncomputable def resetP {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : SigBlock (CrossIdx m) :=
  vecResetSig (idxP η) (outerX (m := m)) outerX_injective
    (fun q => outerX_ne_P q η) (resetR lev A) (resetBeta lev a)

noncomputable def resetN {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) : SigBlock (CrossIdx m) :=
  vecResetSig (idxN η) (outerX (m := m)) outerX_injective
    (fun q => outerX_ne_N q η) (resetR lev A) (resetBeta lev a)

noncomputable def resetBlock {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) : SigBlock (CrossIdx m) :=
  (resetP lev A (cellParity a) a).chain (resetN lev A (cellParity a) a)

noncomputable def insertBlock {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev) :
    SigBlock (CrossIdx m) :=
  let η := cellParity a
  let e0 := e a a0
  let s : CrossIdx m := if 0 ≤ e0 then idxP η else idxN η
  maskedSig s (idxX 0)
    (by
      dsimp [s]
      split_ifs
      · exact idxP_ne_idxX0 η
      · exact idxN_ne_idxX0 η)
    (outerX (m := m)) outerX_injective
    (fun q => by
      dsimp [s]
      split_ifs
      · exact outerX_ne_P q η
      · exact outerX_ne_N q η)
    (outerX_ne_X0)
    (insertC lev e0) (insertT lev a0) (coordH lev 0)
    (insertM lev a e0) (resetBeta lev a)

noncomputable def insertValue {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    (z : CrossIdx m → ℝ) : ℝ :=
  let e0 := e a a0
  insertC lev e0 * (coordH lev 0 / 2 - max (z (idxX 0) - insertT lev a0) 0 -
      max (insertT lev a0 - z (idxX 0)) 0) -
    ∑ q : Fin m, insertM lev a e0 q *
      max (resetBeta lev a q - z (outerX q)) 0

lemma resetBlock_eval {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) (z : CrossIdx m → ℝ) (hz : ∀ u, 0 ≤ z u) :
    (resetBlock lev A a).evalVec z =
      Function.update
        (Function.update z (idxP (cellParity a))
          (min (z (idxP (cellParity a))) (resetArm lev A a z)))
        (idxN (cellParity a))
        (min (z (idxN (cellParity a))) (resetArm lev A a z)) := by
  classical
  unfold resetBlock
  let η := cellParity a
  let arm := resetArm lev A a z
  have harm : 0 ≤ arm := resetArm_nonneg lev hA a z
  have hP : (resetP lev A η a).evalVec z =
      Function.update z (idxP η) (min (z (idxP η)) arm) := by
    simpa [resetP, η, arm] using
      vecResetSig_eval (idxP η) (outerX (m := m)) outerX_injective
        (fun q => outerX_ne_P q η) (resetR lev A) (resetBeta lev a) z hz
  have hzP : ∀ u, 0 ≤ (resetP lev A η a).evalVec z u := by
    intro u
    rw [hP]
    by_cases hu : u = idxP η
    · subst hu
      simp only [Function.update_self]
      exact le_min (hz (idxP η)) harm
    · simp [Function.update, hu, hz u]
  have hchain := SigBlock.evalVec_chain (resetP lev A η a) (resetN lev A η a) z hzP
  rw [hchain]
  let y := (resetP lev A η a).evalVec z
  have hN : (resetN lev A η a).evalVec y =
      Function.update y (idxN η) (min (y (idxN η)) arm) := by
    have hNarm : resetArm lev A a y = arm := by
      unfold resetArm
      refine Finset.sum_congr rfl ?_
      intro q _
      have hpres : y (outerX q) = z (outerX q) := by
        change (resetP lev A η a).evalVec z (outerX q) = z (outerX q)
        rw [hP]
        have hne : outerX q ≠ idxP η := outerX_ne_P q η
        simp [Function.update, hne]
      simp [hpres]
    change (vecResetSig (idxN η) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_N q η) (resetR lev A) (resetBeta lev a)).evalVec y = _
    have hN0 : (vecResetSig (idxN η) (outerX (m := m)) outerX_injective
        (fun q => outerX_ne_N q η) (resetR lev A) (resetBeta lev a)).evalVec y =
        Function.update y (idxN η) (min (y (idxN η)) (resetArm lev A a y)) := by
      simpa [resetArm, η] using
        vecResetSig_eval (idxN η) (outerX (m := m)) outerX_injective
          (fun q => outerX_ne_N q η) (resetR lev A) (resetBeta lev a) y hzP
    rw [hN0, hNarm]
  rw [hN]
  change Function.update y (idxN η) (min (y (idxN η)) arm) =
    Function.update (Function.update z (idxP η) (min (z (idxP η)) arm))
      (idxN η) (min (z (idxN η)) arm)
  have hy : y = Function.update z (idxP η) (min (z (idxP η)) arm) := hP
  rw [hy]
  ext u
  by_cases hup : u = idxP η
  · subst hup
    have hne : idxP η ≠ idxN η := idxP_ne_idxN _ η
    simp [Function.update, hne]
  · by_cases hun : u = idxN η
    · subst hun
      simp [Function.update, hup]
    · simp [Function.update, hup, hun]

lemma insertBlock_eval {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    (z : CrossIdx m → ℝ) (hz : ∀ u, 0 ≤ z u) :
    let η := cellParity a
    let s : CrossIdx m := if 0 ≤ e a a0 then idxP η else idxN η
    (insertBlock lev e a a0).evalVec z =
      Function.update z s (max (z s) (insertValue lev e a a0 z)) := by
  classical
  dsimp only
  let η := cellParity a
  let e0 := e a a0
  let s : CrossIdx m := if 0 ≤ e0 then idxP η else idxN η
  have hsX : s ≠ idxX 0 := by
    dsimp [s]
    split_ifs
    · exact idxP_ne_idxX0 η
    · exact idxN_ne_idxX0 η
  have hsout : ∀ q, outerX (m := m) q ≠ s := by
    intro q
    dsimp [s]
    split_ifs
    · exact outerX_ne_P q η
    · exact outerX_ne_N q η
  unfold insertBlock
  dsimp only
  rw [maskedSig_eval s (idxX 0) hsX (outerX (m := m)) outerX_injective
    (fun q => hsout q) (outerX_ne_X0) (insertC lev e0) (insertT lev a0)
    (coordH lev 0) (insertM lev a e0) (resetBeta lev a) z hz]
  rfl

lemma insertC_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (e0 : ℝ) :
    0 ≤ insertC lev e0 := by
  unfold insertC
  exact div_nonneg (mul_nonneg (by norm_num) (abs_nonneg e0)) (coordH_pos lev 0).le

lemma insertValue_le_abs {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    (z : CrossIdx m → ℝ) :
    insertValue lev e a a0 z ≤ |e a a0| := by
  classical
  let e0 := e a a0
  let h0 := coordH lev 0
  have hh0 : 0 < h0 := coordH_pos lev 0
  have hc0 : 0 ≤ insertC lev e0 := insertC_nonneg lev e0
  have hmax1 : 0 ≤ max (z (idxX 0) - insertT lev a0) 0 := le_max_right _ _
  have hmax2 : 0 ≤ max (insertT lev a0 - z (idxX 0)) 0 := le_max_right _ _
  have htau : h0 / 2 - max (z (idxX 0) - insertT lev a0) 0 -
      max (insertT lev a0 - z (idxX 0)) 0 ≤ h0 / 2 := by
    linarith
  have hterm : insertC lev e0 * (h0 / 2 - max (z (idxX 0) - insertT lev a0) 0 -
      max (insertT lev a0 - z (idxX 0)) 0) ≤ |e0| := by
    calc
      _ ≤ insertC lev e0 * (h0 / 2) := mul_le_mul_of_nonneg_left htau hc0
      _ = |e0| := by
        unfold insertC
        have : (2 * |e0| / h0) * (h0 / 2) = |e0| := by
          field_simp [ne_of_gt hh0]
        exact this
  have hsum_nonneg : 0 ≤ ∑ q : Fin m, insertM lev a e0 q *
      max (resetBeta lev a q - z (outerX q)) 0 := by
    exact Finset.sum_nonneg (fun q _ => mul_nonneg (by
      unfold insertM
      exact div_nonneg (abs_nonneg e0) (coordH_pos lev q.succ).le)
      (le_max_right _ _))
  unfold insertValue
  dsimp only
  linarith

lemma insertValue_eq_raw_of_inCell {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ q, inInterval (coordH lev q.succ) (z (outerX q)) (a q).val) :
    insertValue lev e a a0 z =
      insertC lev (e a a0) * tentRaw (coordH lev 0) a0.val (z (idxX 0)) := by
  unfold insertValue
  have hsum : (∑ q : Fin m, insertM lev a (e a a0) q *
      max (resetBeta lev a q - z (outerX q)) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    have hq := hz q
    have hzero : max (resetBeta lev a q - z (outerX q)) 0 = 0 := by
      apply max_eq_right
      unfold resetBeta
      have hlow := hq.1
      linarith
    simp [hzero]
  change insertC lev (e a a0) * (coordH lev 0 / 2 -
      max (z (idxX 0) - insertT lev a0) 0 -
      max (insertT lev a0 - z (idxX 0)) 0) -
      ∑ q : Fin m, insertM lev a (e a a0) q *
        max (resetBeta lev a q - z (outerX q)) 0 = _
  rw [hsum, sub_zero]
  unfold tentRaw tentMid insertT
  congr 2

lemma insertValue_le_zero_of_prior {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {a b : OuterCell lev}
    (a0 : InnerCell lev) {z : CrossIdx m → ℝ}
    (hz : ∀ q, inInterval (coordH lev q.succ) (z (outerX q)) (b q).val)
    {r : Fin m} (hr : (b r).val + 2 ≤ (a r).val) :
    insertValue lev e a a0 z ≤ 0 := by
  classical
  let e0 := e a a0
  have hupper := insertValue_le_abs lev e a a0 z
  have hzr := hz r
  let hrpos : 0 < coordH lev r.succ := coordH_pos lev r.succ
  have hgap : coordH lev r.succ ≤ resetBeta lev a r - z (outerX r) := by
    unfold resetBeta
    have hb1 : z (outerX r) ≤ ((b r).val : ℝ) * coordH lev r.succ +
        coordH lev r.succ := by
      simpa [add_mul, one_mul, mul_comm] using hzr.2
    have hrcast : ((b r).val : ℝ) + 2 ≤ (a r).val := by exact_mod_cast hr
    have hdiff : ((a r).val : ℝ) - ((b r).val : ℝ) ≥ 2 := by linarith
    nlinarith [hrpos]
  have hmax : coordH lev r.succ ≤ max (resetBeta lev a r - z (outerX r)) 0 :=
    le_max_of_le_left hgap
  have hmask_term : |e0| ≤ insertM lev a e0 r *
      max (resetBeta lev a r - z (outerX r)) 0 := by
    unfold insertM
    have hmul : (|e0| / coordH lev r.succ) * coordH lev r.succ = |e0| := by
      field_simp [ne_of_gt hrpos]
    calc
      |e0| = (|e0| / coordH lev r.succ) * coordH lev r.succ := hmul.symm
      _ ≤ (|e0| / coordH lev r.succ) *
          max (resetBeta lev a r - z (outerX r)) 0 := by
        exact mul_le_mul_of_nonneg_left hmax
          (div_nonneg (abs_nonneg e0) hrpos.le)
  have hsum : insertM lev a e0 r * max (resetBeta lev a r - z (outerX r)) 0 ≤
      ∑ q : Fin m, insertM lev a e0 q *
        max (resetBeta lev a q - z (outerX q)) 0 := by
    exact Finset.single_le_sum (f := fun q : Fin m => insertM lev a e0 q *
      max (resetBeta lev a q - z (outerX q)) 0)
      (fun q _ => mul_nonneg (by
        unfold insertM
        exact div_nonneg (abs_nonneg e0) (coordH_pos lev q.succ).le)
        (le_max_right _ _))
      (Finset.mem_univ r)
  have hterm_le : insertC lev e0 * (coordH lev 0 / 2 -
      max (z (idxX 0) - insertT lev a0) 0 -
      max (insertT lev a0 - z (idxX 0)) 0) ≤ |e0| := by
    have hh0 : 0 < coordH lev 0 := coordH_pos lev 0
    have htau : coordH lev 0 / 2 - max (z (idxX 0) - insertT lev a0) 0 -
        max (insertT lev a0 - z (idxX 0)) 0 ≤ coordH lev 0 / 2 := by
      have h1 := le_max_right (z (idxX 0) - insertT lev a0) 0
      have h2 := le_max_right (insertT lev a0 - z (idxX 0)) 0
      linarith
    calc
      _ ≤ insertC lev e0 * (coordH lev 0 / 2) :=
        mul_le_mul_of_nonneg_left htau (insertC_nonneg lev e0)
      _ = |e0| := by
        unfold insertC
        field_simp [ne_of_gt hh0]
  unfold insertValue
  dsimp only
  linarith

def strictOuter {m : ℕ} (lev : Fin (m + 1) → ℕ) (a : OuterCell lev)
    (x : Fin (m + 1) → ℝ) : Prop :=
  ∀ q : Fin m, (a q : ℝ) * coordH lev q.succ < x q.succ ∧
    x q.succ < ((a q : ℝ) + 1) * coordH lev q.succ

lemma inOuterCell_of_strict {m : ℕ} {lev : Fin (m + 1) → ℕ}
    {a : OuterCell lev} {x : Fin (m + 1) → ℝ} (h : strictOuter lev a x) :
    inOuterCell lev a x := by
  intro q
  exact ⟨(h q).1.le, (h q).2.le⟩

lemma coordinate_inCell_of_strict {m : ℕ} {lev : Fin (m + 1) → ℕ}
    {a : OuterCell lev} {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : strictOuter lev a x) (hX : ∀ i, z (idxX i) = x i) :
    ∀ q, inInterval (coordH lev q.succ) (z (outerX q)) (a q).val := by
  intro q
  have hz : z (outerX q) = x q.succ := by simpa [outerX] using hX q.succ
  rw [hz]
  exact ⟨(hx q).1.le, (hx q).2.le⟩

lemma coordinate_inCell_of_inOuterCell {m : ℕ} {lev : Fin (m + 1) → ℕ}
    {a : OuterCell lev} {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : inOuterCell lev a x) (hX : ∀ i, z (idxX i) = x i) :
    ∀ q, inInterval (coordH lev q.succ) (z (outerX q)) (a q).val := by
  intro q
  have hz : z (outerX q) = x q.succ := by simpa [outerX] using hX q.succ
  rw [hz]
  exact hx q

lemma resetArm_eq_zero_of_strict {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : strictOuter lev a x) (hX : ∀ i, z (idxX i) = x i) :
    resetArm lev A a z = 0 :=
  resetArm_eq_zero_of_inCell lev A a (coordinate_inCell_of_strict hx hX)

lemma resetArm_eq_zero_of_inOuterCell {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : inOuterCell lev a x) (hX : ∀ i, z (idxX i) = x i) :
    resetArm lev A a z = 0 :=
  resetArm_eq_zero_of_inCell lev A a (coordinate_inCell_of_inOuterCell hx hX)

lemma resetArm_ge_of_prior_strict {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    {a b : OuterCell lev} {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : strictOuter lev b x) (hX : ∀ i, z (idxX i) = x i)
    {r : Fin m} (hr : (b r).val + 2 ≤ (a r).val) :
    A ≤ resetArm lev A a z :=
  resetArm_ge_of_prior lev hA (coordinate_inCell_of_strict hx hX) hr

lemma resetArm_ge_of_prior_inOuterCell {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    {a b : OuterCell lev} {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : inOuterCell lev b x) (hX : ∀ i, z (idxX i) = x i)
    {r : Fin m} (hr : (b r).val + 2 ≤ (a r).val) :
    A ≤ resetArm lev A a z :=
  resetArm_ge_of_prior lev hA (coordinate_inCell_of_inOuterCell hx hX) hr

lemma insertValue_le_zero_of_prior_strict {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {a b : OuterCell lev}
    (a0 : InnerCell lev) {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : strictOuter lev b x) (hX : ∀ i, z (idxX i) = x i)
    {r : Fin m} (hr : (b r).val + 2 ≤ (a r).val) :
    insertValue lev e a a0 z ≤ 0 :=
  insertValue_le_zero_of_prior lev e a0 (coordinate_inCell_of_strict hx hX) hr

lemma insertValue_le_zero_of_prior_inOuterCell {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {a b : OuterCell lev}
    (a0 : InnerCell lev) {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : inOuterCell lev b x) (hX : ∀ i, z (idxX i) = x i)
    {r : Fin m} (hr : (b r).val + 2 ≤ (a r).val) :
    insertValue lev e a a0 z ≤ 0 :=
  insertValue_le_zero_of_prior lev e a0 (coordinate_inCell_of_inOuterCell hx hX) hr

lemma insertValue_eq_raw_of_strict {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : strictOuter lev a x) (hX : ∀ i, z (idxX i) = x i) :
    insertValue lev e a a0 z =
      insertC lev (e a a0) * tentRaw (coordH lev 0) a0.val (z (idxX 0)) :=
  insertValue_eq_raw_of_inCell lev e a a0 (coordinate_inCell_of_strict hx hX)

lemma insertValue_eq_raw_of_inOuterCell {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} {x : Fin (m + 1) → ℝ}
    (hx : inOuterCell lev a x) (hX : ∀ i, z (idxX i) = x i) :
    insertValue lev e a a0 z =
      insertC lev (e a a0) * tentRaw (coordH lev 0) a0.val (z (idxX 0)) :=
  insertValue_eq_raw_of_inCell lev e a a0 (coordinate_inCell_of_inOuterCell hx hX)

lemma tentRaw_pos_of_pos {h : ℝ} {a : ℕ} {x : ℝ} (hp : 0 < tentRaw h a x) :
    0 < tentV h a x := by
  simp [tentV, hp]

lemma tentRaw_nonpos_of_ne_of_pos {h : ℝ} (hh : 0 < h) {a b : ℕ} {x : ℝ}
    (hab : a ≠ b) (hp : 0 < tentRaw h a x) : tentRaw h b x ≤ 0 := by
  have hzero : tentV h b x = 0 :=
    tentV_eq_zero_of_ne hh hab (tentRaw_pos_of_pos hp)
  unfold tentV at hzero
  have hle : tentRaw h b x ≤ max (tentRaw h b x) 0 := le_max_left _ _
  rwa [hzero] at hle

noncomputable def innerCandP {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ)
    (a0 : InnerCell lev) : ℝ :=
  if 0 ≤ e a a0 then
    insertC lev (e a a0) * tentRaw (coordH lev 0) a0.val x1
  else 0

noncomputable def innerCandN {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ)
    (a0 : InnerCell lev) : ℝ :=
  if e a a0 < 0 then
    insertC lev (e a a0) * tentRaw (coordH lev 0) a0.val x1
  else 0

noncomputable def coeffP {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ) : ℝ :=
  ((List.finRange (2 ^ lev 0)).map fun a0 =>
    max (innerCandP lev e a x1 a0) 0).sum

noncomputable def coeffN {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ) : ℝ :=
  ((List.finRange (2 ^ lev 0)).map fun a0 =>
    max (innerCandN lev e a x1 a0) 0).sum

lemma list_foldl_max_of_nonpos {α : Type} (l : List α) (f : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ 0) {s : ℝ} (hs : 0 ≤ s) :
    l.foldl (fun acc a => max acc (f a)) s = s := by
  induction l generalizing s with
  | nil => rfl
  | cons a as ih =>
      have ha : f a ≤ 0 := h a (by simp)
      have has : ∀ b ∈ as, f b ≤ 0 := by
        intro b hb
        exact h b (by simp [hb])
      have hmax : max s (f a) = s := max_eq_left (ha.trans hs)
      rw [List.foldl_cons, hmax]
      exact ih has hs

lemma list_foldl_max_eq_sum_pos {α : Type} (l : List α) (f : α → ℝ)
    (hnd : l.Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ¬(0 < f a ∧ 0 < f b)) :
    l.foldl (fun acc a => max acc (f a)) 0 =
      (l.map fun a => max (f a) 0).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      have htail : ∀ b ∈ as, ∀ c ∈ as, b ≠ c → ¬(0 < f b ∧ 0 < f c) := by
        intro b hb c hc hbc
        exact hdisj b (by simp [hb]) c (by simp [hc]) hbc
      have hndAs : as.Nodup := hnd'.2
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases ha : 0 < f a
      · have hnonpos : ∀ b ∈ as, f b ≤ 0 := by
          intro b hb
          by_contra hpos
          have hne : a ≠ b := by
            intro hEq
            subst hEq
            exact hnd'.1 hb
          exact hdisj a (by simp) b (by simp [hb]) hne ⟨ha, lt_of_not_ge hpos⟩
        have hmax : max (0 : ℝ) (f a) = f a := max_eq_right ha.le
        have hmaxR : max (f a) 0 = f a := max_eq_left ha.le
        have hsumzero : (as.map fun b => max (f b) 0).sum = 0 := by
          apply List.sum_eq_zero
          intro b hb
          rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
          exact max_eq_right (hnonpos c hc)
        rw [hmax, list_foldl_max_of_nonpos as f hnonpos ha.le, hsumzero, hmaxR, add_zero]
      · have hle : f a ≤ 0 := le_of_not_gt ha
        have hmax : max (0 : ℝ) (f a) = 0 := max_eq_left hle
        have hmaxR : max (f a) 0 = 0 := max_eq_right hle
        rw [hmax, ih hndAs htail, hmaxR, zero_add]

lemma innerCandP_disjoint {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ)
    {a0 b0 : InnerCell lev} (hab : a0 ≠ b0) :
    ¬(0 < innerCandP lev e a x1 a0 ∧ 0 < innerCandP lev e a x1 b0) := by
  intro h
  have hposA := h.1
  have hposB := h.2
  unfold innerCandP at hposA hposB
  have hapos : 0 < tentRaw (coordH lev 0) a0.val x1 := by
    by_cases he : 0 ≤ e a a0
    · simp only [if_pos he] at hposA
      by_contra hnot
      have htr : tentRaw (coordH lev 0) a0.val x1 ≤ 0 := le_of_not_gt hnot
      have hc := insertC_nonneg lev (e a a0)
      have : insertC lev (e a a0) * tentRaw (coordH lev 0) a0.val x1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc htr
      exact not_lt_of_ge this hposA
    · simp [he] at hposA
  have htrb : tentRaw (coordH lev 0) b0.val x1 ≤ 0 :=
    tentRaw_nonpos_of_ne_of_pos (coordH_pos lev 0)
      (by intro hval; exact hab (Fin.ext hval)) hapos
  by_cases he : 0 ≤ e a b0
  · simp only [if_pos he] at hposB
    have hc := insertC_nonneg lev (e a b0)
    have : insertC lev (e a b0) * tentRaw (coordH lev 0) b0.val x1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc htrb
    exact not_lt_of_ge this hposB
  · simp [he] at hposB

lemma innerCandN_disjoint {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ)
    {a0 b0 : InnerCell lev} (hab : a0 ≠ b0) :
    ¬(0 < innerCandN lev e a x1 a0 ∧ 0 < innerCandN lev e a x1 b0) := by
  intro h
  have hposA := h.1
  have hposB := h.2
  unfold innerCandN at hposA hposB
  have hapos : 0 < tentRaw (coordH lev 0) a0.val x1 := by
    by_cases he : e a a0 < 0
    · simp only [if_pos he] at hposA
      by_contra hnot
      have htr : tentRaw (coordH lev 0) a0.val x1 ≤ 0 := le_of_not_gt hnot
      have hc := insertC_nonneg lev (e a a0)
      have : insertC lev (e a a0) * tentRaw (coordH lev 0) a0.val x1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc htr
      exact not_lt_of_ge this hposA
    · simp [he] at hposA
  have htrb : tentRaw (coordH lev 0) b0.val x1 ≤ 0 :=
    tentRaw_nonpos_of_ne_of_pos (coordH_pos lev 0)
      (by intro hval; exact hab (Fin.ext hval)) hapos
  by_cases he : e a b0 < 0
  · simp only [if_pos he] at hposB
    have hc := insertC_nonneg lev (e a b0)
    have : insertC lev (e a b0) * tentRaw (coordH lev 0) b0.val x1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc htrb
    exact not_lt_of_ge this hposB
  · simp [he] at hposB

lemma coeffP_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ) :
    0 ≤ coeffP lev e a x1 := by
  unfold coeffP
  exact List.sum_nonneg (by
    intro y hy
    rcases List.mem_map.mp hy with ⟨a0, _, rfl⟩
    exact le_max_right _ _)

lemma coeffN_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (x1 : ℝ) :
    0 ≤ coeffN lev e a x1 := by
  unfold coeffN
  exact List.sum_nonneg (by
    intro y hy
    rcases List.mem_map.mp hy with ⟨a0, _, rfl⟩
    exact le_max_right _ _)

lemma coeffP_le_bound {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (a : OuterCell lev) (x1 : ℝ) :
    coeffP lev e a x1 ≤ A * (2 ^ lev 0 : ℝ) := by
  unfold coeffP
  have hpos : 0 < 2 ^ lev 0 := pow_pos (by norm_num) _
  have hA0 : 0 ≤ A := (abs_nonneg (e a ⟨0, hpos⟩)).trans (he a ⟨0, hpos⟩)
  have hterm : ∀ a0 : InnerCell lev, max (innerCandP lev e a x1 a0) 0 ≤ A := by
    intro a0
    apply max_le
    · unfold innerCandP
      by_cases h0 : 0 ≤ e a a0
      · simp only [if_pos h0]
        have hcand : insertC lev (e a a0) * tentRaw (coordH lev 0) a0.val x1 ≤
            insertC lev (e a a0) * (coordH lev 0 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (insertC_nonneg lev _)
          exact tentRaw_le_half _ _ _
        have heq : insertC lev (e a a0) * (coordH lev 0 / 2) = |e a a0| := by
          unfold insertC
          have hh : coordH lev 0 ≠ 0 := ne_of_gt (coordH_pos lev 0)
          field_simp [hh]
        exact hcand.trans ((le_of_eq heq).trans (he a a0))
      · simp [h0]
        exact hA0
    · exact hA0
  have hsum : ((List.finRange (2 ^ lev 0)).map fun a0 =>
      max (innerCandP lev e a x1 a0) 0).sum ≤
      ((List.finRange (2 ^ lev 0)).map fun _ => A).sum := by
    exact List.sum_le_sum (l := List.finRange (2 ^ lev 0))
      (f := fun a0 => max (innerCandP lev e a x1 a0) 0)
      (g := fun _ => A) (by intro a0 _; exact hterm a0)
  have hlen : ((List.finRange (2 ^ lev 0)).map fun _ => A).sum =
      A * (2 ^ lev 0 : ℝ) := by
    simp [List.map_const', List.sum_replicate, Nat.cast_pow]
    ring
  exact hsum.trans hlen.le

lemma insertBlock_eval_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) :
    ∀ u, 0 ≤ (insertBlock lev e a a0).evalVec z u := by
  classical
  intro u
  rw [insertBlock_eval lev e a a0 z hz]
  by_cases hus : u = (if 0 ≤ e a a0 then idxP (cellParity a) else idxN (cellParity a))
  · subst hus
    simp only [Function.update_self]
    exact (hz _).trans (le_max_left _ _)
  · simp [Function.update, hus, hz u]

lemma resetBlock_eval_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) :
    ∀ u, 0 ≤ (resetBlock lev A a).evalVec z u := by
  intro u
  rw [resetBlock_eval lev hA a z hz]
  by_cases hp : u = idxP (cellParity a)
  · subst hp
    have hne : idxP (cellParity a) ≠ idxN (cellParity a) := idxP_ne_idxN _ _
    rw [Function.update_of_ne hne, Function.update_self]
    exact le_min (hz _) (resetArm_nonneg lev hA a z)
  · by_cases hn : u = idxN (cellParity a)
    · subst hn
      simp only [Function.update_self]
      exact le_min (hz _) (resetArm_nonneg lev hA a z)
    · simp [Function.update, hp, hn, hz u]

lemma coeff_le_of_state {m : ℕ} {A : ℝ} {z : CrossIdx m → ℝ}
    (hp : ∀ η, z (idxP η) ≤ A) (hn : ∀ η, z (idxN η) ≤ A)
    (s : CrossIdx m) (hs : (∃ η, s = idxP η) ∨ (∃ η, s = idxN η)) : z s ≤ A := by
  rcases hs with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · exact hp η
  · exact hn η

lemma insertBlock_eval_coeffBound {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A) :
    (∀ η, (insertBlock lev e a a0).evalVec z (idxP η) ≤ A) ∧
    (∀ η, (insertBlock lev e a a0).evalVec z (idxN η) ≤ A) := by
  classical
  let η0 := cellParity a
  have hiv : insertValue lev e a a0 z ≤ A :=
    (insertValue_le_abs lev e a a0 z).trans (he a a0)
  have heval := insertBlock_eval lev e a a0 z hz
  constructor
  · intro η
    rw [heval]
    change Function.update z
      (if 0 ≤ e a a0 then idxP η0 else idxN η0)
      (max (z (if 0 ≤ e a a0 then idxP η0 else idxN η0)) (insertValue lev e a a0 z))
      (idxP η) ≤ A
    by_cases hsign : 0 ≤ e a a0
    · rw [if_pos hsign]
      by_cases hη : idxP η = idxP η0
      · rw [hη, Function.update_self]
        exact max_le (hP η0) hiv
      · rw [Function.update_of_ne hη]
        exact hP η
    · rw [if_neg hsign]
      have hη : idxP η ≠ idxN η0 := by simp [idxP, idxN]
      rw [Function.update_of_ne hη]
      exact hP η
  · intro η
    rw [heval]
    change Function.update z
      (if 0 ≤ e a a0 then idxP η0 else idxN η0)
      (max (z (if 0 ≤ e a a0 then idxP η0 else idxN η0)) (insertValue lev e a a0 z))
      (idxN η) ≤ A
    by_cases hsign : 0 ≤ e a a0
    · rw [if_pos hsign]
      have hη : idxN η ≠ idxP η0 := by simp [idxP, idxN]
      rw [Function.update_of_ne hη]
      exact hN η
    · rw [if_neg hsign]
      by_cases hη : idxN η = idxN η0
      · rw [hη, Function.update_self]
        exact max_le (hN η0) hiv
      · rw [Function.update_of_ne hη]
        exact hN η

lemma resetBlock_eval_coeffBound {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A) :
    (∀ η, (resetBlock lev A a).evalVec z (idxP η) ≤ A) ∧
    (∀ η, (resetBlock lev A a).evalVec z (idxN η) ≤ A) := by
  classical
  let η0 := cellParity a
  have hηne : idxP η0 ≠ idxN η0 := idxP_ne_idxN _ η0
  have heval := resetBlock_eval lev hA a z hz
  constructor
  · intro η
    rw [heval]
    change Function.update (Function.update z (idxP η0)
        (min (z (idxP η0)) (resetArm lev A a z))) (idxN η0)
        (min (z (idxN η0)) (resetArm lev A a z)) (idxP η) ≤ A
    by_cases hPη : idxP η = idxP η0
    · rw [hPη, Function.update_of_ne hηne, Function.update_self]
      exact (min_le_left _ _).trans (hP η0)
    · by_cases hNη : idxP η = idxN η0
      · rw [hNη, Function.update_self]
        exact (min_le_left _ _).trans (hN η0)
      · rw [Function.update_of_ne hNη, Function.update_of_ne hPη]
        exact hP η
  · intro η
    rw [heval]
    change Function.update (Function.update z (idxP η0)
        (min (z (idxP η0)) (resetArm lev A a z))) (idxN η0)
        (min (z (idxN η0)) (resetArm lev A a z)) (idxN η) ≤ A
    by_cases hNη : idxN η = idxN η0
    · rw [hNη, Function.update_self]
      exact (min_le_left _ _).trans (hN η0)
    · by_cases hPη : idxN η = idxP η0
      · rw [hPη, Function.update_of_ne hηne, Function.update_self]
        exact (min_le_left _ _).trans (hP η0)
      · rw [Function.update_of_ne hNη, Function.update_of_ne hPη]
        exact hN η

lemma resetBlock_eval_of_other {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    {u : CrossIdx m} (hup : u ≠ idxP (cellParity a)) (hun : u ≠ idxN (cellParity a)) :
    (resetBlock lev A a).evalVec z u = z u := by
  rw [resetBlock_eval lev hA a z hz]
  simp [Function.update, hup, hun]

lemma insertBlock_eval_of_other {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    {u : CrossIdx m}
    (hu : u ≠ (if 0 ≤ e a a0 then idxP (cellParity a) else idxN (cellParity a))) :
    (insertBlock lev e a a0).evalVec z u = z u := by
  rw [insertBlock_eval lev e a a0 z hz]
  simp [Function.update, hu]

lemma insertBlock_eval_X {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (i : Fin (m + 1)) :
    (insertBlock lev e a a0).evalVec z (idxX i) = z (idxX i) := by
  apply insertBlock_eval_of_other lev e a a0 hz (u := idxX i)
  dsimp
  split_ifs <;> simp [idxP, idxN, idxX]

lemma resetBlock_eval_X {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (i : Fin (m + 1)) :
    (resetBlock lev A a).evalVec z (idxX i) = z (idxX i) := by
  apply resetBlock_eval_of_other lev hA a hz (u := idxX i) <;>
    simp [idxP, idxN, idxX]

lemma inner_insert_fold {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (a : OuterCell lev)
    (x : Fin (m + 1) → ℝ) (hx : inOuterCell lev a x)
    (z : CrossIdx m → ℝ) (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    (hX : ∀ i, z (idxX i) = x i) :
    ∀ L : List (InnerCell lev),
      let z' := L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) z
      (∀ u, 0 ≤ z' u) ∧
      (∀ η, z' (idxP η) ≤ A) ∧ (∀ η, z' (idxN η) ≤ A) ∧
      z' (idxP (cellParity a)) =
        L.foldl (fun p a0 => max p (innerCandP lev e a (z (idxX 0)) a0))
          (z (idxP (cellParity a))) ∧
      z' (idxN (cellParity a)) =
        L.foldl (fun p a0 => max p (innerCandN lev e a (z (idxX 0)) a0))
          (z (idxN (cellParity a))) ∧
      (∀ i, z' (idxX i) = x i) := by
  intro L
  induction L generalizing z with
  | nil =>
      exact ⟨hz, hP, hN, rfl, rfl, hX⟩
  | cons a0 as ih =>
      let y := (insertBlock lev e a a0).evalVec z
      have hynonneg := insertBlock_eval_nonneg lev e a a0 hz
      have hybounds := insertBlock_eval_coeffBound lev e he a a0 hz hP hN
      have hyX : ∀ i, y (idxX i) = x i := by
        intro i
        dsimp [y]
        rw [insertBlock_eval_X lev e a a0 hz i]
        exact hX i
      have hIH := ih y hynonneg hybounds.1 hybounds.2 hyX
      have hy0 : y (idxX 0) = z (idxX 0) := by
        dsimp [y]
        rw [insertBlock_eval_X lev e a a0 hz 0]
      have hfold : (a0 :: as).foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) z =
          as.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) y := by
        rfl
      rw [hfold]
      refine ⟨hIH.1, hIH.2.1, hIH.2.2.1, ?_, ?_, hIH.2.2.2.2.2⟩
      · rw [hIH.2.2.2.1]
        simp only [hy0]
        rw [List.foldl_cons]
        have hPval : y (idxP (cellParity a)) =
            max (z (idxP (cellParity a))) (innerCandP lev e a (z (idxX 0)) a0) := by
          dsimp [y]
          rw [insertBlock_eval lev e a a0 z hz]
          by_cases hsign : 0 ≤ e a a0
          · have hs : (if 0 ≤ e a a0 then idxP (cellParity a) else idxN (cellParity a)) =
                idxP (cellParity a) := if_pos hsign
            rw [hs, Function.update_self,
              insertValue_eq_raw_of_inCell lev e a a0
                (coordinate_inCell_of_inOuterCell hx hX)]
            simp only [innerCandP, hsign, if_pos]
          · have hs : (if 0 ≤ e a a0 then idxP (cellParity a) else idxN (cellParity a)) =
                idxN (cellParity a) := if_neg hsign
            have hne : idxP (cellParity a) ≠ idxN (cellParity a) := idxP_ne_idxN _ _
            rw [hs, Function.update_of_ne hne]
            have hzero : innerCandP lev e a (z (idxX 0)) a0 = 0 := by
              simp [innerCandP, hsign]
            rw [hzero]
            exact (max_eq_left (hz (idxP (cellParity a)))).symm
        rw [hPval]
      · rw [hIH.2.2.2.2.1]
        simp only [hy0]
        rw [List.foldl_cons]
        have hNval : y (idxN (cellParity a)) =
            max (z (idxN (cellParity a))) (innerCandN lev e a (z (idxX 0)) a0) := by
          dsimp [y]
          rw [insertBlock_eval lev e a a0 z hz]
          by_cases hsign : 0 ≤ e a a0
          · have hs : (if 0 ≤ e a a0 then idxP (cellParity a) else idxN (cellParity a)) =
                idxP (cellParity a) := if_pos hsign
            have hne : idxN (cellParity a) ≠ idxP (cellParity a) := (idxP_ne_idxN _ _).symm
            rw [hs, Function.update_of_ne hne]
            have hzero : innerCandN lev e a (z (idxX 0)) a0 = 0 := by
              simp [innerCandN, hsign]
            rw [hzero]
            exact (max_eq_left (hz (idxN (cellParity a)))).symm
          · have hsign' : e a a0 < 0 := lt_of_not_ge hsign
            have hs : (if 0 ≤ e a a0 then idxP (cellParity a) else idxN (cellParity a)) =
                idxN (cellParity a) := if_neg hsign
            rw [hs, Function.update_self,
              insertValue_eq_raw_of_inOuterCell lev e a a0 hx hX]
            simp only [innerCandN, hsign', if_pos]
        rw [hNval]

noncomputable def evalBlocks {S : Type} [Fintype S] [DecidableEq S]
    (Bs : List (SigBlock S)) (z : S → ℝ) : S → ℝ :=
  Bs.foldl (fun y B => B.evalVec y) z

lemma evalBlocks_append {S : Type} [Fintype S] [DecidableEq S]
    (As Bs : List (SigBlock S)) (z : S → ℝ) :
    evalBlocks (As ++ Bs) z = evalBlocks Bs (evalBlocks As z) := by
  simp [evalBlocks, List.foldl_append]

lemma evalBlocks_flatMap {S α : Type} [Fintype S] [DecidableEq S]
    (L : List α) (F : α → List (SigBlock S)) (z : S → ℝ) :
    evalBlocks (L.flatMap F) z = L.foldl (fun y a => evalBlocks (F a) y) z := by
  induction L generalizing z with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons]
      rw [evalBlocks_append]
      exact ih _

lemma evalBlocks_chainList {S : Type} [Fintype S] [DecidableEq S]
    (Bs : List (SigBlock S)) {z : S → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hpos : ∀ B ∈ Bs, ∀ y : S → ℝ, (∀ u, 0 ≤ y u) → ∀ u, 0 ≤ B.evalVec y u) :
    (chainList (idSig S) Bs).evalVec z = evalBlocks Bs z := by
  have h := evalVec_chainList (idSig S) Bs z hz (by simpa using hz) hpos
  simpa [evalBlocks] using h

lemma idxP_injective {m : ℕ} : Function.Injective (idxP (m := m)) := by
  intro a b h
  simpa [idxP] using h

lemma idxN_injective {m : ℕ} : Function.Injective (idxN (m := m)) := by
  intro a b h
  simpa [idxN] using h

lemma insertBlock_eq_of_nonpos_state {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    {u : CrossIdx m} (hiv : insertValue lev e a a0 z ≤ 0) :
    (insertBlock lev e a a0).evalVec z u = z u := by
  classical
  rw [insertBlock_eval lev e a a0 z hz]
  change Function.update z
    (if 0 ≤ e a a0 then idxP (cellParity a) else idxN (cellParity a))
    (max (z (if 0 ≤ e a a0 then idxP (cellParity a) else idxN (cellParity a)))
      (insertValue lev e a a0 z)) u = z u
  by_cases hsign : 0 ≤ e a a0
  · rw [if_pos hsign]
    by_cases hu : u = idxP (cellParity a)
    · rw [hu, Function.update_self]
      exact max_eq_left (hiv.trans (hz (idxP (cellParity a))))
    · rw [Function.update_of_ne hu]
  · rw [if_neg hsign]
    by_cases hu : u = idxN (cellParity a)
    · rw [hu, Function.update_self]
      exact max_eq_left (hiv.trans (hz (idxN (cellParity a))))
    · rw [Function.update_of_ne hu]

lemma resetBlock_eq_of_ge_arm {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ}
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    {u : CrossIdx m} (hle : A ≤ resetArm lev A a z)
    (huP : u = idxP (cellParity a) ∨ u = idxN (cellParity a)) :
    (resetBlock lev A a).evalVec z u = z u := by
  have hA : 0 ≤ A := (hz (idxP (cellParity a))).trans (hP (cellParity a))
  have hηne : idxP (cellParity a) ≠ idxN (cellParity a) := idxP_ne_idxN _ _
  rw [resetBlock_eval lev hA a z hz]
  rcases huP with rfl | rfl
  · rw [Function.update_of_ne hηne, Function.update_self]
    exact min_eq_left ((hP (cellParity a)).trans hle)
  · rw [Function.update_self]
    exact min_eq_left ((hN (cellParity a)).trans hle)

lemma cellParity_mod_eq {m : ℕ} {lev : Fin (m + 1) → ℕ}
    {b a : OuterCell lev} (h : cellParity b = cellParity a) (q : Fin m) :
    (b q).val % 2 = (a q).val % 2 := by
  have hq := congrFun h q
  simp only [cellParity] at hq
  have hb := Nat.mod_two_eq_zero_or_one (b q).val
  have ha := Nat.mod_two_eq_zero_or_one (a q).val
  rcases hb with hb | hb <;> rcases ha with ha | ha <;> simp_all

lemma insertBlock_eval_P_of_parity_ne {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    {β : Parity m} (hβ : β ≠ cellParity a) :
    (insertBlock lev e a a0).evalVec z (idxP β) = z (idxP β) := by
  apply insertBlock_eval_of_other lev e a a0 hz
  by_cases hsign : 0 ≤ e a a0
  · simp only [if_pos hsign]
    intro heq
    apply hβ
    apply idxP_injective
    exact heq
  · simp only [if_neg hsign]
    simp [idxP, idxN]

lemma insertBlock_eval_N_of_parity_ne {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    {β : Parity m} (hβ : β ≠ cellParity a) :
    (insertBlock lev e a a0).evalVec z (idxN β) = z (idxN β) := by
  apply insertBlock_eval_of_other lev e a a0 hz
  by_cases hsign : 0 ≤ e a a0
  · simp only [if_pos hsign]
    simp [idxP, idxN]
  · simp only [if_neg hsign]
    intro heq
    apply hβ
    apply idxN_injective
    exact heq

lemma inner_inserts_preserve_P_of_ne {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (L : List (InnerCell lev))
    {β : Parity m} (hβ : β ≠ cellParity a) :
    (L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) z) (idxP β) =
      z (idxP β) := by
  induction L generalizing z with
  | nil => rfl
  | cons a0 as ih =>
      let y := (insertBlock lev e a a0).evalVec z
      have hy : ∀ u, 0 ≤ y u := insertBlock_eval_nonneg lev e a a0 hz
      have hyz : y (idxP β) = z (idxP β) :=
        insertBlock_eval_P_of_parity_ne lev e a a0 hz hβ
      change (as.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) y) (idxP β) =
        z (idxP β)
      rw [ih hy, hyz]

lemma inner_inserts_preserve_N_of_ne {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (L : List (InnerCell lev))
    {β : Parity m} (hβ : β ≠ cellParity a) :
    (L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) z) (idxN β) =
      z (idxN β) := by
  induction L generalizing z with
  | nil => rfl
  | cons a0 as ih =>
      let y := (insertBlock lev e a a0).evalVec z
      have hy : ∀ u, 0 ≤ y u := insertBlock_eval_nonneg lev e a a0 hz
      have hyz : y (idxN β) = z (idxN β) :=
        insertBlock_eval_N_of_parity_ne lev e a a0 hz hβ
      change (as.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) y) (idxN β) =
        z (idxN β)
      rw [ih hy, hyz]

lemma inner_inserts_preserve_prior {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {a b : OuterCell lev}
    (x : Fin (m + 1) → ℝ) (hx : inOuterCell lev b x)
    (hlex : lexLess (n := m) (K := fun q : Fin m => 2 ^ lev q.succ) b a)
    (hpar : cellParity b = cellParity a)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (hX : ∀ i, z (idxX i) = x i)
    (L : List (InnerCell lev)) :
    let z' := L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) z
    z' (idxP (cellParity b)) = z (idxP (cellParity b)) ∧
    z' (idxN (cellParity b)) = z (idxN (cellParity b)) := by
  induction L generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons a0 as ih =>
      let y := (insertBlock lev e a a0).evalVec z
      have hy : ∀ u, 0 ≤ y u := insertBlock_eval_nonneg lev e a a0 hz
      have hyX : ∀ i, y (idxX i) = x i := by
        intro i
        dsimp [y]
        rw [insertBlock_eval_X lev e a a0 hz i]
        exact hX i
      have hmod := cellParity_mod_eq hpar
      have hgap := lexLess_gap (K := fun q : Fin m => 2 ^ lev q.succ) hlex hmod
      rcases hgap with ⟨r, hr⟩
      have hiv : insertValue lev e a a0 z ≤ 0 :=
        insertValue_le_zero_of_prior_inOuterCell lev e (a := a) (b := b) a0 hx hX hr
      have hpresP : y (idxP (cellParity b)) = z (idxP (cellParity b)) :=
        insertBlock_eq_of_nonpos_state lev e a a0 hz hiv
      have hpresN : y (idxN (cellParity b)) = z (idxN (cellParity b)) :=
        insertBlock_eq_of_nonpos_state lev e a a0 hz hiv
      have hIH := ih hy hyX
      change (as.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) y)
          (idxP (cellParity b)) = z (idxP (cellParity b)) ∧
        (as.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) y)
          (idxN (cellParity b)) = z (idxN (cellParity b))
      rw [hIH.1, hIH.2, hpresP, hpresN]
      exact ⟨rfl, rfl⟩

noncomputable def outerStep {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (a : OuterCell lev) :
    List (SigBlock (CrossIdx m)) :=
  resetBlock lev A a :: (List.finRange (2 ^ lev 0)).map (insertBlock lev e a)

noncomputable def coeffSteps {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    List (SigBlock (CrossIdx m)) :=
  (lexCells m (fun q => 2 ^ lev q.succ)).flatMap (outerStep lev e A)

lemma inner_inserts_bounds {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (a : OuterCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    (L : List (InnerCell lev)) :
    let z' := L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) z
    (∀ u, 0 ≤ z' u) ∧ (∀ η, z' (idxP η) ≤ A) ∧ (∀ η, z' (idxN η) ≤ A) := by
  induction L generalizing z with
  | nil => exact ⟨hz, hP, hN⟩
  | cons a0 as ih =>
      let y := (insertBlock lev e a a0).evalVec z
      have hy0 := insertBlock_eval_nonneg lev e a a0 hz
      have hyb := insertBlock_eval_coeffBound lev e he a a0 hz hP hN
      change (let z' := as.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) y;
        (∀ u, 0 ≤ z' u) ∧ (∀ η, z' (idxP η) ≤ A) ∧ (∀ η, z' (idxN η) ≤ A))
      exact ih hy0 hyb.1 hyb.2

lemma inner_inserts_X {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (L : List (InnerCell lev))
    (i : Fin (m + 1)) :
    (L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) z) (idxX i) = z (idxX i) := by
  induction L generalizing z with
  | nil => rfl
  | cons a0 as ih =>
      let y := (insertBlock lev e a a0).evalVec z
      have hy := insertBlock_eval_nonneg lev e a a0 hz
      have hyz := insertBlock_eval_X lev e a a0 hz i
      change (as.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) y) (idxX i) = z (idxX i)
      rw [ih hy, hyz]

lemma evalBlocks_outerStep_eq {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (a : OuterCell lev)
    (z : CrossIdx m → ℝ) :
    evalBlocks (outerStep lev e A a) z =
      (List.finRange (2 ^ lev 0)).foldl
        (fun y a0 => (insertBlock lev e a a0).evalVec y)
        ((resetBlock lev A a).evalVec z) := by
  simp [evalBlocks, outerStep, List.foldl_map]

lemma resetBlock_eval_current_P {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    {x : Fin (m + 1) → ℝ} (hx : inOuterCell lev a x) (hX : ∀ i, z (idxX i) = x i) :
    (resetBlock lev A a).evalVec z (idxP (cellParity a)) = 0 := by
  have hηne : idxP (cellParity a) ≠ idxN (cellParity a) := idxP_ne_idxN _ _
  rw [resetBlock_eval lev hA a z hz, Function.update_of_ne hηne, Function.update_self]
  rw [resetArm_eq_zero_of_inOuterCell lev A a hx hX]
  exact min_eq_right (hz _)

lemma resetBlock_eval_current_N {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    {x : Fin (m + 1) → ℝ} (hx : inOuterCell lev a x) (hX : ∀ i, z (idxX i) = x i) :
    (resetBlock lev A a).evalVec z (idxN (cellParity a)) = 0 := by
  rw [resetBlock_eval lev hA a z hz, Function.update_self]
  rw [resetArm_eq_zero_of_inOuterCell lev A a hx hX]
  exact min_eq_right (hz _)

lemma outerStep_eval_current {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (a : OuterCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    {x : Fin (m + 1) → ℝ} (hx : inOuterCell lev a x) (hX : ∀ i, z (idxX i) = x i) :
    let z' := evalBlocks (outerStep lev e A a) z
    (∀ u, 0 ≤ z' u) ∧
    (∀ η, z' (idxP η) ≤ A) ∧ (∀ η, z' (idxN η) ≤ A) ∧
    z' (idxP (cellParity a)) = coeffP lev e a (z (idxX 0)) ∧
    z' (idxN (cellParity a)) = coeffN lev e a (z (idxX 0)) ∧
    (∀ i, z' (idxX i) = x i) := by
  classical
  let r := (resetBlock lev A a).evalVec z
  have hA : 0 ≤ A := (hz (idxP (cellParity a))).trans (hP (cellParity a))
  have hr0 : ∀ u, 0 ≤ r u := resetBlock_eval_nonneg lev hA a hz
  have hrb := resetBlock_eval_coeffBound lev hA a hz hP hN
  have hrX : ∀ i, r (idxX i) = x i := by
    intro i
    dsimp [r]
    rw [resetBlock_eval_X lev hA a hz i]
    exact hX i
  have hrP0 : r (idxP (cellParity a)) = 0 :=
    resetBlock_eval_current_P lev hA a hz hx hX
  have hrN0 : r (idxN (cellParity a)) = 0 :=
    resetBlock_eval_current_N lev hA a hz hx hX
  have hrX0 : r (idxX 0) = z (idxX 0) := by
    dsimp [r]
    rw [resetBlock_eval_X lev hA a hz 0]
  let L := List.finRange (2 ^ lev 0)
  have hfold := inner_insert_fold lev e he a x hx r hr0 hrb.1 hrb.2 hrX L
  have heval : evalBlocks (outerStep lev e A a) z =
      L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) r := by
    simp [evalBlocks_outerStep_eq, L, r]
  rw [heval]
  change (let z' := L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) r;
    (∀ u, 0 ≤ z' u) ∧ (∀ η, z' (idxP η) ≤ A) ∧ (∀ η, z' (idxN η) ≤ A) ∧
    z' (idxP (cellParity a)) = coeffP lev e a (z (idxX 0)) ∧
    z' (idxN (cellParity a)) = coeffN lev e a (z (idxX 0)) ∧
    (∀ i, z' (idxX i) = x i))
  refine ⟨hfold.1, hfold.2.1, hfold.2.2.1, ?_, ?_, hfold.2.2.2.2.2⟩
  · rw [hfold.2.2.2.1, hrX0, hrP0]
    have hsum := list_foldl_max_eq_sum_pos L
      (fun a0 => innerCandP lev e a (r (idxX 0)) a0)
      (List.nodup_finRange (2 ^ lev 0))
      (by
        intro a0 _ b0 _ hab
        exact innerCandP_disjoint lev e a (r (idxX 0)) hab)
    have hsum' := list_foldl_max_eq_sum_pos L
      (fun a0 => innerCandP lev e a (z (idxX 0)) a0)
      (List.nodup_finRange (2 ^ lev 0))
      (by
        intro a0 _ b0 _ hab
        exact innerCandP_disjoint lev e a (z (idxX 0)) hab)
    simpa [L, coeffP, hrX0] using hsum'
  · rw [hfold.2.2.2.2.1, hrX0, hrN0]
    have hsum' := list_foldl_max_eq_sum_pos L
      (fun a0 => innerCandN lev e a (z (idxX 0)) a0)
      (List.nodup_finRange (2 ^ lev 0))
      (by
        intro a0 _ b0 _ hab
        exact innerCandN_disjoint lev e a (z (idxX 0)) hab)
    simpa [L, coeffN, hrX0] using hsum'

lemma outerStep_eval_bounds_X {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (a : OuterCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A) :
    let z' := evalBlocks (outerStep lev e A a) z
    (∀ u, 0 ≤ z' u) ∧ (∀ η, z' (idxP η) ≤ A) ∧ (∀ η, z' (idxN η) ≤ A) ∧
    ∀ i, z' (idxX i) = z (idxX i) := by
  let r := (resetBlock lev A a).evalVec z
  have hA : 0 ≤ A := (hz (idxP (cellParity a))).trans (hP (cellParity a))
  have hr0 := resetBlock_eval_nonneg lev hA a hz
  have hrb := resetBlock_eval_coeffBound lev hA a hz hP hN
  have hri := inner_inserts_bounds lev e he a hr0 hrb.1 hrb.2 (List.finRange (2 ^ lev 0))
  have hrix := inner_inserts_X lev e a hr0 (List.finRange (2 ^ lev 0))
  rw [evalBlocks_outerStep_eq]
  refine ⟨hri.1, hri.2.1, hri.2.2, ?_⟩
  intro i
  rw [hrix i]
  exact resetBlock_eval_X lev hA a hz i

lemma outerStep_eval_preserve {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 ≤ A)
    {a b : OuterCell lev} (x : Fin (m + 1) → ℝ) (hx : inOuterCell lev b x)
    (hlex : lexLess (n := m) (K := fun q : Fin m => 2 ^ lev q.succ) b a)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    (hX : ∀ i, z (idxX i) = x i) :
    let z' := evalBlocks (outerStep lev e A a) z
    z' (idxP (cellParity b)) = z (idxP (cellParity b)) ∧
    z' (idxN (cellParity b)) = z (idxN (cellParity b)) := by
  classical
  let r := (resetBlock lev A a).evalVec z
  have hr0 : ∀ u, 0 ≤ r u := resetBlock_eval_nonneg lev hA a hz
  have hrX : ∀ i, r (idxX i) = x i := by
    intro i
    dsimp [r]
    rw [resetBlock_eval_X lev hA a hz i]
    exact hX i
  have heval : evalBlocks (outerStep lev e A a) z =
      (List.finRange (2 ^ lev 0)).foldl
        (fun y a0 => (insertBlock lev e a a0).evalVec y) r := by
    simp [evalBlocks_outerStep_eq, r]
  rw [heval]
  dsimp only
  by_cases hpar : cellParity b = cellParity a
  · have hmod := cellParity_mod_eq hpar
    have hgap := lexLess_gap (K := fun q : Fin m => 2 ^ lev q.succ) hlex hmod
    rcases hgap with ⟨rr, hrr⟩
    have harm : A ≤ resetArm lev A a z := resetArm_ge_of_prior_inOuterCell lev hA hx hX hrr
    have hrP : r (idxP (cellParity b)) = z (idxP (cellParity b)) := by
      dsimp [r]
      apply resetBlock_eq_of_ge_arm lev a hz hP hN harm
      exact Or.inl (by simp [hpar])
    have hrN : r (idxN (cellParity b)) = z (idxN (cellParity b)) := by
      dsimp [r]
      apply resetBlock_eq_of_ge_arm lev a hz hP hN harm
      exact Or.inr (by simp [hpar])
    have hpres := inner_inserts_preserve_prior lev e x hx hlex hpar hr0 hrX
      (List.finRange (2 ^ lev 0))
    dsimp only at hpres
    rw [hpres.1, hpres.2, hrP, hrN]
    exact ⟨rfl, rfl⟩
  · have hβ : cellParity b ≠ cellParity a := hpar
    have hrP : r (idxP (cellParity b)) = z (idxP (cellParity b)) := by
      dsimp [r]
      apply resetBlock_eval_of_other lev hA a hz
      · intro heq
        apply hβ
        apply idxP_injective
        exact heq
      · simp [idxP, idxN]
    have hrN : r (idxN (cellParity b)) = z (idxN (cellParity b)) := by
      dsimp [r]
      apply resetBlock_eval_of_other lev hA a hz
      · simp [idxP, idxN]
      · intro heq
        apply hβ
        apply idxN_injective
        exact heq
    have hpresP := inner_inserts_preserve_P_of_ne lev e a hr0
      (List.finRange (2 ^ lev 0)) (β := cellParity b) hβ
    have hpresN := inner_inserts_preserve_N_of_ne lev e a hr0
      (List.finRange (2 ^ lev 0)) (β := cellParity b) hβ
    rw [hpresP, hpresN, hrP, hrN]
    exact ⟨rfl, rfl⟩


noncomputable def geomSteps {m : ℕ} (lev : Fin (m + 1) → ℕ) :
    List (SigBlock (CrossIdx m)) :=
  (List.finRange m).map (fun q => geomBlock lev q)

noncomputable def evalCells {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (L : List (OuterCell lev)) (z : CrossIdx m → ℝ) : CrossIdx m → ℝ :=
  L.foldl (fun y a => evalBlocks (outerStep lev e A a) y) z

lemma evalBlocks_coeffSteps {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (z : CrossIdx m → ℝ) :
    evalBlocks (coeffSteps lev e A) z = evalCells lev e A
      (lexCells m (fun q : Fin m => 2 ^ lev q.succ)) z := by
  simp [coeffSteps, evalBlocks_flatMap, evalCells]

lemma evalBlocks_outerStep_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (a : OuterCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A) :
    ∀ u, 0 ≤ evalBlocks (outerStep lev e A a) z u :=
  (outerStep_eval_bounds_X lev e he a hz hP hN).1

lemma evalCells_preserve_prior {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) {b : OuterCell lev}
    (x : Fin (m + 1) → ℝ) (hx : inOuterCell lev b x)
    (cells : List (OuterCell lev))
    (hlexAll : ∀ a ∈ cells,
      lexLess (n := m) (K := fun q : Fin m => 2 ^ lev q.succ) b a)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    (hX : ∀ i, z (idxX i) = x i) :
    let z' := evalCells lev e A cells z
    z' (idxP (cellParity b)) = z (idxP (cellParity b)) ∧
    z' (idxN (cellParity b)) = z (idxN (cellParity b)) := by
  induction cells generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
      let z1 := evalBlocks (outerStep lev e A a) z
      have h1 := outerStep_eval_preserve lev e
        ((hz (idxP (cellParity a))).trans (hP (cellParity a))) (x := x) hx
        (hlexAll a (by simp)) hz hP hN hX
      have hb := outerStep_eval_bounds_X lev e he a hz hP hN
      have hX1 : ∀ i, z1 (idxX i) = x i := by
        intro i
        have := hb.2.2.2 i
        calc
          z1 (idxX i) = z (idxX i) := this
          _ = x i := hX i
      have hlexTail : ∀ a' ∈ as,
          lexLess (n := m) (K := fun q : Fin m => 2 ^ lev q.succ) b a' := by
        intro a' ha'
        exact hlexAll a' (by simp [ha'])
      have hIH := ih hlexTail hb.1 hb.2.1 hb.2.2.1 hX1
      change (let z' := evalCells lev e A as z1;
        z' (idxP (cellParity b)) = z (idxP (cellParity b)) ∧
        z' (idxN (cellParity b)) = z (idxN (cellParity b)))
      dsimp only
      rw [hIH.1, hIH.2]
      exact h1

lemma evalCells_correct {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A)
    (cells : List (OuterCell lev))
    (hpair : cells.Pairwise
      (lexLess (n := m) (K := fun q : Fin m => 2 ^ lev q.succ)))
    (x : Fin (m + 1) → ℝ) {z : CrossIdx m → ℝ}
    (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    (hX : ∀ i, z (idxX i) = x i) :
    let z' := evalCells lev e A cells z
    (∀ u, 0 ≤ z' u) ∧
    (∀ η, z' (idxP η) ≤ A) ∧ (∀ η, z' (idxN η) ≤ A) ∧
    (∀ i, z' (idxX i) = x i) ∧
    ∀ a ∈ cells, inOuterCell lev a x →
      z' (idxP (cellParity a)) = coeffP lev e a (x 0) ∧
      z' (idxN (cellParity a)) = coeffN lev e a (x 0) := by
  induction cells generalizing z with
  | nil =>
      exact ⟨hz, hP, hN, hX, by simp⟩
  | cons a as ih =>
      rw [List.pairwise_cons] at hpair
      let z1 := evalBlocks (outerStep lev e A a) z
      have hb := outerStep_eval_bounds_X lev e he a hz hP hN
      have hX1 : ∀ i, z1 (idxX i) = x i := by
        intro i
        calc
          z1 (idxX i) = z (idxX i) := hb.2.2.2 i
          _ = x i := hX i
      have hIH := ih hpair.2 hb.1 hb.2.1 hb.2.2.1 hX1
      let z' := evalCells lev e A as z1
      change (let z' := evalCells lev e A as z1;
        (∀ u, 0 ≤ z' u) ∧
        (∀ η, z' (idxP η) ≤ A) ∧ (∀ η, z' (idxN η) ≤ A) ∧
        (∀ i, z' (idxX i) = x i) ∧
        ∀ a' ∈ a :: as, inOuterCell lev a' x →
          z' (idxP (cellParity a')) = coeffP lev e a' (x 0) ∧
          z' (idxN (cellParity a')) = coeffN lev e a' (x 0))
      dsimp only
      rcases hIH with ⟨hz', hP', hN', hX', hdone⟩
      refine ⟨hz', hP', hN', hX', ?_⟩
      intro b hb' hbstrict
      rcases List.mem_cons.mp hb' with hbeq | hbas
      · subst b
        have hcur := outerStep_eval_current lev e he a hz hP hN hbstrict hX
        have hpres := evalCells_preserve_prior lev e he x hbstrict as hpair.1
          hb.1 hb.2.1 hb.2.2.1 hX1
        dsimp only at hpres
        rw [hpres.1, hpres.2]
        rcases hcur with ⟨_, _, _, hcurP, hcurN, _⟩
        exact ⟨by simpa [hX 0] using hcurP, by simpa [hX 0] using hcurN⟩
      · exact hdone b hbas hbstrict



noncomputable def fullScan {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) : SigBlock (CrossIdx m) :=
  chainList (idSig (CrossIdx m)) (geomSteps lev ++ coeffSteps lev e A)

lemma geomBlock_eval_props {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hY0 : z (idxY q false) = 0) (hY1 : z (idxY q true) = 0) :
    let z' := (geomBlock lev q).evalVec z
    (∀ u, 0 ≤ z' u) ∧
    (∀ γ : Bool, z' (idxY q γ) =
      Real.sqrt (coordH lev q.succ) *
        (∑ a ∈ Finset.range (2 ^ lev q.succ),
          if decide (a % 2 = 1) = γ then
            tentV (coordH lev q.succ) a (z (outerX q)) else 0)) ∧
    (∀ u, u ≠ idxY q false → u ≠ idxY q true → z' u = z u) := by
  have h := geomRun_eval lev q (2 ^ lev q.succ) (le_refl _) z hz hY0 hY1
  simpa [geomBlock] using h

lemma geomBlock_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hY0 : z (idxY q false) = 0) (hY1 : z (idxY q true) = 0) :
    ∀ u, 0 ≤ (geomBlock lev q).evalVec z u :=
  (geomBlock_eval_props lev q hz hY0 hY1).1

lemma geomList_eval {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (L : List (Fin m)) (hnd : L.Nodup) (z : CrossIdx m → ℝ)
    (hz : ∀ u, 0 ≤ z u)
    (hYzero : ∀ q ∈ L, ∀ γ, z (idxY q γ) = 0)
    (hP0 : ∀ η, z (idxP η) = 0) (hN0 : ∀ η, z (idxN η) = 0) :
    let z' := evalBlocks (L.map fun q => geomBlock lev q) z
    (∀ u, 0 ≤ z' u) ∧
    (∀ η, z' (idxP η) = 0) ∧ (∀ η, z' (idxN η) = 0) ∧
    (∀ i, z' (idxX i) = z (idxX i)) ∧
    (∀ q ∈ L, ∀ γ : Bool, z' (idxY q γ) =
      Real.sqrt (coordH lev q.succ) *
        (∑ a ∈ Finset.range (2 ^ lev q.succ),
          if decide (a % 2 = 1) = γ then
            tentV (coordH lev q.succ) a (z (outerX q)) else 0)) ∧
    (∀ q ∉ L, ∀ γ : Bool, z' (idxY q γ) = z (idxY q γ)) := by
  induction L generalizing z with
  | nil =>
      refine ⟨hz, hP0, hN0, ?_, ?_, ?_⟩
      · intro i
        rfl
      · intro q hq
        cases hq
      · intro q _ γ
        rfl
  | cons q qs ih =>
      have hqnot : q ∉ qs := (List.nodup_cons.mp hnd).1
      have hndTail : qs.Nodup := (List.nodup_cons.mp hnd).2
      let z1 := (geomBlock lev q).evalVec z
      have hqY0 : z (idxY q false) = 0 := hYzero q (by simp) false
      have hqY1 : z (idxY q true) = 0 := hYzero q (by simp) true
      have hg := geomBlock_eval_props lev q hz hqY0 hqY1
      dsimp only at hg
      have hYzero1 : ∀ q' ∈ qs, ∀ γ, z1 (idxY q' γ) = 0 := by
        intro q' hq' γ
        have hne : q' ≠ q := by
          intro hEq
          exact hqnot (by simpa [hEq] using hq')
        have hpres := hg.2.2 (idxY q' γ)
          (by simp [idxY, hne]) (by simp [idxY, hne])
        dsimp only [z1]
        rw [hpres]
        exact hYzero q' (by simp [hq']) γ
      have hP1 : ∀ η, z1 (idxP η) = 0 := by
        intro η
        dsimp only [z1]
        rw [hg.2.2 (idxP η) (by simp [idxP, idxY]) (by simp [idxP, idxY])]
        exact hP0 η
      have hN1 : ∀ η, z1 (idxN η) = 0 := by
        intro η
        dsimp only [z1]
        rw [hg.2.2 (idxN η) (by simp [idxN, idxY]) (by simp [idxN, idxY])]
        exact hN0 η
      have hX1 : ∀ i, z1 (idxX i) = z (idxX i) := by
        intro i
        dsimp only [z1]
        rw [hg.2.2 (idxX i) (by simp [idxX, idxY]) (by simp [idxX, idxY])]
      have hIH := ih hndTail z1 hg.1 hYzero1 hP1 hN1
      change (let z' := evalBlocks (qs.map fun q => geomBlock lev q) z1;
        (∀ u, 0 ≤ z' u) ∧
        (∀ η, z' (idxP η) = 0) ∧ (∀ η, z' (idxN η) = 0) ∧
        (∀ i, z' (idxX i) = z (idxX i)) ∧
        (∀ q' ∈ q :: qs, ∀ γ : Bool, z' (idxY q' γ) =
          Real.sqrt (coordH lev q'.succ) *
            (∑ a ∈ Finset.range (2 ^ lev q'.succ),
              if decide (a % 2 = 1) = γ then
                tentV (coordH lev q'.succ) a (z (outerX q')) else 0)) ∧
        (∀ q' ∉ q :: qs, ∀ γ : Bool, z' (idxY q' γ) = z (idxY q' γ)))
      dsimp only
      rcases hIH with ⟨h0, hP, hN, hX', hform, hpresout⟩
      refine ⟨h0, hP, hN, ?_, ?_, ?_⟩
      · intro i
        rw [hX' i]
        exact hX1 i
      · intro q' hq' γ
        rcases List.mem_cons.mp hq' with hqeq | hq'tail
        · subst q'
          rw [hpresout q (fun hmem => hqnot hmem) γ]
          dsimp only [z1]
          exact hg.2.1 γ
        · have hform' := hform q' hq'tail γ
          have hout : z1 (outerX q') = z (outerX q') := by
            simpa [outerX] using hX1 q'.succ
          rw [hout] at hform'
          exact hform'
      · intro q' hq' γ
        have hqhead : q' ≠ q := by
          intro hEq
          subst hEq
          exact hq' (by simp)
        have hqtail : q' ∉ qs := by
          intro hmem
          exact hq' (by simp [hmem])
        rw [hpresout q' hqtail γ]
        dsimp only [z1]
        exact hg.2.2 (idxY q' γ)
          (by simp [idxY, hqhead]) (by simp [idxY, hqhead])

lemma insertBlock_eval_Y {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (q : Fin m) (γ : Bool) :
    (insertBlock lev e a a0).evalVec z (idxY q γ) = z (idxY q γ) := by
  apply insertBlock_eval_of_other lev e a a0 hz
  dsimp
  split_ifs <;> simp [idxP, idxN, idxY]

lemma resetBlock_eval_Y {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (q : Fin m) (γ : Bool) :
    (resetBlock lev A a).evalVec z (idxY q γ) = z (idxY q γ) := by
  apply resetBlock_eval_of_other lev hA a hz <;> simp [idxP, idxN, idxY]

lemma inner_inserts_Y {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (L : List (InnerCell lev))
    (q : Fin m) (γ : Bool) :
    (L.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) z) (idxY q γ) =
      z (idxY q γ) := by
  induction L generalizing z with
  | nil => rfl
  | cons a0 as ih =>
      let y := (insertBlock lev e a a0).evalVec z
      have hy := insertBlock_eval_nonneg lev e a a0 hz
      have hyz := insertBlock_eval_Y lev e a a0 hz q γ
      change (as.foldl (fun y a0 => (insertBlock lev e a a0).evalVec y) y) (idxY q γ) =
        z (idxY q γ)
      rw [ih hy, hyz]

lemma outerStep_eval_Y {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (a : OuterCell lev) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) (q : Fin m) (γ : Bool) :
    evalBlocks (outerStep lev e A a) z (idxY q γ) = z (idxY q γ) := by
  let r := (resetBlock lev A a).evalVec z
  have hr0 : ∀ u, 0 ≤ r u := resetBlock_eval_nonneg lev hA a hz
  have hrY : r (idxY q γ) = z (idxY q γ) := resetBlock_eval_Y lev hA a hz q γ
  rw [evalBlocks_outerStep_eq]
  change ((List.finRange (2 ^ lev 0)).foldl
    (fun y a0 => (insertBlock lev e a a0).evalVec y) r) (idxY q γ) = z (idxY q γ)
  rw [inner_inserts_Y lev e a hr0 (List.finRange (2 ^ lev 0)) q γ, hrY]

lemma evalCells_eval_Y {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (L : List (OuterCell lev))
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u)
    (hP : ∀ η, z (idxP η) ≤ A) (hN : ∀ η, z (idxN η) ≤ A)
    (q : Fin m) (γ : Bool) :
    evalCells lev e A L z (idxY q γ) = z (idxY q γ) := by
  induction L generalizing z with
  | nil => rfl
  | cons a as ih =>
      let z1 := evalBlocks (outerStep lev e A a) z
      have hA : 0 ≤ A := (hz (idxP (cellParity a))).trans (hP (cellParity a))
      have hyY : z1 (idxY q γ) = z (idxY q γ) :=
        outerStep_eval_Y lev e hA a hz q γ
      have hb := outerStep_eval_bounds_X lev e he a hz hP hN
      change evalCells lev e A as z1 (idxY q γ) = z (idxY q γ)
      have hih := ih hb.1 hb.2.1 hb.2.2.1
      rw [hih]
      exact hyY

lemma geomStep_evalVec_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) :
    ∀ u, 0 ≤ (geomStep lev q a).evalVec z u :=
  geomStep_nonneg lev q a z hz

lemma geomRun_nonneg_any {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → (hN : N ≤ 2 ^ lev q.succ) → {z : CrossIdx m → ℝ} →
    (∀ u, 0 ≤ z u) → ∀ u, 0 ≤ (geomRun lev q N hN).evalVec z u
  | 0, _, z, hz => by
      intro u
      have hzid : (geomRun lev q 0 (Nat.zero_le _)).evalVec z = z := by
        change (idSig (CrossIdx m)).evalVec z = z
        exact idSig_evalVec (CrossIdx m) z
      rw [hzid]
      exact hz u
  | N + 1, hN, z, hz => by
      intro u
      let A := geomRun lev q N (Nat.le_of_succ_le hN)
      let B := geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩
      let y := A.evalVec z
      have hy : ∀ v, 0 ≤ y v := geomRun_nonneg_any lev q N (Nat.le_of_succ_le hN) hz
      have hchain : (geomRun lev q (N + 1) hN).evalVec z = B.evalVec y := by
        simp [geomRun, A, B, y]
        exact SigBlock.evalVec_chain A B z hy
      rw [hchain]
      exact geomStep_nonneg lev q ⟨N, Nat.lt_of_succ_le hN⟩ y hy u

lemma geomBlock_nonneg_any {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    {z : CrossIdx m → ℝ} (hz : ∀ u, 0 ≤ z u) :
    ∀ u, 0 ≤ (geomBlock lev q).evalVec z u :=
  geomRun_nonneg_any lev q (2 ^ lev q.succ) (le_refl _) hz

lemma fullScan_eval {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let z := (fullScan lev e A).evalVec (crossInitState x)
    (∀ u, 0 ≤ z u) ∧
    (∀ η, z (idxP η) ≤ A) ∧ (∀ η, z (idxN η) ≤ A) ∧
    (∀ i, z (idxX i) = x i) ∧
    (∀ (q : Fin m) (γ : Bool), z (idxY q γ) =
      Real.sqrt (coordH lev q.succ) *
        (∑ a ∈ Finset.range (2 ^ lev q.succ),
          if decide (a % 2 = 1) = γ then
            tentV (coordH lev q.succ) a (x q.succ) else 0)) ∧
    (∀ a : OuterCell lev, inOuterCell lev a x →
      z (idxP (cellParity a)) = coeffP lev e a (x 0) ∧
      z (idxN (cellParity a)) = coeffN lev e a (x 0)) := by
  classical
  let z0 := crossInitState x
  have hz0 : ∀ u, 0 ≤ z0 u := crossInitState_nonneg hx
  have hP0 : ∀ η, z0 (idxP η) = 0 := by intro η; rfl
  have hN0 : ∀ η, z0 (idxN η) = 0 := by intro η; rfl
  have hX0 : ∀ i, z0 (idxX i) = x i := by intro i; rfl
  let zg := evalBlocks (geomSteps lev) z0
  have hgeom := geomList_eval lev (List.finRange m) (List.nodup_finRange m)
    z0 hz0 (by intro q _ γ; rfl) hP0 hN0
  dsimp only at hgeom
  have hgeom' : evalBlocks ((List.finRange m).map (fun q => geomBlock lev q)) z0 = zg := rfl
  rw [hgeom'] at hgeom
  rcases hgeom with ⟨hzg0, hzgP, hzgN, hzgX, hzgY, _⟩
  have hzgY' : ∀ (q : Fin m) (γ : Bool), zg (idxY q γ) =
      Real.sqrt (coordH lev q.succ) *
        (∑ a ∈ Finset.range (2 ^ lev q.succ),
          if decide (a % 2 = 1) = γ then
            tentV (coordH lev q.succ) a (z0 (outerX q)) else 0) := by
    intro q γ
    exact hzgY q (List.mem_finRange q) γ
  have hXg : ∀ i, zg (idxX i) = x i := by
    intro i
    rw [hzgX i, hX0 i]
  let cells := lexCells m (fun q : Fin m => 2 ^ lev q.succ)
  let zc := evalCells lev e A cells zg
  have hcoeff := evalCells_correct lev e he cells (lexCells_pairwise _)
    x hzg0 (fun η => by rw [hzgP η]; exact hA0) (fun η => by rw [hzgN η]; exact hA0) hXg
  dsimp only at hcoeff
  rcases hcoeff with ⟨hzc0, hzcP, hzcN, hzcX, hzcPc⟩
  have hYpres : ∀ (q : Fin m) (γ : Bool), zc (idxY q γ) = zg (idxY q γ) := by
    intro q γ
    exact evalCells_eval_Y lev e he cells
      (z := zg) hzg0 (fun η => by rw [hzgP η]; exact hA0)
      (fun η => by rw [hzgN η]; exact hA0) q γ
  have hfullEval : (fullScan lev e A).evalVec z0 = zc := by
    unfold fullScan
    have hpos : ∀ B ∈ geomSteps lev ++ coeffSteps lev e A, ∀ y : CrossIdx m → ℝ,
        (∀ u, 0 ≤ y u) → ∀ u, 0 ≤ B.evalVec y u := by
      intro B hB y hy u
      rcases List.mem_append.mp hB with hBg | hBc
      · unfold geomSteps at hBg
        rcases List.mem_map.mp hBg with ⟨q, _, rfl⟩
        exact geomBlock_nonneg_any lev q hy u
      · unfold coeffSteps at hBc
        rcases List.mem_flatMap.mp hBc with ⟨a, _, ha⟩
        unfold outerStep at ha
        rcases List.mem_cons.mp ha with rfl | hins
        · exact resetBlock_eval_nonneg lev hA0 a hy u
        · rcases List.mem_map.mp hins with ⟨a0, _, rfl⟩
          exact insertBlock_eval_nonneg lev e a a0 hy u
    have hchain := evalBlocks_chainList (geomSteps lev ++ coeffSteps lev e A)
      hz0 hpos
    rw [hchain]
    rw [evalBlocks_append]
    rw [evalBlocks_coeffSteps]
  change (let z := (fullScan lev e A).evalVec z0; _)
  dsimp only
  rw [hfullEval]
  refine ⟨hzc0, hzcP, hzcN, hzcX, ?_, ?_⟩
  · intro q γ
    rw [hYpres q γ, hzgY' q γ]
    simp [outerX, hX0]
  · intro a ha
    exact hzcPc a (mem_lexCells _ a) ha

lemma fullScan_Y_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) (q : Fin m) (γ : Bool) :
    (fullScan lev e A).evalVec (crossInitState x) (idxY q γ) ≤
      Real.sqrt (coordH lev q.succ) * (coordH lev q.succ / 2) := by
  have h := (fullScan_eval lev e he hA0 x hx).2.2.2.2.1 q γ
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hsum := sum_tentV_parity_le_half (coordH_nonneg lev q.succ)
    (2 ^ lev q.succ) (if γ then 1 else 0) (x q.succ)
  have hsum' : (∑ a ∈ Finset.range (2 ^ lev q.succ),
      if decide (a % 2 = 1) = γ then tentV (coordH lev q.succ) a (x q.succ) else 0) ≤
      coordH lev q.succ / 2 := by
    have heq : (∑ a ∈ Finset.range (2 ^ lev q.succ),
        if decide (a % 2 = 1) = γ then tentV (coordH lev q.succ) a (x q.succ) else 0) =
        (∑ a ∈ Finset.range (2 ^ lev q.succ),
          if a % 2 = (if γ then 1 else 0) then tentV (coordH lev q.succ) a (x q.succ) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      cases γ
      · have hlt := Nat.mod_lt a (by norm_num : 0 < 2)
        by_cases hp : a % 2 = 1
        · have h0 : a % 2 ≠ 0 := by omega
          simp [hp, h0]
        · have h0 : a % 2 = 0 := by omega
          simp [hp, h0]
      · simp
    rw [heq]
    exact hsum
  exact hsum'

lemma fullScan_P_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) (η : Parity m) :
    (fullScan lev e A).evalVec (crossInitState x) (idxP η) ≤ A :=
  (fullScan_eval lev e he hA0 x hx).2.1 η

lemma fullScan_N_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) (η : Parity m) :
    (fullScan lev e A).evalVec (crossInitState x) (idxN η) ≤ A :=
  (fullScan_eval lev e he hA0 x hx).2.2.1 η

lemma fullScan_X_eq {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin (m + 1)) :
    (fullScan lev e A).evalVec (crossInitState x) (idxX i) = x i :=
  (fullScan_eval lev e he hA0 x hx).2.2.2.1 i

lemma fullScan_coeff {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (a : OuterCell lev) (ha : inOuterCell lev a x) :
    (fullScan lev e A).evalVec (crossInitState x) (idxP (cellParity a)) =
        coeffP lev e a (x 0) ∧
    (fullScan lev e A).evalVec (crossInitState x) (idxN (cellParity a)) =
        coeffN lev e a (x 0) :=
  (fullScan_eval lev e he hA0 x hx).2.2.2.2.2 a ha

lemma fullScan_coeff_strict {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A : ℝ}
    (he : ∀ a a0, |e a a0| ≤ A) (hA0 : 0 ≤ A)
    (x : Fin (m + 1) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (a : OuterCell lev) (ha : strictOuter lev a x) :
    (fullScan lev e A).evalVec (crossInitState x) (idxP (cellParity a)) =
        coeffP lev e a (x 0) ∧
    (fullScan lev e A).evalVec (crossInitState x) (idxN (cellParity a)) =
        coeffN lev e a (x 0) :=
  fullScan_coeff lev e he hA0 x hx a (inOuterCell_of_strict ha)


end Scan

end LipschitzNN
