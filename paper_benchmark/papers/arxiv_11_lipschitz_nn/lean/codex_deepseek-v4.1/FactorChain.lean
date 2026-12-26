import CrossScan

set_option maxHeartbeats 2000000
open BigOperators

namespace LipschitzNN

namespace Scan

lemma list_prod_le_exp_sum {α : Type*} (l : List α) (f g : α → ℝ)
    (hf : ∀ a ∈ l, 0 ≤ f a)
    (h : ∀ a ∈ l, f a ≤ Real.exp (g a)) :
    (l.map f).prod ≤ Real.exp ((l.map g).sum) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hfa : 0 ≤ f a := hf a (by simp)
      have hha : f a ≤ Real.exp (g a) := h a (by simp)
      have htail : (as.map f).prod ≤ Real.exp ((as.map g).sum) := by
        refine ih ?_ ?_
        · intro b hb
          exact hf b (by simp [hb])
        · intro b hb
          exact h b (by simp [hb])
      have htail0 : 0 ≤ (as.map f).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact hf b (by simp [hb])
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      calc
        f a * (as.map f).prod
            ≤ Real.exp (g a) * Real.exp ((as.map g).sum) := by
              exact mul_le_mul hha htail htail0 (Real.exp_nonneg _)
        _ = Real.exp (g a + (as.map g).sum) := by rw [Real.exp_add]

lemma list_prod_le_exp_sum_of_le_add_one {α : Type*} (l : List α) (x : α → ℝ)
    (hx : ∀ a ∈ l, 0 ≤ x a) :
    (l.map (fun a => 1 + x a)).prod ≤ Real.exp ((l.map x).sum) := by
  refine list_prod_le_exp_sum l (fun a => 1 + x a) x ?_ ?_
  · intro a ha
    have := hx a ha
    linarith
  · intro a ha
    simpa [add_comm] using Real.add_one_le_exp (x a)

lemma SigBlock.outAllAdmissible_chain {S : Type} [Fintype S]
    (A B : SigBlock S) (hB : B.outAllAdmissible) :
    (A.chain B).outAllAdmissible := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  simpa [SigBlock.outAllAdmissible, SigBlock.chain, chainBlock, SigBlock] using hB

lemma idSig_splitFactor_le_one (S : Type) [Fintype S] [DecidableEq S]
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    (idSig S).splitFactor prev hprev ≤ 1 := by
  classical
  unfold SigBlock.splitFactor
  change IActNet.iHiddenProd (.id S inferInstance) prev hprev *
      iLayerFactor (ILayer.id S)
        (IActNet.tailFamily (.id S inferInstance) prev)
        (IActNet.tailFamily_nonempty (.id S inferInstance) prev hprev) ≤ 1
  have hfac : iLayerFactor (ILayer.id S)
      (IActNet.tailFamily (.id S inferInstance) prev)
      (IActNet.tailFamily_nonempty (.id S inferInstance) prev hprev) ≤ 1 := by
    have h := ILayer.iLayerFactor_le_normFactor (ILayer.id S) prev hprev
    simpa [ILayer.normFactor_id] using h
  simpa [IActNet.iHiddenProd, IActNet.tailFamily] using hfac

lemma idSig_outAllAdmissible (S : Type) [Fintype S] [DecidableEq S] :
    (idSig S).outAllAdmissible := by
  classical
  unfold SigBlock.outAllAdmissible
  change iAdmissibleSets (ILayer.id S) = Finset.univ
  exact iAdmissibleSets_id S

lemma chainList_splitFactor_le {S : Type} [Fintype S]
    (A : SigBlock S) (hA : A.outAllAdmissible)
    (Bs : List (SigBlock S)) (hBs : ∀ B ∈ Bs, B.outAllAdmissible)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    (chainList A Bs).splitFactor prev hprev ≤
      A.splitFactor prev hprev *
        (Bs.map (fun B => B.splitFactor
          (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩)).prod := by
  induction Bs generalizing A prev hprev with
  | nil =>
      simp [chainList]
  | cons B Cs ih =>
      have hB : B.outAllAdmissible := hBs B (by simp)
      have hCs : ∀ C ∈ Cs, C.outAllAdmissible := by
        intro C hC
        exact hBs C (by simp [hC])
      have hAB : (A.chain B).outAllAdmissible := SigBlock.outAllAdmissible_chain A B hB
      have hrec := ih (A.chain B) hAB hCs prev hprev
      have hstep := SigBlock.splitFactor_chain_le A B prev hprev hA
      have hrest0 : 0 ≤ (Cs.map (fun C => C.splitFactor
          (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩)).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        exact SigBlock.splitFactor_nonneg C _ _
      have hABnonneg : 0 ≤ (A.chain B).splitFactor prev hprev :=
        SigBlock.splitFactor_nonneg _ _ _
      change (chainList (A.chain B) Cs).splitFactor prev hprev ≤ _
      calc
        (chainList (A.chain B) Cs).splitFactor prev hprev
            ≤ (A.chain B).splitFactor prev hprev *
                (Cs.map (fun C => C.splitFactor
                  (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩)).prod := hrec
        _ ≤ (A.splitFactor prev hprev * B.splitFactor
              (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩) *
                (Cs.map (fun C => C.splitFactor
                  (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩)).prod := by
              exact mul_le_mul_of_nonneg_right hstep hrest0
        _ = A.splitFactor prev hprev * ((B :: Cs).map (fun C => C.splitFactor
              (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩)).prod := by
              simp [mul_assoc]

lemma chainList_idSig_splitFactor_le {S : Type} [Fintype S] [DecidableEq S]
    (Bs : List (SigBlock S)) (hBs : ∀ B ∈ Bs, B.outAllAdmissible)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    (chainList (idSig S) Bs).splitFactor prev hprev ≤
      (Bs.map (fun B => B.splitFactor
        (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩)).prod := by
  have h := chainList_splitFactor_le (idSig S) (idSig_outAllAdmissible S) Bs hBs prev hprev
  have hid := idSig_splitFactor_le_one S prev hprev
  have hprod0 : 0 ≤ (Bs.map (fun B => B.splitFactor
      (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩)).prod := by
    refine List.prod_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
    exact SigBlock.splitFactor_nonneg B _ _
  calc
    (chainList (idSig S) Bs).splitFactor prev hprev
        ≤ 1 * (Bs.map (fun B => B.splitFactor
            (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩)).prod :=
          h.trans (mul_le_mul_of_nonneg_right hid hprod0)
    _ = _ := one_mul _

lemma splitFactor_le_sqrt_one_add {S : Type} [Fintype S]
    (B : SigBlock S) (prev : Finset (Finset S)) (hprev : prev.Nonempty)
    {x : ℝ} (hx : 0 ≤ x)
    (h : B.splitFactor prev hprev ≤ Real.sqrt (1 + x)) :
    B.splitFactor prev hprev ≤ 1 + x := by
  have hsqrt : Real.sqrt (1 + x) ≤ 1 + x := by
    have hsquare : 1 + x ≤ (1 + x) ^ 2 := by nlinarith [sq_nonneg x]
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, hsquare⟩
  exact h.trans hsqrt

/-! ## Global bounds for the cross-detail scanner -/

lemma sqrt_one_add_le_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ Real.exp x := by
  have hsqrt : Real.sqrt (1 + x) ≤ 1 + x := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg x]
  exact hsqrt.trans (by simpa [add_comm] using Real.add_one_le_exp x)

lemma two_pow_mul_coordH {d : ℕ} (lev : Fin d → ℕ) (i : Fin d) :
    (2 : ℝ) ^ lev i * coordH lev i = 1 := by
  unfold coordH
  field_simp

lemma geomStep_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ)) :
    (geomStep lev q a).outAllAdmissible := by
  unfold geomStep
  exact tentSig_outAllAdmissible _ _ _ _ _ _

lemma geomStep_splitFactor_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ))
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (geomStep lev q a).splitFactor prev hprev ≤
      Real.exp (coordH lev q.succ) := by
  unfold geomStep
  have h := tentSig_splitFactor_le (idxY q (decide (a.val % 2 = 1)))
    (outerX q) (idxY_ne_outerX q q _) (Real.sqrt (coordH lev q.succ))
    (tentMid (coordH lev q.succ) a.val) (coordH lev q.succ) prev hprev
  have hsqrt : Real.sqrt (coordH lev q.succ) ^ 2 = coordH lev q.succ :=
    Real.sq_sqrt (coordH_nonneg lev q.succ)
  rw [hsqrt] at h
  exact h.trans (sqrt_one_add_le_exp (coordH_nonneg lev q.succ))

lemma geomRun_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → (hN : N ≤ 2 ^ lev q.succ) →
    (geomRun lev q N hN).outAllAdmissible
  | 0, _ => by
      simpa [geomRun] using idSig_outAllAdmissible (CrossIdx m)
  | N + 1, hN => by
      have hA := geomRun_outAllAdmissible lev q N (Nat.le_of_succ_le hN)
      have hB := geomStep_outAllAdmissible lev q ⟨N, Nat.lt_of_succ_le hN⟩
      simpa [geomRun] using SigBlock.outAllAdmissible_chain _ _ hB

lemma geomRun_splitFactor_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → (hN : N ≤ 2 ^ lev q.succ) →
    (prev : Finset (Finset (CrossIdx m))) → (hprev : prev.Nonempty) →
    (geomRun lev q N hN).splitFactor prev hprev ≤
      Real.exp ((N : ℝ) * coordH lev q.succ)
  | 0, _, prev, hprev => by
      have h : (geomRun lev q 0 (Nat.zero_le _)).splitFactor prev hprev ≤ 1 := by
        simpa [geomRun] using idSig_splitFactor_le_one (CrossIdx m) prev hprev
      simpa using h
  | N + 1, hN, prev, hprev => by
      have hNle := Nat.le_of_succ_le hN
      have hA := geomRun_outAllAdmissible lev q N hNle
      have hchain := SigBlock.splitFactor_chain_le
        (geomRun lev q N hNle) (geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩)
        prev hprev hA
      have hstep := geomStep_splitFactor_le lev q ⟨N, Nat.lt_of_succ_le hN⟩
        (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
      have hrec := geomRun_splitFactor_le lev q N hNle prev hprev
      calc
        (geomRun lev q (N + 1) hN).splitFactor prev hprev
            ≤ (geomRun lev q N hNle).splitFactor prev hprev *
                (geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩).splitFactor
                  (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩ := by
                simpa [geomRun] using hchain
        _ ≤ Real.exp ((N : ℝ) * coordH lev q.succ) *
              Real.exp (coordH lev q.succ) :=
              mul_le_mul hrec hstep (SigBlock.splitFactor_nonneg _ _ _) (Real.exp_nonneg _)
        _ = Real.exp (((N + 1 : ℕ) : ℝ) * coordH lev q.succ) := by
              rw [← Real.exp_add]
              congr 1
              push_cast
              ring

lemma geomBlock_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (geomBlock lev q).outAllAdmissible :=
  geomRun_outAllAdmissible lev q (2 ^ lev q.succ) (le_refl _)

lemma geomBlock_splitFactor_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (geomBlock lev q).splitFactor prev hprev ≤ Real.exp 1 := by
  have h := geomRun_splitFactor_le lev q (2 ^ lev q.succ) (le_refl _) prev hprev
  have hmul : ((2 ^ lev q.succ : ℕ) : ℝ) * coordH lev q.succ = 1 := by
    rw [Nat.cast_pow]
    exact two_pow_mul_coordH lev q.succ
  rw [hmul] at h
  simpa [geomBlock] using h

lemma geomSteps_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ) :
    ∀ B ∈ geomSteps lev, B.outAllAdmissible := by
  intro B hB
  unfold geomSteps at hB
  rcases List.mem_map.mp hB with ⟨q, _, rfl⟩
  exact geomBlock_outAllAdmissible lev q

lemma geomSteps_splitFactor_prod_le {m : ℕ} (lev : Fin (m + 1) → ℕ) :
    ((geomSteps lev).map (fun B => B.splitFactor
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod ≤
      Real.exp (m : ℝ) := by
  unfold geomSteps
  rw [List.map_map]
  let f : Fin m → ℝ := fun q => (geomBlock lev q).splitFactor
    (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
  let g : Fin m → ℝ := fun _ => 1
  have hf0 : ∀ q ∈ List.finRange m, 0 ≤ f q := by
    intro q _
    exact SigBlock.splitFactor_nonneg _ _ _
  have hfg : ∀ q ∈ List.finRange m, f q ≤ Real.exp (g q) := by
    intro q _
    simpa [f, g] using geomBlock_splitFactor_le lev q
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
  have h := list_prod_le_exp_sum (List.finRange m) f g hf0 hfg
  have hsum : ((List.finRange m).map g).sum = (m : ℝ) := by
    simp [g]
  simpa [List.map_map, f, g, hsum] using h

lemma resetP_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) :
    (resetP lev A η a).outAllAdmissible := by
  unfold resetP
  exact vecResetSig_outAllAdmissible _ _ _ _ _ _

lemma resetN_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (η : Parity m) (a : OuterCell lev) :
    (resetN lev A η a).outAllAdmissible := by
  unfold resetN
  exact vecResetSig_outAllAdmissible _ _ _ _ _ _

lemma resetBlock_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) :
    (resetBlock lev A a).outAllAdmissible := by
  unfold resetBlock
  exact SigBlock.outAllAdmissible_chain _ _
    (resetN_outAllAdmissible lev A (cellParity a) a)

lemma resetBlock_splitFactor_le {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (resetBlock lev A a).splitFactor prev hprev ≤
      1 + (Rstar (resetR lev A)) ^ 2 := by
  unfold resetBlock
  have hP := resetP_outAllAdmissible lev A (cellParity a) a
  have hchain := SigBlock.splitFactor_chain_le
    (resetP lev A (cellParity a) a) (resetN lev A (cellParity a) a) prev hprev hP
  have h1 : (resetP lev A (cellParity a) a).splitFactor prev hprev ≤
      Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) := by
    simpa [resetP] using vecResetSig_splitFactor_le
      (idxP (cellParity a)) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_P q (cellParity a)) (resetR lev A) (resetBeta lev a) prev hprev
  have h2 : (resetN lev A (cellParity a) a).splitFactor
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩ ≤
      Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) := by
    simpa [resetN] using vecResetSig_splitFactor_le
      (idxN (cellParity a)) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_N q (cellParity a)) (resetR lev A) (resetBeta lev a)
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
  calc
    ((resetP lev A (cellParity a) a).chain (resetN lev A (cellParity a) a)).splitFactor
        prev hprev
        ≤ Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) *
          Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) :=
          hchain.trans (mul_le_mul h1 h2
            (SigBlock.splitFactor_nonneg _ _ _) (Real.sqrt_nonneg _))
    _ = 1 + (Rstar (resetR lev A)) ^ 2 := by
          have hsq := Real.sq_sqrt (show 0 ≤ 1 + (Rstar (resetR lev A)) ^ 2 by
            exact add_nonneg zero_le_one (sq_nonneg _))
          nlinarith

lemma insertBlock_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev) :
    (insertBlock lev e a a0).outAllAdmissible := by
  unfold insertBlock
  dsimp only
  split_ifs <;> exact maskedSig_outAllAdmissible _ _ _ _ _ _ _ _ _ _ _ _

lemma insertBlock_splitFactor_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (insertBlock lev e a a0).splitFactor prev hprev ≤
      Real.sqrt (1 + (insertC lev (e a a0)) ^ 2 +
        ∑ q : Fin m, (insertM lev a (e a a0) q) ^ 2) := by
  classical
  unfold insertBlock
  dsimp only
  split_ifs
  · exact maskedSig_splitFactor_le _ _ _ _ _ _ _ _ _ _ _ _ prev hprev
  · exact maskedSig_splitFactor_le _ _ _ _ _ _ _ _ _ _ _ _ prev hprev

noncomputable def insertExp {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (a : OuterCell lev) (e0 : ℝ) : ℝ :=
  (insertC lev e0) ^ 2 + ∑ q : Fin m, (insertM lev a e0 q) ^ 2

lemma insertExp_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (a : OuterCell lev) (e0 : ℝ) : 0 ≤ insertExp lev a e0 := by
  unfold insertExp
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun q _ => sq_nonneg _))

lemma insertBlock_splitFactor_le_exp {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (insertBlock lev e a a0).splitFactor prev hprev ≤
      Real.exp (insertExp lev a (e a a0)) := by
  have heq : 1 + insertExp lev a (e a a0) =
      1 + (insertC lev (e a a0)) ^ 2 +
        ∑ q : Fin m, (insertM lev a (e a a0) q) ^ 2 := by
    unfold insertExp
    ring
  exact (insertBlock_splitFactor_le lev e a a0 prev hprev).trans (by
    rw [← heq]
    exact sqrt_one_add_le_exp (insertExp_nonneg lev a (e a a0)))

noncomputable def outerResetExp {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) : ℝ :=
  (Rstar (resetR lev A)) ^ 2

lemma outerResetExp_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    0 ≤ outerResetExp lev A := sq_nonneg _

lemma outerStep_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (a : OuterCell lev) :
    ∀ B ∈ outerStep lev e A a, B.outAllAdmissible := by
  intro B hB
  unfold outerStep at hB
  rcases List.mem_cons.mp hB with rfl | hIns
  · exact resetBlock_outAllAdmissible lev A a
  · rcases List.mem_map.mp hIns with ⟨a0, _, rfl⟩
    exact insertBlock_outAllAdmissible lev e a a0

lemma outerStep_splitFactor_prod_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (a : OuterCell lev) :
    ((outerStep lev e A a).map (fun B => B.splitFactor
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod ≤
      Real.exp (outerResetExp lev A +
        ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum) := by
  classical
  unfold outerStep
  simp only [List.map_cons, List.prod_cons, List.map_map]
  let ff : SigBlock (CrossIdx m) → ℝ := fun B => B.splitFactor
    (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
  let fIns : Fin (2 ^ lev 0) → ℝ := fun a0 => ff
    (insertBlock lev e a a0)
  let gIns : Fin (2 ^ lev 0) → ℝ := fun a0 => insertExp lev a (e a a0)
  have hIns0 : ∀ a0 ∈ List.finRange (2 ^ lev 0), 0 ≤ fIns a0 := by
    intro a0 _
    exact SigBlock.splitFactor_nonneg _ _ _
  have hInsExp : ∀ a0 ∈ List.finRange (2 ^ lev 0), fIns a0 ≤ Real.exp (gIns a0) := by
    intro a0 _
    exact insertBlock_splitFactor_le_exp lev e a a0 _ _
  have hinsProd := list_prod_le_exp_sum (List.finRange (2 ^ lev 0)) fIns gIns hIns0 hInsExp
  have hreset0 : 0 ≤ ff (resetBlock lev A a) := SigBlock.splitFactor_nonneg _ _ _
  have hreset : ff (resetBlock lev A a) ≤ Real.exp (outerResetExp lev A) := by
    have h := resetBlock_splitFactor_le lev A a
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
    have hle : 1 + (Rstar (resetR lev A)) ^ 2 ≤
        Real.exp ((Rstar (resetR lev A)) ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp ((Rstar (resetR lev A)) ^ 2)
    exact h.trans hle
  have hprod :
      ((List.finRange (2 ^ lev 0)).map fIns).prod ≤
        Real.exp (((List.finRange (2 ^ lev 0)).map gIns).sum) := by
    simpa [List.map_map, fIns, gIns] using hinsProd
  calc
    ff (resetBlock lev A a) * ((List.finRange (2 ^ lev 0)).map fIns).prod
        ≤ Real.exp (outerResetExp lev A) *
            Real.exp (((List.finRange (2 ^ lev 0)).map gIns).sum) := by
          exact mul_le_mul hreset hprod (List.prod_nonneg (by
            intro x hx
            rcases List.mem_map.mp hx with ⟨a0, _, rfl⟩
            exact hIns0 a0 (List.mem_finRange a0))) (Real.exp_nonneg _)
    _ = Real.exp (outerResetExp lev A +
          ((List.finRange (2 ^ lev 0)).map gIns).sum) := by rw [Real.exp_add]
    _ = _ := by rfl

lemma coeffSteps_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    ∀ B ∈ coeffSteps lev e A, B.outAllAdmissible := by
  intro B hB
  unfold coeffSteps at hB
  rcases List.mem_flatMap.mp hB with ⟨a, _, ha⟩
  exact outerStep_outAllAdmissible lev e A a B ha

lemma list_flatMap_prod_le_exp {α : Type} (l : List α)
    (f : α → List ℝ) (g : α → ℝ)
    (hf0 : ∀ a ∈ l, ∀ x ∈ f a, 0 ≤ x)
    (hfg : ∀ a ∈ l, (f a).prod ≤ Real.exp (g a)) :
    ((l.flatMap f).prod) ≤ Real.exp ((l.map g).sum) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hfa := hfg a (by simp)
      have hrest := ih
        (by intro b hb; exact hf0 b (by simp [hb]))
        (by intro b hb; exact hfg b (by simp [hb]))
      have hrest0 : 0 ≤ (as.flatMap f).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨b, hb, hxmem⟩
        exact hf0 b (by simp [hb]) x hxmem
      calc
        ((a :: as).flatMap f).prod
            = (f a).prod * (as.flatMap f).prod := by simp [List.flatMap]
        _ ≤ Real.exp (g a) * Real.exp ((as.map g).sum) :=
              mul_le_mul hfa hrest hrest0 (Real.exp_nonneg _)
        _ = Real.exp (g a + (as.map g).sum) := by rw [Real.exp_add]
        _ = Real.exp (((a :: as).map g).sum) := by simp

lemma coeffSteps_splitFactor_prod_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    ((coeffSteps lev e A).map (fun B => B.splitFactor
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod ≤
      Real.exp (
        ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map (fun a =>
          outerResetExp lev A +
            ((List.finRange (2 ^ lev 0)).map (fun a0 =>
              insertExp lev a (e a a0))).sum)).sum) := by
  classical
  unfold coeffSteps
  rw [List.map_flatMap]
  let f : OuterCell lev → List ℝ := fun a =>
    (outerStep lev e A a).map (fun B => B.splitFactor
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)
  let g : OuterCell lev → ℝ := fun a =>
    outerResetExp lev A +
      ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum
  refine list_flatMap_prod_le_exp
    (lexCells m (fun q : Fin m => 2 ^ lev q.succ)) f g ?_ ?_
  · intro a _ x hx
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
    exact SigBlock.splitFactor_nonneg _ _ _
  · intro a _
    simpa [f, g] using outerStep_splitFactor_prod_le lev e A a

lemma chainList_outAllAdmissible {S : Type} [Fintype S] [DecidableEq S]
    (A : SigBlock S) (hA : A.outAllAdmissible)
    (Bs : List (SigBlock S)) (hBs : ∀ B ∈ Bs, B.outAllAdmissible) :
    (chainList A Bs).outAllAdmissible := by
  induction Bs generalizing A with
  | nil => simpa [chainList] using hA
  | cons B Cs ih =>
      have hB : B.outAllAdmissible := hBs B (by simp)
      have hrest : ∀ C ∈ Cs, C.outAllAdmissible := by
        intro C hC; exact hBs C (by simp [hC])
      exact ih (A.chain B) (SigBlock.outAllAdmissible_chain A B hB) hrest

lemma fullScan_outAllAdmissible {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    (fullScan lev e A).outAllAdmissible := by
  classical
  unfold fullScan
  have hg : ∀ B ∈ geomSteps lev ++ coeffSteps lev e A, B.outAllAdmissible := by
    intro B hB
    rcases List.mem_append.mp hB with hg | hc
    · exact geomSteps_outAllAdmissible lev B hg
    · exact coeffSteps_outAllAdmissible lev e A B hc
  exact chainList_outAllAdmissible (idSig (CrossIdx m)) (idSig_outAllAdmissible (CrossIdx m)) _ hg

lemma fullScan_splitFactor_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (prev : Finset (Finset (CrossIdx m))) (hprev : prev.Nonempty) :
    (fullScan lev e A).splitFactor prev hprev ≤
      Real.exp ((m : ℝ) +
        ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map (fun a =>
          outerResetExp lev A +
            ((List.finRange (2 ^ lev 0)).map (fun a0 =>
              insertExp lev a (e a a0))).sum)).sum) := by
  classical
  unfold fullScan
  have hall : ∀ B ∈ geomSteps lev ++ coeffSteps lev e A, B.outAllAdmissible := by
    intro B hB
    rcases List.mem_append.mp hB with hg | hc
    · exact geomSteps_outAllAdmissible lev B hg
    · exact coeffSteps_outAllAdmissible lev e A B hc
  have hbase := chainList_idSig_splitFactor_le (S := CrossIdx m)
    (geomSteps lev ++ coeffSteps lev e A) hall prev hprev
  have hgeo := geomSteps_splitFactor_prod_le lev
  have hcoef := coeffSteps_splitFactor_prod_le lev e A
  have hc0 : 0 ≤ ((coeffSteps lev e A).map (fun B => B.splitFactor
      (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod := by
    refine List.prod_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
    exact SigBlock.splitFactor_nonneg B _ _
  calc
    (chainList (idSig (CrossIdx m)) (geomSteps lev ++ coeffSteps lev e A)).splitFactor
        prev hprev
        ≤ (((geomSteps lev ++ coeffSteps lev e A).map (fun B => B.splitFactor
            (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod) := hbase
    _ = ((geomSteps lev).map (fun B => B.splitFactor
          (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod *
        ((coeffSteps lev e A).map (fun B => B.splitFactor
          (Finset.univ : Finset (Finset (CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod := by
          simp [List.map_append, List.prod_append]
    _ ≤ Real.exp (m : ℝ) * Real.exp (
          ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map (fun a =>
            outerResetExp lev A +
              ((List.finRange (2 ^ lev 0)).map (fun a0 =>
                insertExp lev a (e a a0))).sum)).sum) :=
          mul_le_mul hgeo hcoef hc0 (Real.exp_nonneg _)
    _ = Real.exp ((m : ℝ) +
          ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map (fun a =>
            outerResetExp lev A +
              ((List.finRange (2 ^ lev 0)).map (fun a0 =>
                insertExp lev a (e a a0))).sum)).sum) := by rw [Real.exp_add]

lemma list_sum_le_fintype_sum {α : Type} [Fintype α] [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (l.map f).sum ≤ ∑ a : α, f a := by
  classical
  rw [← List.sum_toFinset f hnd]
  have hsub : l.toFinset ⊆ (Finset.univ : Finset α) := by
    intro a _; exact Finset.mem_univ a
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (by intro a _ _; exact hf a)
  simpa using h

end Scan

end LipschitzNN
