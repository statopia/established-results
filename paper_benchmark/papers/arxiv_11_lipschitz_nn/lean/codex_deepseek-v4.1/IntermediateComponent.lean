import IntermediateScanner
import ScannerLiftNet
import ScannerLiftSSNP2
import ScannerLiftSSNP3
import GadgetsIdx

set_option maxHeartbeats 16000000
open BigOperators
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace LipschitzNN

/-! ## Scanner-cell correspondence for a fixed intermediate component -/

noncomputable def intermediateTailCount {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) : ℕ :=
  (alphaQ α - 1) + intermediateP σ

lemma intermediateN_sub_one_eq {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) :
    intermediateN α σ - 1 = intermediateTailCount α σ := by
  unfold intermediateN intermediateTailCount
  omega

noncomputable def intermediateActiveEquiv {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    Fin (intermediateP σ) ≃ {i : Fin (alphaM α) // i ∈ activeFinset σ} :=
  (finCongr (intermediateP_eq σ)).trans (activeEquiv σ)

lemma intermediateActiveEquiv_isSome {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (p : Fin (intermediateP σ)) :
    (σ (intermediateActiveEquiv α σ p).1).isSome = true := by
  simpa [intermediateActiveEquiv] using activeEquiv_isSome σ (Fin.cast (intermediateP_eq σ) p)

lemma intermediateActiveEquiv_mem {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (p : Fin (intermediateP σ)) :
    (intermediateActiveEquiv α σ p).1 ∈ activeList σ := by
  have h := (intermediateActiveEquiv α σ p).2
  simpa [activeFinset] using List.mem_toFinset.mp h

lemma intermediateP_lt_active {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J))
    (p : Fin (intermediateP σ)) : p.val < (activeList σ).length := by
  calc
    p.val < intermediateP σ := p.isLt
    _ = (activeList σ).length := intermediateP_eq σ

lemma intermediateTailIndex_val_lt {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (q : Fin (intermediateN α σ - 1)) :
    q.val < (alphaQ α - 1) + (activeList σ).length := by
  calc
    q.val < intermediateN α σ - 1 := q.isLt
    _ = (alphaQ α - 1) + (activeList σ).length := by
      rw [intermediateN_sub_one_eq α σ hq]
      simp [intermediateTailCount, intermediateP]


noncomputable def intermediateCrossLev {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) :
    Fin (intermediateN α σ - 1 + 1) → ℕ :=
  fun i => intermediateLev α σ
    (Fin.cast (by unfold intermediateN; omega) i)

lemma intermediateCrossLev_zero {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) :
    intermediateCrossLev α σ hq 0 = J := by
  classical
  have hq0 : 0 < alphaQ α := by omega
  have hcast : Fin.cast (by unfold intermediateN; omega)
      (0 : Fin (intermediateN α σ - 1 + 1)) =
      (⟨0, intermediateN_pos_of_q α σ hq0⟩ : Fin (intermediateN α σ)) := by
    ext
    simp
  unfold intermediateCrossLev
  rw [hcast]
  exact intermediateLev_zero α σ hq0

lemma intermediateCrossLev_succ_active {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (r : Fin (intermediateN α σ - 1)) (hr : r.val < alphaQ α - 1) :
    intermediateCrossLev α σ hq r.succ = J := by
  classical
  have hcast : Fin.cast (by unfold intermediateN; omega) r.succ =
      (⟨r.val + 1, by
        have hr' := r.isLt
        unfold intermediateN intermediateP at hr' ⊢
        omega⟩ : Fin (intermediateN α σ)) := by
    ext
    simp [Fin.val_succ]
  unfold intermediateCrossLev
  rw [hcast]
  unfold intermediateLev
  have hlt : r.val + 1 < alphaQ α := by omega
  simp [hlt]

lemma intermediateDetailTailIndex_lt {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (p : Fin (intermediateP σ)) :
    (alphaQ α - 1) + p.val < intermediateN α σ - 1 := by
  have hp : p.val < (activeList σ).length := by simpa [intermediateP] using p.isLt
  unfold intermediateN intermediateP
  omega

noncomputable abbrev intermediateDetailTailType {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) : Type :=
  (p : Fin (intermediateP σ)) →
    Fin (2 ^ sigmaLevel (σ (intermediateActiveEquiv α σ p).1))

lemma intermediateCrossLev_succ_sigma {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (p : Fin (intermediateP σ)) :
    intermediateCrossLev α σ hq
      (Fin.succ (⟨(alphaQ α - 1) + p.val,
        intermediateDetailTailIndex_lt α σ hq p⟩ : Fin (intermediateN α σ - 1))) =
      sigmaLevel (σ (intermediateActiveEquiv α σ p).1) := by
  classical
  let r : Fin (intermediateN α σ - 1) :=
    ⟨(alphaQ α - 1) + p.val, intermediateDetailTailIndex_lt α σ hq p⟩
  let s0 : Fin (intermediateN α σ) :=
    ⟨alphaQ α + p.val, by
      have hp : p.val < (activeList σ).length := by simpa [intermediateP] using p.isLt
      unfold intermediateN intermediateP
      omega⟩
  have hcast : Fin.cast (by unfold intermediateN; omega) r.succ = s0 := by
    ext
    simp [r, s0]
    omega
  unfold intermediateCrossLev
  rw [hcast]
  have hsigma := intermediateLev_sigma (α := α) (σ := σ) p
  simpa [s0, intermediateActiveEquiv] using hsigma

noncomputable def intermediateInnerEquivOfQ {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 0 < alphaQ α) :
    Fin (2 ^ J) ≃ Scan.InnerCell
      (intermediateCrossLev α σ (Nat.succ_le_of_lt hq)) := by
  classical
  have h0 := intermediateCrossLev_zero α σ (Nat.succ_le_of_lt hq)
  exact (finCongr (by rw [h0])).symm

/-- Split the tail indices into the remaining active coordinates and the active
coordinates of the inactive multiscale pattern. -/
noncomputable def intermediateTailIndexEquiv {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) :
    Fin (intermediateN α σ - 1) ≃ Fin (alphaQ α - 1) ⊕ Fin (intermediateP σ) := by
  classical
  exact (finCongr (intermediateN_sub_one_eq α σ hq)).trans
    (finSumFinEquiv (m := alphaQ α - 1) (n := intermediateP σ)).symm

noncomputable def intermediateActiveTailIndex {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (j : Fin (alphaQ α - 1)) : Fin (intermediateN α σ - 1) :=
  (intermediateTailIndexEquiv α σ hq).symm (Sum.inl j)

noncomputable def intermediateDetailTailIndex {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (p : Fin (intermediateP σ)) : Fin (intermediateN α σ - 1) :=
  (intermediateTailIndexEquiv α σ hq).symm (Sum.inr p)

lemma intermediateActiveTailIndex_val {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (j : Fin (alphaQ α - 1)) :
    (intermediateActiveTailIndex α σ hq j).val = j.val := by
  classical
  unfold intermediateActiveTailIndex intermediateTailIndexEquiv
  rw [Equiv.symm_trans_apply]
  change ((finCongr (intermediateN_sub_one_eq α σ hq)).symm
    (finSumFinEquiv (Sum.inl j))).val = j.val
  rw [finSumFinEquiv_apply_left]
  simp

lemma intermediateDetailTailIndex_val {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (p : Fin (intermediateP σ)) :
    (intermediateDetailTailIndex α σ hq p).val = (alphaQ α - 1) + p.val := by
  classical
  unfold intermediateDetailTailIndex intermediateTailIndexEquiv
  rw [Equiv.symm_trans_apply]
  change ((finCongr (intermediateN_sub_one_eq α σ hq)).symm
    (finSumFinEquiv (Sum.inr p))).val = (alphaQ α - 1) + p.val
  rw [finSumFinEquiv_apply_right]
  simp [Fin.val_natAdd]

lemma intermediateCrossLev_succ_activeTail {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (j : Fin (alphaQ α - 1)) :
    intermediateCrossLev α σ hq
      (intermediateActiveTailIndex α σ hq j).succ = J := by
  apply intermediateCrossLev_succ_active
  rw [intermediateActiveTailIndex_val α σ hq j]
  exact j.isLt

lemma intermediateCrossLev_succ_detailTail {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (p : Fin (intermediateP σ)) :
    intermediateCrossLev α σ hq
      (intermediateDetailTailIndex α σ hq p).succ =
      sigmaLevel (σ (intermediateActiveEquiv α σ p).1) := by
  let r : Fin (intermediateN α σ - 1) :=
    ⟨(alphaQ α - 1) + p.val, intermediateDetailTailIndex_lt α σ hq p⟩
  have hr : intermediateDetailTailIndex α σ hq p = r := by
    apply Fin.ext
    exact intermediateDetailTailIndex_val α σ hq p
  rw [hr]
  exact intermediateCrossLev_succ_sigma α σ hq p

lemma intermediateTailIndexEquiv_inl {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (j : Fin (alphaQ α - 1)) :
    intermediateTailIndexEquiv α σ hq
      (intermediateActiveTailIndex α σ hq j) = Sum.inl j := by
  exact Equiv.apply_symm_apply _ _

lemma intermediateTailIndexEquiv_inr {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (p : Fin (intermediateP σ)) :
    intermediateTailIndexEquiv α σ hq
      (intermediateDetailTailIndex α σ hq p) = Sum.inr p := by
  exact Equiv.apply_symm_apply _ _

/-- The outer scanner cells split into the remaining active grid cells and the
active-pattern coordinates of a detail cell. -/
noncomputable def intermediateOuterTailEquiv {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) :
    Scan.OuterCell (intermediateCrossLev α σ hq) ≃
      (Fin (alphaQ α - 1) → Fin (2 ^ J)) × intermediateDetailTailType α σ := by
  classical
  let e := intermediateTailIndexEquiv α σ hq
  let lev := intermediateCrossLev α σ hq
  let P : Fin (intermediateN α σ - 1) → Type := fun q => Fin (2 ^ lev q.succ)
  let eBase : (∀ q, P q) ≃
      ∀ s : Fin (alphaQ α - 1) ⊕ Fin (intermediateP σ), P (e.symm s) :=
    Equiv.piCongrLeft' P e
  let eSplit :
      (∀ s : Fin (alphaQ α - 1) ⊕ Fin (intermediateP σ), P (e.symm s)) ≃
        (Fin (alphaQ α - 1) → Fin (2 ^ J)) × intermediateDetailTailType α σ :=
    (Equiv.sumPiEquivProdPi (fun s => P (e.symm s))).trans
      (Equiv.prodCongr
        (Equiv.piCongrRight (fun j => finCongr (by
          change 2 ^ intermediateCrossLev α σ hq
            (intermediateActiveTailIndex α σ hq j).succ = 2 ^ J
          rw [intermediateCrossLev_succ_activeTail α σ hq j])))
        (Equiv.piCongrRight (fun p => finCongr (by
          change 2 ^ intermediateCrossLev α σ hq
            (intermediateDetailTailIndex α σ hq p).succ =
            2 ^ sigmaLevel (σ (intermediateActiveEquiv α σ p).1)
          rw [intermediateCrossLev_succ_detailTail α σ hq p]))))
  exact eBase.trans eSplit

lemma isSome_of_ne_none {J : ℕ} {o : Option (Fin J)} (h : o ≠ none) :
    o.isSome = true := by
  cases o <;> simp_all

noncomputable def intermediateDetailOfTail {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J))
    (f : intermediateDetailTailType α σ) (i : Fin (alphaM α)) :
    Fin (2 ^ detailLev σ i.succ) := by
  classical
  by_cases hσ : σ i = none
  · refine ⟨0, ?_⟩
    rw [detailLev_succ, hσ]
    simp
  · have hsome : (σ i).isSome = true := isSome_of_ne_none hσ
    have hi : i ∈ activeList σ := by
      simp [activeList, hsome, List.mem_filter]
    let p : Fin (intermediateP σ) :=
      (intermediateActiveEquiv α σ).symm
        ⟨i, by simpa [activeFinset] using List.mem_toFinset.mpr hi⟩
    have hp : (intermediateActiveEquiv α σ p).1 = i := by simp [p]
    exact Fin.cast (by rw [hp, detailLev_succ]) (f p)

noncomputable def intermediateTailOfDetail {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (b : DetailCell σ) :
    intermediateDetailTailType α σ :=
  fun p => b (intermediateActiveEquiv α σ p).1

lemma intermediateDetailOfTail_none {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J))
    (f : intermediateDetailTailType α σ) (i : Fin (alphaM α))
    (hσ : σ i = none) :
    intermediateDetailOfTail α σ f i =
      (⟨0, by rw [detailLev_succ, hσ]; simp⟩ : Fin (2 ^ detailLev σ i.succ)) := by
  unfold intermediateDetailOfTail
  rw [dif_pos hσ]

lemma intermediateDetailOfTail_active {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J))
    (f : intermediateDetailTailType α σ) (i : Fin (alphaM α))
    (hσ : σ i ≠ none) (p : Fin (intermediateP σ))
    (hp : (intermediateActiveEquiv α σ p).1 = i) :
    intermediateDetailOfTail α σ f i =
      Fin.cast (by rw [hp, detailLev_succ]) (f p) := by
  classical
  unfold intermediateDetailOfTail
  rw [dif_neg hσ]
  have hsome : (σ i).isSome = true := isSome_of_ne_none hσ
  have hi : i ∈ activeList σ := by
    simp [activeList, hsome, List.mem_filter]
  let p' : Fin (intermediateP σ) :=
    (intermediateActiveEquiv α σ).symm
      ⟨i, by simpa [activeFinset] using List.mem_toFinset.mpr hi⟩
  change Fin.cast (by
      have hp' : (intermediateActiveEquiv α σ p').1 = i := by simp [p']
      rw [hp', detailLev_succ]) (f p') = _
  have hpp' : p' = p := by
    apply (intermediateActiveEquiv α σ).injective
    apply Subtype.ext
    have hp' : (intermediateActiveEquiv α σ p').1 = i := by simp [p']
    exact hp'.trans hp.symm
  subst hpp'
  apply Fin.ext
  rfl

/-- A function on the active pattern indices is the same as a detail cell. -/
noncomputable def intermediateDetailTailEquiv {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    intermediateDetailTailType α σ ≃ DetailCell σ := by
  classical
  exact
    { toFun := intermediateDetailOfTail α σ
      invFun := intermediateTailOfDetail α σ
      left_inv := by
        intro f
        funext p
        let i := (intermediateActiveEquiv α σ p).1
        have hsome := intermediateActiveEquiv_isSome α σ p
        have hσ : σ i ≠ none := by
          intro hnone
          simp [i, hnone] at hsome
        have hp : (intermediateActiveEquiv α σ p).1 = i := rfl
        unfold intermediateTailOfDetail
        rw [intermediateDetailOfTail_active α σ f i hσ p hp]
        apply Fin.ext
        rfl
      right_inv := by
        intro b
        funext i
        by_cases hσ : σ i = none
        · rw [intermediateDetailOfTail_none α σ (intermediateTailOfDetail α σ b) i hσ]
          apply Fin.ext
          have hlev : detailLev σ i.succ = 0 := by
            rw [detailLev_succ, hσ]
            rfl
          have hpow : 2 ^ detailLev σ i.succ = 1 := by simpa [hlev]
          have hlt : (b i).val < 1 := lt_of_lt_of_eq (b i).isLt hpow
          simp only [Fin.val_mk, Fin.val_zero]
          omega
        · have hsome : (σ i).isSome = true := isSome_of_ne_none hσ
          have hi : i ∈ activeList σ := by
            simp [activeList, hsome, List.mem_filter]
          let p : Fin (intermediateP σ) :=
            (intermediateActiveEquiv α σ).symm
              ⟨i, by simpa [activeFinset] using List.mem_toFinset.mpr hi⟩
          have hpi : (intermediateActiveEquiv α σ p).1 = i := by simp [p]
          rw [intermediateDetailOfTail_active α σ (intermediateTailOfDetail α σ b) i hσ p hpi]
          apply Fin.ext
          change (b (intermediateActiveEquiv α σ p).1).val = (b i).val
          exact Fin.val_eq_val_of_heq (congr_arg_heq b hpi) }

noncomputable def intermediateOuterEquiv {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) :
    Scan.OuterCell (intermediateCrossLev α σ hq) ≃
      (Fin (alphaQ α - 1) → Fin (2 ^ J)) × DetailCell σ :=
  (intermediateOuterTailEquiv α σ hq).trans
    (Equiv.prodCongr (Equiv.refl _) (intermediateDetailTailEquiv α σ))

end LipschitzNN
