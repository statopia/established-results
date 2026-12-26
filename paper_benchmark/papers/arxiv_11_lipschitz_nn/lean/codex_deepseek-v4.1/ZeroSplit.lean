import ZeroEnvelope
import LiftedSSNP
import ScalarOps
import HighOrderAcc
import NetTools

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

/-! ## Splitting coordinates into active and inactive parts for zero-order terms -/

lemma mem_activeList_iff {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) :
    i ∈ activeList σ ↔ (σ i).isSome := by
  classical
  unfold activeList
  simp [List.mem_filter, List.mem_finRange]

lemma mem_inactiveList_iff {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) :
    i ∈ inactiveList σ ↔ ¬ (σ i).isSome := by
  classical
  unfold inactiveList
  simp [List.mem_filter, List.mem_finRange]

lemma not_mem_active_iff_mem_inactive {d J : ℕ} (σ : Fin d → Option (Fin J)) (i : Fin d) :
    i ∉ activeList σ ↔ i ∈ inactiveList σ := by
  rw [mem_activeList_iff, mem_inactiveList_iff]

lemma activeList_nonempty_of_ne_none {d J : ℕ} {σ : Fin d → Option (Fin J)}
    (hne : σ ≠ fun _ => none) : 0 < (activeList σ).length := by
  by_contra h
  have hzero : (activeList σ).length = 0 := Nat.eq_zero_of_not_pos h
  have hnil : activeList σ = [] := List.eq_nil_of_length_eq_zero hzero
  apply hne
  funext i
  have hnot : i ∉ activeList σ := by simp [hnil]
  have hinact : i ∈ inactiveList σ := (not_mem_active_iff_mem_inactive σ i).mp hnot
  have hnone : ¬ (σ i).isSome := (mem_inactiveList_iff σ i).mp hinact
  cases h : σ i with
  | none => rfl
  | some l => simp [h] at hnone

lemma mem_activeList_of_not_mem_inactive' {d J : ℕ} (σ : Fin d → Option (Fin J))
    {i : Fin d} (hi : i ∉ inactiveList σ) : i ∈ activeList σ := by
  by_contra h
  exact hi ((not_mem_active_iff_mem_inactive σ i).mp h)

/-- Equivalence between all coordinates and the disjoint union of inactive then active
coordinates. -/
noncomputable def zeroSumEquiv {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    Fin d ≃ {i : Fin d // i ∈ inactiveList σ} ⊕ {i : Fin d // i ∈ activeList σ} where
  toFun i :=
    if h : i ∈ inactiveList σ then Sum.inl ⟨i, h⟩
    else Sum.inr ⟨i, mem_activeList_of_not_mem_inactive' σ h⟩
  invFun x :=
    match x with
    | Sum.inl i => i.1
    | Sum.inr i => i.1
  left_inv i := by
    by_cases h : i ∈ inactiveList σ <;> simp [h]
  right_inv x := by
    rcases x with i | i
    · simp [i.2]
    · have hnot : i.1 ∉ inactiveList σ := by
        intro hmem
        exact not_mem_inactiveList_of_mem_active σ i.2 hmem
      simp [hnot]

/-- The coordinate equivalence used by the lifted scanner for a nonempty active pattern. -/
noncomputable def zeroCoordEquiv {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    Fin d ≃ Fin (inactiveList σ).length ⊕ Fin ((activeList σ).length - 1 + 1) := by
  classical
  let r := (activeList σ).length
  let eInact := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  let eAct := nodupFinListEquiv (activeList σ) (activeList_nodup σ)
  let eR : Fin (r - 1 + 1) ≃ Fin r := finCongr (Nat.sub_add_cancel hr)
  exact (zeroSumEquiv σ).trans
    (Equiv.sumCongr eInact.symm (eAct.symm.trans eR.symm))

/-- The level assigned to each active coordinate. -/
noncomputable def zeroLev {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    Fin ((activeList σ).length - 1 + 1) → ℕ := by
  classical
  let r := (activeList σ).length
  let eAct := nodupFinListEquiv (activeList σ) (activeList_nodup σ)
  let eR : Fin (r - 1 + 1) ≃ Fin r := finCongr (Nat.sub_add_cancel hr)
  exact fun i =>
    match σ ((eAct (eR i)).1) with
    | some l => l.val
    | none => 0

lemma zeroCoordEquiv_symm_inl_apply {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (p : Fin (inactiveList σ).length) :
    (zeroCoordEquiv σ hr).symm (Sum.inl p) =
      (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ) p).1 := by
  classical
  unfold zeroCoordEquiv
  rw [Equiv.symm_trans_apply]
  show (zeroSumEquiv σ).symm
    ((Equiv.sumCongr (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)).symm
      ((nodupFinListEquiv (activeList σ) (activeList_nodup σ)).symm.trans
        (finCongr (Nat.sub_add_cancel hr)).symm)).symm (Sum.inl p)) = _
  rw [Equiv.sumCongr_symm, Equiv.sumCongr_apply]
  rfl

lemma zeroCoordEquiv_symm_inr {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (i : Fin ((activeList σ).length - 1 + 1)) :
    (zeroCoordEquiv σ hr).symm (Sum.inr i) =
      (nodupFinListEquiv (activeList σ) (activeList_nodup σ)
        (finCongr (Nat.sub_add_cancel hr) i)).1 := by
  classical
  unfold zeroCoordEquiv
  rw [Equiv.symm_trans_apply]
  show (zeroSumEquiv σ).symm
    ((Equiv.sumCongr (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)).symm
      ((nodupFinListEquiv (activeList σ) (activeList_nodup σ)).symm.trans
        (finCongr (Nat.sub_add_cancel hr)).symm)).symm (Sum.inr i)) = _
  rw [Equiv.sumCongr_symm, Equiv.sumCongr_apply]
  rfl

lemma zeroLev_apply {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (i : Fin ((activeList σ).length - 1 + 1)) :
    zeroLev σ hr i =
      match σ ((zeroCoordEquiv σ hr).symm (Sum.inr i)) with
      | some l => l.val
      | none => 0 := by
  classical
  unfold zeroLev
  rw [zeroCoordEquiv_symm_inr]

lemma zeroLev_coord_isSome {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (i : Fin ((activeList σ).length - 1 + 1)) :
    (σ ((zeroCoordEquiv σ hr).symm (Sum.inr i))).isSome = true := by
  classical
  rw [zeroCoordEquiv_symm_inr]
  have hmem : (nodupFinListEquiv (activeList σ) (activeList_nodup σ)
      (finCongr (Nat.sub_add_cancel hr) i)).1 ∈ activeList σ := by
    have := (nodupFinListEquiv (activeList σ) (activeList_nodup σ)
      (finCongr (Nat.sub_add_cancel hr) i)).2
    simpa using this
  exact (List.mem_filter.mp hmem).2

lemma coordH_zeroLev {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (i : Fin ((activeList σ).length - 1 + 1)) :
    Scan.coordH (zeroLev σ hr) i = activeH σ ((zeroCoordEquiv σ hr).symm (Sum.inr i)) := by
  classical
  unfold Scan.coordH
  rw [zeroLev_apply]
  have hsome := zeroLev_coord_isSome σ hr i
  cases h : σ ((zeroCoordEquiv σ hr).symm (Sum.inr i)) with
  | none => simp [h] at hsome
  | some l => simp [activeH, h]

noncomputable def zeroActiveVec {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (x : E d) :
    Fin ((activeList σ).length - 1 + 1) → ℝ :=
  fun i => x.ofLp ((zeroCoordEquiv σ hr).symm (Sum.inr i))

lemma zeroActiveVec_apply {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (x : E d)
    (i : Fin ((activeList σ).length - 1 + 1)) :
    zeroActiveVec σ hr x i = x.ofLp ((zeroCoordEquiv σ hr).symm (Sum.inr i)) := rfl

/-- The closed cell midpoint point, used to define the fixed coefficient array. -/
noncomputable def zeroCellPoint {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length)
    (a : Scan.OuterCell (zeroLev σ hr)) (a0 : Scan.InnerCell (zeroLev σ hr)) : E d :=
  WithLp.toLp 2 (fun j =>
    match zeroCoordEquiv σ hr j with
    | Sum.inl _ => 0
    | Sum.inr i =>
        if hi : i = 0 then
          ((a0 : ℝ) + (1 / 2 : ℝ)) * Scan.coordH (zeroLev σ hr) 0
        else
          ((a (Fin.pred i hi) : ℝ) + (1 / 2 : ℝ)) * Scan.coordH (zeroLev σ hr) i)

lemma cellMid_le_one {N : ℕ} (hN : 0 < N) (a : Fin N) :
    ((a : ℝ) + (1 / 2 : ℝ)) * ((N : ℝ)⁻¹) ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha1 : (a : ℝ) + 1 ≤ (N : ℝ) := by
    have : a.val + 1 ≤ N := Nat.succ_le_of_lt a.isLt
    exact_mod_cast this
  have hle : (a : ℝ) + (1 / 2 : ℝ) ≤ (N : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hNpos.le)
  rw [mul_inv_cancel₀ hNpos.ne'] at hmul
  exact hmul

lemma cellMid_nonneg (N : ℕ) (a : Fin N) : 0 ≤ ((a : ℝ) + (1 / 2 : ℝ)) * ((N : ℝ)⁻¹) := by
  positivity

lemma zeroCellPoint_mem_cube {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length)
    (a : Scan.OuterCell (zeroLev σ hr)) (a0 : Scan.InnerCell (zeroLev σ hr)) :
    zeroCellPoint σ hr a a0 ∈ cube d := by
  classical
  intro j
  unfold zeroCellPoint
  simp only [WithLp.ofLp_toLp]
  cases h : zeroCoordEquiv σ hr j with
  | inl p =>
      simp [h]
  | inr i =>
      have hNeq : (2 ^ zeroLev σ hr i : ℕ) > 0 := pow_pos (by norm_num) _
      have hcoord : Scan.coordH (zeroLev σ hr) i = ((2 ^ zeroLev σ hr i : ℕ) : ℝ)⁻¹ := by
        unfold Scan.coordH
        norm_num
      simp only [h]
      by_cases hi : i = 0
      · subst hi
        simp only [dif_pos rfl]
        rw [hcoord]
        exact ⟨cellMid_nonneg _ a0, cellMid_le_one hNeq a0⟩
      · simp only [dif_neg hi]
        rw [hcoord]
        have hsucc : (Fin.pred i hi).succ = i := by
          ext
          simp [Fin.pred]
        let aq : Fin (2 ^ zeroLev σ hr i) :=
          Fin.cast (congrArg (fun j => 2 ^ zeroLev σ hr j) hsucc)
            (a (Fin.pred i hi))
        have hcoe : (aq : ℝ) = (a (Fin.pred i hi) : ℝ) := by
          simp [aq]
        have hnonneg := cellMid_nonneg (2 ^ zeroLev σ hr i) aq
        have hle := cellMid_le_one
          (pow_pos (by norm_num) (zeroLev σ hr i)) aq
        rw [hcoe] at hnonneg hle
        exact ⟨hnonneg, hle⟩

end LipschitzNN
