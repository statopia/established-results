import IntermediateNodal
import ScannerProduct

set_option maxHeartbeats 16000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Multiscale coordinate ordering and scanner cells -/

noncomputable def intermediateP {m J : ℕ} (σ : Fin m → Option (Fin J)) : ℕ :=
  (activeList σ).length

noncomputable def intermediateQP {m J : ℕ} (σ : Fin m → Option (Fin J)) : ℕ :=
  (inactiveList σ).length

noncomputable def intermediateN {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) : ℕ :=
  alphaQ α + intermediateP σ

lemma intermediateP_eq {m J : ℕ} (σ : Fin m → Option (Fin J)) :
    intermediateP σ = (activeList σ).length := rfl

lemma intermediateQP_eq {m J : ℕ} (σ : Fin m → Option (Fin J)) :
    intermediateQP σ = (inactiveList σ).length := rfl

lemma intermediateN_eq {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    intermediateN α σ = alphaQ α + (activeList σ).length := rfl

lemma intermediateQP_add_p_eq {m J : ℕ} (σ : Fin m → Option (Fin J)) :
    intermediateQP σ + intermediateP σ = m := by
  classical
  have hlen : (activeList σ).length + (inactiveList σ).length = m := by
    simpa using (activeList_append_inactiveList_perm σ).length_eq
  simpa [Nat.add_comm, intermediateQP, intermediateP] using hlen

lemma alphaM_add_alphaQ_eq {d : ℕ} (α : MultiIndex d) :
    alphaM α + alphaQ α = d := by
  simpa [Nat.add_comm] using alphaQ_add_alphaM α

lemma intermediateN_add_qp_eq {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    intermediateQP σ + intermediateN α σ = d := by
  have h1 := intermediateQP_add_p_eq σ
  have h2 := alphaM_add_alphaQ_eq α
  unfold intermediateN
  omega

lemma intermediateN_pos {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hr : 1 ≤ multiOrder α) :
    0 < intermediateN α σ := by
  have hq : 0 < alphaQ α := alphaQ_pos α hr
  unfold intermediateN
  omega

lemma intermediateN_pos_of_q {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 0 < alphaQ α) :
    0 < intermediateN α σ := by
  unfold intermediateN
  omega

/-- Split the inactive coordinates of `α` into `σ`-inactive and `σ`-active blocks. -/
noncomputable def intermediateSigmaSplitEquiv {m J : ℕ}
    (σ : Fin m → Option (Fin J)) :
    Fin m ≃ Fin (intermediateQP σ) ⊕ Fin (intermediateP σ) := by
  classical
  let eInact := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  let eAct := nodupFinListEquiv (activeList σ) (activeList_nodup σ)
  exact (zeroSumEquiv σ).trans (Equiv.sumCongr eInact.symm eAct.symm)

lemma intermediateSigmaSplitEquiv_apply_inactive {m J : ℕ}
    (σ : Fin m → Option (Fin J)) {i : Fin m} (hi : i ∈ inactiveList σ) :
    intermediateSigmaSplitEquiv σ i =
      Sum.inl ((nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)).symm ⟨i, hi⟩) := by
  classical
  simp [intermediateSigmaSplitEquiv, zeroSumEquiv, hi]
  congr 1

lemma intermediateSigmaSplitEquiv_apply_active {m J : ℕ}
    (σ : Fin m → Option (Fin J)) {i : Fin m} (hi : i ∈ activeList σ) :
    intermediateSigmaSplitEquiv σ i =
      Sum.inr ((nodupFinListEquiv (activeList σ) (activeList_nodup σ)).symm ⟨i, hi⟩) := by
  classical
  have hnot : i ∉ inactiveList σ := not_mem_inactiveList_of_mem_active σ hi
  simp [intermediateSigmaSplitEquiv, zeroSumEquiv, hnot]
  congr 1

lemma intermediateSigmaSplitEquiv_symm_inl {m J : ℕ}
    (σ : Fin m → Option (Fin J)) (p : Fin (intermediateQP σ)) :
    (intermediateSigmaSplitEquiv σ).symm (Sum.inl p) ∈ inactiveList σ := by
  classical
  unfold intermediateSigmaSplitEquiv
  rw [Equiv.symm_trans_apply]
  let eInact := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  let eAct := nodupFinListEquiv (activeList σ) (activeList_nodup σ)
  change (zeroSumEquiv σ).symm
    (Equiv.sumCongr eInact eAct (Sum.inl p)) ∈ inactiveList σ
  rw [Equiv.sumCongr_apply]
  exact (eInact p).2

lemma intermediateSigmaSplitEquiv_symm_inr {m J : ℕ}
    (σ : Fin m → Option (Fin J)) (p : Fin (intermediateP σ)) :
    (intermediateSigmaSplitEquiv σ).symm (Sum.inr p) ∈ activeList σ := by
  classical
  unfold intermediateSigmaSplitEquiv
  rw [Equiv.symm_trans_apply]
  let eInact := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  let eAct := nodupFinListEquiv (activeList σ) (activeList_nodup σ)
  change (zeroSumEquiv σ).symm
    (Equiv.sumCongr eInact eAct (Sum.inr p)) ∈ activeList σ
  rw [Equiv.sumCongr_apply]
  exact (eAct p).2

lemma intermediateSigmaSplitEquiv_symm_inr_eq {m J : ℕ}
    (σ : Fin m → Option (Fin J)) (p : Fin (intermediateP σ)) :
    (intermediateSigmaSplitEquiv σ).symm (Sum.inr p) = (activeEquiv σ p).1 := by
  classical
  unfold intermediateSigmaSplitEquiv
  rw [Equiv.symm_trans_apply]
  let eInact := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  let eAct := nodupFinListEquiv (activeList σ) (activeList_nodup σ)
  change (zeroSumEquiv σ).symm (Equiv.sumCongr eInact eAct (Sum.inr p)) = _
  rw [Equiv.sumCongr_apply]
  rfl

/-- Coordinates ordered as pinned coordinates first, followed by the `n` scanned
coordinates (the active coordinates of `α`, then the `σ`-active inactive coordinates). -/
noncomputable def intermediateCoordEquiv {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    Fin d ≃ Fin (intermediateQP σ) ⊕ Fin (intermediateN α σ) := by
  classical
  let e1 : Fin d ≃
      (Fin (intermediateQP σ) ⊕ Fin (intermediateP σ)) ⊕ Fin (alphaQ α) :=
    (alphaCoordEquiv α).trans
      (Equiv.sumCongr (intermediateSigmaSplitEquiv σ) (Equiv.refl (Fin (alphaQ α))))
  let e2 : (Fin (intermediateQP σ) ⊕ Fin (intermediateP σ)) ⊕ Fin (alphaQ α) ≃
      Fin (intermediateQP σ) ⊕ Fin (intermediateN α σ) :=
    (Equiv.sumAssoc (Fin (intermediateQP σ)) (Fin (intermediateP σ)) (Fin (alphaQ α))).trans
      (Equiv.sumCongr (Equiv.refl (Fin (intermediateQP σ)))
        ((Equiv.sumComm (Fin (intermediateP σ)) (Fin (alphaQ α))).trans
          (finSumFinEquiv (m := alphaQ α) (n := intermediateP σ))))
  exact e1.trans e2

lemma intermediateCoordEquiv_symm_pinned {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (p : Fin (intermediateQP σ)) :
    (intermediateCoordEquiv α σ).symm (Sum.inl p) =
      (alphaInactiveEquiv α
        ((intermediateSigmaSplitEquiv σ).symm (Sum.inl p))).1 := by
  classical
  unfold intermediateCoordEquiv
  simp [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Equiv.sumAssoc_symm_apply_inl, Equiv.sumComm, Equiv.refl_symm,
    alphaCoordEquiv_symm_inl]

lemma intermediateCoordEquiv_symm_scan_inl {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (j : Fin (alphaQ α)) :
    (intermediateCoordEquiv α σ).symm
        (Sum.inr (finSumFinEquiv (Sum.inl j))) =
      (alphaActiveEquiv α j).1 := by
  classical
  unfold intermediateCoordEquiv
  simp [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm, Equiv.refl_symm,
    finSumFinEquiv, alphaCoordEquiv_symm_inr]

lemma intermediateCoordEquiv_symm_scan_inr {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (p : Fin (intermediateP σ)) :
    (intermediateCoordEquiv α σ).symm
        (Sum.inr (finSumFinEquiv (Sum.inr p))) =
      (alphaInactiveEquiv α ((intermediateSigmaSplitEquiv σ).symm (Sum.inr p))).1 := by
  classical
  unfold intermediateCoordEquiv
  simp [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm, Equiv.refl_symm,
    finSumFinEquiv, alphaCoordEquiv_symm_inl]

lemma intermediateCoordEquiv_symm_scan {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (idx : Fin (intermediateN α σ)) :
      (intermediateCoordEquiv α σ).symm (Sum.inr idx) =
      if h : idx.val < alphaQ α then
        (alphaActiveEquiv α ⟨idx.val, h⟩).1
      else
        (alphaInactiveEquiv α
          ((intermediateSigmaSplitEquiv σ).symm
            (Sum.inr ⟨idx.val - alphaQ α, by
              have hi := idx.isLt
              have hP : intermediateP σ = (activeList σ).length := rfl
              have hN : intermediateN α σ = alphaQ α + (activeList σ).length := rfl
              have hge : alphaQ α ≤ idx.val := Nat.le_of_not_gt h
              omega⟩))).1 := by
  classical
  cases h : finSumFinEquiv.symm idx with
  | inl j =>
      have hidx : idx = finSumFinEquiv (Sum.inl j) := by
        rw [← h, Equiv.apply_symm_apply]
      rw [hidx, intermediateCoordEquiv_symm_scan_inl]
      have hj : j.val < alphaQ α := j.isLt
      have hfin : (⟨j.val, hj⟩ : Fin (alphaQ α)) = j := rfl
      simp [hj, hfin, finSumFinEquiv_apply_left]
  | inr p =>
      have hidx : idx = finSumFinEquiv (Sum.inr p) := by
        rw [← h, Equiv.apply_symm_apply]
      rw [hidx, intermediateCoordEquiv_symm_scan_inr]
      have hval : idx.val = alphaQ α + p.val := by
        rw [hidx, finSumFinEquiv_apply_right]
        simp [Fin.val_natAdd]
      have hj : ¬ idx.val < alphaQ α := by
        omega
      have hsub : idx.val - alphaQ α = p.val := by omega
      have hp : (⟨idx.val - alphaQ α, by
          have hi := idx.isLt
          have hP : intermediateP σ = (activeList σ).length := rfl
          have hN : intermediateN α σ = alphaQ α + (activeList σ).length := rfl
          omega⟩ : Fin (intermediateP σ)) = p := by
        ext
        exact hsub
      simp [hj, hp]

/-- The `n` coordinates sent to the multivariate scanner. -/
noncomputable def intermediateScannerVec {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (x : E d) :
    Fin (intermediateN α σ) → ℝ :=
  fun idx =>
    if h : idx.val < alphaQ α then
      alphaActiveVec α x ⟨idx.val, h⟩
    else
      alphaInactiveVec α x
        (activeEquiv σ ⟨idx.val - alphaQ α, by
          have hi := idx.isLt
          have hP : intermediateP σ = (activeList σ).length := rfl
          have hN : intermediateN α σ = alphaQ α + (activeList σ).length := rfl
          have hge : alphaQ α ≤ idx.val := Nat.le_of_not_gt h
          omega⟩).1

lemma intermediateCoordEquiv_symm_scan_vec {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (x : E d)
    (idx : Fin (intermediateN α σ)) :
    x.ofLp ((intermediateCoordEquiv α σ).symm (Sum.inr idx)) =
      intermediateScannerVec α σ x idx := by
  classical
  rw [intermediateCoordEquiv_symm_scan]
  by_cases h : idx.val < alphaQ α
  · rw [dif_pos h]
    unfold intermediateScannerVec
    rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    unfold intermediateScannerVec
    rw [dif_neg h]
    rw [intermediateSigmaSplitEquiv_symm_inr_eq]
    rfl

/-- The coordinate mesh size for each scanned coordinate. -/
noncomputable def intermediateLev {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) :
    Fin (intermediateN α σ) → ℕ :=
  fun idx =>
    if h : idx.val < alphaQ α then J
    else sigmaLevel (σ (activeEquiv σ ⟨idx.val - alphaQ α, by
      have hi := idx.isLt
      have hP : intermediateP σ = (activeList σ).length := rfl
      have hN : intermediateN α σ = alphaQ α + (activeList σ).length := rfl
      have hge : alphaQ α ≤ idx.val := Nat.le_of_not_gt h
      omega⟩).1)

lemma intermediateLev_zero {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 0 < alphaQ α) :
    intermediateLev α σ (⟨0, intermediateN_pos_of_q α σ hq⟩ : Fin (intermediateN α σ)) = J := by
  unfold intermediateLev
  simp [hq]

lemma intermediateLev_active {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (j : Fin (alphaQ α)) :
    let idx : Fin (intermediateN α σ) := ⟨j.val, by
      have hN : intermediateN α σ = alphaQ α + (activeList σ).length := rfl
      omega⟩
    intermediateLev α σ idx = J := by
  intro idx
  unfold intermediateLev
  simp [idx]

lemma intermediateLev_sigma {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (p : Fin (intermediateP σ)) :
    let idx : Fin (intermediateN α σ) := ⟨alphaQ α + p.val, by
      have hP : intermediateP σ = (activeList σ).length := rfl
      have hN : intermediateN α σ = alphaQ α + (activeList σ).length := rfl
      omega⟩
    intermediateLev α σ idx = sigmaLevel (σ (activeEquiv σ p).1) := by
  intro idx
  unfold intermediateLev
  have hnot : ¬ idx.val < alphaQ α := by simp [idx]
  have hsub : idx.val - alphaQ α = p.val := by
    simp [idx]
  have hp : (⟨idx.val - alphaQ α, by
      have hi := idx.isLt
      have hP : intermediateP σ = (activeList σ).length := rfl
      have hN : intermediateN α σ = alphaQ α + (activeList σ).length := rfl
      omega⟩ : Fin (intermediateP σ)) = p := by
    ext
    exact hsub
  simp [hnot, hp]

end LipschitzNN
