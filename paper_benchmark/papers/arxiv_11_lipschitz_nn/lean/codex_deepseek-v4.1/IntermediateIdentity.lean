import IntermediateComponent

set_option maxHeartbeats 16000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-- The multiscale point of the intermediate scanner, obtained from the active
coordinates and the selected inactive coordinates of `σ`. -/
noncomputable def intermediateCrossPoint {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) (x : E d) :
    Fin (intermediateN α σ - 1 + 1) → ℝ :=
  fun i => intermediateScannerVec α σ x
    (Fin.cast (by unfold intermediateN; omega) i)

lemma intermediateScannerVec_mem_Icc {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (x : E d) (hx : x ∈ cube d)
    (idx : Fin (intermediateN α σ)) :
    0 ≤ intermediateScannerVec α σ x idx ∧ intermediateScannerVec α σ x idx ≤ 1 := by
  classical
  unfold intermediateScannerVec
  split_ifs with h
  · exact hx (alphaActiveEquiv α ⟨idx.val, h⟩).1
  · simpa [alphaInactiveVec] using
      hx (alphaInactiveEquiv α (activeEquiv σ _).1).1


lemma cellOf_castK {K K' : ℕ} (h : K = K') (hK : 0 < K) (hK' : 0 < K')
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Fin.cast (by rw [h]) (Scan.cellOf K hK z hz0 hz1) =
      Scan.cellOf K' hK' z hz0 hz1 := by
  cases h
  rfl

lemma intermediateCrossPoint_zero {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) (x : E d) :
    intermediateCrossPoint α σ hq x 0 = alphaActiveVec α x ⟨0, hq⟩ := by
  classical
  have hq0 : 0 < alphaQ α := by omega
  unfold intermediateCrossPoint intermediateScannerVec
  simp [hq0]

lemma intermediateCrossPoint_succ_activeTail {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) (x : E d)
    (j : Fin (alphaQ α - 1)) :
    intermediateCrossPoint α σ hq x (intermediateActiveTailIndex α σ hq j).succ =
      alphaActiveVec α x ⟨j.val + 1, by have := j.isLt; omega⟩ := by
  classical
  let i : Fin (intermediateN α σ - 1 + 1) := (intermediateActiveTailIndex α σ hq j).succ
  let idx : Fin (intermediateN α σ) := Fin.cast (by unfold intermediateN; omega) i
  have hidxval : idx.val = j.val + 1 := by
    change (Fin.cast (by unfold intermediateN; omega) i).val = j.val + 1
    rw [Fin.val_cast]
    change (i.val) = j.val + 1
    simp [i, intermediateActiveTailIndex_val]
  have hlt : idx.val < alphaQ α := by
    have hj := j.isLt
    omega
  unfold intermediateCrossPoint
  change intermediateScannerVec α σ x idx = _
  unfold intermediateScannerVec
  rw [dif_pos hlt]
  congr 1

lemma intermediateCrossPoint_succ_detailTail {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) (x : E d)
    (p : Fin (intermediateP σ)) :
    intermediateCrossPoint α σ hq x (intermediateDetailTailIndex α σ hq p).succ =
      (alphaInactiveVec α x).ofLp (intermediateActiveEquiv α σ p).1 := by
  classical
  let i : Fin (intermediateN α σ - 1 + 1) := (intermediateDetailTailIndex α σ hq p).succ
  let idx : Fin (intermediateN α σ) := Fin.cast (by unfold intermediateN; omega) i
  have hidxval : idx.val = alphaQ α + p.val := by
    change (Fin.cast (by unfold intermediateN; omega) i).val = alphaQ α + p.val
    rw [Fin.val_cast]
    change i.val = alphaQ α + p.val
    simp [i, intermediateDetailTailIndex_val]
    have hp := p.isLt
    have hq0 : 0 < alphaQ α := by omega
    omega
  have hnot : ¬ idx.val < alphaQ α := by omega
  have hsub : idx.val - alphaQ α = p.val := by omega
  unfold intermediateCrossPoint
  change intermediateScannerVec α σ x idx = _
  unfold intermediateScannerVec
  rw [dif_neg hnot]
  have hf : (⟨idx.val - alphaQ α, by
      have hi := idx.isLt
      have hP : intermediateP σ = (activeList σ).length := rfl
      have hN : intermediateN α σ = alphaQ α + (activeList σ).length := rfl
      have hge : alphaQ α ≤ idx.val := Nat.le_of_not_gt hnot
      omega⟩ : Fin (activeList σ).length) =
      Fin.cast (intermediateP_eq σ) p := by
    apply Fin.ext
    simpa using hsub
  have hae : intermediateActiveEquiv α σ p =
      activeEquiv σ (Fin.cast (intermediateP_eq σ) p) := rfl
  rw [hae, hf]

noncomputable def intermediateOuterCellOf {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (x : E d) (hx : x ∈ cube d) :
    Scan.OuterCell (intermediateCrossLev α σ hq) :=
  fun q =>
    let hmem := intermediateScannerVec_mem_Icc α σ x hx
      (Fin.cast (by unfold intermediateN; omega) q.succ)
    Scan.cellOf (2 ^ intermediateCrossLev α σ hq q.succ)
      (Nat.two_pow_pos _)
      (intermediateCrossPoint α σ hq x q.succ)
      hmem.1 hmem.2

noncomputable def intermediateInnerCellOf {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (x : E d) (hx : x ∈ cube d) :
    Scan.InnerCell (intermediateCrossLev α σ hq) :=
  let hmem := intermediateScannerVec_mem_Icc α σ x hx
    (Fin.cast (by unfold intermediateN; omega) (0 : Fin (intermediateN α σ - 1 + 1)))
  Scan.cellOf (2 ^ intermediateCrossLev α σ hq 0)
    (Nat.two_pow_pos _)
    (intermediateCrossPoint α σ hq x 0)
    hmem.1 hmem.2

lemma intermediateOuterCellOf_mem {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α)
    (x : E d) (hx : x ∈ cube d) :
    Scan.inOuterCell (intermediateCrossLev α σ hq)
      (intermediateOuterCellOf α σ hq x hx)
      (intermediateCrossPoint α σ hq x) := by
  intro q
  have hspec := Scan.cellOf_spec (2 ^ intermediateCrossLev α σ hq q.succ)
    (Nat.two_pow_pos _) (intermediateCrossPoint α σ hq x q.succ)
    (intermediateScannerVec_mem_Icc α σ x hx
      (Fin.cast (by unfold intermediateN; omega) q.succ)).1
    (intermediateScannerVec_mem_Icc α σ x hx
      (Fin.cast (by unfold intermediateN; omega) q.succ)).2
  simpa [intermediateOuterCellOf, Scan.inOuterCell, Scan.coordH, div_eq_mul_inv] using hspec

lemma intermediateOuterCellOf_activeTail_cast {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) (x : E d)
    (hx : x ∈ cube d) (j : Fin (alphaQ α - 1)) :
    Fin.cast (by rw [intermediateCrossLev_succ_activeTail α σ hq j])
      (intermediateOuterCellOf α σ hq x hx (intermediateActiveTailIndex α σ hq j))
      = activeCellVec α (Nat.two_pow_pos J) hx
          ⟨j.val + 1, by have := j.isLt; omega⟩ := by
  classical
  let idx := intermediateActiveTailIndex α σ hq j
  let K := 2 ^ intermediateCrossLev α σ hq idx.succ
  have hK : 0 < K := Nat.two_pow_pos _
  have hmem := intermediateScannerVec_mem_Icc α σ x hx
    (Fin.cast (by unfold intermediateN; omega) idx.succ)
  have hz : intermediateCrossPoint α σ hq x idx.succ =
      alphaActiveVec α x ⟨j.val + 1, by have := j.isLt; omega⟩ :=
    intermediateCrossPoint_succ_activeTail α σ hq x j
  have hcell : Scan.cellOf K hK (intermediateCrossPoint α σ hq x idx.succ)
      hmem.1 hmem.2 =
      Scan.cellOf K hK (alphaActiveVec α x ⟨j.val + 1, by have := j.isLt; omega⟩)
        (hx (alphaActiveEquiv α ⟨j.val + 1, by have := j.isLt; omega⟩).1).1
        (hx (alphaActiveEquiv α ⟨j.val + 1, by have := j.isLt; omega⟩).1).2 := by
    exact cellOf_congr hK hmem.1 hmem.2 _ _ hz
  have hcast := cellOf_castK
    (K := K) (K' := 2 ^ J)
    (by dsimp [K, idx]; rw [intermediateCrossLev_succ_activeTail α σ hq j])
    hK (Nat.two_pow_pos J)
    (z := alphaActiveVec α x ⟨j.val + 1, by have := j.isLt; omega⟩)
    (hx (alphaActiveEquiv α ⟨j.val + 1, by have := j.isLt; omega⟩).1).1
    (hx (alphaActiveEquiv α ⟨j.val + 1, by have := j.isLt; omega⟩).1).2
  simp only [intermediateOuterCellOf, activeCellVec]
  dsimp [K, idx] at hcell hcast
  rw [hcell]
  exact hcast

lemma intermediateInnerCellOf_cast {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) (x : E d)
    (hx : x ∈ cube d) :
    Fin.cast (by rw [intermediateCrossLev_zero α σ hq])
      (intermediateInnerCellOf α σ hq x hx)
      = activeCellVec α (Nat.two_pow_pos J) hx ⟨0, hq⟩ := by
  classical
  let K := 2 ^ intermediateCrossLev α σ hq 0
  have hK : 0 < K := Nat.two_pow_pos _
  have hmem := intermediateScannerVec_mem_Icc α σ x hx
    (Fin.cast (by unfold intermediateN; omega) (0 : Fin (intermediateN α σ - 1 + 1)))
  have hz := intermediateCrossPoint_zero α σ hq x
  have hcell : Scan.cellOf K hK (intermediateCrossPoint α σ hq x 0)
      hmem.1 hmem.2 =
      Scan.cellOf K hK (alphaActiveVec α x ⟨0, hq⟩)
        (hx (alphaActiveEquiv α ⟨0, hq⟩).1).1
        (hx (alphaActiveEquiv α ⟨0, hq⟩).1).2 := by
    exact cellOf_congr hK hmem.1 hmem.2 _ _ hz
  have hcast := cellOf_castK
    (K := K) (K' := 2 ^ J)
    (by dsimp [K]; rw [intermediateCrossLev_zero α σ hq])
    hK (Nat.two_pow_pos J)
    (z := alphaActiveVec α x ⟨0, hq⟩)
    (hx (alphaActiveEquiv α ⟨0, hq⟩).1).1
    (hx (alphaActiveEquiv α ⟨0, hq⟩).1).2
  simp only [intermediateInnerCellOf, activeCellVec]
  dsimp [K] at hcell hcast
  rw [hcell]
  exact hcast

lemma intermediateOuterCellOf_detailTail_sigma {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) (x : E d)
    (hx : x ∈ cube d) (p : Fin (intermediateP σ)) :
    Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p])
      (intermediateOuterCellOf α σ hq x hx (intermediateDetailTailIndex α σ hq p)) =
      Fin.cast (by rw [activeK_eq_two_pow_sigmaLevel σ (intermediateActiveEquiv α σ p).1])
        (activeCell σ (alphaInactiveVec α x) (intermediateActiveEquiv α σ p).1
          (alphaInactiveVec_mem_cube (α := α) hx)) := by
  classical
  let idx := intermediateDetailTailIndex α σ hq p
  let i := (intermediateActiveEquiv α σ p).1
  let K := 2 ^ intermediateCrossLev α σ hq idx.succ
  let K' := 2 ^ sigmaLevel (σ i)
  have hK : 0 < K := Nat.two_pow_pos _
  have hmem := intermediateScannerVec_mem_Icc α σ x hx
    (Fin.cast (by unfold intermediateN; omega) idx.succ)
  have hxZ : alphaInactiveVec α x ∈ cube (alphaM α) := alphaInactiveVec_mem_cube α hx
  have hz : intermediateCrossPoint α σ hq x idx.succ = (alphaInactiveVec α x).ofLp i :=
    intermediateCrossPoint_succ_detailTail α σ hq x p
  have hcell : Scan.cellOf K hK (intermediateCrossPoint α σ hq x idx.succ) hmem.1 hmem.2 =
      Scan.cellOf K hK ((alphaInactiveVec α x).ofLp i) (hxZ i).1 (hxZ i).2 := by
    exact cellOf_congr hK hmem.1 hmem.2 _ _ hz
  have hcast := cellOf_castK (K := K) (K' := K')
    (by dsimp [K, K', i, idx]; rw [intermediateCrossLev_succ_detailTail α σ hq p])
    hK (by dsimp [K']; positivity)
    (z := (alphaInactiveVec α x).ofLp i) (hxZ i).1 (hxZ i).2
  have hact : Scan.cellOf K' (by dsimp [K']; positivity) ((alphaInactiveVec α x).ofLp i)
      (hxZ i).1 (hxZ i).2 =
      Fin.cast (by rw [activeK_eq_two_pow_sigmaLevel σ i])
        (activeCell σ (alphaInactiveVec α x) i hxZ) := by
    rw [activeCell]
    -- activeCell is cellOf (activeK σ i)
    exact (cellOf_castK (K := activeK σ i) (K' := K')
      (by dsimp [K']; rw [activeK_eq_two_pow_sigmaLevel])
      (activeK_pos σ i) (by dsimp [K']; positivity)
      (z := (alphaInactiveVec α x).ofLp i) (hxZ i).1 (hxZ i).2).symm
  simp only [intermediateOuterCellOf]
  dsimp [K, K', i, idx] at hcell hcast hact
  rw [hcell, hcast]
  exact hact

/-- The outer cell selector associated with the cross scanner coordinates. -/
noncomputable def intermediateScannerCoeff {d J : ℕ} (α : MultiIndex d)
    (f : E d → ℝ) (s : ℝ)
    (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) :
    Scan.OuterCell (intermediateCrossLev α σ hq) →
      Scan.InnerCell (intermediateCrossLev α σ hq) → ℝ :=
  fun a a0 =>
    let a0' : Fin (2 ^ J) :=
      Fin.cast (by rw [intermediateCrossLev_zero α σ hq]) a0
    let ka : Fin (alphaQ α - 1) → Fin (2 ^ J) := fun j =>
      Fin.cast (by rw [intermediateCrossLev_succ_activeTail α σ hq j])
        (a (intermediateActiveTailIndex α σ hq j))
    let bTail : intermediateDetailTailType α σ := fun p =>
      Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p])
        (a (intermediateDetailTailIndex α σ hq p))
    let b : DetailCell σ := intermediateDetailTailEquiv α σ bTail
    let k' : Fin (alphaQ α - 1 + 1) → Fin (2 ^ J) := Fin.cons a0' ka
    let k : Fin (alphaQ α) → Fin (2 ^ J) :=
      fun i => k' (Fin.cast (by omega) i)
    intermediateCoeff α f J s η σ ε k b

lemma intermediateDetailTailEquiv_apply_active {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J))
    (f : intermediateDetailTailType α σ) (p : Fin (intermediateP σ)) :
    (intermediateDetailTailEquiv α σ f) (intermediateActiveEquiv α σ p).1 =
      Fin.cast (by rw [detailLev_succ]) (f p) := by
  classical
  let i := (intermediateActiveEquiv α σ p).1
  have hsome := intermediateActiveEquiv_isSome α σ p
  have hσ : σ i ≠ none := by
    intro hnone
    simp [i, hnone] at hsome
  unfold intermediateDetailTailEquiv
  change intermediateDetailOfTail α σ f i = _
  rw [intermediateDetailOfTail_active α σ f i hσ p rfl]

lemma intermediateScannerCoeff_at_X {d J : ℕ} (α : MultiIndex d)
    (f : E d → ℝ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) (x : E d) (hx : x ∈ cube d) :
    intermediateScannerCoeff α f s η σ ε hq
      (intermediateOuterCellOf α σ hq x hx)
      (intermediateInnerCellOf α σ hq x hx) =
    intermediateCoeff α f J s η σ ε
      (activeCellVec α (Nat.two_pow_pos J) hx)
      (detailCellOfX σ (alphaInactiveVec_mem_cube α hx)) := by
  classical
  let a := intermediateOuterCellOf α σ hq x hx
  let a0 := intermediateInnerCellOf α σ hq x hx
  let k : Fin (alphaQ α) → Fin (2 ^ J) := fun i =>
    Fin.cons (α := fun _ => Fin (2 ^ J))
      (Fin.cast (by rw [intermediateCrossLev_zero α σ hq]) a0)
      (fun j => Fin.cast (by rw [intermediateCrossLev_succ_activeTail α σ hq j])
        (a (intermediateActiveTailIndex α σ hq j)))
      (Fin.cast (by omega : alphaQ α = alphaQ α - 1 + 1) i)
  let bTail : intermediateDetailTailType α σ := fun p =>
    Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p])
      (a (intermediateDetailTailIndex α σ hq p))
  let b : DetailCell σ := intermediateDetailTailEquiv α σ bTail
  change intermediateCoeff α f J s η σ ε k b =
    intermediateCoeff α f J s η σ ε
      (activeCellVec α (Nat.two_pow_pos J) hx)
      (detailCellOfX σ (alphaInactiveVec_mem_cube α hx))
  have hk : k = activeCellVec α (Nat.two_pow_pos J) hx := by
    funext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hq⟩ := by apply Fin.ext; exact hi0
      have hcast0 : Fin.cast (by omega : alphaQ α = alphaQ α - 1 + 1) i =
          (⟨0, by omega⟩ : Fin (alphaQ α - 1 + 1)) := by
        apply Fin.ext
        simpa using hi0
      dsimp [k]
      rw [hcast0]
      change Fin.cons (α := fun _ => Fin (2 ^ J))
        (Fin.cast (by rw [intermediateCrossLev_zero α σ hq]) a0)
        (fun j => Fin.cast (by rw [intermediateCrossLev_succ_activeTail α σ hq j])
          (a (intermediateActiveTailIndex α σ hq j)))
        (0 : Fin (alphaQ α - 1 + 1)) = activeCellVec α (Nat.two_pow_pos J) hx i
      rw [Fin.cons_zero]
      dsimp [a0]
      rw [intermediateInnerCellOf_cast α σ hq x hx, hi_eq]
    · let j : Fin (alphaQ α - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hi_eq : i = ⟨j.val + 1, by have := i.isLt; omega⟩ := by
        apply Fin.ext
        dsimp [j]
        omega
      have hcastsucc : Fin.cast (by omega : alphaQ α = alphaQ α - 1 + 1) i = j.succ := by
        apply Fin.ext
        change i.val = j.val + 1
        dsimp [j]
        omega
      dsimp [k]
      rw [hcastsucc, Fin.cons_succ]
      dsimp [a]
      rw [intermediateOuterCellOf_activeTail_cast α σ hq x hx j, ← hi_eq]
  have hb : b = detailCellOfX σ (alphaInactiveVec_mem_cube α hx) := by
    funext i
    by_cases hσ : σ i = none
    · apply Fin.ext
      have hpow : 2 ^ detailLev σ i.succ = 1 := by
        rw [detailLev_succ, sigmaLevel_eq_zero_of_none hσ]
        norm_num
      have hb' : (b i).val < 1 := Nat.lt_of_lt_of_eq (b i).isLt hpow
      have hd' : (detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i).val < 1 :=
        Nat.lt_of_lt_of_eq
          (detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i).isLt hpow
      omega
    · have hsome : (σ i).isSome = true := isSome_of_ne_none hσ
      have hi : i ∈ activeList σ := by simp [activeList, hsome, List.mem_filter]
      let p : Fin (intermediateP σ) :=
        (intermediateActiveEquiv α σ).symm
          ⟨i, by simpa [activeFinset] using List.mem_toFinset.mpr hi⟩
      have hp : (intermediateActiveEquiv α σ p).1 = i := by simp [p]
      dsimp [b]
      rw [← hp]
      unfold bTail
      rw [intermediateDetailTailEquiv_apply_active]
      rw [intermediateOuterCellOf_detailTail_sigma α σ hq x hx p]
      let i' := (intermediateActiveEquiv α σ p).1
      change Fin.cast (by rw [detailLev_succ])
          (Fin.cast (by rw [activeK_eq_two_pow_sigmaLevel σ i'])
            (activeCell σ (alphaInactiveVec α x) i' (alphaInactiveVec_mem_cube α hx))) =
        detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i'
      unfold detailCellOfX
      apply Fin.ext
      rfl
  rw [hk, hb]

lemma intermediateOuterDetailCell_eq {d J : ℕ} (α : MultiIndex d)
    (σ : Fin (alphaM α) → Option (Fin J)) (hq : 1 ≤ alphaQ α) (x : E d)
    (hx : x ∈ cube d) :
    intermediateDetailTailEquiv α σ (fun p =>
      Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p])
        (intermediateOuterCellOf α σ hq x hx
          (intermediateDetailTailIndex α σ hq p))) =
      detailCellOfX σ (alphaInactiveVec_mem_cube α hx) := by
  classical
  let b : DetailCell σ := intermediateDetailTailEquiv α σ (fun p =>
    Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p])
      (intermediateOuterCellOf α σ hq x hx
        (intermediateDetailTailIndex α σ hq p)))
  change b = detailCellOfX σ (alphaInactiveVec_mem_cube α hx)
  funext i
  by_cases hσ : σ i = none
  · apply Fin.ext
    have hpow : 2 ^ detailLev σ i.succ = 1 := by
      rw [detailLev_succ, sigmaLevel_eq_zero_of_none hσ]
      norm_num
    have hb' : (b i).val < 1 := Nat.lt_of_lt_of_eq (b i).isLt hpow
    have hd' : (detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i).val < 1 :=
      Nat.lt_of_lt_of_eq
        (detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i).isLt hpow
    omega
  · have hsome : (σ i).isSome = true := isSome_of_ne_none hσ
    have hi : i ∈ activeList σ := by simp [activeList, hsome, List.mem_filter]
    let p : Fin (intermediateP σ) :=
      (intermediateActiveEquiv α σ).symm
        ⟨i, by simpa [activeFinset] using List.mem_toFinset.mpr hi⟩
    have hp : (intermediateActiveEquiv α σ p).1 = i := by simp [p]
    dsimp [b]
    rw [← hp]
    rw [intermediateDetailTailEquiv_apply_active]
    rw [intermediateOuterCellOf_detailTail_sigma α σ hq x hx p]
    let i' := (intermediateActiveEquiv α σ p).1
    change Fin.cast (by rw [detailLev_succ])
        (Fin.cast (by rw [activeK_eq_two_pow_sigmaLevel σ i'])
          (activeCell σ (alphaInactiveVec α x) i' (alphaInactiveVec_mem_cube α hx))) =
      detailCellOfX σ (alphaInactiveVec_mem_cube α hx) i'
    unfold detailCellOfX
    apply Fin.ext
    rfl

lemma abs_intermediateScannerCoeff_le_envelope {d J : ℕ} (α : MultiIndex d)
    (f : E d → ℝ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α)
    (a : Scan.OuterCell (intermediateCrossLev α σ hq))
    (a0 : Scan.InnerCell (intermediateCrossLev α σ hq)) :
    |intermediateScannerCoeff α f s η σ ε hq a a0| ≤
      intermediateEnvelope α f J s η σ ε := by
  classical
  unfold intermediateScannerCoeff intermediateEnvelope
  exact abs_intermediateCoeff_le_envelope (s := s) α f J η σ ε _ _


lemma cross_scale_arith (K q r : ℕ) (hK : 0 < K) (hqr : q ≤ r) :
    (2 * (K : ℝ)) ^ q * (((2 : ℝ) ^ q)⁻¹ * ((K : ℝ)⁻¹) ^ (r : ℝ)) =
      ((K : ℝ)⁻¹) ^ ((r : ℝ) - (q : ℝ)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hsub : (r : ℝ) - (q : ℝ) = ((r - q : ℕ) : ℝ) := by
    rw [Nat.cast_sub hqr]
  rw [hsub, Real.rpow_natCast, Real.rpow_natCast]
  rw [mul_pow, inv_pow, inv_pow_sub₀ hKne hqr]
  field_simp [hKne]

lemma intermediateScale_theta_inactive_crossDetailValue_withEnvelope {d J : ℕ}
    (α : MultiIndex d)
    (f : E d → ℝ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) (x : E d) (hx : x ∈ cube d)
    (A' : ℝ) (hA'pos : 0 < A')
    (hAle : intermediateEnvelope α f J s η σ ε ≤ A') :
    intermediateScale s α σ *
      interpTheta (2 ^ J) α η (alphaActiveVec α x) *
      inactiveProduct σ ε (alphaInactiveVec α x) *
      Scan.crossDetailValue (intermediateCrossLev α σ hq)
        (intermediateScannerCoeff α f s η σ ε hq)
        A'
        (intermediateCrossPoint α σ hq x) =
    (intermediateH J) ^ ((multiOrder α : ℝ) - (alphaQ α : ℝ)) *
      ULambda α f (2 ^ J) η σ ε x := by
  classical
  let K : ℕ := 2 ^ J
  have hK : 0 < K := Nat.two_pow_pos J
  let lev := intermediateCrossLev α σ hq
  let H := Scan.coordH lev
  let e := intermediateScannerCoeff α f s η σ ε hq
  let A : ℝ := A'
  let z := intermediateCrossPoint α σ hq x
  let xA := alphaActiveVec α x
  let xZ := alphaInactiveVec α x
  have hxZ : xZ ∈ cube (alphaM α) := alphaInactiveVec_mem_cube α hx
  let a := intermediateOuterCellOf α σ hq x hx
  let a0 := intermediateInnerCellOf α σ hq x hx
  have hA0 : 0 ≤ A := le_of_lt hA'pos
  have he : ∀ aa bb, |e aa bb| ≤ A := fun aa bb =>
    (abs_intermediateScannerCoeff_le_envelope α f s η σ ε hq aa bb).trans hAle
  have hz_nonneg : ∀ i, 0 ≤ z i := by
    intro i
    simpa [z, intermediateCrossPoint] using
      (intermediateScannerVec_mem_Icc α σ x hx
        (Fin.cast (by unfold intermediateN; omega) i)).1
  have ha : Scan.inOuterCell lev a z := intermediateOuterCellOf_mem α σ hq x hx
  have hstrict := Scan.crossDetailValue_strict lev e he hA0 hA'pos hz_nonneg a ha
  have hH0 : H 0 = intermediateH J := by
    dsimp [H, lev]
    unfold Scan.coordH intermediateH
    rw [intermediateCrossLev_zero α σ hq]
    simp [Nat.cast_pow]
  have ha0_mem : ((a0 : ℕ) : ℝ) * H 0 ≤ z 0 ∧
      z 0 ≤ (((a0 : ℕ) : ℝ) + 1) * H 0 := by
    have hspec := Scan.cellOf_spec (2 ^ lev 0) (Nat.two_pow_pos _) (z 0)
      (hz_nonneg 0) (by
        simpa [z, intermediateCrossPoint] using
          (intermediateScannerVec_mem_Icc α σ x hx
            (Fin.cast (by unfold intermediateN; omega) (0 : Fin (intermediateN α σ - 1 + 1)))).2)
    simpa [H, Scan.coordH, a0, intermediateInnerCellOf, lev, div_eq_mul_inv] using hspec
  have hsum_inner :
      (∑ b : Scan.InnerCell lev, e a b * Scan.tentV (H 0) b.val (z 0)) =
        e a a0 * Scan.tentV (H 0) a0.val (z 0) := by
    refine Finset.sum_eq_single a0 ?_ ?_
    · intro b _ hba
      have hzero : Scan.tentV (H 0) b.val (z 0) = 0 := by
        refine tentV_eq_zero_of_mem_cell_ne (a := a0.val) (Scan.coordH_pos lev 0)
          ha0_mem ?_
        intro hval
        apply hba
        exact Fin.ext hval
      rw [hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have ha0val : (a0 : ℕ) = (activeCellVec α hK hx ⟨0, hq⟩ : ℕ) := by
    have hc := intermediateInnerCellOf_cast α σ hq x hx
    simpa [a0, Fin.val_cast] using congrArg Fin.val hc
  have hz0 : z 0 = xA ⟨0, hq⟩ := by
    simpa [z, xA] using intermediateCrossPoint_zero α σ hq x
  have hinner_eq :
      (∑ b : Scan.InnerCell lev, e a b * Scan.tentV (H 0) b.val (z 0)) =
        intermediateCoeff α f J s η σ ε
            (activeCellVec α hK hx) (detailCellOfX σ hxZ) *
          activeCellFactor K (activeCellVec α hK hx ⟨0, hq⟩) (xA ⟨0, hq⟩) := by
    rw [hsum_inner]
    change intermediateScannerCoeff α f s η σ ε hq
        (intermediateOuterCellOf α σ hq x hx)
        (intermediateInnerCellOf α σ hq x hx) *
        Scan.tentV (H 0) a0.val (z 0) = _
    rw [intermediateScannerCoeff_at_X α f s η σ ε hq x hx]
    rw [hH0, hz0, ha0val]
    rfl
  -- Split the tail product into the remaining active coordinates and detail coordinates.
  let tail := intermediateTailIndexEquiv α σ hq
  let F : Fin (intermediateN α σ - 1) → ℝ := fun q =>
    (2 / H q.succ) * Scan.tentV (H q.succ) (a q).val (z q.succ)
  have htail_split :
      (∏ q : Fin (intermediateN α σ - 1), F q) =
        (∏ j : Fin (alphaQ α - 1), F (tail.symm (Sum.inl j))) *
          (∏ p : Fin (intermediateP σ), F (tail.symm (Sum.inr p))) := by
    calc
      (∏ q : Fin (intermediateN α σ - 1), F q)
          = ∏ s : Fin (alphaQ α - 1) ⊕ Fin (intermediateP σ), F (tail.symm s) := by
              simpa using Equiv.prod_comp tail (fun s => F (tail.symm s))
      _ = _ := by rw [Fintype.prod_sum_type]
  have hf_active : ∀ j : Fin (alphaQ α - 1),
      F (tail.symm (Sum.inl j)) =
        (2 / intermediateH J) *
          activeCellFactor K (activeCellVec α hK hx
            ⟨j.val + 1, by have := j.isLt; omega⟩)
            (xA ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    intro j
    let idx : Fin (intermediateN α σ - 1) := intermediateActiveTailIndex α σ hq j
    let i : Fin (alphaQ α) := ⟨j.val + 1, by have := j.isLt; omega⟩
    change F idx = _
    dsimp [F]
    have hH : H idx.succ = intermediateH J := by
      dsimp [H, lev, idx]
      unfold Scan.coordH intermediateH
      rw [intermediateCrossLev_succ_activeTail α σ hq j]
      simp [Nat.cast_pow]
    have hcast := intermediateOuterCellOf_activeTail_cast α σ hq x hx j
    have hval : (a idx).val = (activeCellVec α hK hx i).val := by
      simpa [a, idx, i] using congrArg Fin.val hcast
    have hz : z idx.succ = xA i := by
      simpa [z, xA, idx, i] using intermediateCrossPoint_succ_activeTail α σ hq x j
    rw [hH, hval, hz]
    rfl
  have hf_detail : ∀ p : Fin (intermediateP σ),
      F (tail.symm (Sum.inr p)) =
        detailCellFactor σ (intermediateActiveEquiv α σ p).1
          (detailCellOfX σ hxZ) (xZ.ofLp (intermediateActiveEquiv α σ p).1) := by
    intro p
    let idx : Fin (intermediateN α σ - 1) := intermediateDetailTailIndex α σ hq p
    let i : Fin (alphaM α) := (intermediateActiveEquiv α σ p).1
    change F idx = _
    dsimp [F]
    have hH : H idx.succ = activeH σ i := by
      dsimp [H, lev, idx]
      unfold Scan.coordH
      rw [intermediateCrossLev_succ_detailTail α σ hq p]
      rw [activeH_eq_inv_two_pow_sigmaLevel σ i]
    have ha_val : (a idx).val = (detailCellOfX σ hxZ i).val := by
      have hd := intermediateDetailTailEquiv_apply_active α σ
        (fun p => Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p])
          (a (intermediateDetailTailIndex α σ hq p))) p
      have hbEq := congrFun (intermediateOuterDetailCell_eq α σ hq x hx) i
      have hEq : Fin.cast (by rw [detailLev_succ])
          (Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p]) (a idx)) =
          detailCellOfX σ hxZ i := hd.symm.trans hbEq
      simpa [a, idx, Fin.val_cast] using congrArg Fin.val hEq
    have hz : z idx.succ = xZ.ofLp i := by
      simpa [z, xZ, idx, i] using intermediateCrossPoint_succ_detailTail α σ hq x p
    rw [hH, ha_val, hz]
    unfold detailCellFactor
    rfl
  let C : ℝ := 2 / intermediateH J
  let k0 : Fin (alphaQ α) → Fin K := activeCellVec α hK hx
  let b0 : DetailCell σ := detailCellOfX σ hxZ
  have hC_eq : C = 2 * (K : ℝ) := by
    dsimp [C, intermediateH, K]
    have hKpos : (0 : ℝ) < (((2 : ℕ) ^ J : ℕ) : ℝ) := by positivity
    field_simp [ne_of_gt hKpos]
  have hprod_active_tail :
      (∏ j : Fin (alphaQ α - 1),
          C * activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
            (xA ⟨j.val + 1, by have := j.isLt; omega⟩)) =
        C ^ (alphaQ α - 1) *
          ∏ j : Fin (alphaQ α - 1),
            activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
              (xA ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    rw [Finset.prod_mul_distrib]
    simp
  have hcross_reform :
      Scan.crossDetailValue lev e A z =
        C * (intermediateCoeff α f J s η σ ε k0 b0 *
            activeCellFactor K (k0 ⟨0, hq⟩) (xA ⟨0, hq⟩)) *
          ((∏ j : Fin (alphaQ α - 1),
              C * activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
                (xA ⟨j.val + 1, by have := j.isLt; omega⟩)) *
            ∏ p : Fin (intermediateP σ),
              detailCellFactor σ (intermediateActiveEquiv α σ p).1
                (detailCellOfX σ hxZ) (xZ.ofLp (intermediateActiveEquiv α σ p).1)) := by
    rw [hstrict]
    have hsum' := hinner_eq
    have htail' := htail_split
    have hAprod : (∏ j : Fin (alphaQ α - 1), F (tail.symm (Sum.inl j))) =
        ∏ j : Fin (alphaQ α - 1), C *
          activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
            (xA ⟨j.val + 1, by have := j.isLt; omega⟩) :=
      Finset.prod_congr rfl (fun j _ => hf_active j)
    have hDprod : (∏ p : Fin (intermediateP σ), F (tail.symm (Sum.inr p))) =
        ∏ p : Fin (intermediateP σ),
          detailCellFactor σ (intermediateActiveEquiv α σ p).1
            (detailCellOfX σ hxZ) (xZ.ofLp (intermediateActiveEquiv α σ p).1) :=
      Finset.prod_congr rfl (fun p _ => hf_detail p)
    dsimp [H] at hsum'
    dsimp [H] at hH0
    rw [hsum', hH0]
    change (2 / intermediateH J * (intermediateCoeff α f J s η σ ε k0 b0 *
          activeCellFactor K (k0 ⟨0, hq⟩) (xA ⟨0, hq⟩))) *
        (∏ q : Fin (intermediateN α σ - 1), F q) = _
    rw [htail', hAprod, hDprod]
  let eDetail : Fin (intermediateP σ) ≃
      {i : Fin (alphaM α) // i ∈ activeList σ} :=
    (intermediateActiveEquiv α σ).trans
      (Equiv.subtypeEquivRight (fun i => by simp [activeFinset]))
  have hdetail_product :
      (∏ p : Fin (intermediateP σ),
          detailCellFactor σ (intermediateActiveEquiv α σ p).1
            (detailCellOfX σ hxZ) (xZ.ofLp (intermediateActiveEquiv α σ p).1)) =
        detailProduct σ b0 xZ := by
    unfold detailProduct
    change (∏ p : Fin (intermediateP σ),
        detailCellFactor σ (eDetail p).1 b0 (xZ.ofLp (eDetail p).1)) =
      ∏ j : {j : Fin (alphaM α) // j ∈ activeList σ},
        detailCellFactor σ j.1 b0 (xZ.ofLp j.1)
    exact Equiv.prod_comp eDetail
      (fun j : {j : Fin (alphaM α) // j ∈ activeList σ} =>
        detailCellFactor σ j.1 b0 (xZ.ofLp j.1))
  let eqv : Fin (alphaQ α - 1 + 1) ≃ Fin (alphaQ α) :=
    finCongr (by omega)
  have hactive_product :
      activeProduct α K k0 xA =
        activeCellFactor K (k0 ⟨0, hq⟩) (xA ⟨0, hq⟩) *
          ∏ j : Fin (alphaQ α - 1),
            activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
              (xA ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    unfold activeProduct
    rw [← Equiv.prod_comp eqv
      (fun i : Fin (alphaQ α) => activeCellFactor K (k0 i) (xA i))]
    rw [Fin.prod_univ_succ]
    congr 1
  have hcross_combined :
      Scan.crossDetailValue lev e A z =
        C ^ (alphaQ α) * intermediateCoeff α f J s η σ ε k0 b0 *
          activeProduct α K k0 xA * detailProduct σ b0 xZ := by
    rw [hcross_reform, hprod_active_tail, hdetail_product, hactive_product]
    have hCpow : C * C ^ (alphaQ α - 1) = C ^ (alphaQ α) := by
      calc
        C * C ^ (alphaQ α - 1) = C ^ (alphaQ α - 1) * C := by ring
        _ = C ^ ((alphaQ α - 1) + 1) := (pow_succ C (alphaQ α - 1)).symm
        _ = C ^ (alphaQ α) := by rw [show (alphaQ α - 1) + 1 = alphaQ α by omega]
    rw [← hCpow]
    ring
  have hscale_arith :
      C ^ (alphaQ α) *
          (((2 : ℝ) ^ (alphaQ α))⁻¹ * (intermediateH J) ^ (multiOrder α : ℝ)) =
        (intermediateH J) ^ ((multiOrder α : ℝ) - (alphaQ α : ℝ)) := by
    rw [hC_eq]
    have hHK : intermediateH J = (K : ℝ)⁻¹ := by rfl
    rw [hHK]
    exact cross_scale_arith K (alphaQ α) (multiOrder α) hK (alphaQ_le_multiOrder α)
  have hcross_final :
      Scan.crossDetailValue lev e A z =
        (intermediateH J) ^ ((multiOrder α : ℝ) - (alphaQ α : ℝ)) /
            intermediateScale s α σ *
          (detailCoeff α f K η σ ε k0 b0 * activeProduct α K k0 xA *
            detailProduct σ b0 xZ) := by
    rw [hcross_combined]
    unfold intermediateCoeff
    calc
      C ^ (alphaQ α) *
            ((((2 : ℝ) ^ (alphaQ α))⁻¹ * (intermediateH J) ^ (multiOrder α : ℝ) /
              intermediateScale s α σ) * detailCoeff α f K η σ ε k0 b0) *
          activeProduct α K k0 xA * detailProduct σ b0 xZ
          = (C ^ (alphaQ α) *
                (((2 : ℝ) ^ (alphaQ α))⁻¹ * (intermediateH J) ^ (multiOrder α : ℝ))) /
              intermediateScale s α σ *
              (detailCoeff α f K η σ ε k0 b0 * activeProduct α K k0 xA *
                detailProduct σ b0 xZ) := by ring
      _ = _ := by rw [hscale_arith]
  have hsum_b : ∀ k : Fin (alphaQ α) → Fin K,
      (∑ b : DetailCell σ,
          detailCoeff α f K η σ ε k b * activeProduct α K k xA *
            detailProduct σ b xZ) =
        detailCoeff α f K η σ ε k b0 * activeProduct α K k xA *
          detailProduct σ b0 xZ := by
    intro k
    refine Finset.sum_eq_single b0 ?_ ?_
    · intro b _ hb
      rw [detailProduct_eq_zero_of_ne_detailCellOfX σ hxZ hb]
      ring
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hsum_k :
      (∑ k : Fin (alphaQ α) → Fin K,
          detailCoeff α f K η σ ε k b0 * activeProduct α K k xA *
            detailProduct σ b0 xZ) =
        detailCoeff α f K η σ ε k0 b0 * activeProduct α K k0 xA *
          detailProduct σ b0 xZ := by
    calc
      (∑ k : Fin (alphaQ α) → Fin K,
          detailCoeff α f K η σ ε k b0 * activeProduct α K k xA *
            detailProduct σ b0 xZ)
          = ∑ k : Fin (alphaQ α) → Fin K,
              activeProduct α K k xA *
                (detailCoeff α f K η σ ε k b0 * detailProduct σ b0 xZ) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            ring
      _ = activeProduct α K k0 xA *
            (detailCoeff α f K η σ ε k0 b0 * detailProduct σ b0 xZ) :=
          sum_activeProduct_eq α hK hx
            (fun k => detailCoeff α f K η σ ε k b0 * detailProduct σ b0 xZ)
      _ = _ := by ring
  have hULambda :
      ULambda α f K η σ ε x =
        interpTheta K α η xA *
          (inactiveProduct σ ε xZ *
            (detailCoeff α f K η σ ε k0 b0 * activeProduct α K k0 xA *
              detailProduct σ b0 xZ)) := by
    unfold ULambda
    dsimp only [xA, xZ, k0, b0, K] at hsum_b hsum_k ⊢
    simp_rw [hsum_b]
    rw [hsum_k]
    ring
  rw [hcross_final, hULambda]
  have hscale_ne : intermediateScale s α σ ≠ 0 :=
    ne_of_gt (intermediateScale_pos α σ)
  field_simp [hscale_ne]
  ring

lemma intermediateScale_theta_inactive_crossDetailValue {d J : ℕ} (α : MultiIndex d)
    (f : E d → ℝ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) (x : E d) (hx : x ∈ cube d)
    (hApos : 0 < intermediateEnvelope α f J s η σ ε) :
    intermediateScale s α σ *
      interpTheta (2 ^ J) α η (alphaActiveVec α x) *
      inactiveProduct σ ε (alphaInactiveVec α x) *
      Scan.crossDetailValue (intermediateCrossLev α σ hq)
        (intermediateScannerCoeff α f s η σ ε hq)
        (intermediateEnvelope α f J s η σ ε)
        (intermediateCrossPoint α σ hq x) =
    (intermediateH J) ^ ((multiOrder α : ℝ) - (alphaQ α : ℝ)) *
      ULambda α f (2 ^ J) η σ ε x :=
  intermediateScale_theta_inactive_crossDetailValue_withEnvelope α f s η σ ε
    hq x hx (intermediateEnvelope α f J s η σ ε) hApos le_rfl

end LipschitzNN
