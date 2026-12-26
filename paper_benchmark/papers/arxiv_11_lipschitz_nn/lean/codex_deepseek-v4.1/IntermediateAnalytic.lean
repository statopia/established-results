import IntermediateBase

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Coordinate splitting for an active multi-index -/

/-- Coordinates ordered as inactive first and active second. -/
noncomputable def alphaCoordEquiv {d : ℕ} (α : MultiIndex d) :
    Fin d ≃ Fin (alphaM α) ⊕ Fin (alphaQ α) := by
  classical
  exact (zeroSumEquiv (alphaPattern α)).trans
    (Equiv.sumCongr
      (nodupFinListEquiv (alphaInactiveList α)
        (inactiveList_nodup (alphaPattern α))).symm
      (nodupFinListEquiv (alphaActiveList α)
        (activeList_nodup (alphaPattern α))).symm)

lemma alphaCoordEquiv_symm_inl {d : ℕ} (α : MultiIndex d) (p : Fin (alphaM α)) :
    (alphaCoordEquiv α).symm (Sum.inl p) = (alphaInactiveEquiv α p).1 := by
  classical
  unfold alphaCoordEquiv alphaInactiveEquiv
  simp [Equiv.symm_trans_apply, Equiv.sumCongr_apply, Equiv.sumCongr_symm,
    zeroSumEquiv]
  rfl

lemma alphaCoordEquiv_symm_inr {d : ℕ} (α : MultiIndex d) (j : Fin (alphaQ α)) :
    (alphaCoordEquiv α).symm (Sum.inr j) = (alphaActiveEquiv α j).1 := by
  classical
  unfold alphaCoordEquiv alphaActiveEquiv alphaActiveList activeEquiv
  simp [Equiv.symm_trans_apply, Equiv.sumCongr_apply, Equiv.sumCongr_symm,
    zeroSumEquiv]
  rfl

lemma mem_alphaActiveFinset_iff {d : ℕ} (α : MultiIndex d) (i : Fin d) :
    i ∈ alphaActiveFinset α ↔ 0 < α i := by
  classical
  simp [alphaActiveFinset, mem_alphaActiveList_iff]

lemma mem_alphaInactiveFinset_iff {d : ℕ} (α : MultiIndex d) (i : Fin d) :
    i ∈ alphaInactiveFinset α ↔ α i = 0 := by
  classical
  simp [alphaInactiveFinset, mem_alphaInactiveList_iff]

lemma alphaCoordEquiv_apply_of_inactive {d : ℕ} (α : MultiIndex d) {i : Fin d}
    (hi : i ∈ alphaInactiveFinset α) :
    alphaCoordEquiv α i =
      Sum.inl ((alphaInactiveEquiv α).symm ⟨i, hi⟩) := by
  classical
  apply (alphaCoordEquiv α).symm.injective
  rw [Equiv.symm_apply_apply, alphaCoordEquiv_symm_inl]
  simp

lemma alphaCoordEquiv_apply_of_active {d : ℕ} (α : MultiIndex d) {i : Fin d}
    (hi : i ∈ alphaActiveFinset α) :
    alphaCoordEquiv α i =
      Sum.inr ((alphaActiveEquiv α).symm ⟨i, hi⟩) := by
  classical
  apply (alphaCoordEquiv α).symm.injective
  rw [Equiv.symm_apply_apply, alphaCoordEquiv_symm_inr]
  simp

lemma mem_alphaActiveFinset_of_not_mem_inactive {d : ℕ} (α : MultiIndex d) {i : Fin d}
    (hi : i ∉ alphaInactiveFinset α) : i ∈ alphaActiveFinset α := by
  by_cases ha : i ∈ alphaActiveFinset α
  · exact ha
  · exfalso
    have hzero : α i = 0 := Nat.eq_zero_of_not_pos ((mem_alphaActiveFinset_iff α i).not.mp ha)
    exact hi ((mem_alphaInactiveFinset_iff α i).mpr hzero)

lemma multiOrder_eq_sum_activeOrder {d : ℕ} (α : MultiIndex d) :
    multiOrder α = ∑ j : Fin (alphaQ α), alphaActiveOrder α j := by
  classical
  unfold multiOrder alphaActiveOrder
  calc
    (∑ i : Fin d, α i)
        = ∑ s : Fin (alphaM α) ⊕ Fin (alphaQ α), α ((alphaCoordEquiv α).symm s) := by
          exact (Fintype.sum_equiv (alphaCoordEquiv α).symm
            (fun s => α ((alphaCoordEquiv α).symm s))
            (fun i => α i) (by intro i; simp)).symm
    _ = (∑ p : Fin (alphaM α), α ((alphaCoordEquiv α).symm (Sum.inl p))) +
          ∑ j : Fin (alphaQ α), α ((alphaCoordEquiv α).symm (Sum.inr j)) := by
          rw [Fintype.sum_sum_type]
    _ = ∑ j : Fin (alphaQ α), α ((alphaActiveEquiv α j).1) := by
          have hinact : ∀ p : Fin (alphaM α),
              α ((alphaCoordEquiv α).symm (Sum.inl p)) = 0 := by
            intro p
            rw [alphaCoordEquiv_symm_inl]
            exact alphaInactiveEquiv_is_zero α p
          have hact : ∀ j : Fin (alphaQ α),
              α ((alphaCoordEquiv α).symm (Sum.inr j)) =
                α ((alphaActiveEquiv α j).1) := by
            intro j
            rw [alphaCoordEquiv_symm_inr]
          simp [hinact, hact]

lemma multiFactorial_eq_active {d : ℕ} (α : MultiIndex d) :
    (multiFactorial α : ℝ) =
      ∏ j : Fin (alphaQ α), (Nat.factorial (alphaActiveOrder α j) : ℝ) := by
  classical
  unfold multiFactorial alphaActiveOrder
  have hnat : (∏ i : Fin d, Nat.factorial (α i)) =
      ∏ j : Fin (alphaQ α), Nat.factorial (α ((alphaActiveEquiv α j).1)) := by
    calc
      (∏ i : Fin d, Nat.factorial (α i))
        = ∏ s : Fin (alphaM α) ⊕ Fin (alphaQ α),
            Nat.factorial (α ((alphaCoordEquiv α).symm s)) := by
          exact (Fintype.prod_equiv (alphaCoordEquiv α).symm
            (fun s => Nat.factorial (α ((alphaCoordEquiv α).symm s)))
            (fun i => Nat.factorial (α i)) (by intro i; simp)).symm
      _ = (∏ p : Fin (alphaM α), Nat.factorial (α ((alphaCoordEquiv α).symm (Sum.inl p)))) *
            ∏ j : Fin (alphaQ α), Nat.factorial (α ((alphaCoordEquiv α).symm (Sum.inr j))) := by
            rw [Fintype.prod_sum_type]
      _ = ∏ j : Fin (alphaQ α), Nat.factorial (α ((alphaActiveEquiv α j).1)) := by
            have hinact : ∀ p : Fin (alphaM α),
                Nat.factorial (α ((alphaCoordEquiv α).symm (Sum.inl p))) = 1 := by
              intro p
              rw [alphaCoordEquiv_symm_inl]
              simp [alphaInactiveEquiv_is_zero α p]
            have hact : ∀ j : Fin (alphaQ α),
                Nat.factorial (α ((alphaCoordEquiv α).symm (Sum.inr j))) =
                  Nat.factorial (α ((alphaActiveEquiv α j).1)) := by
              intro j
              rw [alphaCoordEquiv_symm_inr]
            rw [Finset.prod_eq_one (fun p _ => hinact p)]
            simp [hact]
  rw [hnat]
  push_cast
  rfl

/-- Split a grid vertex into inactive and active coordinates. -/
noncomputable def alphaGridEquiv {d K : ℕ} (α : MultiIndex d) :
    GridNode d K ≃ GridNode (alphaM α) K × GridNode (alphaQ α) K :=
  (Equiv.piCongrLeft (fun _ : Fin (alphaM α) ⊕ Fin (alphaQ α) => Fin (K + 1))
      (alphaCoordEquiv α)).trans
    (Equiv.sumArrowEquivProdArrow (Fin (alphaM α)) (Fin (alphaQ α)) (Fin (K + 1)))

lemma alphaGridEquiv_symm_inl {d K : ℕ} (α : MultiIndex d)
    (τZ : GridNode (alphaM α) K) (τA : GridNode (alphaQ α) K)
    (p : Fin (alphaM α)) :
    (alphaGridEquiv α).symm (τZ, τA) ((alphaCoordEquiv α).symm (Sum.inl p)) = τZ p := by
  classical
  simp [alphaGridEquiv, Equiv.piCongrLeft, Equiv.sumArrowEquivProdArrow]

lemma alphaGridEquiv_symm_inr {d K : ℕ} (α : MultiIndex d)
    (τZ : GridNode (alphaM α) K) (τA : GridNode (alphaQ α) K)
    (j : Fin (alphaQ α)) :
    (alphaGridEquiv α).symm (τZ, τA) ((alphaCoordEquiv α).symm (Sum.inr j)) = τA j := by
  classical
  simp [alphaGridEquiv, Equiv.piCongrLeft, Equiv.sumArrowEquivProdArrow]

noncomputable def alphaActiveE {d : ℕ} (α : MultiIndex d) (x : E d) :
    E (alphaQ α) :=
  WithLp.toLp 2 (alphaActiveVec α x)

noncomputable def alphaActiveGridPoint {d K : ℕ} (α : MultiIndex d)
    (τA : GridNode (alphaQ α) K) : E (alphaQ α) :=
  WithLp.toLp 2 (fun j => ((τA j : ℕ) : ℝ) / (K : ℝ))

noncomputable def alphaActiveFixed {d K : ℕ} (α : MultiIndex d)
    (τA : GridNode (alphaQ α) K) : Fin d → ℝ :=
  fun i => if h : i ∈ alphaActiveFinset α then
    ((τA ((alphaActiveEquiv α).symm ⟨i, h⟩) : ℕ) : ℝ) / (K : ℝ) else 0

noncomputable def alphaSlicePoint {d K : ℕ} (α : MultiIndex d)
    (τA : GridNode (alphaQ α) K) (z : E (alphaM α)) : E d :=
  sliceEmbed (alphaInactiveFinset α) (alphaInactiveEquiv α)
    (alphaActiveFixed α τA) z

noncomputable def alphaSliceDeriv {d K : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (τA : GridNode (alphaQ α) K) (z : E (alphaM α)) : ℝ :=
  gridDeriv α f (alphaSlicePoint α τA z) / (multiFactorial α : ℝ)

/-- The active exponent sequence, indexed by the active coordinates. -/
noncomputable def alphaActiveMultiIndex {d : ℕ} (α : MultiIndex d) :
    MultiIndex (alphaQ α) :=
  alphaActiveOrder α

lemma alphaRepeatIndex_active {d : ℕ} (α : MultiIndex d)
    (j : Fin (multiOrder α)) : 0 < α (repeatIndex α j) :=
  repeatIndex_active α j

/-- The active-coordinate index corresponding to a derivative word of `α`. -/
noncomputable def alphaRepeatIndex {d : ℕ} (α : MultiIndex d)
    (j : Fin (multiOrder α)) : Fin (alphaQ α) :=
  (alphaActiveEquiv α).symm ⟨repeatIndex α j, by
    exact List.mem_toFinset.mpr ((mem_alphaActiveList_iff α _).mpr
      (alphaRepeatIndex_active α j))⟩

lemma alphaActiveEquiv_alphaRepeatIndex {d : ℕ} (α : MultiIndex d)
    (j : Fin (multiOrder α)) :
    (alphaActiveEquiv α (alphaRepeatIndex α j)).1 = repeatIndex α j := by
  simp [alphaRepeatIndex]

lemma alphaActiveFixed_mem_Icc {d K : ℕ} (α : MultiIndex d) {hK : 0 < K}
    (τA : GridNode (alphaQ α) K) (i : Fin d) :
    0 ≤ alphaActiveFixed α τA i ∧ alphaActiveFixed α τA i ≤ 1 := by
  classical
  by_cases hi : i ∈ alphaActiveFinset α
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    let j : Fin (alphaQ α) := (alphaActiveEquiv α).symm ⟨i, hi⟩
    have hlt : (τA j : ℕ) ≤ K := Nat.le_of_lt_succ (τA j).isLt
    have hlt' : ((τA j : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlt
    simp [alphaActiveFixed, hi, j]
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hKpos.le
    · rw [div_le_one hKpos]
      exact hlt'
  · have h0 : alphaActiveFixed α τA i = 0 := by simp [alphaActiveFixed, hi]
    rw [h0]
    norm_num

noncomputable def alphaInactiveFixed {d : ℕ} (α : MultiIndex d)
    (z : E (alphaM α)) : Fin d → ℝ :=
  fun i => if h : i ∈ alphaInactiveFinset α then
    z.ofLp ((alphaInactiveEquiv α).symm ⟨i, h⟩) else 0

noncomputable def alphaInactiveSlice {d : ℕ} (α : MultiIndex d)
    (z : E (alphaM α)) (y : E (alphaQ α)) : E d :=
  sliceEmbed (alphaActiveFinset α) (alphaActiveEquiv α)
    (alphaInactiveFixed α z) y

lemma alphaInactiveFixed_mem_Icc {d : ℕ} (α : MultiIndex d)
    {z : E (alphaM α)} (hz : z ∈ cube (alphaM α)) (i : Fin d) :
    0 ≤ alphaInactiveFixed α z i ∧ alphaInactiveFixed α z i ≤ 1 := by
  classical
  by_cases hi : i ∈ alphaInactiveFinset α
  · let p : Fin (alphaM α) := (alphaInactiveEquiv α).symm ⟨i, hi⟩
    have hp : alphaInactiveFixed α z i = z.ofLp p := by
      simp [alphaInactiveFixed, hi, p]
    rw [hp]
    exact hz p
  · have h0 : alphaInactiveFixed α z i = 0 := by simp [alphaInactiveFixed, hi]
    rw [h0]
    norm_num

lemma alphaInactiveSlice_alphaActiveGridPoint {d K : ℕ} (α : MultiIndex d)
    (τA : GridNode (alphaQ α) K) (z : E (alphaM α)) :
    alphaInactiveSlice α z (alphaActiveGridPoint α τA) =
      alphaSlicePoint α τA z := by
  classical
  ext i
  unfold alphaInactiveSlice alphaSlicePoint
  rw [sliceEmbed_ofLp, sliceEmbed_ofLp]
  by_cases hi : i ∈ alphaActiveFinset α
  · have hnot : i ∉ alphaInactiveFinset α := by
      intro hmem
      have hact := (List.mem_toFinset.mp hi)
      have hin := (List.mem_toFinset.mp hmem)
      exact not_mem_inactiveList_of_mem_active (alphaPattern α) hact hin
    rw [dif_pos hi, dif_neg hnot]
    simp [alphaActiveGridPoint, alphaActiveFixed, hi]
  · have hin : i ∈ alphaInactiveFinset α := by
      have hnot : i ∉ alphaActiveList α := by
        intro hmem
        exact hi (List.mem_toFinset.mpr hmem)
      exact List.mem_toFinset.mpr
        (mem_inactiveList_of_not_mem_active (alphaPattern α) hnot)
    rw [dif_neg hi, dif_pos hin]
    simp [alphaInactiveFixed, hin]

lemma alphaActiveGridPoint_mem_cube {d K : ℕ} (α : MultiIndex d) {hK : 0 < K}
    (τA : GridNode (alphaQ α) K) : alphaActiveGridPoint α τA ∈ cube (alphaQ α) := by
  classical
  intro j
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlt : (τA j : ℕ) ≤ K := Nat.le_of_lt_succ (τA j).isLt
  have hlt' : ((τA j : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlt
  dsimp [alphaActiveGridPoint]
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hKpos.le
  · rw [div_le_one hKpos]
    exact hlt'

lemma gridDeriv_alphaSlice_eq {d K u : ℕ} (α : MultiIndex d) {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) (hm : multiOrder α ≤ u)
    {hK : 0 < K} (τA : GridNode (alphaQ α) K) {z : E (alphaM α)}
    (hz : z ∈ cube (alphaM α)) :
    gridDeriv α f (alphaSlicePoint α τA z) =
      partialDerivWithin (alphaRepeatIndex α)
        (fun y => f (alphaInactiveSlice α z y)) (alphaActiveGridPoint α τA) := by
  classical
  unfold gridDeriv
  rw [← alphaInactiveSlice_alphaActiveGridPoint α τA z]
  have hslice := partialDerivWithin_sliceEmbed (f := f) hf
    (alphaActiveFinset α) (alphaActiveEquiv α) (alphaInactiveFixed α z)
    (fun i _ => alphaInactiveFixed_mem_Icc α hz i) (m := multiOrder α) hm
    (w := alphaRepeatIndex α) (x := alphaActiveGridPoint α τA)
    (alphaActiveGridPoint_mem_cube α (hK := hK) τA)
  have hidx : (fun j => (alphaActiveEquiv α (alphaRepeatIndex α j)).1) =
      repeatIndex α := by
    funext j
    exact alphaActiveEquiv_alphaRepeatIndex α j
  calc
    partialDerivWithin (repeatIndex α) f
        (alphaInactiveSlice α z (alphaActiveGridPoint α τA))
        = partialDerivWithin (fun j => (alphaActiveEquiv α
            (alphaRepeatIndex α j)).1) f
            (alphaInactiveSlice α z (alphaActiveGridPoint α τA)) := by rw [hidx]
    _ = partialDerivWithin (alphaRepeatIndex α)
          (fun y => f (alphaInactiveSlice α z y))
          (alphaActiveGridPoint α τA) := hslice.symm

lemma monoPow_alphaGridEquiv_symm {d K : ℕ} (α : MultiIndex d) (x : E d)
    (τZ : GridNode (alphaM α) K) (τA : GridNode (alphaQ α) K) :
    monoPow α (fun i => x.ofLp i -
        (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp i) =
      monoPow (alphaActiveMultiIndex α) (fun j => alphaActiveVec α x j -
        (alphaActiveGridPoint α τA).ofLp j) := by
  classical
  unfold monoPow
  calc
    (∏ i : Fin d, (x.ofLp i -
        (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp i) ^ α i)
        = ∏ s : Fin (alphaM α) ⊕ Fin (alphaQ α),
            (x.ofLp ((alphaCoordEquiv α).symm s) -
              (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp
                ((alphaCoordEquiv α).symm s)) ^
                α ((alphaCoordEquiv α).symm s) := by
          exact (Fintype.prod_equiv (alphaCoordEquiv α).symm
            (fun s => (x.ofLp ((alphaCoordEquiv α).symm s) -
              (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp
                ((alphaCoordEquiv α).symm s)) ^ α ((alphaCoordEquiv α).symm s))
            (fun i => (x.ofLp i -
              (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp i) ^ α i)
            (by intro i; simp)).symm
    _ = (∏ p : Fin (alphaM α),
            (x.ofLp ((alphaCoordEquiv α).symm (Sum.inl p)) -
              (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp
                ((alphaCoordEquiv α).symm (Sum.inl p))) ^
                α ((alphaCoordEquiv α).symm (Sum.inl p))) *
          ∏ j : Fin (alphaQ α),
            (x.ofLp ((alphaCoordEquiv α).symm (Sum.inr j)) -
              (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp
                ((alphaCoordEquiv α).symm (Sum.inr j))) ^
                α ((alphaCoordEquiv α).symm (Sum.inr j)) := by
          rw [Fintype.prod_sum_type]
    _ = ∏ j : Fin (alphaQ α),
          (alphaActiveVec α x j - (alphaActiveGridPoint α τA).ofLp j) ^
            alphaActiveOrder α j := by
          have hin : ∀ p : Fin (alphaM α),
              (x.ofLp ((alphaCoordEquiv α).symm (Sum.inl p)) -
                (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp
                  ((alphaCoordEquiv α).symm (Sum.inl p))) ^
                  α ((alphaCoordEquiv α).symm (Sum.inl p)) = 1 := by
            intro p
            rw [alphaCoordEquiv_symm_inl, alphaInactiveEquiv_is_zero α p]
            simp
          rw [Finset.prod_eq_one (fun p _ => hin p), one_mul]
          refine Finset.prod_congr rfl ?_
          intro j _
          rw [alphaCoordEquiv_symm_inr]
          have hgrid :
              (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))).ofLp
                ((alphaActiveEquiv α j).1) =
                (alphaActiveGridPoint α τA).ofLp j := by
            rw [← alphaCoordEquiv_symm_inr α j, gridPoint_apply,
              alphaGridEquiv_symm_inr α τZ τA j]
            rfl
          rw [hgrid]
          rfl
    _ = ∏ j : Fin (alphaQ α), (alphaActiveVec α x j -
          (alphaActiveGridPoint α τA).ofLp j) ^ alphaActiveMultiIndex α j := rfl

lemma alphaActiveFixed_apply_active {d K : ℕ} (α : MultiIndex d)
    (τA : GridNode (alphaQ α) K) {i : Fin d} (hi : i ∈ alphaActiveFinset α) :
    alphaActiveFixed α τA i =
      ((τA ((alphaActiveEquiv α).symm ⟨i, hi⟩) : ℕ) : ℝ) / (K : ℝ) := by
  simp [alphaActiveFixed, hi]

lemma alphaSlicePoint_apply_active {d K : ℕ} (α : MultiIndex d)
    (τA : GridNode (alphaQ α) K) (z : E (alphaM α))
    {i : Fin d} (hi : i ∈ alphaActiveFinset α) :
    (alphaSlicePoint α τA z).ofLp i =
      ((τA ((alphaActiveEquiv α).symm ⟨i, hi⟩) : ℕ) : ℝ) / (K : ℝ) := by
  classical
  unfold alphaSlicePoint
  rw [sliceEmbed_ofLp]
  have hnot : i ∉ alphaInactiveFinset α := by
    intro hmem
    have hact := (List.mem_toFinset.mp hi)
    have hin := (List.mem_toFinset.mp hmem)
    exact not_mem_inactiveList_of_mem_active (alphaPattern α) hact hin
  simp [hnot, alphaActiveFixed_apply_active α τA hi]

lemma alphaSlicePoint_apply_inactive {d K : ℕ} (α : MultiIndex d)
    (τA : GridNode (alphaQ α) K) (z : E (alphaM α)) (j : Fin (alphaM α)) :
    (alphaSlicePoint α τA z).ofLp (alphaInactiveEquiv α j).1 = z.ofLp j := by
  classical
  unfold alphaSlicePoint
  rw [sliceEmbed_ofLp]
  simp

lemma gridPoint_alphaGridEquiv_symm {d K : ℕ} (α : MultiIndex d)
    (τZ : GridNode (alphaM α) K) (τA : GridNode (alphaQ α) K) :
    gridPoint d K ((alphaGridEquiv α).symm (τZ, τA)) =
      alphaSlicePoint α τA (gridPoint (alphaM α) K τZ) := by
  classical
  ext i
  unfold alphaSlicePoint
  rw [gridPoint_apply, sliceEmbed_ofLp]
  by_cases hi : i ∈ alphaInactiveFinset α
  · rw [dif_pos hi]
    let p : Fin (alphaM α) := (alphaInactiveEquiv α).symm ⟨i, hi⟩
    have hcoord : alphaCoordEquiv α i = Sum.inl p := by
      simpa [p] using alphaCoordEquiv_apply_of_inactive α hi
    have hiEq : i = (alphaCoordEquiv α).symm (Sum.inl p) := by
      have := congrArg (alphaCoordEquiv α).symm hcoord
      simpa using this
    have hnode : (alphaGridEquiv α).symm (τZ, τA) i = τZ p := by
      rw [hiEq]
      exact alphaGridEquiv_symm_inl α τZ τA p
    rw [gridPoint_apply]
    change ((((alphaGridEquiv α).symm (τZ, τA) i : ℕ) : ℝ) / (K : ℝ)) =
      (((τZ p : ℕ) : ℝ) / (K : ℝ))
    rw [hnode]
  · rw [dif_neg hi]
    have hact : i ∈ alphaActiveFinset α :=
      mem_alphaActiveFinset_of_not_mem_inactive α hi
    let j : Fin (alphaQ α) := (alphaActiveEquiv α).symm ⟨i, hact⟩
    have hcoord : alphaCoordEquiv α i = Sum.inr j := by
      simpa [j] using alphaCoordEquiv_apply_of_active α hact
    have hiEq : i = (alphaCoordEquiv α).symm (Sum.inr j) := by
      have := congrArg (alphaCoordEquiv α).symm hcoord
      simpa using this
    have hnode : (alphaGridEquiv α).symm (τZ, τA) i = τA j := by
      rw [hiEq]
      exact alphaGridEquiv_symm_inr α τZ τA j
    change ((((alphaGridEquiv α).symm (τZ, τA) i : ℕ) : ℝ) / (K : ℝ)) =
      alphaActiveFixed α τA i
    rw [hnode]
    simp [alphaActiveFixed, hact, j]

lemma Psi_alphaGridEquiv_symm {d K : ℕ} (α : MultiIndex d)
    (τZ : GridNode (alphaM α) K) (τA : GridNode (alphaQ α) K) (x : E d) :
    Psi d K ((alphaGridEquiv α).symm (τZ, τA)) x =
      Psi (alphaM α) K τZ (alphaInactiveVec α x) *
        Psi (alphaQ α) K τA (alphaActiveE α x) := by
  classical
  unfold Psi
  calc
    (∏ i : Fin d, tent ((K : ℝ) * x.ofLp i -
        (((alphaGridEquiv α).symm (τZ, τA)) i : ℝ)))
        = ∏ s : Fin (alphaM α) ⊕ Fin (alphaQ α),
            tent ((K : ℝ) * x.ofLp ((alphaCoordEquiv α).symm s) -
              (((alphaGridEquiv α).symm (τZ, τA))
                ((alphaCoordEquiv α).symm s) : ℝ)) := by
          exact (Fintype.prod_equiv (alphaCoordEquiv α).symm
            (fun s => tent ((K : ℝ) * x.ofLp ((alphaCoordEquiv α).symm s) -
              (((alphaGridEquiv α).symm (τZ, τA))
                ((alphaCoordEquiv α).symm s) : ℝ)))
            (fun i => tent ((K : ℝ) * x.ofLp i -
              (((alphaGridEquiv α).symm (τZ, τA)) i : ℝ)))
            (by intro i; simp)).symm
    _ = (∏ p : Fin (alphaM α), tent ((K : ℝ) * (alphaInactiveVec α x).ofLp p -
            (τZ p : ℝ))) *
          ∏ j : Fin (alphaQ α), tent ((K : ℝ) * (alphaActiveE α x).ofLp j -
            (τA j : ℝ)) := by
          rw [Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl ?_
            intro p _
            rw [alphaGridEquiv_symm_inl, alphaCoordEquiv_symm_inl]
            rfl
          · refine Finset.prod_congr rfl ?_
            intro j _
            rw [alphaGridEquiv_symm_inr, alphaCoordEquiv_symm_inr]
            rfl

lemma alphaSliceDeriv_alphaGridEquiv_symm {d K u : ℕ} (α : MultiIndex d)
    {f : E d → ℝ} (hf : ContDiffOn ℝ u f (cube d)) (hm : multiOrder α ≤ u)
    {hK : 0 < K} (τZ : GridNode (alphaM α) K) (τA : GridNode (alphaQ α) K) :
    alphaSliceDeriv α f τA (gridPoint (alphaM α) K τZ) =
      gridDeriv α f (gridPoint d K ((alphaGridEquiv α).symm (τZ, τA))) /
        (multiFactorial α : ℝ) := by
  rw [alphaSliceDeriv, gridPoint_alphaGridEquiv_symm]

lemma taylorAlpha_factor {d K u : ℕ} (α : MultiIndex d) {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) (hm : multiOrder α ≤ u)
    {hK : 0 < K} (x : E d) :
    taylorAlpha (K := K) α f x =
      ∑ τA : GridNode (alphaQ α) K,
        Psi (alphaQ α) K τA (alphaActiveE α x) *
          monoPow (alphaActiveMultiIndex α) (fun j => alphaActiveVec α x j -
            (alphaActiveGridPoint α τA).ofLp j) *
          zeroInterp (alphaM α) K (alphaSliceDeriv α f τA) (alphaInactiveVec α x) := by
  classical
  let F : GridNode d K → ℝ := fun τ =>
    Psi d K τ x * (gridDeriv α f (gridPoint d K τ) /
      (multiFactorial α : ℝ) * monoPow α (fun i => x.ofLp i -
        (gridPoint d K τ).ofLp i))
  unfold taylorAlpha taylorTerm zeroInterp
  calc
    (∑ τ : GridNode d K, F τ)
        = ∑ p : GridNode (alphaM α) K × GridNode (alphaQ α) K,
            F ((alphaGridEquiv α).symm p) :=
          (Equiv.sum_comp (alphaGridEquiv α).symm F).symm
    _ = ∑ τA : GridNode (alphaQ α) K, ∑ τZ : GridNode (alphaM α) K,
          (Psi (alphaM α) K τZ (alphaInactiveVec α x) *
            Psi (alphaQ α) K τA (alphaActiveE α x)) *
          (alphaSliceDeriv α f τA (gridPoint (alphaM α) K τZ) *
            monoPow (alphaActiveMultiIndex α) (fun j => alphaActiveVec α x j -
              (alphaActiveGridPoint α τA).ofLp j)) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro τA _
          refine Finset.sum_congr rfl ?_
          intro τZ _
          dsimp only [F]
          rw [Psi_alphaGridEquiv_symm α τZ τA x,
            alphaSliceDeriv_alphaGridEquiv_symm α hf hm (hK := hK) τZ τA,
            monoPow_alphaGridEquiv_symm α x τZ τA]
    _ = ∑ τA : GridNode (alphaQ α) K, ∑ τZ : GridNode (alphaM α) K,
          (Psi (alphaQ α) K τA (alphaActiveE α x) *
            monoPow (alphaActiveMultiIndex α) (fun j => alphaActiveVec α x j -
              (alphaActiveGridPoint α τA).ofLp j)) *
          (alphaSliceDeriv α f τA (gridPoint (alphaM α) K τZ) *
            Psi (alphaM α) K τZ (alphaInactiveVec α x)) := by
          refine Finset.sum_congr rfl ?_
          intro τA _
          refine Finset.sum_congr rfl ?_
          intro τZ _
          ring
    _ = ∑ τA : GridNode (alphaQ α) K,
          Psi (alphaQ α) K τA (alphaActiveE α x) *
            monoPow (alphaActiveMultiIndex α) (fun j => alphaActiveVec α x j -
              (alphaActiveGridPoint α τA).ofLp j) *
            (∑ τZ : GridNode (alphaM α) K,
              alphaSliceDeriv α f τA (gridPoint (alphaM α) K τZ) *
                Psi (alphaM α) K τZ (alphaInactiveVec α x)) := by
          refine Finset.sum_congr rfl ?_
          intro τA _
          rw [Finset.mul_sum]

end LipschitzNN
