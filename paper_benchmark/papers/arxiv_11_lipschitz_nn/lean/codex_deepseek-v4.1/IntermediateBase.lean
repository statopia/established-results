import ZeroOrderFinal
import HighOrderFinal

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Intermediate-order data and geometric factors -/

/-- The active coordinate set of a multi-index, encoded as an option-valued pattern. -/
noncomputable def alphaPattern {d : ℕ} (α : MultiIndex d) : Fin d → Option (Fin 1) :=
  fun i => if 0 < α i then some 0 else none

noncomputable def alphaActiveList {d : ℕ} (α : MultiIndex d) : List (Fin d) :=
  activeList (alphaPattern α)

noncomputable def alphaInactiveList {d : ℕ} (α : MultiIndex d) : List (Fin d) :=
  inactiveList (alphaPattern α)

noncomputable def alphaQ {d : ℕ} (α : MultiIndex d) : ℕ :=
  (alphaActiveList α).length

noncomputable def alphaM {d : ℕ} (α : MultiIndex d) : ℕ :=
  (alphaInactiveList α).length

noncomputable def alphaActiveFinset {d : ℕ} (α : MultiIndex d) : Finset (Fin d) :=
  (alphaActiveList α).toFinset

noncomputable def alphaInactiveFinset {d : ℕ} (α : MultiIndex d) : Finset (Fin d) :=
  (alphaInactiveList α).toFinset

noncomputable def alphaActiveEquiv {d : ℕ} (α : MultiIndex d) :
    Fin (alphaQ α) ≃ {i : Fin d // i ∈ alphaActiveFinset α} :=
  activeEquiv (alphaPattern α)

noncomputable def alphaInactiveEquiv {d : ℕ} (α : MultiIndex d) :
    Fin (alphaM α) ≃ {i : Fin d // i ∈ alphaInactiveFinset α} := by
  classical
  let eList := nodupFinListEquiv (alphaInactiveList α) (inactiveList_nodup (alphaPattern α))
  let eSet : {i : Fin d // i ∈ alphaInactiveList α} ≃
      {i : Fin d // i ∈ alphaInactiveFinset α} :=
    Equiv.subtypeEquivRight (fun i => by simp [alphaInactiveFinset])
  exact eList.trans eSet

lemma mem_alphaActiveList_iff {d : ℕ} (α : MultiIndex d) (i : Fin d) :
    i ∈ alphaActiveList α ↔ 0 < α i := by
  classical
  unfold alphaActiveList alphaPattern
  simp [activeList, List.mem_filter, List.mem_finRange]

lemma mem_alphaInactiveList_iff {d : ℕ} (α : MultiIndex d) (i : Fin d) :
    i ∈ alphaInactiveList α ↔ α i = 0 := by
  classical
  unfold alphaInactiveList alphaPattern inactiveList
  simp [List.mem_filter, List.mem_finRange]

lemma alphaQ_pos {d : ℕ} (α : MultiIndex d) (hr : 1 ≤ multiOrder α) :
    0 < alphaQ α := by
  by_contra h
  have hzero : alphaQ α = 0 := Nat.eq_zero_of_not_pos h
  have hnil : alphaActiveList α = [] := List.eq_nil_of_length_eq_zero hzero
  have hall : ∀ i : Fin d, α i = 0 := by
    intro i
    have hmem : i ∉ alphaActiveList α := by simp [hnil]
    exact (mem_alphaInactiveList_iff α i).mp
      (mem_inactiveList_of_not_mem_active (alphaPattern α) hmem)
  have hord : multiOrder α = 0 := by
    unfold multiOrder
    exact Finset.sum_eq_zero (fun i _ => hall i)
  omega

lemma alphaQ_add_alphaM {d : ℕ} (α : MultiIndex d) :
    alphaQ α + alphaM α = d := by
  classical
  have hiff : ∀ i : Fin d, i ∈ alphaActiveList α ∨ i ∈ alphaInactiveList α := by
    intro i
    by_cases h : 0 < α i
    · exact Or.inl ((mem_alphaActiveList_iff α i).mpr h)
    · exact Or.inr ((mem_alphaInactiveList_iff α i).mpr (Nat.eq_zero_of_not_pos h))
  have hdisj : ∀ i : Fin d, ¬(i ∈ alphaActiveList α ∧ i ∈ alphaInactiveList α) := by
    intro i hi
    have hpos := (mem_alphaActiveList_iff α i).mp hi.1
    have hzero := (mem_alphaInactiveList_iff α i).mp hi.2
    omega
  have hperm : (alphaActiveList α ++ alphaInactiveList α).Perm (List.finRange d) := by
    exact activeList_append_inactiveList_perm (alphaPattern α)
  have hlen := hperm.length_eq
  simpa [alphaQ, alphaM] using hlen

lemma alphaActiveEquiv_is_active {d : ℕ} (α : MultiIndex d) (j : Fin (alphaQ α)) :
    0 < α (alphaActiveEquiv α j).1 := by
  classical
  have hfin : (alphaActiveEquiv α j).1 ∈ alphaActiveFinset α := (alphaActiveEquiv α j).2
  exact (mem_alphaActiveList_iff α _).mp ((List.mem_toFinset).mp hfin)

lemma alphaInactiveEquiv_is_zero {d : ℕ} (α : MultiIndex d) (j : Fin (alphaM α)) :
    α (alphaInactiveEquiv α j).1 = 0 := by
  classical
  have hfin : (alphaInactiveEquiv α j).1 ∈ alphaInactiveFinset α :=
    (alphaInactiveEquiv α j).2
  exact (mem_alphaInactiveList_iff α _).mp ((List.mem_toFinset).mp hfin)

noncomputable def alphaActiveOrder {d : ℕ} (α : MultiIndex d) : Fin (alphaQ α) → ℕ :=
  fun i => α (alphaActiveEquiv α i).1

noncomputable def alphaEtaValid {d : ℕ} (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) : Prop :=
  ∀ i, alphaActiveOrder α i = 1 → η i = true

/-! ### Parity-sum hats and the geometric factor -/

noncomputable def interpNodeHat (K m : ℕ) (u : ℝ) : ℝ :=
  tent ((K : ℝ) * u - (m : ℝ))

noncomputable def interpHat (K : ℕ) (γ : Bool) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (K + 1),
    if decide (m % 2 = 1) = γ then interpNodeHat K m u else 0

noncomputable def interpR (K : ℕ) (u : ℝ) : ℝ :=
  max (interpHat K false u) (interpHat K true u)

noncomputable def interpBracket (a η : ℕ) (H0 H1 : ℝ) : ℝ :=
  (H1 ^ (a - 1) + (-1 : ℝ) ^ (a + η) * H0 ^ (a - 1)) / 2

noncomputable def interpTheta {d : ℕ} (K : ℕ) (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) (xA : Fin (alphaQ α) → ℝ) : ℝ :=
  ∏ i : Fin (alphaQ α),
    let H0 := interpHat K false (xA i)
    let H1 := interpHat K true (xA i)
    interpR K (xA i) *
      interpBracket (alphaActiveOrder α i)
        (if η i then (1 : ℕ) else 0) H0 H1

lemma interpNodeHat_nonneg (K m : ℕ) (u : ℝ) : 0 ≤ interpNodeHat K m u := by
  unfold interpNodeHat
  exact tent_nonneg _

lemma interpNodeHat_le_one (K m : ℕ) (u : ℝ) : interpNodeHat K m u ≤ 1 := by
  unfold interpNodeHat
  exact tent_le_one _

lemma interpHat_nonneg (K : ℕ) (γ : Bool) (u : ℝ) : 0 ≤ interpHat K γ u := by
  unfold interpHat
  refine Finset.sum_nonneg ?_
  intro m _
  split_ifs with h
  · exact interpNodeHat_nonneg K m u
  · simp

lemma interpHat_le_one (K : ℕ) (hK : 0 < K) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (γ : Bool) : interpHat K γ u ≤ 1 := by
  classical
  have hsum := tent_partition_range K hK (r := (K : ℝ) * u)
    (by positivity) (by nlinarith)
  have hsplit : interpHat K true u + interpHat K false u =
      ∑ m ∈ Finset.range (K + 1), interpNodeHat K m u := by
    unfold interpHat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    by_cases h : decide (m % 2 = 1) = true <;> simp [h]
  have hsum' : (∑ m ∈ Finset.range (K + 1), interpNodeHat K m u) = 1 := by
    simpa [interpNodeHat] using hsum
  have hnonnegT := interpHat_nonneg K true u
  have hnonnegF := interpHat_nonneg K false u
  cases γ
  · have hle : interpHat K false u ≤ interpHat K true u + interpHat K false u :=
      le_add_of_nonneg_left hnonnegT
    rw [hsplit, hsum'] at hle
    exact hle
  · have hle : interpHat K true u ≤ interpHat K true u + interpHat K false u :=
      le_add_of_nonneg_right hnonnegF
    rw [hsplit, hsum'] at hle
    exact hle

lemma interpR_nonneg (K : ℕ) (u : ℝ) : 0 ≤ interpR K u :=
  le_trans (interpHat_nonneg K false u) (le_max_left _ _)

lemma interpR_le_one (K : ℕ) (hK : 0 < K) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    interpR K u ≤ 1 :=
  max_le (interpHat_le_one K hK hu0 hu1 false) (interpHat_le_one K hK hu0 hu1 true)

lemma neg_one_pow_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
  induction n with
  | zero => left; simp
  | succ n ih =>
      rcases ih with h | h <;> simp [pow_succ, h]

lemma abs_interpBracket_le_one {a η : ℕ} (ha : 1 ≤ a) (hη : a = 1 → η = 1)
    {H0 H1 : ℝ} (h0 : 0 ≤ H0) (h1 : 0 ≤ H1) (h0le : H0 ≤ 1) (h1le : H1 ≤ 1) :
    |interpBracket a η H0 H1| ≤ 1 := by
  by_cases ha1 : a = 1
  · have hη1 : η = 1 := hη ha1
    subst a; subst η
    simp [interpBracket]
  · unfold interpBracket
    have hp0 : 0 ≤ H0 ^ (a - 1) := pow_nonneg h0 _
    have hp1 : 0 ≤ H1 ^ (a - 1) := pow_nonneg h1 _
    have hp0le : H0 ^ (a - 1) ≤ 1 := pow_le_one₀ h0 h0le
    have hp1le : H1 ^ (a - 1) ≤ 1 := pow_le_one₀ h1 h1le
    have hsign_abs : |(-1 : ℝ) ^ (a + η)| = 1 := by
      rw [abs_pow]
      norm_num
    have htri := abs_add_le (H1 ^ (a - 1))
      (((-1 : ℝ) ^ (a + η)) * H0 ^ (a - 1))
    have hmul_abs : |((-1 : ℝ) ^ (a + η)) * H0 ^ (a - 1)| = H0 ^ (a - 1) := by
      rw [abs_mul, hsign_abs, abs_of_nonneg hp0, one_mul]
    have hnum : |H1 ^ (a - 1) + (-1 : ℝ) ^ (a + η) * H0 ^ (a - 1)| ≤ 2 := by
      have htri' : |H1 ^ (a - 1) + (-1 : ℝ) ^ (a + η) * H0 ^ (a - 1)| ≤
          H1 ^ (a - 1) + H0 ^ (a - 1) := by
        simpa [abs_of_nonneg hp1, hmul_abs] using htri
      nlinarith
    rw [abs_div, abs_two]
    nlinarith

lemma interpTheta_abs_le_one {d : ℕ} {K : ℕ} (hK : 0 < K) {α : MultiIndex d}
    {η : Fin (alphaQ α) → Bool} (hη : alphaEtaValid α η)
    {xA : Fin (alphaQ α) → ℝ} (hx0 : ∀ i, 0 ≤ xA i) (hx1 : ∀ i, xA i ≤ 1) :
    |interpTheta K α η xA| ≤ 1 := by
  unfold interpTheta
  rw [Finset.abs_prod]
  calc
    (∏ i : Fin (alphaQ α),
        |interpR K (xA i) * interpBracket (alphaActiveOrder α i)
          (if η i then (1 : ℕ) else 0)
          (interpHat K false (xA i)) (interpHat K true (xA i))|)
        ≤ ∏ _i : Fin (alphaQ α), (1 : ℝ) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro i _
            exact abs_nonneg _
          · intro i _
            have h0 := interpHat_nonneg K false (xA i)
            have h1 := interpHat_nonneg K true (xA i)
            have h0le := interpHat_le_one K hK (hx0 i) (hx1 i) false
            have h1le := interpHat_le_one K hK (hx0 i) (hx1 i) true
            have hr0 := interpR_nonneg K (xA i)
            have hr := interpR_le_one K hK (hx0 i) (hx1 i)
            have ha : 1 ≤ alphaActiveOrder α i := alphaActiveEquiv_is_active α i
            have hηnat : alphaActiveOrder α i = 1 →
                (if η i then (1 : ℕ) else 0) = 1 := by
              intro h
              rw [hη i h]
              rfl
            have hbr := abs_interpBracket_le_one
              (a := alphaActiveOrder α i) (η := if η i then (1 : ℕ) else 0)
              ha hηnat h0 h1 h0le h1le
            rw [abs_mul]
            have hrabs : |interpR K (xA i)| ≤ 1 := by
              rw [abs_of_nonneg hr0]
              exact hr
            exact mul_le_one₀ hrabs (abs_nonneg _) hbr
    _ = 1 := by simp

/-! ### Active and inactive coordinate slices -/

noncomputable def alphaActiveVec {d : ℕ} (α : MultiIndex d) (x : E d) :
    Fin (alphaQ α) → ℝ :=
  fun i => x.ofLp (alphaActiveEquiv α i).1

noncomputable def alphaInactiveVec {d : ℕ} (α : MultiIndex d) (x : E d) : E (alphaM α) :=
  WithLp.toLp 2 (fun i => x.ofLp (alphaInactiveEquiv α i).1)

noncomputable def alphaActivePoint {d : ℕ} (α : MultiIndex d) (K : ℕ)
    (k : Fin (alphaQ α) → Fin K) (ν : Fin (alphaQ α) → Bool) : Fin d → ℝ :=
  fun j =>
    if h : j ∈ alphaActiveFinset α then
      let i := (alphaActiveEquiv α).symm ⟨j, h⟩
      (((k i).val + (if ν i then 1 else 0)) : ℝ) / (K : ℝ)
    else 0

noncomputable def alphaCoeffPoint {d : ℕ} (α : MultiIndex d) (K : ℕ)
    (k : Fin (alphaQ α) → Fin K) (ν : Fin (alphaQ α) → Bool) (z : E (alphaM α)) : E d :=
  sliceEmbed (alphaInactiveFinset α) (alphaInactiveEquiv α)
    (alphaActivePoint α K k ν) z

lemma alphaActivePoint_mem_Icc {d : ℕ} (α : MultiIndex d) {K : ℕ} (hK : 0 < K)
    (k : Fin (alphaQ α) → Fin K) (ν : Fin (alphaQ α) → Bool) (j : Fin d) :
    0 ≤ alphaActivePoint α K k ν j ∧ alphaActivePoint α K k ν j ≤ 1 := by
  classical
  by_cases hj : j ∈ alphaActiveFinset α
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    let i : Fin (alphaQ α) := (alphaActiveEquiv α).symm ⟨j, hj⟩
    have hlt : (k i).val < K := (k i).isLt
    have hnum1 : (k i).val + (if ν i then 1 else 0) ≤ K := by
      cases hν : ν i
      · simpa [hν] using Nat.le_of_lt hlt
      · simpa [hν] using Nat.succ_le_of_lt hlt
    have hnum1' : (((k i).val + (if ν i then 1 else 0) : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast hnum1
    have hval : alphaActivePoint α K k ν j =
        (((k i).val + (if ν i then 1 else 0) : ℕ) : ℝ) / (K : ℝ) := by
      simp [alphaActivePoint, hj, i]
    rw [hval]
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hKpos.le
    · rw [div_le_one hKpos]
      exact hnum1'
  · have hval : alphaActivePoint α K k ν j = 0 := by
      simp [alphaActivePoint, hj]
    rw [hval]
    norm_num

lemma alphaCoeffPoint_mem_cube {d : ℕ} (α : MultiIndex d) {K : ℕ} (hK : 0 < K)
    (k : Fin (alphaQ α) → Fin K) (ν : Fin (alphaQ α) → Bool)
    {z : E (alphaM α)} (hz : z ∈ cube (alphaM α)) :
    alphaCoeffPoint α K k ν z ∈ cube d := by
  classical
  refine sliceEmbed_mem_cube (alphaInactiveFinset α) (alphaInactiveEquiv α) ?_ hz
  intro i hi
  have hnotZero : ¬ α i = 0 := by
    intro hzero
    apply hi
    exact List.mem_toFinset.mpr ((mem_alphaInactiveList_iff α i).mpr hzero)
  have hpos : 0 < α i := Nat.pos_of_ne_zero hnotZero
  have hmem : i ∈ alphaActiveFinset α := by
    exact List.mem_toFinset.mpr ((mem_alphaActiveList_iff α i).mpr hpos)
  have hfixed := alphaActivePoint_mem_Icc α hK k ν i
  simpa [alphaActivePoint, hmem] using hfixed

/-- The active coefficient function `a_{η,k}` on the inactive coordinate space. -/
noncomputable def aEta {d : ℕ} (α : MultiIndex d) (f : E d → ℝ) (K : ℕ)
    (η : Fin (alphaQ α) → Bool) (k : Fin (alphaQ α) → Fin K)
    (z : E (alphaM α)) : ℝ :=
  let sign := (-1 : ℝ) ^
    (∑ i : Fin (alphaQ α),
      (alphaActiveOrder α i + (if η i then 1 else 0)) * (k i).val)
  let s := ∑ ν : Fin (alphaQ α) → Bool,
    (-1 : ℝ) ^
      (∑ i : Fin (alphaQ α),
        (if η i then 1 else 0) * (if ν i then 1 else 0)) *
      (gridDeriv α f (alphaCoeffPoint α K k ν z) /
        (multiFactorial α : ℝ))
  sign * s

/-! ### Detail cells for an inactive multiscale pattern -/

noncomputable def sigmaLevel {J : ℕ} : Option (Fin J) → ℕ
  | none => 0
  | some l => l.val

noncomputable def detailLev {m J : ℕ} (σ : Fin m → Option (Fin J)) :
    Fin (m + 1) → ℕ :=
  Fin.cases 0 (fun i => sigmaLevel (σ i))

abbrev DetailCell {m J : ℕ} (σ : Fin m → Option (Fin J)) : Type :=
  Scan.OuterCell (detailLev σ)

lemma detailLev_succ {m J : ℕ} (σ : Fin m → Option (Fin J)) (i : Fin m) :
    detailLev σ i.succ = sigmaLevel (σ i) := rfl

noncomputable def detailCellOfNat {m J : ℕ} (σ : Fin m → Option (Fin J))
    (i : Fin m) (b : DetailCell σ) : Fin (2 ^ sigmaLevel (σ i)) :=
  b i

noncomputable def detailPoint {m J : ℕ} (σ : Fin m → Option (Fin J))
    (b : DetailCell σ) : E m := by
  exact WithLp.toLp 2 (fun i => match σ i with
    | none => 0
    | some l => ((b i : ℝ) + (1 / 2 : ℝ)) * (2 : ℝ)⁻¹ ^ l.val)

lemma detailPoint_apply {m J : ℕ} (σ : Fin m → Option (Fin J))
    (b : DetailCell σ) (i : Fin m) :
    (detailPoint σ b).ofLp i = match σ i with
      | none => 0
      | some l => ((b i : ℝ) + (1 / 2 : ℝ)) * (2 : ℝ)⁻¹ ^ l.val := by
  simp [detailPoint]

lemma detailPoint_mem_cube {m J : ℕ} (σ : Fin m → Option (Fin J))
    (b : DetailCell σ) : detailPoint σ b ∈ cube m := by
  classical
  intro i
  cases h : σ i with
  | none => simp [detailPoint_apply, h]
  | some l =>
      have hval : (detailPoint σ b).ofLp i =
          ((b i : ℝ) + (1 / 2 : ℝ)) * (2 : ℝ)⁻¹ ^ l.val := by
        rw [detailPoint_apply]
        simp [h]
      rw [hval]
      have hpowpos : (0 : ℝ) < (2 : ℝ) ^ l.val := by positivity
      have hb : (b i : ℕ) < 2 ^ l.val := by
        have hlt := (b i).isLt
        have hlt' : (b i : ℕ) < 2 ^ sigmaLevel (σ i) := by
          simpa [detailLev_succ] using hlt
        rw [h] at hlt'
        simpa [sigmaLevel] using hlt'
      have hnum0 : (0 : ℝ) ≤ (b i : ℝ) + (1 / 2 : ℝ) := by positivity
      have hnum1 : (b i : ℝ) + (1 / 2 : ℝ) ≤ (2 : ℝ) ^ l.val := by
        have hb' : (b i : ℝ) + 1 ≤ (2 : ℝ) ^ l.val := by
          have hcast : ((b i : ℕ) + 1 : ℕ) ≤ 2 ^ l.val := by omega
          exact_mod_cast hcast
        linarith
      have hinv : (2 : ℝ)⁻¹ ^ l.val = ((2 : ℝ) ^ l.val)⁻¹ := by rw [inv_pow]
      rw [hinv]
      constructor
      · exact mul_nonneg hnum0 (inv_nonneg.mpr hpowpos.le)
      · rw [mul_inv_le_iff₀ hpowpos]
        simpa using hnum1

lemma sigmaLevel_eq_zero_of_none {J : ℕ} {o : Option (Fin J)} (h : o = none) :
    sigmaLevel o = 0 := by rw [h]; rfl

noncomputable def inactiveFinset {d J : ℕ} (σ : Fin d → Option (Fin J)) : Finset (Fin d) :=
  (inactiveList σ).toFinset

noncomputable def inactiveEquiv {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    Fin (inactiveList σ).length ≃ {i : Fin d // i ∈ inactiveFinset σ} := by
  classical
  let eList := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  let eSet : {i : Fin d // i ∈ inactiveList σ} ≃
      {i : Fin d // i ∈ inactiveFinset σ} :=
    Equiv.subtypeEquivRight (fun i => by simp [inactiveFinset])
  exact eList.trans eSet

noncomputable def inactiveVec {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d) :
    E (inactiveList σ).length :=
  WithLp.toLp 2 (fun i => x.ofLp (inactiveEquiv σ i).1)

noncomputable def detailCoeff {d J : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (K : ℕ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (k : Fin (alphaQ α) → Fin K) (b : DetailCell σ) : ℝ :=
  zeroCoeff σ ε (aEta α f K η k) (detailPoint σ b) (detailPoint_mem_cube σ b)

noncomputable def endpointRho (ε : Bool) (u : ℝ) : ℝ :=
  if ε then u else 1 - u

lemma endpointRho_nonneg {ε : Bool} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ endpointRho ε u := by
  cases ε <;> simp [endpointRho] <;> linarith

lemma endpointRho_le_one {ε : Bool} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    endpointRho ε u ≤ 1 := by
  cases ε <;> simp [endpointRho] <;> linarith

noncomputable def activeCellFactor (K : ℕ) (k : Fin K) (t : ℝ) : ℝ :=
  Scan.tentV ((K : ℝ)⁻¹) k.val t

noncomputable def detailCellFactor {m J : ℕ} (σ : Fin m → Option (Fin J))
    (j : Fin m) (b : DetailCell σ) (t : ℝ) : ℝ :=
  (2 / activeH σ j) * Scan.tentV (activeH σ j) (b j).val t

lemma detailCellFactor_nonneg {m J : ℕ} (σ : Fin m → Option (Fin J))
    (j : Fin m) (b : DetailCell σ) (t : ℝ) : 0 ≤ detailCellFactor σ j b t := by
  unfold detailCellFactor
  exact mul_nonneg (div_nonneg (by norm_num) (activeH_pos σ j).le)
    (Scan.tentV_nonneg _ _ _)

lemma detailCellFactor_le_one {m J : ℕ} (σ : Fin m → Option (Fin J))
    (j : Fin m) (b : DetailCell σ) {t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    detailCellFactor σ j b t ≤ 1 := by
  unfold detailCellFactor
  have hHpos := activeH_pos σ j
  have hHle := activeH_le_one σ j
  have hV : Scan.tentV (activeH σ j) (b j).val t ≤ activeH σ j / 2 :=
    Scan.tentV_le_half hHpos.le (b j).val t
  calc
    (2 / activeH σ j) * Scan.tentV (activeH σ j) (b j).val t
        ≤ (2 / activeH σ j) * (activeH σ j / 2) :=
          mul_le_mul_of_nonneg_left hV (div_nonneg (by norm_num) hHpos.le)
    _ = 1 := by field_simp [ne_of_gt hHpos]

noncomputable def inactiveProduct {m J : ℕ} (σ : Fin m → Option (Fin J))
    (ε : ({i : Fin m // i ∈ inactiveList σ} → Bool)) (xZ : E m) : ℝ :=
  ∏ i : {i : Fin m // i ∈ inactiveList σ}, endpointRho (ε i) (xZ.ofLp i.1)

noncomputable def detailProduct {m J : ℕ} (σ : Fin m → Option (Fin J))
    (b : DetailCell σ) (xZ : E m) : ℝ :=
  ∏ j : {j : Fin m // j ∈ activeList σ}, detailCellFactor σ j.1 b (xZ.ofLp j.1)

noncomputable def activeProduct {d : ℕ} (α : MultiIndex d) (K : ℕ)
    (k : Fin (alphaQ α) → Fin K) (xA : Fin (alphaQ α) → ℝ) : ℝ :=
  ∏ i : Fin (alphaQ α), activeCellFactor K (k i) (xA i)

noncomputable def ULambda {d : ℕ} {J : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (K : ℕ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool)) (x : E d) : ℝ :=
  interpTheta K α η (alphaActiveVec α x) *
    inactiveProduct σ ε (alphaInactiveVec α x) *
    ∑ k : Fin (alphaQ α) → Fin K, ∑ b : DetailCell σ,
      detailCoeff α f K η σ ε k b *
        activeProduct α K k (alphaActiveVec α x) *
        detailProduct σ b (alphaInactiveVec α x)

end LipschitzNN
