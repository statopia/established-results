import GadgetsIdx
import IndexedLift

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! ## Sum decomposition helpers for the indexed state types -/

lemma sum_MaxMid {α : Type} [Fintype α] {M : Type} [AddCommMonoid M]
    (f : MaxMid α → M) :
    ∑ x : MaxMid α, f x =
      (f (Sum.inl ()) + f (Sum.inr (Sum.inl ()))) + ∑ a : α, f (Sum.inr (Sum.inr a)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [add_assoc]

lemma sum_MaxHidden {α : Type} [Fintype α] {M : Type} [AddCommMonoid M]
    (f : MaxHidden α → M) :
    ∑ x : MaxHidden α, f x =
      (∑ k : Fin 4, f (Sum.inl k)) + ∑ a : α, f (Sum.inr a) := by
  rw [Fintype.sum_sum_type]

lemma sum_TwoState {α : Type} [Fintype α] {M : Type} [AddCommMonoid M]
    (f : TwoState α → M) :
    ∑ x : TwoState α, f x = f (Sum.inl ()) + ∑ a : α, f (Sum.inr a) := by
  rw [Fintype.sum_sum_type]
  simp

/-! ## Indexed submatrix norm bounds -/

lemma iSubmatrixNorm_le_of_row_orth {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ILayer α β) (S : Finset β) (T : Finset α)
    {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∑ a : α, L.W i a * L.W j a = 0)
    (hrow : ∀ i ∈ S, ∑ a : α, (L.W i a) ^ 2 ≤ g ^ 2) :
    iSubmatrixNorm L S T ≤ g := by
  classical
  let A : Matrix {i // i ∈ S} α ℝ := L.W.submatrix (fun i : {i // i ∈ S} => i.1) id
  have hA : ‖A‖ ≤ g := by
    refine Matrix.norm_le_of_row_orth A hg ?_ ?_
    · intro i j hij
      exact horth i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
    · intro i
      exact hrow i.1 i.2
  have hsub := Matrix.norm_colsub_le A T
  have heq : A.submatrix id (fun j : {j // j ∈ T} => j.1) =
      L.W.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    rfl
  unfold iSubmatrixNorm
  rw [← heq]
  exact hsub.trans hA

lemma iSubmatrixNorm_le_of_row_orth_on_T {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ILayer α β) (S : Finset β) (T : Finset α)
    {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∑ a ∈ T, L.W i a * L.W j a = 0)
    (hrow : ∀ i ∈ S, ∑ a ∈ T, (L.W i a) ^ 2 ≤ g ^ 2) :
    iSubmatrixNorm L S T ≤ g := by
  classical
  unfold iSubmatrixNorm
  refine Matrix.norm_le_of_row_orth
    (L.W.submatrix (fun i : {i // i ∈ S} => i.1) (fun a : {a // a ∈ T} => a.1)) hg ?_ ?_
  · intro i j hij
    have hsum := horth i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
    change (∑ k : {k // k ∈ T}, L.W i.1 k.1 * L.W j.1 k.1) = 0
    rw [Finset.sum_coe_sort T (fun a => L.W i.1 a * L.W j.1 a)]
    exact hsum
  · intro i
    have hsum := hrow i.1 i.2
    change (∑ k : {k // k ∈ T}, (L.W i.1 k.1) ^ 2) ≤ g ^ 2
    rw [Finset.sum_coe_sort T (fun a => (L.W i.1 a) ^ 2)]
    exact hsum

/-! ## Layer 1 of the indexed max/min block -/

lemma iMaxMinV_entry_core {α : Type} (k : Fin 4) :
    ∀ j : MaxMid α,
      (iMaxMinLayer1 α).W (Sum.inl k) j =
        match j with
        | Sum.inl _ =>
            (if k = 0 then invSqrtTwo else if k = 1 then -invSqrtTwo
              else if k = 2 then invSqrtTwo else -invSqrtTwo)
        | Sum.inr (Sum.inl _) =>
            (if k = 0 then invSqrtTwo else if k = 1 then -invSqrtTwo
              else if k = 2 then -invSqrtTwo else invSqrtTwo)
        | Sum.inr (Sum.inr _) => 0 := by
  intro j
  cases j with
  | inl u => cases u; simp [iMaxMinLayer1]
  | inr j' => cases j' with
    | inl v => cases v; simp [iMaxMinLayer1]
    | inr a => simp [iMaxMinLayer1]

lemma iMaxMinV_entry_carried {α : Type} [DecidableEq α] (a : α) :
    ∀ j : MaxMid α,
      (iMaxMinLayer1 α).W (Sum.inr a) j =
        match j with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr b) => if a = b then 1 else 0 := by
  intro j
  cases j with
  | inl u => cases u; simp [iMaxMinLayer1]
  | inr j' => cases j' with
    | inl v => cases v; simp [iMaxMinLayer1]
    | inr b => simp [iMaxMinLayer1]

lemma iMaxMinV_core_sq_pointwise {α : Type} [Fintype α] [DecidableEq α] (k : Fin 4)
    (j : MaxMid α) :
    ((iMaxMinLayer1 α).W (Sum.inl k) j) ^ 2 =
      (if j = Sum.inl () then (1 / 2 : ℝ) else 0) +
      (if j = Sum.inr (Sum.inl ()) then (1 / 2 : ℝ) else 0) := by
  classical
  rw [iMaxMinV_entry_core]
  cases j with
  | inl u =>
      cases u
      fin_cases k <;> simp [invSqrtTwo_sq]
  | inr j' =>
      cases j' with
      | inl v =>
          cases v
          fin_cases k <;> simp [invSqrtTwo_sq]
      | inr a => simp

lemma iMaxMinV_carried_sq_pointwise {α : Type} [Fintype α] [DecidableEq α] (a : α)
    (j : MaxMid α) :
    ((iMaxMinLayer1 α).W (Sum.inr a) j) ^ 2 =
      if j = Sum.inr (Sum.inr a) then 1 else 0 := by
  classical
  rw [iMaxMinV_entry_carried]
  cases j with
  | inl u =>
      cases u
      simp
  | inr j' =>
      cases j' with
      | inl v =>
          cases v
          simp
      | inr b =>
          by_cases hab : a = b
          · subst hab; simp
          · have hba : b ≠ a := Ne.symm hab
            simp [hab, hba]

lemma iMaxMinV_core_sum_sq_le_one {α : Type} [Fintype α] [DecidableEq α]
    (k : Fin 4) (T : Finset (MaxMid α)) :
    ∑ j ∈ T, ((iMaxMinLayer1 α).W (Sum.inl k) j) ^ 2 ≤ 1 := by
  classical
  simp_rw [iMaxMinV_core_sq_pointwise]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  split_ifs <;> norm_num

lemma iMaxMinV_carried_sum_sq_le_one {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (T : Finset (MaxMid α)) :
    ∑ j ∈ T, ((iMaxMinLayer1 α).W (Sum.inr a) j) ^ 2 ≤ 1 := by
  classical
  simp_rw [iMaxMinV_carried_sq_pointwise]
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

lemma iMaxMinV_row_sq_le_one {α : Type} [Fintype α] [DecidableEq α]
    (T : Finset (MaxMid α)) (i : MaxHidden α) :
    ∑ j ∈ T, ((iMaxMinLayer1 α).W i j) ^ 2 ≤ 1 := by
  cases i with
  | inl k => exact iMaxMinV_core_sum_sq_le_one k T
  | inr a => exact iMaxMinV_carried_sum_sq_le_one a T

lemma iMaxMinV_opposite_01 {α : Type} [DecidableEq α] :
    (iMaxMinLayer1 α).W (Sum.inl (0 : Fin 4)) = -(iMaxMinLayer1 α).W (Sum.inl (1 : Fin 4)) ∧
      (iMaxMinLayer1 α).b (Sum.inl (0 : Fin 4)) = -(iMaxMinLayer1 α).b (Sum.inl (1 : Fin 4)) := by
  classical
  refine ⟨?_, ?_⟩
  · funext j
    rw [Pi.neg_apply]
    cases j with
    | inl u => cases u; simp [iMaxMinLayer1]
    | inr j' => cases j' with
      | inl v => cases v; simp [iMaxMinLayer1]
      | inr a => simp [iMaxMinLayer1]
  · simp [iMaxMinLayer1]

lemma iMaxMinV_opposite_23 {α : Type} [DecidableEq α] :
    (iMaxMinLayer1 α).W (Sum.inl (2 : Fin 4)) = -(iMaxMinLayer1 α).W (Sum.inl (3 : Fin 4)) ∧
      (iMaxMinLayer1 α).b (Sum.inl (2 : Fin 4)) = -(iMaxMinLayer1 α).b (Sum.inl (3 : Fin 4)) := by
  classical
  refine ⟨?_, ?_⟩
  · funext j
    rw [Pi.neg_apply]
    cases j with
    | inl u => cases u; simp [iMaxMinLayer1]
    | inr j' => cases j' with
      | inl v => cases v; simp [iMaxMinLayer1]
      | inr a => simp [iMaxMinLayer1]
  · simp [iMaxMinLayer1]

lemma iMaxMinV_dot_zero {α : Type} [Fintype α] [DecidableEq α]
    {i j : MaxHidden α} (hij : i ≠ j)
    (hno : ¬ ((iMaxMinLayer1 α).W i = -(iMaxMinLayer1 α).W j ∧
      (iMaxMinLayer1 α).b i = -(iMaxMinLayer1 α).b j)) :
    ∑ k : MaxMid α, (iMaxMinLayer1 α).W i k * (iMaxMinLayer1 α).W j k = 0 := by
  classical
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      have hab : a ≠ b := fun h => hij (by rw [h])
      rw [sum_MaxMid]
      have hcarried : (∑ x : α,
          (iMaxMinLayer1 α).W (Sum.inl a) (Sum.inr (Sum.inr x)) *
            (iMaxMinLayer1 α).W (Sum.inl b) (Sum.inr (Sum.inr x))) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        simp [iMaxMinLayer1]
      rw [hcarried, add_zero]
      simp only [iMaxMinLayer1, Matrix.of_apply]
      fin_cases a <;> fin_cases b <;>
        simp_all [invSqrtTwo_sq]
      all_goals
        exfalso
        apply hno
        · funext j
          cases j with
          | inl u => cases u; simp [iMaxMinLayer1]
          | inr j' => cases j' with
            | inl v => cases v; simp [iMaxMinLayer1]
            | inr x => simp [iMaxMinLayer1]
        · simp [iMaxMinLayer1]
    | inr b =>
      rw [sum_MaxMid]
      simp [iMaxMinLayer1]
  | inr a =>
    cases j with
    | inl b =>
      rw [sum_MaxMid]
      simp [iMaxMinLayer1]
    | inr b =>
      have hab : a ≠ b := fun h => hij (by rw [h])
      rw [sum_MaxMid]
      have h0 : (iMaxMinLayer1 α).W (Sum.inr a) (Sum.inl ()) *
          (iMaxMinLayer1 α).W (Sum.inr b) (Sum.inl ()) = 0 := by
        simp [iMaxMinLayer1]
      have h1 : (iMaxMinLayer1 α).W (Sum.inr a) (Sum.inr (Sum.inl ())) *
          (iMaxMinLayer1 α).W (Sum.inr b) (Sum.inr (Sum.inl ())) = 0 := by
        simp [iMaxMinLayer1]
      rw [h0, h1, zero_add, zero_add]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hax : a = x
      · subst hax
        have hbx : b ≠ a := fun h => hab h.symm
        simp [iMaxMinLayer1, hbx]
      · simp [iMaxMinLayer1, hax]

lemma iMaxMinLayer1_boundOn {α : Type} [Fintype α] [DecidableEq α]
    (prev : Finset (Finset (MaxMid α))) :
    IBoundOn (iMaxMinLayer1 α) prev 1 := by
  intro S T hS hT
  refine iSubmatrixNorm_le_of_row_orth (iMaxMinLayer1 α) S T (by norm_num) ?_ ?_
  · intro i hi j hj hij
    exact iMaxMinV_dot_zero hij (hS i hi j hj hij)
  · intro i hi
    have h := iMaxMinV_row_sq_le_one (Finset.univ) i
    simpa using h

/-! ## Layer 2 of the indexed max/min block -/

lemma iMaxMinW_entry_top {α : Type} (rho : ℝ) :
    ∀ j : MaxHidden α,
      (iMaxMinLayer2 rho α).W (Sum.inl ()) j =
        match j with
        | Sum.inl k =>
            if k = 0 then invSqrtTwo else if k = 1 then -invSqrtTwo
            else if k = 2 then rho * invSqrtTwo else rho * invSqrtTwo
        | Sum.inr _ => 0 := by
  intro j
  cases j with
  | inl k => fin_cases k <;> simp [iMaxMinLayer2]
  | inr a => simp [iMaxMinLayer2]

lemma iMaxMinW_entry_carried {α : Type} [DecidableEq α] (rho : ℝ) (a : α) :
    ∀ j : MaxHidden α,
      (iMaxMinLayer2 rho α).W (Sum.inr a) j =
        match j with
        | Sum.inl _ => 0
        | Sum.inr b => if a = b then 1 else 0 := by
  intro j
  cases j with
  | inl k => fin_cases k <;> simp [iMaxMinLayer2]
  | inr b => simp [iMaxMinLayer2]

lemma iMaxMinW_top_sq_pointwise {α : Type} (rho : ℝ) (hρ : rho = 1 ∨ rho = -1)
    (j : MaxHidden α) :
    ((iMaxMinLayer2 rho α).W (Sum.inl ()) j) ^ 2 =
      match j with
      | Sum.inl _ => (1 / 2 : ℝ)
      | Sum.inr _ => 0 := by
  rw [iMaxMinW_entry_top]
  rcases hρ with rfl | rfl
  · cases j with
    | inl k => fin_cases k <;> simp [invSqrtTwo_sq]
    | inr a => simp
  · cases j with
    | inl k => fin_cases k <;> simp [invSqrtTwo_sq]
    | inr a => simp

lemma iMaxMinW_carried_sq_pointwise {α : Type} [DecidableEq α] (rho : ℝ) (a : α)
    (j : MaxHidden α) :
    ((iMaxMinLayer2 rho α).W (Sum.inr a) j) ^ 2 =
      if j = Sum.inr a then 1 else 0 := by
  rw [iMaxMinW_entry_carried]
  cases j with
  | inl k => fin_cases k <;> simp
  | inr b =>
      by_cases hab : a = b
      · subst b
        simp
      · have hba : b ≠ a := fun h => hab h.symm
        simp [hab, hba]

lemma iMaxMinW_top_sum_sq_le_one {α : Type} [Fintype α] [DecidableEq α] (rho : ℝ)
    (hρ : rho = 1 ∨ rho = -1)
    {T : Finset (MaxHidden α)} (hT : T ∈ iAdmissibleSets (iMaxMinLayer1 α)) :
    ∑ j ∈ T, ((iMaxMinLayer2 rho α).W (Sum.inl ()) j) ^ 2 ≤ 1 := by
  classical
  have hTadm : IAdmissible (iMaxMinLayer1 α) T := (mem_iAdmissibleSets _ T).mp hT
  have hnot01 : ¬ (Sum.inl (0 : Fin 4) ∈ T ∧ Sum.inl (1 : Fin 4) ∈ T) := by
    rintro ⟨h0, h1⟩
    exact (hTadm (Sum.inl (0 : Fin 4)) h0 (Sum.inl (1 : Fin 4)) h1 (by simp))
      iMaxMinV_opposite_01
  have hnot23 : ¬ (Sum.inl (2 : Fin 4) ∈ T ∧ Sum.inl (3 : Fin 4) ∈ T) := by
    rintro ⟨h2, h3⟩
    exact (hTadm (Sum.inl (2 : Fin 4)) h2 (Sum.inl (3 : Fin 4)) h3 (by simp))
      iMaxMinV_opposite_23
  let x : Fin 4 → ℝ := fun k => if Sum.inl k ∈ T then 1 else 0
  have hx0 : ∀ k, 0 ≤ x k := by intro k; dsimp [x]; split_ifs <;> norm_num
  have hx1 : ∀ k, x k ≤ 1 := by intro k; dsimp [x]; split_ifs <;> norm_num
  have hx01 : x 0 * x 1 = 0 := by
    dsimp [x]
    by_cases h0 : Sum.inl (0 : Fin 4) ∈ T <;> by_cases h1 : Sum.inl (1 : Fin 4) ∈ T
    all_goals simp_all
  have hx23 : x 2 * x 3 = 0 := by
    dsimp [x]
    by_cases h2 : Sum.inl (2 : Fin 4) ∈ T <;> by_cases h3 : Sum.inl (3 : Fin 4) ∈ T
    all_goals simp_all
  have hsum_eq : ∑ j ∈ T, ((iMaxMinLayer2 rho α).W (Sum.inl ()) j) ^ 2 =
      (1 / 2 : ℝ) * ∑ k : Fin 4, x k := by
    have hmem : ∑ j ∈ T, ((iMaxMinLayer2 rho α).W (Sum.inl ()) j) ^ 2 =
        ∑ j : MaxHidden α,
          if j ∈ T then ((iMaxMinLayer2 rho α).W (Sum.inl ()) j) ^ 2 else 0 := by
      rw [Finset.sum_ite_mem]
      simp
    rw [hmem, sum_MaxHidden]
    simp_rw [iMaxMinW_top_sq_pointwise rho hρ]
    have hright : (∑ a : α,
        if Sum.inr a ∈ T then
          (match (Sum.inr a : MaxHidden α) with
            | Sum.inl _ => (1 / 2 : ℝ)
            | Sum.inr _ => 0) else 0) = 0 := by
      simp
    rw [hright, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp [x]
  rw [hsum_eq]
  have hxle : ∑ k : Fin 4, x k ≤ 2 := by
    rw [Fin.sum_univ_four]
    rcases mul_eq_zero.mp hx01 with h0 | h1 <;>
      rcases mul_eq_zero.mp hx23 with h2 | h3 <;>
      linarith [hx0 0, hx0 1, hx0 2, hx0 3, hx1 0, hx1 1, hx1 2, hx1 3]
  nlinarith

lemma iMaxMinW_top_dot_carried_on_T {α : Type} [Fintype α] [DecidableEq α] (rho : ℝ)
    (a : α) (T : Finset (MaxHidden α)) :
    ∑ j ∈ T,
      (iMaxMinLayer2 rho α).W (Sum.inl ()) j *
        (iMaxMinLayer2 rho α).W (Sum.inr a) j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  cases j with
  | inl k => fin_cases k <;> simp [iMaxMinW_entry_top, iMaxMinW_entry_carried]
  | inr b => simp [iMaxMinW_entry_top, iMaxMinW_entry_carried]

lemma iMaxMinW_carried_dot_on_T {α : Type} [Fintype α] [DecidableEq α] (rho : ℝ)
    (a b : α) (hab : a ≠ b) (T : Finset (MaxHidden α)) :
    ∑ j ∈ T,
      (iMaxMinLayer2 rho α).W (Sum.inr a) j *
        (iMaxMinLayer2 rho α).W (Sum.inr b) j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  cases j with
  | inl k => fin_cases k <;> simp [iMaxMinW_entry_carried]
  | inr c =>
      simp only [iMaxMinW_entry_carried]
      by_cases hac : a = c <;> by_cases hbc : b = c <;> simp_all

lemma iMaxMinW_carried_sum_sq_le_one {α : Type} [Fintype α] [DecidableEq α] (rho : ℝ)
    (a : α) (T : Finset (MaxHidden α)) :
    ∑ j ∈ T, ((iMaxMinLayer2 rho α).W (Sum.inr a) j) ^ 2 ≤ 1 := by
  classical
  simp_rw [iMaxMinW_carried_sq_pointwise]
  rw [Finset.sum_ite_eq']
  split_ifs <;> norm_num

lemma iMaxMinLayer2_boundOn {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1) :
    IBoundOn (iMaxMinLayer2 rho α) (iAdmissibleSets (iMaxMinLayer1 α)) 1 := by
  classical
  intro S T _ hT
  refine iSubmatrixNorm_le_of_row_orth_on_T (iMaxMinLayer2 rho α) S T (by norm_num) ?_ ?_
  · intro i _ j _ hij
    cases i with
    | inl u =>
        cases u
        cases j with
        | inl u' => cases u'; exact absurd rfl hij
        | inr b => exact iMaxMinW_top_dot_carried_on_T rho b T
    | inr a =>
        cases j with
        | inl u =>
            cases u
            simpa [mul_comm] using iMaxMinW_top_dot_carried_on_T rho a T
        | inr b =>
            have hab : a ≠ b := fun h => hij (by rw [h])
            exact iMaxMinW_carried_dot_on_T rho a b hab T
  · intro i _
    cases i with
    | inl u =>
        cases u
        simpa using iMaxMinW_top_sum_sq_le_one rho hρ hT
    | inr a =>
        simpa using iMaxMinW_carried_sum_sq_le_one rho a T

lemma iMaxMinBlock_hidden_fineBound {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1) :
    IActNet.IFineBound (iMaxMinBlock rho α).hidden
      ({Finset.univ} : Finset (Finset (MaxMid α))) 1 := by
  classical
  let L1 := iMaxMinLayer1 α
  let rest : IActNet (MaxHidden α) inferInstance (MaxHidden α) inferInstance :=
    IActNet.id (MaxHidden α) inferInstance
  have hL1 : IBoundOn L1 ({Finset.univ} : Finset (Finset (MaxMid α))) 1 :=
    iMaxMinLayer1_boundOn _
  have hid : IActNet.IFineBound rest (iAdmissibleSets L1) 1 :=
    IActNet.IFineBound.id (MaxHidden α) inferInstance (iAdmissibleSets L1)
  have h := IActNet.IFineBound.relu (α := MaxMid α) L1 rest
    ({Finset.univ} : Finset (Finset (MaxMid α))) 1 1 (by norm_num) (by norm_num) hL1 hid
  simpa [iMaxMinBlock, L1, rest] using h

lemma iMaxMinBlock_out_factor_le_one {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1) :
    iLayerFactor (iMaxMinLayer2 rho α)
      (IActNet.tailFamily (iMaxMinBlock rho α).hidden
        ({Finset.univ} : Finset (Finset (MaxMid α))))
      (IActNet.tailFamily_nonempty (iMaxMinBlock rho α).hidden _
        (singleton_family_nonempty (α := MaxMid α))) ≤ 1 := by
  classical
  exact iLayerFactor_le_of_boundOn
    (IActNet.tailFamily_nonempty (iMaxMinBlock rho α).hidden _
      (singleton_family_nonempty (α := MaxMid α)))
    (by
      intro T hT
      exact hT)
    (iMaxMinLayer2_boundOn rho hρ)

lemma iMaxMinBlock_iHiddenProd_le_one {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1) :
    IActNet.iHiddenProd (iMaxMinBlock rho α).hidden
      ({Finset.univ} : Finset (Finset (MaxMid α)))
      (singleton_family_nonempty (α := MaxMid α)) ≤ 1 := by
  exact IActNet.iHiddenProd_le_fineBound (iMaxMinBlock rho α).hidden _
    (singleton_family_nonempty (α := MaxMid α)) (iMaxMinBlock_hidden_fineBound rho hρ)

lemma iMaxMinBlock_ssnppAux_le_one {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1) :
    Net.ssnppAux (iMaxMinBlock rho α).toNetWith
      (mapFinFamily (IActNet.inputEquiv (iMaxMinBlock rho α).hidden)
        ({Finset.univ} : Finset (Finset (MaxMid α))))
      (by
        rw [mapFinFamily_univ]
        exact singleton_family_nonempty) ≤ 1 := by
  classical
  let B := iMaxMinBlock rho α
  let net := IActNet.toINet (α := MaxMid α) (iα := inferInstance)
    (β := MaxHidden α) (iβ := inferInstance) (ρ := TwoState α) inferInstance B.hidden B.out
  have hnet : B.toNetWith = INet.toNet net := by
    simpa [net] using
      IActNet.toNetWith_eq_toINet B.hidden (ρ := TwoState α) inferInstance B.out
  let eα : MaxMid α ≃ Fin (Fintype.card (MaxMid α)) := IActNet.inputEquiv B.hidden
  let hfin : (mapFinFamily eα ({Finset.univ} : Finset (Finset (MaxMid α)))).Nonempty := by
    rw [mapFinFamily_univ]
    exact singleton_family_nonempty
  have h1 : Net.ssnppAux (INet.toNet net)
      (mapFinFamily eα ({Finset.univ} : Finset (Finset (MaxMid α)))) hfin ≤
      INet.iHiddenProd net ({Finset.univ} : Finset (Finset (MaxMid α)))
        (singleton_family_nonempty (α := MaxMid α)) :=
    INet.ssnppAux_toNet_le_iHiddenProd net _
      (singleton_family_nonempty (α := MaxMid α)) hfin
  have h2 : INet.iHiddenProd net ({Finset.univ} : Finset (Finset (MaxMid α)))
        (singleton_family_nonempty (α := MaxMid α)) =
      IActNet.iHiddenProd B.hidden ({Finset.univ} : Finset (Finset (MaxMid α)))
          (singleton_family_nonempty (α := MaxMid α)) *
        iLayerFactor B.out
          (IActNet.tailFamily B.hidden ({Finset.univ} : Finset (Finset (MaxMid α))))
          (IActNet.tailFamily_nonempty B.hidden _ (singleton_family_nonempty (α := MaxMid α))) :=
    IActNet.INet.iHiddenProd_toINet B.hidden inferInstance B.out _ _
  have h3 : IActNet.iHiddenProd B.hidden ({Finset.univ} : Finset (Finset (MaxMid α)))
        (singleton_family_nonempty (α := MaxMid α)) ≤ 1 := iMaxMinBlock_iHiddenProd_le_one rho hρ
  have h4 : iLayerFactor B.out
          (IActNet.tailFamily B.hidden ({Finset.univ} : Finset (Finset (MaxMid α))))
          (IActNet.tailFamily_nonempty B.hidden _ (singleton_family_nonempty (α := MaxMid α))) ≤ 1 :=
    iMaxMinBlock_out_factor_le_one rho hρ
  have hnonneg : 0 ≤ IActNet.iHiddenProd B.hidden
      ({Finset.univ} : Finset (Finset (MaxMid α)))
      (singleton_family_nonempty (α := MaxMid α)) :=
    IActNet.iHiddenProd_nonneg _ _ _
  have hprod : IActNet.iHiddenProd B.hidden ({Finset.univ} : Finset (Finset (MaxMid α)))
        (singleton_family_nonempty (α := MaxMid α)) *
        iLayerFactor B.out
          (IActNet.tailFamily B.hidden ({Finset.univ} : Finset (Finset (MaxMid α))))
          (IActNet.tailFamily_nonempty B.hidden _ (singleton_family_nonempty (α := MaxMid α))) ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul h3 h4 (iLayerFactor_nonneg _ _ _) (by norm_num)
      _ = 1 := by norm_num
  rw [hnet]
  exact h1.trans (by rw [h2]; exact hprod)

end LipschitzNN
