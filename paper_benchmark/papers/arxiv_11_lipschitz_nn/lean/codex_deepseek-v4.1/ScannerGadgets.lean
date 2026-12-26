import Scanner
import GadgetsMore

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! ## Indexed scanner gadget state types -/

/-- State `(H, z, carried)` for an indexed one-sided reset. -/
abbrev VecState (ι α : Type) := TwoState (ι ⊕ α)

/-- Hidden state `(H, z, hinge, carried)` of a multivariate reset. -/
abbrev ResetHidden (ι α : Type) := Unit ⊕ (ι ⊕ (ι ⊕ α))

/-- Intermediate state `(H, q, z, carried)` before the min operation. -/
abbrev ResetMid (ι α : Type) := MaxMid (ι ⊕ α)

/-- Hidden state `(H, x, pos, neg, z, mask, carried)` of a masked insertion. -/
abbrev MaskHidden (ι α : Type) := Fin 4 ⊕ (ι ⊕ (ι ⊕ α))

/-- Intermediate state `(H, q, x, z, carried)` before the max operation. -/
abbrev MaskMid (ι α : Type) := MaxMid (Unit ⊕ (ι ⊕ α))

/-! ## Generic indexed norm and fine-bound helpers -/

lemma iSubmatrixNorm_le_of_col_orth_on_ST
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (S : Finset β) (T : Finset α) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → ∑ i ∈ S, L.W i j * L.W i k = 0)
    (hcol : ∀ j ∈ T, ∑ i ∈ S, (L.W i j) ^ 2 ≤ g ^ 2) :
    iSubmatrixNorm L S T ≤ g := by
  classical
  let A : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    L.W.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)
  have hcolmask : ∀ j ∈ T, ∑ i ∈ S, (L.W i j) ^ 2 ≤ g ^ 2 := hcol
  have horth' : ∀ j k : {j // j ∈ T}, j ≠ k →
      ∑ i : {i // i ∈ S}, A i j * A i k = 0 := by
    intro j k hjk
    change (∑ i : {i // i ∈ S}, L.W i.1 j.1 * L.W i.1 k.1) = 0
    rw [Finset.sum_coe_sort S (fun i => L.W i j.1 * L.W i k.1)]
    exact horth j.1 j.2 k.1 k.2 (fun h => hjk (Subtype.ext h))
  have hcol' : ∀ j : {j // j ∈ T}, ∑ i : {i // i ∈ S}, (A i j) ^ 2 ≤ g ^ 2 := by
    intro j
    change (∑ i : {i // i ∈ S}, (L.W i.1 j.1) ^ 2) ≤ g ^ 2
    rw [Finset.sum_coe_sort S (fun i => (L.W i j.1) ^ 2)]
    exact hcol j.1 j.2
  have hA : ‖A‖ ≤ g := Matrix.norm_le_of_col_orth A hg horth' hcol'
  simpa [iSubmatrixNorm, A] using hA

lemma iSubmatrixNorm_le_of_full_col_orth
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (S : Finset β) (T : Finset α) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ j k : α, j ≠ k → ∑ i : β, L.W i j * L.W i k = 0)
    (hcol : ∀ j : α, ∑ i : β, (L.W i j) ^ 2 ≤ g ^ 2) :
    iSubmatrixNorm L S T ≤ g := by
  classical
  have hA : ‖L.W‖ ≤ g := Matrix.norm_le_of_col_orth L.W hg horth hcol
  have hrow : ‖L.W.submatrix (fun i : {i // i ∈ S} => i.1) id‖ ≤ ‖L.W‖ :=
    Matrix.norm_rowsub_le L.W S
  have hcolsub := Matrix.norm_colsub_le
    (L.W.submatrix (fun i : {i // i ∈ S} => i.1) id) T
  have heq : (L.W.submatrix (fun i : {i // i ∈ S} => i.1) id).submatrix
      id (fun j : {j // j ∈ T} => j.1) =
      L.W.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    rfl
  unfold iSubmatrixNorm
  rw [← heq]
  exact (hcolsub.trans hrow).trans hA

lemma iSubmatrixNorm_le_of_full_row_orth
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (S : Finset β) (T : Finset α) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ i j : β, i ≠ j → ∑ a : α, L.W i a * L.W j a = 0)
    (hrow : ∀ i : β, ∑ a : α, (L.W i a) ^ 2 ≤ g ^ 2) :
    iSubmatrixNorm L S T ≤ g :=
  iSubmatrixNorm_le_of_row_orth L S T hg
    (fun i _ j _ hij => horth i j hij) (fun i _ => hrow i)

lemma IBoundOn.of_full_col_orth
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (prev : Finset (Finset α)) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ j k : α, j ≠ k → ∑ i : β, L.W i j * L.W i k = 0)
    (hcol : ∀ j : α, ∑ i : β, (L.W i j) ^ 2 ≤ g ^ 2) :
    IBoundOn L prev g := by
  intro S T _ _
  exact iSubmatrixNorm_le_of_full_col_orth L S T hg horth hcol

lemma IBoundOn.of_full_row_orth
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (prev : Finset (Finset α)) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ i j : β, i ≠ j → ∑ a : α, L.W i a * L.W j a = 0)
    (hrow : ∀ i : β, ∑ a : α, (L.W i a) ^ 2 ≤ g ^ 2) :
    IBoundOn L prev g := by
  intro S T _ _
  exact iSubmatrixNorm_le_of_full_row_orth L S T hg horth hrow

/-! ## The indexed max/min block for arbitrary previous families -/

lemma iMaxMinBlock_hidden_fineBound_any {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1)
    (prev : Finset (Finset (MaxMid α))) :
    IActNet.IFineBound (iMaxMinBlock rho α).hidden prev 1 := by
  classical
  let L1 := iMaxMinLayer1 α
  let rest : IActNet (MaxHidden α) inferInstance (MaxHidden α) inferInstance :=
    IActNet.id (MaxHidden α) inferInstance
  have hL1 : IBoundOn L1 prev 1 := iMaxMinLayer1_boundOn _ 
  have hid : IActNet.IFineBound rest (iAdmissibleSets L1) 1 :=
    IActNet.IFineBound.id (MaxHidden α) inferInstance (iAdmissibleSets L1)
  have h := IActNet.IFineBound.relu (α := MaxMid α) L1 rest
    prev 1 1 (by norm_num) (by norm_num) hL1 hid
  simpa [iMaxMinBlock, L1, rest] using h

lemma iMaxMinBlock_out_bound_any {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1)
    (prev : Finset (Finset (MaxMid α))) :
    IBoundOn (iMaxMinLayer2 rho α)
      (IActNet.tailFamily (iMaxMinBlock rho α).hidden prev) 1 := by
  classical
  simpa [iMaxMinBlock, IActNet.tailFamily] using
    (iMaxMinLayer2_boundOn rho hρ)

lemma IActNet.IFineBound.append_aux : {α : Type} → {iα : Fintype α} →
    {β : Type} → {iβ : Fintype β} → {γ : Type} → (iγ : Fintype γ) →
    (net : IActNet α iα β iβ) → (A : ILayer β γ) →
    (prev : Finset (Finset α)) → {g₁ g₂ : ℝ} →
    IActNet.IFineBound net prev g₁ →
    IBoundOn A (IActNet.tailFamily net prev) g₂ →
    0 ≤ g₂ →
    IActNet.IFineBound (IActNet.append net iγ A) prev (g₁ * g₂)
  | α, iα, _, _, γ, iγ, .id _ _, A, prev, g₁, g₂, h, hA, hg₂ => by
      classical
      cases h with
      | id _ _ _ =>
          have hA' : IBoundOn A prev g₂ := by simpa [IActNet.tailFamily] using hA
          have hid : IActNet.IFineBound (IActNet.id γ iγ) (iAdmissibleSets A) 1 :=
            IActNet.IFineBound.id γ iγ (iAdmissibleSets A)
          have hrel := IActNet.IFineBound.relu (α := α) A (IActNet.id γ iγ)
            prev g₂ 1 hg₂ (by norm_num) hA' hid
          simpa [IActNet.append, mul_one] using hrel
  | α, iα, _, _, γ, iγ, .relu _ iμ _ L rest, A, prev, g₁, g₂, h, hA, hg₂ => by
      classical
      cases h with
      | relu _ _ _ gL gR hgL hgR hL hRest =>
          have ih := IActNet.IFineBound.append_aux iγ rest A
            (iAdmissibleSets L) hRest hA hg₂
          have hres := IActNet.IFineBound.relu (α := _) L
            (IActNet.append rest iγ A) prev gL (gR * g₂)
            hgL (mul_nonneg hgR hg₂)
            hL ih
          convert hres using 1
          ring

lemma iMaxMinAppend_fineBound_any {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1)
    (prev : Finset (Finset (MaxMid α))) :
    IActNet.IFineBound
      (IActNet.append (iMaxMinBlock rho α).hidden (γ := TwoState α) inferInstance
        (iMaxMinBlock rho α).out) prev 1 := by
  classical
  have h := IActNet.IFineBound.append_aux (α := MaxMid α) (β := MaxHidden α)
    (γ := TwoState α) inferInstance (iMaxMinBlock rho α).hidden
    (iMaxMinBlock rho α).out prev
    (iMaxMinBlock_hidden_fineBound_any rho hρ prev)
    (iMaxMinBlock_out_bound_any rho hρ prev) (by norm_num)
  have h1 : (1 : ℝ) * 1 = 1 := by norm_num
  rw [h1] at h
  exact h

/-! ## Sparse layer constructions for the scanner gadgets -/

noncomputable def sqrtTwo : ℝ := Real.sqrt 2

lemma sqrtTwo_sq : sqrtTwo ^ 2 = 2 := by
  unfold sqrtTwo
  exact Real.sq_sqrt (by norm_num)

lemma sqrtTwo_nonneg : 0 ≤ sqrtTwo := by
  unfold sqrtTwo
  exact Real.sqrt_nonneg 2

lemma inv_sqrtTwo_mul : (1 / sqrtTwo) * sqrtTwo = 1 := by
  have hpos : sqrtTwo ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ => x ^ 2) h
    simp [sqrtTwo_sq] at this
  field_simp [hpos]

noncomputable def tentL1 (c t : ℝ) (α : Type) [DecidableEq α] :
    ILayer (MaxMid α) (MaxHidden α) where
  W := Matrix.of fun out inp =>
    match out, inp with
    | Sum.inl 0, Sum.inl () => 1
    | Sum.inl 1, Sum.inr (Sum.inl ()) => 1
    | Sum.inl 2, Sum.inr (Sum.inl ()) => c
    | Sum.inl 3, Sum.inr (Sum.inl ()) => -c
    | Sum.inr a, Sum.inr (Sum.inr b) => if a = b then 1 else 0
    | _, _ => 0
  b := fun out =>
    match out with
    | Sum.inl 2 => -c * t
    | Sum.inl 3 => c * t
    | _ => 0

noncomputable def tentL2 (c h : ℝ) (α : Type) [DecidableEq α] :
    ILayer (MaxHidden α) (MaxMid (Unit ⊕ α)) where
  W := Matrix.of fun out inp =>
    match out, inp with
    | Sum.inl (), Sum.inl 0 => 1
    | Sum.inr (Sum.inl ()), Sum.inl 2 => -1
    | Sum.inr (Sum.inl ()), Sum.inl 3 => -1
    | Sum.inr (Sum.inr (Sum.inl ())), Sum.inl 1 => 1
    | Sum.inr (Sum.inr (Sum.inr a)), Sum.inr b => if a = b then 1 else 0
    | _, _ => 0
  b := fun out =>
    match out with
    | Sum.inr (Sum.inl ()) => c * h / 2
    | _ => 0

lemma tentL1_apply {α : Type} [Fintype α] [DecidableEq α]
    (c t H z : ℝ) (w : α → ℝ) :
    (tentL1 c t α).apply
        (Sum.elim (fun _ : Unit => H) (Sum.elim (fun _ : Unit => z) w)) =
      Sum.elim
        (fun k : Fin 4 =>
          if k = 0 then H
          else if k = 1 then z
          else if k = 2 then c * z - c * t
          else -c * z + c * t)
        w := by
  ext out
  cases out with
  | inl k =>
      fin_cases k <;>
        simp [tentL1, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four] <;> ring
  | inr a =>
      classical
      simp only [tentL1, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hab : a ≠ b := fun h => hba h.symm
        simp [hab]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))

lemma tentL1_relu {α : Type} [Fintype α] [DecidableEq α]
    (c t H z : ℝ) (w : α → ℝ) (hH : 0 ≤ H) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hw : ∀ a, 0 ≤ w a) :
    irelu ((tentL1 c t α).apply
        (Sum.elim (fun _ : Unit => H) (Sum.elim (fun _ : Unit => z) w))) =
      Sum.elim
        (fun k : Fin 4 =>
          if k = 0 then H
          else if k = 1 then z
          else if k = 2 then c * max (z - t) 0
          else c * max (t - z) 0)
        w := by
  rw [tentL1_apply]
  funext out
  cases out with
  | inl k =>
      fin_cases k <;> simp [irelu, hH, hz]
      · rw [show c * z - c * t = c * (z - t) by ring]
        exact max_mul_nonneg (t := z - t) hc
      · rw [show -(c * z) + c * t = c * (t - z) by ring]
        exact max_mul_nonneg (t := t - z) hc
  | inr a => simp [irelu, hw a]

lemma tentL2_apply {α : Type} [Fintype α] [DecidableEq α]
    (c h H z qp qm : ℝ) (w : α → ℝ) :
    (tentL2 c h α).apply
        (Sum.elim
          (fun k : Fin 4 =>
            if k = 0 then H
            else if k = 1 then z
            else if k = 2 then qp else qm)
          w) =
      Sum.elim
        (fun _ : Unit => H)
        (Sum.elim
          (fun _ : Unit => c * h / 2 - qp - qm)
          (Sum.elim (fun _ : Unit => z) w)) := by
  ext out
  cases out with
  | inl u =>
      cases u
      simp [tentL2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sum_type, Fin.sum_univ_four]
  | inr u =>
      cases u with
      | inl u =>
          cases u
          simp [tentL2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Fintype.sum_sum_type, Fin.sum_univ_four]
          ring
      | inr u =>
          cases u with
          | inl u =>
              cases u
              simp [tentL2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
                Fintype.sum_sum_type, Fin.sum_univ_four]
          | inr a =>
              classical
              simp only [tentL2, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
                Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
                Fintype.sum_unique]
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba
                have hab : a ≠ b := fun h => hba h.symm
                simp [hab]
              · intro ha
                exact False.elim (ha (Finset.mem_univ a))

lemma tentL2_relu {α : Type} [Fintype α] [DecidableEq α]
    (c h H z qp qm : ℝ) (w : α → ℝ) (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hw : ∀ a, 0 ≤ w a) :
    irelu ((tentL2 c h α).apply
        (Sum.elim
          (fun k : Fin 4 =>
            if k = 0 then H
            else if k = 1 then z
            else if k = 2 then qp else qm)
          w)) =
      Sum.elim
        (fun _ : Unit => H)
        (Sum.elim
          (fun _ : Unit => max (c * h / 2 - qp - qm) 0)
          (Sum.elim (fun _ : Unit => z) w)) := by
  rw [tentL2_apply]
  funext out
  cases out with
  | inl u => cases u; simp [irelu, hH]
  | inr u =>
      cases u with
      | inl u => cases u; simp [irelu]
      | inr u =>
          cases u with
          | inl u => cases u; simp [irelu, hz]
          | inr a => simp [irelu, hw a]

noncomputable def Rstar {ι : Type} [Fintype ι] (R : ι → ℝ) : ℝ :=
  Real.sqrt (∑ j, (R j) ^ 2)

lemma Rstar_sq {ι : Type} [Fintype ι] (R : ι → ℝ) :
    Rstar R ^ 2 = ∑ j, (R j) ^ 2 := by
  unfold Rstar
  exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)

lemma Rstar_nonneg {ι : Type} [Fintype ι] (R : ι → ℝ) : 0 ≤ Rstar R := by
  unfold Rstar
  exact Real.sqrt_nonneg _

noncomputable def vecResetL1 {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) :
    ILayer (VecState ι α) (ResetHidden ι α) where
  W := Matrix.of fun out inp =>
    match out, inp with
    | Sum.inl (), Sum.inl () => 1
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl k) => if j = k then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr (Sum.inl k) =>
        if j = k then -Rstar R else 0
    | Sum.inr (Sum.inr (Sum.inr a)), Sum.inr (Sum.inr b) =>
        if a = b then 1 else 0
    | _, _ => 0
  b := fun out =>
    match out with
    | Sum.inr (Sum.inr (Sum.inl j)) => Rstar R * β j
    | _ => 0

noncomputable def vecResetL2 {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) :
    ILayer (ResetHidden ι α) (ResetMid ι α) where
  W := Matrix.of fun out inp =>
    match out, inp with
    | Sum.inl (), Sum.inl () => 1
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inl j)) =>
        if Rstar R = 0 then 0 else R j / Rstar R
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr (Sum.inl k) => if j = k then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr a)), Sum.inr (Sum.inr (Sum.inr b)) =>
        if a = b then 1 else 0
    | _, _ => 0
  b := 0

lemma vecResetL1_apply {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) (H : ℝ) (z : ι → ℝ) (w : α → ℝ) :
    (vecResetL1 R β).apply
        (Sum.elim (fun _ : Unit => H) (Sum.elim z w)) =
      Sum.elim (fun _ : Unit => H)
        (Sum.elim z
          (Sum.elim
            (fun j => Rstar R * β j - Rstar R * z j)
            w)) := by
  ext out
  cases out with
  | inl u =>
      cases u
      simp [vecResetL1, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sum_type]
  | inr u =>
      cases u with
      | inl j =>
          classical
          simp only [vecResetL1, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
            Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
          rw [Finset.sum_eq_single j]
          · simp [Sum.elim]
          · intro k _ hkj
            have hjk : j ≠ k := fun h => hkj h.symm
            simp [hjk]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
      | inr u =>
          cases u with
          | inl j =>
              classical
              simp only [vecResetL1, ILayer.apply, Pi.add_apply, Pi.zero_apply,
                Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
              rw [Finset.sum_eq_single j]
              · simp [Sum.elim]
                ring
              · intro k _ hkj
                have hjk : j ≠ k := fun h => hkj h.symm
                simp [hjk]
              · intro hj
                exact False.elim (hj (Finset.mem_univ j))
          | inr a =>
              classical
              simp only [vecResetL1, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
                Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
              rw [Finset.sum_eq_single a]
              · simp [Sum.elim]
              · intro b _ hba
                have hab : a ≠ b := fun h => hba h.symm
                simp [hab]
              · intro ha
                exact False.elim (ha (Finset.mem_univ a))

lemma vecResetL1_relu {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) (H : ℝ) (z : ι → ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a) :
    irelu ((vecResetL1 R β).apply
        (Sum.elim (fun _ : Unit => H) (Sum.elim z w))) =
      Sum.elim (fun _ : Unit => H)
        (Sum.elim z
          (Sum.elim
            (fun j => Rstar R * max (β j - z j) 0)
            w)) := by
  rw [vecResetL1_apply]
  funext out
  cases out with
  | inl u => cases u; simp [irelu, hH]
  | inr u =>
      cases u with
      | inl j => simp [irelu, hz j]
      | inr u =>
          cases u with
          | inl j =>
              simp [irelu]
              rw [show Rstar R * β j - Rstar R * z j = Rstar R * (β j - z j) by ring]
              exact max_mul_nonneg (t := β j - z j) (Rstar_nonneg R)
          | inr a => simp [irelu, hw a]

lemma vecResetL2_apply {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (R β : ι → ℝ) (H : ℝ) (z h : ι → ℝ) (w : α → ℝ) :
    (vecResetL2 R β).apply
        (Sum.elim (fun _ : Unit => H)
          (Sum.elim z (Sum.elim h w))) =
      Sum.elim (fun _ : Unit => H)
        (Sum.elim
          (fun _ : Unit =>
            if Rstar R = 0 then 0 else (∑ j, R j * h j) / Rstar R)
          (Sum.elim z w)) := by
  ext out
  cases out with
  | inl u =>
      cases u
      simp [vecResetL2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_sum_type]
  | inr u =>
      cases u with
      | inl u =>
          cases u
          classical
          by_cases hR : Rstar R = 0
          · simp [vecResetL2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
              Fintype.sum_sum_type, hR]
          · simp only [vecResetL2, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
              zero_add, zero_mul, Finset.sum_const_zero, Matrix.mulVec, dotProduct, Matrix.of_apply,
              Fintype.sum_sum_type, hR, if_false, Sum.elim_inl, Sum.elim_inr]
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro j _
            ring
      | inr u =>
          cases u with
          | inl j =>
              classical
              simp only [vecResetL2, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
                Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
              rw [Finset.sum_eq_single j]
              · simp [Sum.elim]
              · intro k _ hkj
                have hjk : j ≠ k := fun h => hkj h.symm
                simp [hjk]
              · intro hj
                exact False.elim (hj (Finset.mem_univ j))
          | inr a =>
              classical
              simp only [vecResetL2, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
                Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
              rw [Finset.sum_eq_single a]
              · simp [Sum.elim]
              · intro b _ hba
                have hab : a ≠ b := fun h => hba h.symm
                simp [hab]
              · intro ha
                exact False.elim (ha (Finset.mem_univ a))

noncomputable def MaskR {ι : Type} [Fintype ι] (c : ℝ) (M : ι → ℝ) : ℝ :=
  Real.sqrt (c ^ 2 + ∑ j, (M j) ^ 2)

lemma MaskR_sq {ι : Type} [Fintype ι] (c : ℝ) (M : ι → ℝ) :
    MaskR c M ^ 2 = c ^ 2 + ∑ j, (M j) ^ 2 := by
  unfold MaskR
  exact Real.sq_sqrt (by positivity)

lemma MaskR_nonneg {ι : Type} [Fintype ι] (c : ℝ) (M : ι → ℝ) :
    0 ≤ MaskR c M := by
  unfold MaskR
  exact Real.sqrt_nonneg _

lemma MaskR_eq_zero_imp {ι : Type} [Fintype ι] (c : ℝ) (M : ι → ℝ)
    (h : MaskR c M = 0) : c = 0 ∧ ∀ j, M j = 0 := by
  have hsq : c ^ 2 + ∑ j, (M j) ^ 2 = 0 := by
    have h' := MaskR_sq c M
    rw [h] at h'
    simpa using h'.symm
  have hsum_nonneg : 0 ≤ ∑ j, (M j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc2 : c ^ 2 = 0 := by nlinarith [sq_nonneg c]
  have hsum0 : ∑ j, (M j) ^ 2 = 0 := by nlinarith
  have hc : c = 0 := sq_eq_zero_iff.mp hc2
  refine ⟨hc, ?_⟩
  intro j
  have hj : (M j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (M i))).mp hsum0 j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hj

lemma sum_sq_div_eq {κ : Type} [Fintype κ] (f : κ → ℝ) (r : ℝ) :
    ∑ j, (f j / r) ^ 2 = (∑ j, (f j) ^ 2) / r ^ 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

noncomputable def maskedL1 {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (c t : ℝ) (M β : ι → ℝ) :
    ILayer (MaxMid (ι ⊕ α)) (MaskHidden ι α) where
  W := Matrix.of fun out inp =>
    match out, inp with
    | Sum.inl 0, Sum.inl () => 1
    | Sum.inl 1, Sum.inr (Sum.inl ()) => 1
    | Sum.inl 2, Sum.inr (Sum.inl ()) => MaskR c M
    | Sum.inl 3, Sum.inr (Sum.inl ()) => -MaskR c M
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (Sum.inl k)) => if j = k then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr (Sum.inr (Sum.inl k)) =>
        if j = k then -MaskR c M else 0
    | Sum.inr (Sum.inr (Sum.inr a)), Sum.inr (Sum.inr (Sum.inr b)) =>
        if a = b then 1 else 0
    | _, _ => 0
  b := fun out =>
    match out with
    | Sum.inl 2 => -MaskR c M * t
    | Sum.inl 3 => MaskR c M * t
    | Sum.inr (Sum.inr (Sum.inl j)) => MaskR c M * β j
    | _ => 0

noncomputable def maskedL2 {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (c h : ℝ) (M : ι → ℝ) :
    ILayer (MaskHidden ι α) (MaskMid ι α) where
  W := Matrix.of fun out inp =>
    match out, inp with
    | Sum.inl (), Sum.inl 0 => 1
    | Sum.inr (Sum.inl ()), Sum.inl 2 =>
        if MaskR c M = 0 then 0 else -(c / MaskR c M)
    | Sum.inr (Sum.inl ()), Sum.inl 3 =>
        if MaskR c M = 0 then 0 else -(c / MaskR c M)
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inl j)) =>
        if MaskR c M = 0 then 0 else -(M j / MaskR c M)
    | Sum.inr (Sum.inr (Sum.inl ())), Sum.inl 1 => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), Sum.inr (Sum.inl k) =>
        if j = k then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr a))), Sum.inr (Sum.inr (Sum.inr b)) =>
        if a = b then 1 else 0
    | _, _ => 0
  b := fun out =>
    match out with
    | Sum.inr (Sum.inl ()) => c * h / 2
    | _ => 0

lemma maskedL1_apply {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (c t : ℝ) (M β : ι → ℝ) (H x : ℝ) (z : ι → ℝ) (w : α → ℝ) :
    (maskedL1 c t M β).apply
        (Sum.elim (fun _ : Unit => H)
          (Sum.elim (fun _ : Unit => x) (Sum.elim z w))) =
      Sum.elim
        (fun k : Fin 4 =>
          if k = 0 then H
          else if k = 1 then x
          else if k = 2 then MaskR c M * x - MaskR c M * t
          else -MaskR c M * x + MaskR c M * t)
        (Sum.elim z (Sum.elim (fun j => MaskR c M * β j - MaskR c M * z j) w)) := by
  ext out
  cases out with
  | inl k =>
      fin_cases k <;>
        simp [maskedL1, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four] <;> ring
  | inr u =>
      cases u with
      | inl j =>
          classical
          simp only [maskedL1, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
            Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
          rw [Finset.sum_eq_single j]
          · simp [Sum.elim]
          · intro k _ hkj
            have hjk : j ≠ k := fun h => hkj h.symm
            simp [hjk]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
      | inr u =>
          cases u with
          | inl j =>
              classical
              simp only [maskedL1, ILayer.apply, Pi.add_apply, Pi.zero_apply,
                Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
              rw [Finset.sum_eq_single j]
              · simp [Sum.elim]
                ring
              · intro k _ hkj
                have hjk : j ≠ k := fun h => hkj h.symm
                simp [hjk]
              · intro hj
                exact False.elim (hj (Finset.mem_univ j))
          | inr a =>
              classical
              simp only [maskedL1, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
                Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
              rw [Finset.sum_eq_single a]
              · simp [Sum.elim]
              · intro b _ hba
                have hab : a ≠ b := fun h => hba h.symm
                simp [hab]
              · intro ha
                exact False.elim (ha (Finset.mem_univ a))

lemma maskedL1_relu {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (c t : ℝ) (M β : ι → ℝ) (H x : ℝ) (z : ι → ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a) :
    irelu ((maskedL1 c t M β).apply
        (Sum.elim (fun _ : Unit => H)
          (Sum.elim (fun _ : Unit => x) (Sum.elim z w)))) =
      Sum.elim
        (fun k : Fin 4 =>
          if k = 0 then H
          else if k = 1 then x
          else if k = 2 then MaskR c M * max (x - t) 0
          else MaskR c M * max (t - x) 0)
        (Sum.elim z (Sum.elim (fun j => MaskR c M * max (β j - z j) 0) w)) := by
  rw [maskedL1_apply]
  funext out
  cases out with
  | inl k =>
      fin_cases k <;> simp [irelu, hH, hx]
      · rw [show MaskR c M * x - MaskR c M * t = MaskR c M * (x - t) by ring]
        exact max_mul_nonneg (t := x - t) (MaskR_nonneg c M)
      · rw [show -(MaskR c M * x) + MaskR c M * t = MaskR c M * (t - x) by ring]
        exact max_mul_nonneg (t := t - x) (MaskR_nonneg c M)
  | inr u =>
      cases u with
      | inl j => simp [irelu, hz j]
      | inr u =>
          cases u with
          | inl j =>
              simp [irelu]
              rw [show MaskR c M * β j - MaskR c M * z j = MaskR c M * (β j - z j) by ring]
              exact max_mul_nonneg (t := β j - z j) (MaskR_nonneg c M)
          | inr a => simp [irelu, hw a]

/-! ## Generic restricted-sum and column/row norm tools -/

lemma sum_restricted_eq_indicator {β : Type} [Fintype β] [DecidableEq β]
    (S : Finset β) (f : β → ℝ) :
    ∑ i ∈ S, f i = ∑ i : β, if i ∈ S then f i else 0 := by
  simp [Finset.sum_ite_mem]

lemma sum_restricted_mul_zero {β : Type} [Fintype β] [DecidableEq β]
    (S : Finset β) {f g : β → ℝ} (h : ∀ i, f i * g i = 0) :
    ∑ i ∈ S, f i * g i = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i _
  exact h i

lemma sum_le_total_sub_min {β : Type} [Fintype β] [DecidableEq β]
    (f : β → ℝ) (hf : ∀ i, 0 ≤ f i) {a b : β} (hab : a ≠ b)
    (S : Finset β) (hnot : ¬ (a ∈ S ∧ b ∈ S)) :
    ∑ i ∈ S, f i ≤ ∑ i, f i - min (f a) (f b) := by
  classical
  by_cases ha : a ∈ S
  · have hb : b ∉ S := fun hb => hnot ⟨ha, hb⟩
    have hsub : S ⊆ Finset.univ.erase b := by
      intro i hi
      rw [Finset.mem_erase]
      exact ⟨fun h => by subst h; exact hb hi, Finset.mem_univ i⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => hf i)
    have herase : ∑ i ∈ Finset.univ.erase b, f i = ∑ i, f i - f b := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ b)]
    have hmin : min (f a) (f b) ≤ f b := min_le_right _ _
    calc
      ∑ i ∈ S, f i ≤ ∑ i, f i - f b := by simpa [herase] using hle
      _ ≤ ∑ i, f i - min (f a) (f b) := by linarith
  · have hsub : S ⊆ Finset.univ.erase a := by
      intro i hi
      rw [Finset.mem_erase]
      exact ⟨fun h => by subst h; exact ha hi, Finset.mem_univ i⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => hf i)
    have herase : ∑ i ∈ Finset.univ.erase a, f i = ∑ i, f i - f a := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ a)]
    have hmin : min (f a) (f b) ≤ f a := min_le_left _ _
    calc
      ∑ i ∈ S, f i ≤ ∑ i, f i - f a := by simpa [herase] using hle
      _ ≤ ∑ i, f i - min (f a) (f b) := by linarith

lemma IAdmissible.not_mem_pair {α β : Type} (L : ILayer α β) {S : Finset β}
    (hS : IAdmissible L S) {i j : β} (hij : i ≠ j)
    (hW : L.W i = -L.W j) (hb : L.b i = -L.b j) :
    ¬ (i ∈ S ∧ j ∈ S) := by
  rintro ⟨hi, hj⟩
  exact hS i hi j hj hij ⟨hW, hb⟩

lemma sum_ResetHidden {ι α : Type} [Fintype ι] [Fintype α] {M : Type} [AddCommMonoid M]
    (f : ResetHidden ι α → M) :
    ∑ x : ResetHidden ι α, f x =
      f (Sum.inl ()) + (∑ j : ι, f (Sum.inr (Sum.inl j))) +
        (∑ j : ι, f (Sum.inr (Sum.inr (Sum.inl j)))) +
        (∑ a : α, f (Sum.inr (Sum.inr (Sum.inr a)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  abel

lemma sum_MaskHidden {ι α : Type} [Fintype ι] [Fintype α] {M : Type} [AddCommMonoid M]
    (f : MaskHidden ι α → M) :
    ∑ x : MaskHidden ι α, f x =
      (∑ k : Fin 4, f (Sum.inl k)) +
        (∑ j : ι, f (Sum.inr (Sum.inl j))) +
        (∑ j : ι, f (Sum.inr (Sum.inr (Sum.inl j)))) +
        (∑ a : α, f (Sum.inr (Sum.inr (Sum.inr a)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  abel

/-! ## Column and row orthonormality bounds -/

lemma tentL1_rows23_opposite {α : Type} [DecidableEq α] (c t : ℝ) :
    (tentL1 c t α).W (Sum.inl (2 : Fin 4)) = -(tentL1 c t α).W (Sum.inl (3 : Fin 4)) ∧
      (tentL1 c t α).b (Sum.inl (2 : Fin 4)) = -(tentL1 c t α).b (Sum.inl (3 : Fin 4)) := by
  constructor
  · funext inp
    rcases inp with u | inp'
    · cases u; simp [tentL1]
    · rcases inp' with u | a
      · cases u; simp [tentL1]
      · simp [tentL1]
  · simp [tentL1]

lemma tentL1_full_col_sq {α : Type} [Fintype α] [DecidableEq α]
    (c t : ℝ) (j : MaxMid α) :
    ∑ i : MaxHidden α, ((tentL1 c t α).W i j) ^ 2 =
      match j with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl _) => 1 + 2 * c ^ 2
      | Sum.inr (Sum.inr _) => 1 := by
  classical
  rw [sum_MaxHidden]
  rcases j with u | j'
  · cases u; simp [tentL1, Fin.sum_univ_four]
  · rcases j' with u | a
    · cases u
      simp [tentL1, Fin.sum_univ_four]
      ring
    · simp [tentL1, Fin.sum_univ_four]

lemma tentL1_dot_zero_on {α : Type} [Fintype α] [DecidableEq α]
    (c t : ℝ) (S : Finset (MaxHidden α)) {j k : MaxMid α} (hjk : j ≠ k) :
    ∑ i ∈ S, (tentL1 c t α).W i j * (tentL1 c t α).W i k = 0 := by
  classical
  rw [sum_restricted_eq_indicator, sum_MaxHidden]
  rcases j with u | j'
  · cases u
    rcases k with u | k'
    · cases u; exact absurd rfl hjk
    · rcases k' with u | b
      · cases u; simp [tentL1, Fin.sum_univ_four]
      · simp [tentL1, Fin.sum_univ_four]
  · rcases j' with u | a
    · cases u
      rcases k with u | k'
      · cases u; simp [tentL1, Fin.sum_univ_four]
      · rcases k' with u | b
        · cases u; exact absurd rfl hjk
        · simp [tentL1, Fin.sum_univ_four]
    · rcases k with u | k'
      · cases u; simp [tentL1, Fin.sum_univ_four]
      · rcases k' with u | b
        · cases u; simp [tentL1, Fin.sum_univ_four]
        · have hab : a ≠ b := fun h => hjk (by simp [h])
          simp [tentL1, hab, hab.symm]
          refine Finset.sum_eq_zero ?_
          intro x _
          by_cases hxb : x = b
          · subst hxb; simp [hab.symm]
          · simp [hxb]

lemma tentL1_col_sq_le_on {α : Type} [Fintype α] [DecidableEq α]
    (c t : ℝ) {S : Finset (MaxHidden α)}
    (hS : IAdmissible (tentL1 c t α) S) (j : MaxMid α) :
    ∑ i ∈ S, ((tentL1 c t α).W i j) ^ 2 ≤ 1 + c ^ 2 := by
  classical
  rcases j with u | j'
  · cases u
    let f : MaxHidden α → ℝ := fun i => ((tentL1 c t α).W i (Sum.inl ())) ^ 2
    have hf : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
    have hsubset : ∑ i ∈ S, f i ≤ ∑ i, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hf i)
    have hfull := tentL1_full_col_sq c t (Sum.inl () : MaxMid α)
    change ∑ i ∈ S, f i ≤ 1 + c ^ 2
    refine hsubset.trans ?_
    rw [show (∑ i, f i) = ∑ i, ((tentL1 c t α).W i (Sum.inl ())) ^ 2 by rfl, hfull]
    norm_num
    positivity
  · rcases j' with u | a
    · cases u
      let f : MaxHidden α → ℝ := fun i => ((tentL1 c t α).W i (Sum.inr (Sum.inl ()))) ^ 2
      have hf : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
      have hnot : ¬ (Sum.inl (2 : Fin 4) ∈ S ∧ Sum.inl (3 : Fin 4) ∈ S) :=
        IAdmissible.not_mem_pair (tentL1 c t α) hS
          (i := (Sum.inl (2 : Fin 4) : MaxHidden α))
          (j := (Sum.inl (3 : Fin 4) : MaxHidden α))
          (by simp)
          (tentL1_rows23_opposite (α := α) c t).1
          (tentL1_rows23_opposite (α := α) c t).2
      have hle := sum_le_total_sub_min f hf
        (a := (Sum.inl (2 : Fin 4) : MaxHidden α))
        (b := (Sum.inl (3 : Fin 4) : MaxHidden α)) (by simp) S hnot
      have hfull := tentL1_full_col_sq c t (Sum.inr (Sum.inl ()) : MaxMid α)
      have hmin : min (f (Sum.inl (2 : Fin 4))) (f (Sum.inl (3 : Fin 4))) = c ^ 2 := by
        simp [f, tentL1, Fin.sum_univ_four]
      change ∑ i ∈ S, f i ≤ 1 + c ^ 2
      calc
        ∑ i ∈ S, f i ≤
            ∑ i, f i -
              min (((tentL1 c t α).W (Sum.inl (2 : Fin 4)) (Sum.inr (Sum.inl ()))) ^ 2)
                (((tentL1 c t α).W (Sum.inl (3 : Fin 4)) (Sum.inr (Sum.inl ()))) ^ 2) := hle
        _ = 1 + c ^ 2 := by rw [hfull, hmin]; ring
    · let f : MaxHidden α → ℝ := fun i => ((tentL1 c t α).W i (Sum.inr (Sum.inr a))) ^ 2
      have hf : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
      have hsubset : ∑ i ∈ S, f i ≤ ∑ i, f i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hf i)
      have hfull := tentL1_full_col_sq c t (Sum.inr (Sum.inr a) : MaxMid α)
      change ∑ i ∈ S, f i ≤ 1 + c ^ 2
      refine hsubset.trans ?_
      rw [show (∑ i, f i) = ∑ i, ((tentL1 c t α).W i (Sum.inr (Sum.inr a))) ^ 2 by rfl, hfull]
      nlinarith [sq_nonneg c]

lemma tentL1_boundOn {α : Type} [Fintype α] [DecidableEq α]
    (c t : ℝ) (prev : Finset (Finset (MaxMid α))) :
    IBoundOn (tentL1 c t α) prev (Real.sqrt (1 + c ^ 2)) := by
  intro S T hS hT
  refine iSubmatrixNorm_le_of_col_orth_on_ST (tentL1 c t α) S T
    (Real.sqrt_nonneg _) ?_ ?_
  · intro j _ k _ hjk
    exact tentL1_dot_zero_on c t S hjk
  · intro j _
    rw [Real.sq_sqrt (by positivity)]
    exact tentL1_col_sq_le_on c t hS j

lemma tentL2_dot_zero_on {α : Type} [Fintype α] [DecidableEq α]
    (c h : ℝ) (T : Finset (MaxHidden α)) {i j : MaxMid (Unit ⊕ α)} (hij : i ≠ j) :
    ∑ a ∈ T, (tentL2 c h α).W i a * (tentL2 c h α).W j a = 0 := by
  classical
  rw [sum_restricted_eq_indicator, sum_MaxHidden]
  rcases i with u | i'
  · cases u
    rcases j with u | j'
    · cases u; exact absurd rfl hij
    · rcases j' with u | j''
      · cases u; simp [tentL2, Fin.sum_univ_four]
      · rcases j'' with u | b
        · cases u; simp [tentL2, Fin.sum_univ_four]
        · simp [tentL2, Fin.sum_univ_four]
  · rcases i' with u | i''
    · cases u
      rcases j with u | j'
      · cases u; simp [tentL2, Fin.sum_univ_four]
      · rcases j' with u | j''
        · cases u; exact absurd rfl hij
        · rcases j'' with u | b
          · cases u; simp [tentL2, Fin.sum_univ_four]
          · simp [tentL2, Fin.sum_univ_four]
    · rcases i'' with u | a
      · cases u
        rcases j with u | j'
        · cases u; simp [tentL2, Fin.sum_univ_four]
        · rcases j' with u | j''
          · cases u; simp [tentL2, Fin.sum_univ_four]
          · rcases j'' with u | b
            · cases u; exact absurd rfl hij
            · simp [tentL2, Fin.sum_univ_four]
      · rcases j with u | j'
        · cases u; simp [tentL2]
        · rcases j' with u | j''
          · cases u; simp [tentL2]
          · rcases j'' with u | b
            · cases u; simp [tentL2, Fin.sum_univ_four]
            · have hab : a ≠ b := fun hk => hij (by simp [hk])
              simp [tentL2, hab]
              refine Finset.sum_eq_zero ?_
              intro x _
              by_cases hxb : b = x
              · subst hxb; simp [hab]
              · simp [hxb]

lemma tentL2_full_row_sq {α : Type} [Fintype α] [DecidableEq α]
    (c h : ℝ) (i : MaxMid (Unit ⊕ α)) :
    ∑ a : MaxHidden α, ((tentL2 c h α).W i a) ^ 2 =
      match i with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl _) => 2
      | Sum.inr (Sum.inr (Sum.inl _)) => 1
      | Sum.inr (Sum.inr (Sum.inr _)) => 1 := by
  classical
  rw [sum_MaxHidden]
  rcases i with u | i'
  · cases u; simp [tentL2, Fin.sum_univ_four]
  · rcases i' with u | i''
    · cases u; simp [tentL2, Fin.sum_univ_four]; norm_num
    · rcases i'' with u | a
      · cases u; simp [tentL2, Fin.sum_univ_four]
      · simp [tentL2, Fin.sum_univ_four]

lemma tentL2_row_sq_le_on {α : Type} [Fintype α] [DecidableEq α]
    (c h : ℝ) {T : Finset (MaxHidden α)}
    (hT : IAdmissible (tentL1 c t α) T) (i : MaxMid (Unit ⊕ α)) :
    ∑ a ∈ T, ((tentL2 c h α).W i a) ^ 2 ≤ 1 := by
  classical
  rcases i with u | i'
  · cases u
    let f : MaxHidden α → ℝ := fun a => ((tentL2 c h α).W (Sum.inl ()) a) ^ 2
    have hf : ∀ a, 0 ≤ f a := fun a => sq_nonneg _
    have hsubset : ∑ a ∈ T, f a ≤ ∑ a, f a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun a _ _ => hf a)
    have hfull := tentL2_full_row_sq c h (Sum.inl () : MaxMid (Unit ⊕ α))
    change ∑ a ∈ T, f a ≤ 1
    refine hsubset.trans ?_
    rw [show (∑ a, f a) = ∑ a, ((tentL2 c h α).W (Sum.inl ()) a) ^ 2 by rfl, hfull]
  · rcases i' with u | i''
    · cases u
      let f : MaxHidden α → ℝ := fun a => ((tentL2 c h α).W (Sum.inr (Sum.inl ())) a) ^ 2
      have hf : ∀ a, 0 ≤ f a := fun a => sq_nonneg _
      have hnot : ¬ (Sum.inl (2 : Fin 4) ∈ T ∧ Sum.inl (3 : Fin 4) ∈ T) :=
        IAdmissible.not_mem_pair (tentL1 c t α) hT
          (i := (Sum.inl (2 : Fin 4) : MaxHidden α))
          (j := (Sum.inl (3 : Fin 4) : MaxHidden α))
          (by simp)
          (tentL1_rows23_opposite (α := α) c t).1
          (tentL1_rows23_opposite (α := α) c t).2
      have hle := sum_le_total_sub_min f hf
        (a := (Sum.inl (2 : Fin 4) : MaxHidden α))
        (b := (Sum.inl (3 : Fin 4) : MaxHidden α)) (by simp) T hnot
      have hfull := tentL2_full_row_sq c h (Sum.inr (Sum.inl ()) : MaxMid (Unit ⊕ α))
      have hmin : min (f (Sum.inl (2 : Fin 4))) (f (Sum.inl (3 : Fin 4))) = 1 := by
        simp [f, tentL2, Fin.sum_univ_four]
      change ∑ a ∈ T, f a ≤ 1
      calc
        ∑ a ∈ T, f a ≤
            ∑ a, f a -
              min (((tentL2 c h α).W (Sum.inr (Sum.inl ())) (Sum.inl (2 : Fin 4))) ^ 2)
                (((tentL2 c h α).W (Sum.inr (Sum.inl ())) (Sum.inl (3 : Fin 4))) ^ 2) := hle
        _ = 1 := by rw [hfull, hmin]; norm_num
    · rcases i'' with u | a
      · cases u
        let f : MaxHidden α → ℝ := fun x => ((tentL2 c h α).W (Sum.inr (Sum.inr (Sum.inl ()))) x) ^ 2
        have hf : ∀ x, 0 ≤ f x := fun x => sq_nonneg _
        have hsubset : ∑ x ∈ T, f x ≤ ∑ x, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun x _ _ => hf x)
        have hfull := tentL2_full_row_sq c h (Sum.inr (Sum.inr (Sum.inl ())) : MaxMid (Unit ⊕ α))
        change ∑ x ∈ T, f x ≤ 1
        refine hsubset.trans ?_
        rw [show (∑ x, f x) = ∑ x, ((tentL2 c h α).W (Sum.inr (Sum.inr (Sum.inl ()))) x) ^ 2 by rfl, hfull]
      · let f : MaxHidden α → ℝ := fun x => ((tentL2 c h α).W (Sum.inr (Sum.inr (Sum.inr a))) x) ^ 2
        have hf : ∀ x, 0 ≤ f x := fun x => sq_nonneg _
        have hsubset : ∑ x ∈ T, f x ≤ ∑ x, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun x _ _ => hf x)
        have hfull := tentL2_full_row_sq c h (Sum.inr (Sum.inr (Sum.inr a)) : MaxMid (Unit ⊕ α))
        change ∑ x ∈ T, f x ≤ 1
        refine hsubset.trans ?_
        rw [show (∑ x, f x) = ∑ x, ((tentL2 c h α).W (Sum.inr (Sum.inr (Sum.inr a))) x) ^ 2 by rfl, hfull]

lemma tentL2_boundOn {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) :
    IBoundOn (tentL2 c h α) (iAdmissibleSets (tentL1 c t α)) 1 := by
  intro S T hS hT
  have hTadm : IAdmissible (tentL1 c t α) T := (mem_iAdmissibleSets _ T).mp hT
  exact iSubmatrixNorm_le_of_row_orth_on_T (tentL2 c h α) S T (by norm_num)
    (fun i _ j _ hij => tentL2_dot_zero_on c h T hij)
    (fun i _ => by simpa using tentL2_row_sq_le_on c h hTadm i)

/-! ## One-sided vector reset bounds -/

lemma vecResetL1_full_col_sq {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ) (j : VecState ι α) :
    ∑ i : ResetHidden ι α, ((vecResetL1 R β).W i j) ^ 2 =
      match j with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl _) => 1 + (Rstar R) ^ 2
      | Sum.inr (Sum.inr _) => 1 := by
  classical
  rw [sum_ResetHidden]
  rcases j with u | j'
  · cases u; simp [vecResetL1]
  · rcases j' with a | c
    · simp [vecResetL1]
    · simp [vecResetL1]

lemma vecResetL1_dot_zero_on {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ) (S : Finset (ResetHidden ι α))
    {j k : VecState ι α} (hjk : j ≠ k) :
    ∑ i ∈ S, (vecResetL1 R β).W i j * (vecResetL1 R β).W i k = 0 := by
  classical
  apply sum_restricted_mul_zero S
  intro i
  rcases j with u | j'
  · cases u
    rcases k with u | k'
    · cases u; exact absurd rfl hjk
    · rcases k' with b | c
      · rcases i with _ | i'
        · simp [vecResetL1]
        · rcases i' with l | i''
          · simp [vecResetL1]
          · rcases i'' with l | a
            · simp [vecResetL1]
            · simp [vecResetL1]
      · rcases i with _ | i'
        · simp [vecResetL1]
        · rcases i' with l | i''
          · simp [vecResetL1]
          · rcases i'' with l | a
            · simp [vecResetL1]
            · simp [vecResetL1]
  · rcases j' with a | c
    · rcases k with u | k'
      · cases u
        rcases i with _ | i'
        · simp [vecResetL1]
        · rcases i' with l | i''
          · simp [vecResetL1]
          · rcases i'' with l | d
            · simp [vecResetL1]
            · simp [vecResetL1]
      · rcases k' with b | d
        · by_cases hab : a = b
          · subst hab; exact absurd rfl hjk
          · rcases i with _ | i'
            · simp [vecResetL1]
            · rcases i' with l | i''
              · by_cases hla : l = a
                · subst hla; simp [vecResetL1, hab]
                · simp [vecResetL1, hla]
              · rcases i'' with l | d
                · by_cases hla : l = a
                  · subst hla; simp [vecResetL1, hab]
                  · simp [vecResetL1, hla]
                · simp [vecResetL1]
        · rcases i with _ | i'
          · simp [vecResetL1]
          · rcases i' with l | i''
            · simp [vecResetL1]
            · rcases i'' with l | d
              · simp [vecResetL1]
              · simp [vecResetL1]
    · rcases k with u | k'
      · cases u
        rcases i with _ | i'
        · simp [vecResetL1]
        · rcases i' with l | i''
          · simp [vecResetL1]
          · rcases i'' with l | a
            · simp [vecResetL1]
            · simp [vecResetL1]
      · rcases k' with b | d
        · rcases i with _ | i'
          · simp [vecResetL1]
          · rcases i' with l | i''
            · simp [vecResetL1]
            · rcases i'' with l | a
              · simp [vecResetL1]
              · simp [vecResetL1]
        · have hcd : c ≠ d := fun h => hjk (by simp [h])
          rcases i with _ | i'
          · simp [vecResetL1]
          · rcases i' with l | i''
            · simp [vecResetL1]
            · rcases i'' with l | a
              · simp [vecResetL1]
              · by_cases hac : a = c
                · subst hac; simp [vecResetL1, hcd]
                · simp [vecResetL1, hac]

lemma vecResetL1_boundOn {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (prev : Finset (Finset (VecState ι α))) :
    IBoundOn (vecResetL1 R β) prev (Real.sqrt (1 + (Rstar R) ^ 2)) := by
  classical
  intro S T hS hT
  refine iSubmatrixNorm_le_of_col_orth_on_ST (vecResetL1 R β) S T
    (Real.sqrt_nonneg _) ?_ ?_
  · intro j _ k _ hjk
    exact vecResetL1_dot_zero_on R β S hjk
  · intro j _
    rw [Real.sq_sqrt (by positivity)]
    let f : ResetHidden ι α → ℝ := fun i => ((vecResetL1 R β).W i j) ^ 2
    have hf : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
    have hsubset : ∑ i ∈ S, f i ≤ ∑ i, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hf i)
    have hfull := vecResetL1_full_col_sq R β j
    change ∑ i ∈ S, f i ≤ 1 + (Rstar R) ^ 2
    refine hsubset.trans ?_
    rw [show (∑ i, f i) = ∑ i, ((vecResetL1 R β).W i j) ^ 2 by rfl, hfull]
    rcases j with u | j'
    · cases u; nlinarith [sq_nonneg (Rstar R)]
    · rcases j' with a | c
      · simp
      · nlinarith [sq_nonneg (Rstar R)]

lemma vecResetL2_full_row_sq {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ) (i : ResetMid ι α) :
    ∑ a : ResetHidden ι α, ((vecResetL2 R β).W i a) ^ 2 ≤ 1 := by
  classical
  rw [sum_ResetHidden]
  rcases i with u | i'
  · cases u; simp [vecResetL2]
  · rcases i' with u | i''
    · cases u
      by_cases hR : Rstar R = 0
      · simp [vecResetL2, hR]
      · have hsum : ∑ j : ι, (R j / Rstar R) ^ 2 = 1 := by
          have hden : (Rstar R) ^ 2 ≠ 0 := pow_ne_zero 2 hR
          calc
            ∑ j : ι, (R j / Rstar R) ^ 2 = ∑ j : ι, (R j) ^ 2 / (Rstar R) ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
            _ = (∑ j : ι, (R j) ^ 2) / (Rstar R) ^ 2 := by rw [Finset.sum_div]
            _ = 1 := by rw [← Rstar_sq R, div_self hden]
        simp [vecResetL2, hR, hsum]
    · rcases i'' with j | a
      · simp [vecResetL2]
      · simp [vecResetL2]

lemma vecResetL2_dot_zero {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    {i j : ResetMid ι α} (hij : i ≠ j) :
    ∑ a : ResetHidden ι α, (vecResetL2 R β).W i a * (vecResetL2 R β).W j a = 0 := by
  classical
  rw [sum_ResetHidden]
  rcases i with u | i'
  · cases u
    rcases j with u | j'
    · cases u; exact absurd rfl hij
    · rcases j' with u | j''
      · cases u; simp [vecResetL2]
      · rcases j'' with b | c
        · simp [vecResetL2]
        · simp [vecResetL2]
  · rcases i' with u | i''
    · cases u
      rcases j with u | j'
      · cases u; simp [vecResetL2]
      · rcases j' with u | j''
        · cases u; exact absurd rfl hij
        · rcases j'' with b | c
          · simp [vecResetL2]
          · simp [vecResetL2]
    · rcases i'' with a | c
      · rcases j with u | j'
        · cases u; simp [vecResetL2]
        · rcases j' with u | j''
          · cases u; simp [vecResetL2]
          · rcases j'' with b | d
            · by_cases hab : a = b
              · subst hab; exact absurd rfl hij
              · simp [vecResetL2, hab]
            · simp [vecResetL2]
      · rcases j with u | j'
        · cases u; simp [vecResetL2]
        · rcases j' with u | j''
          · cases u; simp [vecResetL2]
          · rcases j'' with b | d
            · simp [vecResetL2]
            · have hcd : c ≠ d := fun h => hij (by simp [h])
              simp [vecResetL2, hcd]

lemma vecResetL2_boundOn {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (prev : Finset (Finset (ResetHidden ι α))) :
    IBoundOn (vecResetL2 R β) prev 1 := by
  exact IBoundOn.of_full_row_orth (vecResetL2 R β) prev (by norm_num)
    (fun i j hij => vecResetL2_dot_zero R β hij)
    (fun i => by simpa using vecResetL2_full_row_sq R β i)

/-! ## Masked tent-insertion bounds -/

lemma maskedL1_rows23_opposite {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (c t : ℝ) (M β : ι → ℝ) :
    (maskedL1 (ι := ι) (α := α) c t M β).W (Sum.inl (2 : Fin 4)) =
        -(maskedL1 (ι := ι) (α := α) c t M β).W (Sum.inl (3 : Fin 4)) ∧
      (maskedL1 (ι := ι) (α := α) c t M β).b (Sum.inl (2 : Fin 4)) =
        -(maskedL1 (ι := ι) (α := α) c t M β).b (Sum.inl (3 : Fin 4)) := by
  constructor
  · funext inp
    rcases inp with u | inp'
    · cases u; simp [maskedL1]
    · rcases inp' with u | inp''
      · cases u; simp [maskedL1]
      · rcases inp'' with j | a
        · simp [maskedL1]
        · simp [maskedL1]
  · simp [maskedL1]

lemma maskedL1_full_col_sq {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t : ℝ) (M β : ι → ℝ) (j : MaxMid (ι ⊕ α)) :
    ∑ i : MaskHidden ι α, ((maskedL1 c t M β).W i j) ^ 2 =
      match j with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl _) => 1 + 2 * (MaskR c M) ^ 2
      | Sum.inr (Sum.inr (Sum.inl _)) => 1 + (MaskR c M) ^ 2
      | Sum.inr (Sum.inr (Sum.inr _)) => 1 := by
  classical
  rw [sum_MaskHidden]
  rcases j with u | j'
  · cases u; simp [maskedL1, Fin.sum_univ_four]
  · rcases j' with u | j''
    · cases u
      simp [maskedL1, Fin.sum_univ_four]
      ring
    · rcases j'' with a | c'
      · simp [maskedL1, Fin.sum_univ_four]
      · simp [maskedL1, Fin.sum_univ_four]

lemma maskedL1_dot_zero_on {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t : ℝ) (M β : ι → ℝ)
    (S : Finset (MaskHidden ι α)) {j k : MaxMid (ι ⊕ α)} (hjk : j ≠ k) :
    ∑ i ∈ S, (maskedL1 c t M β).W i j * (maskedL1 c t M β).W i k = 0 := by
  classical
  apply sum_restricted_mul_zero S
  intro i
  rcases j with u | j'
  · cases u
    rcases k with u | k'
    · cases u; exact absurd rfl hjk
    · rcases k' with u | k''
      · cases u
        rcases i with h | i'
        · fin_cases h <;> simp [maskedL1]
        · rcases i' with l | i''
          · simp [maskedL1]
          · rcases i'' with l | a
            · simp [maskedL1]
            · simp [maskedL1]
      · rcases k'' with b | d
        · rcases i with h | i'
          · fin_cases h <;> simp [maskedL1]
          · rcases i' with l | i''
            · simp [maskedL1]
            · rcases i'' with l | a
              · simp [maskedL1]
              · simp [maskedL1]
        · rcases i with h | i'
          · fin_cases h <;> simp [maskedL1]
          · rcases i' with l | i''
            · simp [maskedL1]
            · rcases i'' with l | a
              · simp [maskedL1]
              · simp [maskedL1]
  · rcases j' with u | j''
    · cases u
      rcases k with u | k'
      · cases u
        rcases i with h | i'
        · fin_cases h <;> simp [maskedL1]
        · rcases i' with l | i''
          · simp [maskedL1]
          · rcases i'' with l | a
            · simp [maskedL1]
            · simp [maskedL1]
      · rcases k' with u | k''
        · cases u; exact absurd rfl hjk
        · rcases k'' with b | d
          · rcases i with h | i'
            · fin_cases h <;> simp [maskedL1]
            · rcases i' with l | i''
              · simp [maskedL1]
              · rcases i'' with l | a
                · simp [maskedL1]
                · simp [maskedL1]
          · rcases i with h | i'
            · fin_cases h <;> simp [maskedL1]
            · rcases i' with l | i''
              · simp [maskedL1]
              · rcases i'' with l | a
                · simp [maskedL1]
                · simp [maskedL1]
    · rcases j'' with a | c
      · rcases k with u | k'
        · cases u
          rcases i with h | i'
          · fin_cases h <;> simp [maskedL1]
          · rcases i' with l | i''
            · simp [maskedL1]
            · rcases i'' with l | b
              · simp [maskedL1]
              · simp [maskedL1]
        · rcases k' with u | k''
          · cases u
            rcases i with h | i'
            · fin_cases h <;> simp [maskedL1]
            · rcases i' with l | i''
              · simp [maskedL1]
              · rcases i'' with l | b
                · simp [maskedL1]
                · simp [maskedL1]
          · rcases k'' with b | d
            · by_cases hab : a = b
              · subst hab; exact absurd rfl hjk
              · rcases i with h | i'
                · fin_cases h <;> simp [maskedL1, hab]
                · rcases i' with l | i''
                  · by_cases hla : l = a
                    · subst hla; simp [maskedL1, hab]
                    · simp [maskedL1, hla]
                  · rcases i'' with l | e
                    · by_cases hla : l = a
                      · subst hla; simp [maskedL1, hab]
                      · simp [maskedL1, hla]
                    · simp [maskedL1]
            · rcases i with h | i'
              · fin_cases h <;> simp [maskedL1]
              · rcases i' with l | i''
                · simp [maskedL1]
                · rcases i'' with l | e
                  · simp [maskedL1]
                  · simp [maskedL1]
      · rcases k with u | k'
        · cases u
          rcases i with h | i'
          · fin_cases h <;> simp [maskedL1]
          · rcases i' with l | i''
            · simp [maskedL1]
            · rcases i'' with l | b
              · simp [maskedL1]
              · simp [maskedL1]
        · rcases k' with u | k''
          · cases u
            rcases i with h | i'
            · fin_cases h <;> simp [maskedL1]
            · rcases i' with l | i''
              · simp [maskedL1]
              · rcases i'' with l | b
                · simp [maskedL1]
                · simp [maskedL1]
          · rcases k'' with b | d
            · rcases i with h | i'
              · fin_cases h <;> simp [maskedL1]
              · rcases i' with l | i''
                · simp [maskedL1]
                · rcases i'' with l | e
                  · simp [maskedL1]
                  · simp [maskedL1]
            · have hcd : c ≠ d := fun h => hjk (by simp [h])
              rcases i with h | i'
              · fin_cases h <;> simp [maskedL1]
              · rcases i' with l | i''
                · simp [maskedL1]
                · rcases i'' with l | e
                  · simp [maskedL1]
                  · by_cases hec : e = c
                    · subst hec; simp [maskedL1, hcd]
                    · simp [maskedL1, hec]

lemma maskedL1_col_sq_le_on {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t : ℝ) (M β : ι → ℝ)
    {S : Finset (MaskHidden ι α)}
    (hS : IAdmissible (maskedL1 c t M β) S) (j : MaxMid (ι ⊕ α)) :
    ∑ i ∈ S, ((maskedL1 c t M β).W i j) ^ 2 ≤ 1 + (MaskR c M) ^ 2 := by
  classical
  rcases j with u | j'
  · cases u
    let f : MaskHidden ι α → ℝ := fun i => ((maskedL1 c t M β).W i (Sum.inl ())) ^ 2
    have hf : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
    have hsubset : ∑ i ∈ S, f i ≤ ∑ i, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hf i)
    have hfull := maskedL1_full_col_sq c t M β (Sum.inl () : MaxMid (ι ⊕ α))
    change ∑ i ∈ S, f i ≤ 1 + (MaskR c M) ^ 2
    refine hsubset.trans ?_
    rw [show (∑ i, f i) = ∑ i, ((maskedL1 c t M β).W i (Sum.inl ())) ^ 2 by rfl, hfull]
    nlinarith [sq_nonneg (MaskR c M)]
  · rcases j' with u | j''
    · cases u
      let f : MaskHidden ι α → ℝ :=
        fun i => ((maskedL1 c t M β).W i (Sum.inr (Sum.inl ()))) ^ 2
      have hf : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
      have hnot : ¬ ((Sum.inl (2 : Fin 4) : MaskHidden ι α) ∈ S ∧
          (Sum.inl (3 : Fin 4) : MaskHidden ι α) ∈ S) :=
        IAdmissible.not_mem_pair (maskedL1 c t M β) hS
          (i := (Sum.inl (2 : Fin 4) : MaskHidden ι α))
          (j := (Sum.inl (3 : Fin 4) : MaskHidden ι α)) (by simp)
          (maskedL1_rows23_opposite c t M β).1
          (maskedL1_rows23_opposite c t M β).2
      have hle := sum_le_total_sub_min f hf
        (a := (Sum.inl (2 : Fin 4) : MaskHidden ι α))
        (b := (Sum.inl (3 : Fin 4) : MaskHidden ι α)) (by simp) S hnot
      have hfull := maskedL1_full_col_sq c t M β (Sum.inr (Sum.inl ()) : MaxMid (ι ⊕ α))
      have hmin : min (f (Sum.inl (2 : Fin 4))) (f (Sum.inl (3 : Fin 4))) =
          (MaskR c M) ^ 2 := by
        simp [f, maskedL1, Fin.sum_univ_four]
      change ∑ i ∈ S, f i ≤ 1 + (MaskR c M) ^ 2
      calc
        ∑ i ∈ S, f i ≤ ∑ i, f i -
            min (((maskedL1 c t M β).W (Sum.inl (2 : Fin 4)) (Sum.inr (Sum.inl ()))) ^ 2)
              (((maskedL1 c t M β).W (Sum.inl (3 : Fin 4)) (Sum.inr (Sum.inl ()))) ^ 2) := hle
        _ = 1 + (MaskR c M) ^ 2 := by rw [hfull, hmin]; ring
    · rcases j'' with a | d
      · let f : MaskHidden ι α → ℝ :=
          fun i => ((maskedL1 c t M β).W i (Sum.inr (Sum.inr (Sum.inl a)))) ^ 2
        have hf : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
        have hsubset : ∑ i ∈ S, f i ≤ ∑ i, f i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hf i)
        have hfull := maskedL1_full_col_sq c t M β
          (Sum.inr (Sum.inr (Sum.inl a)) : MaxMid (ι ⊕ α))
        change ∑ i ∈ S, f i ≤ 1 + (MaskR c M) ^ 2
        refine hsubset.trans ?_
        rw [show (∑ i, f i) =
          ∑ i, ((maskedL1 c t M β).W i (Sum.inr (Sum.inr (Sum.inl a)))) ^ 2 by rfl, hfull]
      · let f : MaskHidden ι α → ℝ :=
          fun i => ((maskedL1 c t M β).W i (Sum.inr (Sum.inr (Sum.inr d)))) ^ 2
        have hf : ∀ i, 0 ≤ f i := fun i => sq_nonneg _
        have hsubset : ∑ i ∈ S, f i ≤ ∑ i, f i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hf i)
        have hfull := maskedL1_full_col_sq c t M β
          (Sum.inr (Sum.inr (Sum.inr d)) : MaxMid (ι ⊕ α))
        change ∑ i ∈ S, f i ≤ 1 + (MaskR c M) ^ 2
        refine hsubset.trans ?_
        rw [show (∑ i, f i) =
          ∑ i, ((maskedL1 c t M β).W i (Sum.inr (Sum.inr (Sum.inr d)))) ^ 2 by rfl, hfull]
        nlinarith [sq_nonneg (MaskR c M)]

lemma maskedL1_boundOn {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t : ℝ) (M β : ι → ℝ)
    (prev : Finset (Finset (MaxMid (ι ⊕ α)))) :
    IBoundOn (maskedL1 c t M β) prev (Real.sqrt (1 + (MaskR c M) ^ 2)) := by
  intro S T hS hT
  refine iSubmatrixNorm_le_of_col_orth_on_ST (maskedL1 c t M β) S T
    (Real.sqrt_nonneg _) ?_ ?_
  · intro j _ k _ hjk
    exact maskedL1_dot_zero_on c t M β S hjk
  · intro j _
    rw [Real.sq_sqrt (by positivity)]
    exact maskedL1_col_sq_le_on c t M β hS j

lemma maskedL2_q_full_row_sq {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c h : ℝ) (M : ι → ℝ) (hR : MaskR c M ≠ 0) :
    ∑ a : MaskHidden ι α,
        ((maskedL2 c h M).W (Sum.inr (Sum.inl ()) : MaskMid ι α) a) ^ 2 =
      (2 * c ^ 2 + ∑ j, (M j) ^ 2) / (MaskR c M) ^ 2 := by
  classical
  rw [sum_MaskHidden]
  simp [maskedL2, hR, Fin.sum_univ_four]
  rw [show (∑ j : ι, (M j / MaskR c M) ^ 2) =
      (∑ j : ι, (M j) ^ 2) / (MaskR c M) ^ 2 from sum_sq_div_eq M (MaskR c M)]
  ring

lemma maskedL2_row_sq_le_on {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    {T : Finset (MaskHidden ι α)}
    (hT : IAdmissible (maskedL1 c t M β) T) (r : MaskMid ι α) :
    ∑ a ∈ T, ((maskedL2 c h M).W r a) ^ 2 ≤ 1 := by
  classical
  rcases r with u | r'
  · cases u
    let f : MaskHidden ι α → ℝ :=
      fun a => ((maskedL2 c h M).W (Sum.inl () : MaskMid ι α) a) ^ 2
    have hf : ∀ a, 0 ≤ f a := fun a => sq_nonneg _
    have hsubset : ∑ a ∈ T, f a ≤ ∑ a, f a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun a _ _ => hf a)
    have hfull : ∑ a : MaskHidden ι α,
        ((maskedL2 c h M).W (Sum.inl () : MaskMid ι α) a) ^ 2 = 1 := by
      rw [sum_MaskHidden]
      simp [maskedL2, Fin.sum_univ_four]
    change ∑ a ∈ T, f a ≤ 1
    exact hsubset.trans (le_of_eq hfull)
  · rcases r' with u | r''
    · cases u
      let f : MaskHidden ι α → ℝ :=
        fun a => ((maskedL2 c h M).W (Sum.inr (Sum.inl ()) : MaskMid ι α) a) ^ 2
      have hf : ∀ a, 0 ≤ f a := fun a => sq_nonneg _
      by_cases hR : MaskR c M = 0
      · have hzero : ∀ a, f a = 0 := by
          intro a
          rcases a with k | a'
          · fin_cases k <;> simp [f, maskedL2, hR]
          · rcases a' with l | a''
            · simp [f, maskedL2, hR]
            · rcases a'' with l | c
              · simp [f, maskedL2, hR]
              · simp [f, maskedL2, hR]
        have hsum : ∑ a ∈ T, f a = 0 := Finset.sum_eq_zero (fun a _ => hzero a)
        rw [hsum]
        norm_num
      · have hnot : ¬ ((Sum.inl (2 : Fin 4) : MaskHidden ι α) ∈ T ∧
            (Sum.inl (3 : Fin 4) : MaskHidden ι α) ∈ T) :=
          IAdmissible.not_mem_pair (maskedL1 c t M β) hT
            (i := (Sum.inl (2 : Fin 4) : MaskHidden ι α))
            (j := (Sum.inl (3 : Fin 4) : MaskHidden ι α)) (by simp)
            (maskedL1_rows23_opposite c t M β).1
            (maskedL1_rows23_opposite c t M β).2
        have hle := sum_le_total_sub_min f hf
          (a := (Sum.inl (2 : Fin 4) : MaskHidden ι α))
          (b := (Sum.inl (3 : Fin 4) : MaskHidden ι α)) (by simp) T hnot
        have hfull := maskedL2_q_full_row_sq (ι := ι) (α := α) c h M hR
        have hmin : min (f (Sum.inl (2 : Fin 4))) (f (Sum.inl (3 : Fin 4))) =
            c ^ 2 / (MaskR c M) ^ 2 := by
          simp [f, maskedL2, hR, Fin.sum_univ_four]
          ring
        change ∑ a ∈ T, f a ≤ 1
        calc
          ∑ a ∈ T, f a ≤ ∑ a, f a -
              min (((maskedL2 c h M).W (Sum.inr (Sum.inl ()) : MaskMid ι α)
                    (Sum.inl (2 : Fin 4))) ^ 2)
                (((maskedL2 c h M).W (Sum.inr (Sum.inl ()) : MaskMid ι α)
                    (Sum.inl (3 : Fin 4))) ^ 2) := hle
          _ = 1 := by
            rw [hfull, hmin]
            have hMR2 : (MaskR c M) ^ 2 = c ^ 2 + ∑ j, (M j) ^ 2 := MaskR_sq c M
            have hden : (MaskR c M) ^ 2 ≠ 0 := pow_ne_zero 2 hR
            field_simp [hden]
            rw [hMR2]
            ring
    · rcases r'' with u | r'''
      · cases u
        let f : MaskHidden ι α → ℝ :=
          fun a => ((maskedL2 c h M).W (Sum.inr (Sum.inr (Sum.inl ())) : MaskMid ι α) a) ^ 2
        have hf : ∀ a, 0 ≤ f a := fun a => sq_nonneg _
        have hsubset : ∑ a ∈ T, f a ≤ ∑ a, f a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun a _ _ => hf a)
        have hfull : ∑ a : MaskHidden ι α,
            ((maskedL2 c h M).W (Sum.inr (Sum.inr (Sum.inl ())) : MaskMid ι α) a) ^ 2 = 1 := by
          rw [sum_MaskHidden]
          simp [maskedL2, Fin.sum_univ_four]
        change ∑ a ∈ T, f a ≤ 1
        exact hsubset.trans (le_of_eq hfull)
      · rcases r''' with j | a
        · let f : MaskHidden ι α → ℝ :=
            fun x => ((maskedL2 c h M).W
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) : MaskMid ι α) x) ^ 2
          have hf : ∀ x, 0 ≤ f x := fun x => sq_nonneg _
          have hsubset : ∑ x ∈ T, f x ≤ ∑ x, f x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun x _ _ => hf x)
          have hfull : ∑ x : MaskHidden ι α,
              ((maskedL2 c h M).W
                (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) : MaskMid ι α) x) ^ 2 = 1 := by
            rw [sum_MaskHidden]
            simp [maskedL2, Fin.sum_univ_four]
          change ∑ x ∈ T, f x ≤ 1
          exact hsubset.trans (le_of_eq hfull)
        · let f : MaskHidden ι α → ℝ :=
            fun x => ((maskedL2 c h M).W
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))) : MaskMid ι α) x) ^ 2
          have hf : ∀ x, 0 ≤ f x := fun x => sq_nonneg _
          have hsubset : ∑ x ∈ T, f x ≤ ∑ x, f x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun x _ _ => hf x)
          have hfull : ∑ x : MaskHidden ι α,
              ((maskedL2 c h M).W
                (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))) : MaskMid ι α) x) ^ 2 = 1 := by
            rw [sum_MaskHidden]
            simp [maskedL2, Fin.sum_univ_four]
          change ∑ x ∈ T, f x ≤ 1
          exact hsubset.trans (le_of_eq hfull)

lemma maskedL2_dot_zero_on {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c h : ℝ) (M : ι → ℝ)
    (T : Finset (MaskHidden ι α)) {r s : MaskMid ι α} (hrs : r ≠ s) :
    ∑ a ∈ T, (maskedL2 c h M).W r a * (maskedL2 c h M).W s a = 0 := by
  classical
  rw [sum_restricted_eq_indicator, sum_MaskHidden]
  rcases r with u | r'
  · cases u
    rcases s with u | s'
    · cases u; exact absurd rfl hrs
    · rcases s' with u | s''
      · cases u; simp [maskedL2, Fin.sum_univ_four]
      · rcases s'' with u | s'''
        · cases u; simp [maskedL2, Fin.sum_univ_four]
        · rcases s''' with j | a
          · simp [maskedL2, Fin.sum_univ_four]
          · simp [maskedL2, Fin.sum_univ_four]
  · rcases r' with u | r''
    · cases u
      rcases s with u | s'
      · cases u; simp [maskedL2, Fin.sum_univ_four]
      · rcases s' with u | s''
        · cases u; exact absurd rfl hrs
        · rcases s'' with u | s'''
          · cases u; simp [maskedL2, Fin.sum_univ_four]
          · rcases s''' with j | a
            · simp [maskedL2, Fin.sum_univ_four]
            · simp [maskedL2, Fin.sum_univ_four]
    · rcases r'' with u | r'''
      · cases u
        rcases s with u | s'
        · cases u; simp [maskedL2, Fin.sum_univ_four]
        · rcases s' with u | s''
          · cases u; simp [maskedL2, Fin.sum_univ_four]
          · rcases s'' with u | s'''
            · cases u; exact absurd rfl hrs
            · rcases s''' with j | a
              · simp [maskedL2, Fin.sum_univ_four]
              · simp [maskedL2, Fin.sum_univ_four]
      · rcases r''' with j | a
        · rcases s with u | s'
          · cases u; simp [maskedL2, Fin.sum_univ_four]
          · rcases s' with u | s''
            · cases u; simp [maskedL2, Fin.sum_univ_four]
            · rcases s'' with u | s'''
              · cases u; simp [maskedL2, Fin.sum_univ_four]
              · rcases s''' with k | b
                · by_cases hjk : j = k
                  · subst hjk; exact absurd rfl hrs
                  · simp [maskedL2, hjk]
                    refine Finset.sum_eq_zero ?_
                    intro x _
                    by_cases hmem : Sum.inr (Sum.inl x) ∈ T
                    · simp [hmem]
                      by_cases hxj : x = j
                      · have hxk : x ≠ k := fun hxk => hjk (hxj.symm.trans hxk)
                        simp [hxj, hxk]
                        exact fun h => hjk h.symm
                      · exact fun _ => Ne.symm hxj
                    · simp [hmem]
                · simp [maskedL2, Fin.sum_univ_four]
        · rcases s with u | s'
          · cases u; simp [maskedL2, Fin.sum_univ_four]
          · rcases s' with u | s''
            · cases u; simp [maskedL2, Fin.sum_univ_four]
            · rcases s'' with u | s'''
              · cases u; simp [maskedL2, Fin.sum_univ_four]
              · rcases s''' with k | b
                · simp [maskedL2, Fin.sum_univ_four]
                · have hab : a ≠ b := fun hab => hrs (by simp [hab])
                  simp [maskedL2, hab, Fin.sum_univ_four]
                  refine Finset.sum_eq_zero ?_
                  intro x _
                  by_cases hmem : Sum.inr (Sum.inr (Sum.inr x)) ∈ T
                  · simp [hmem]
                    by_cases hxa : x = a
                    · subst hxa; exact fun hb => absurd hb hab.symm
                    · exact fun _ => Ne.symm hxa
                  · simp [hmem]

lemma maskedL2_boundOn {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ) :
    IBoundOn (maskedL2 (ι := ι) (α := α) c h M)
      (iAdmissibleSets (maskedL1 c t M β)) 1 := by
  intro S T hS hT
  have hTadm : IAdmissible (maskedL1 c t M β) T := (mem_iAdmissibleSets _ T).mp hT
  exact iSubmatrixNorm_le_of_row_orth_on_T (maskedL2 c h M) S T (by norm_num)
    (fun r _ s _ hrs => maskedL2_dot_zero_on c h M T hrs)
    (fun r _ => by simpa using maskedL2_row_sq_le_on c t h M β hTadm r)

/-! ## Composition of layer bounds -/

lemma matrix_l2_opNorm_mul_le {α β γ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix γ β ℝ) (B : Matrix β α ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  let fA : EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ γ :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  let fB : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B
  have hcomp : fA.comp fB =
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A * B)) := by
    ext x i
    simp only [ContinuousLinearMap.comp_apply, LinearEquiv.trans_apply,
      LinearMap.coe_toContinuousLinearMap', fA, fB, Matrix.toEuclideanLin_apply,
      WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec]
  calc
    ‖A * B‖ = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A * B)‖ :=
      (Matrix.l2_opNorm_def (A * B)).symm
    _ = ‖fA.comp fB‖ := by rw [← hcomp]
    _ ≤ ‖fA‖ * ‖fB‖ := ContinuousLinearMap.opNorm_comp_le fA fB
    _ = ‖A‖ * ‖B‖ := by
      rw [← Matrix.l2_opNorm_def A, ← Matrix.l2_opNorm_def B]

lemma iSubmatrixNorm_comp_le {α β γ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (L₂ : ILayer β γ) (L₁ : ILayer α β) (S : Finset γ) (T : Finset α)
    {g₂ g₁ : ℝ} (hg₂ : 0 ≤ g₂) (hg₁ : 0 ≤ g₁)
    (h₂ : iSubmatrixNorm L₂ S Finset.univ ≤ g₂)
    (h₁ : iSubmatrixNorm L₁ Finset.univ T ≤ g₁) :
    iSubmatrixNorm (ILayer.comp L₂ L₁) S T ≤ g₂ * g₁ := by
  classical
  let U := {k : β // k ∈ (Finset.univ : Finset β)}
  let A : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    (ILayer.comp L₂ L₁).W.submatrix (fun i => i.1) (fun j => j.1)
  let B : Matrix {i // i ∈ S} U ℝ :=
    L₂.W.submatrix (fun i => i.1) (fun k => k.1)
  let C : Matrix U {j // j ∈ T} ℝ :=
    L₁.W.submatrix (fun k => k.1) (fun j => j.1)
  have hA : A = B * C := by
    ext i j
    simp only [A, B, C, ILayer.comp, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Finset.sum_coe_sort (Finset.univ : Finset β)
      (fun k : β => L₂.W i.1 k * L₁.W k j.1)]
  have hB : ‖B‖ ≤ g₂ := by
    simpa [B, U, iSubmatrixNorm] using h₂
  have hC : ‖C‖ ≤ g₁ := by
    simpa [C, U, iSubmatrixNorm] using h₁
  have hmul := matrix_l2_opNorm_mul_le B C
  unfold iSubmatrixNorm
  rw [show (ILayer.comp L₂ L₁).W.submatrix
      (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1) = A by rfl, hA]
  exact hmul.trans (mul_le_mul hB hC (norm_nonneg C) hg₂)

lemma IAdmissible.of_comp {α β γ : Type} [Fintype α] [Fintype β]
    (L₂ : ILayer β γ) (L₁ : ILayer α β) {S : Finset γ}
    (hS : IAdmissible (ILayer.comp L₂ L₁) S) : IAdmissible L₂ S := by
  intro i hi j hj hij hneg
  apply hS i hi j hj hij
  constructor
  · funext a
    have hrow := congrFun hneg.1
    simp only [Pi.neg_apply] at hrow ⊢
    simp [ILayer.comp, Matrix.mul_apply, hrow, Finset.mul_sum, Finset.sum_neg_distrib]
  · simp [ILayer.comp, Matrix.mulVec, dotProduct, hneg.1, hneg.2, Finset.sum_neg_distrib]
    abel

end LipschitzNN
