import ScannerGadgets

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! ## Elementary max/min identities and full-row layer bounds -/

lemma max_eq_half_add_abs (a b : ℝ) : (a + b + |a - b|) / 2 = max a b := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

lemma min_eq_half_sub_abs (a b : ℝ) : (a + b - |a - b|) / 2 = min a b := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

lemma tentL2_univ_submatrix_le {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) (T : Finset (MaxHidden α))
    (hT : T ∈ iAdmissibleSets (tentL1 c t α)) :
    iSubmatrixNorm (tentL2 c h α) Finset.univ T ≤ 1 := by
  classical
  have hTadm : IAdmissible (tentL1 c t α) T := (mem_iAdmissibleSets _ T).mp hT
  exact iSubmatrixNorm_le_of_row_orth_on_T (tentL2 c h α) Finset.univ T (by norm_num)
    (fun i _ j _ hij => tentL2_dot_zero_on c h T hij)
    (fun i _ => by simpa using tentL2_row_sq_le_on c h hTadm i)

lemma vecResetL2_full_row_submatrix_le {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (S : Finset (ResetMid ι α)) (T : Finset (ResetHidden ι α)) :
    iSubmatrixNorm (vecResetL2 R β) S T ≤ 1 := by
  exact iSubmatrixNorm_le_of_full_row_orth (vecResetL2 R β) S T (by norm_num)
    (fun i j hij => vecResetL2_dot_zero R β hij)
    (fun i => by simpa using vecResetL2_full_row_sq R β i)

lemma maskedL2_univ_submatrix_le {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (T : Finset (MaskHidden ι α))
    (hT : T ∈ iAdmissibleSets (maskedL1 c t M β)) :
    iSubmatrixNorm (maskedL2 c h M) Finset.univ T ≤ 1 := by
  classical
  have hTadm : IAdmissible (maskedL1 c t M β) T := (mem_iAdmissibleSets _ T).mp hT
  exact iSubmatrixNorm_le_of_row_orth_on_T (maskedL2 c h M) Finset.univ T (by norm_num)
    (fun r _ s _ hrs => maskedL2_dot_zero_on c h M T hrs)
    (fun r _ => by simpa using maskedL2_row_sq_le_on c t h M β hTadm r)

/-! ## Bounds for the fused second hidden layers -/

lemma tentFused_boundOn {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) :
    IBoundOn
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α))
      (iAdmissibleSets (tentL1 c t α)) 1 := by
  classical
  intro S T hS hT
  have hS₂ : IAdmissible (iMaxMinLayer1 (Unit ⊕ α)) S :=
    IAdmissible.of_comp _ _ hS
  have h₂ : iSubmatrixNorm (iMaxMinLayer1 (Unit ⊕ α)) S Finset.univ ≤ 1 :=
    (iMaxMinLayer1_boundOn (α := Unit ⊕ α) Finset.univ) S Finset.univ hS₂
      (Finset.mem_univ _)
  have h₁ : iSubmatrixNorm (tentL2 c h α) Finset.univ T ≤ 1 :=
    tentL2_univ_submatrix_le c t h T hT
  have hcomp := iSubmatrixNorm_comp_le (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α)
    S T (by norm_num) (by norm_num) h₂ h₁
  simpa using hcomp

lemma vecResetFused_boundOn {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ) :
    IBoundOn
      (ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β))
      (iAdmissibleSets (vecResetL1 R β)) 1 := by
  classical
  intro S T hS _hT
  have hS₂ : IAdmissible (iMaxMinLayer1 (ι ⊕ α)) S :=
    IAdmissible.of_comp _ _ hS
  have h₂ : iSubmatrixNorm (iMaxMinLayer1 (ι ⊕ α)) S Finset.univ ≤ 1 :=
    (iMaxMinLayer1_boundOn (α := ι ⊕ α) Finset.univ) S Finset.univ hS₂
      (Finset.mem_univ _)
  have h₁ : iSubmatrixNorm (vecResetL2 R β) Finset.univ T ≤ 1 :=
    vecResetL2_full_row_submatrix_le R β Finset.univ T
  have hcomp := iSubmatrixNorm_comp_le (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β)
    S T (by norm_num) (by norm_num) h₂ h₁
  simpa using hcomp

lemma maskedFused_boundOn {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ) :
    IBoundOn
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M))
      (iAdmissibleSets (maskedL1 c t M β)) 1 := by
  classical
  intro S T hS hT
  have hS₂ : IAdmissible (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) S :=
    IAdmissible.of_comp _ _ hS
  have h₂ : iSubmatrixNorm (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) S Finset.univ ≤ 1 :=
    (iMaxMinLayer1_boundOn (α := Unit ⊕ (ι ⊕ α)) Finset.univ) S Finset.univ hS₂
      (Finset.mem_univ _)
  have h₁ : iSubmatrixNorm (maskedL2 c h M) Finset.univ T ≤ 1 :=
    maskedL2_univ_submatrix_le c t h M β T hT
  have hcomp := iSubmatrixNorm_comp_le (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α)))
    (maskedL2 c h M) S T (by norm_num) (by norm_num) h₂ h₁
  simpa using hcomp

/-! ## The three two-hidden-layer scanner blocks -/

noncomputable def tentBlock {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) : IActBlock (MaxMid α) (MaxHidden (Unit ⊕ α)) (MaxMid α) where
  hidden := .relu inferInstance inferInstance inferInstance (tentL1 c t α)
    (.relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α))
      (.id (MaxHidden (Unit ⊕ α)) inferInstance))
  out := iMaxMinLayer2 1 (Unit ⊕ α)

noncomputable def vecResetBlock {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ) :
    IActBlock (VecState ι α) (MaxHidden (ι ⊕ α)) (VecState ι α) where
  hidden := .relu inferInstance inferInstance inferInstance (vecResetL1 R β)
    (.relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β))
      (.id (MaxHidden (ι ⊕ α)) inferInstance))
  out := iMaxMinLayer2 (-1) (ι ⊕ α)

noncomputable def maskedBlock {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ) :
    IActBlock (MaxMid (ι ⊕ α)) (MaxHidden (Unit ⊕ (ι ⊕ α))) (MaxMid (ι ⊕ α)) where
  hidden := .relu inferInstance inferInstance inferInstance (maskedL1 c t M β)
    (.relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M))
      (.id (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance))
  out := iMaxMinLayer2 1 (Unit ⊕ (ι ⊕ α))

@[simp] lemma tentBlock_depth {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) : (tentBlock (α := α) c t h).hidden.depth = 2 := by
  simp [tentBlock, IActNet.depth]

@[simp] lemma vecResetBlock_depth {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ) :
    (vecResetBlock (ι := ι) (α := α) R β).hidden.depth = 2 := by
  simp [vecResetBlock, IActNet.depth]

@[simp] lemma maskedBlock_depth {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ) :
    (maskedBlock (ι := ι) (α := α) c t h M β).hidden.depth = 2 := by
  simp [maskedBlock, IActNet.depth]

lemma tentBlock_width {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) :
    (tentBlock (α := α) c t h).hidden.width = 5 + Fintype.card α := by
  simp [tentBlock, IActNet.width, MaxMid, MaxHidden, TwoState]
  omega

lemma vecResetBlock_width {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ) :
    (vecResetBlock (ι := ι) (α := α) R β).hidden.width =
      max (2 * Fintype.card ι + Fintype.card α + 1)
        (Fintype.card ι + Fintype.card α + 4) := by
  simp [vecResetBlock, IActNet.width, VecState, ResetHidden, MaxHidden, MaxMid, TwoState]
  omega

lemma maskedBlock_width {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ) :
    (maskedBlock (ι := ι) (α := α) c t h M β).hidden.width =
      max (2 * Fintype.card ι + Fintype.card α + 4)
        (Fintype.card ι + Fintype.card α + 5) := by
  simp [maskedBlock, IActNet.width, MaskHidden, MaxHidden, MaxMid, TwoState]
  omega

lemma tentBlock_hidden_fineBound {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) (prev : Finset (Finset (MaxMid α))) :
    IActNet.IFineBound (tentBlock (α := α) c t h).hidden prev
      (Real.sqrt (1 + c ^ 2)) := by
  classical
  let rest : IActNet (MaxHidden α) inferInstance (MaxHidden (Unit ⊕ α)) inferInstance :=
    .relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α))
      (.id (MaxHidden (Unit ⊕ α)) inferInstance)
  have hinner : IActNet.IFineBound rest (iAdmissibleSets (tentL1 c t α)) 1 := by
    have h := IActNet.IFineBound.relu (α := MaxHidden α)
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α))
      (.id (MaxHidden (Unit ⊕ α)) inferInstance)
      (iAdmissibleSets (tentL1 c t α)) 1 1 (by norm_num) (by norm_num)
      (tentFused_boundOn c t h)
      (IActNet.IFineBound.id (MaxHidden (Unit ⊕ α)) inferInstance _)
    simpa [rest] using h
  have hblock := IActNet.IFineBound.relu (α := MaxMid α) (tentL1 c t α) rest
    prev (Real.sqrt (1 + c ^ 2)) 1 (Real.sqrt_nonneg _) (by norm_num)
    (tentL1_boundOn c t prev) hinner
  simpa [tentBlock, rest] using hblock

lemma vecResetBlock_hidden_fineBound {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (prev : Finset (Finset (VecState ι α))) :
    IActNet.IFineBound (vecResetBlock (ι := ι) (α := α) R β).hidden prev
      (Real.sqrt (1 + (Rstar R) ^ 2)) := by
  classical
  let rest : IActNet (ResetHidden ι α) inferInstance (MaxHidden (ι ⊕ α)) inferInstance :=
    .relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β))
      (.id (MaxHidden (ι ⊕ α)) inferInstance)
  have hinner : IActNet.IFineBound rest (iAdmissibleSets (vecResetL1 R β)) 1 := by
    have h := IActNet.IFineBound.relu (α := ResetHidden ι α)
      (ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β))
      (.id (MaxHidden (ι ⊕ α)) inferInstance)
      (iAdmissibleSets (vecResetL1 R β)) 1 1 (by norm_num) (by norm_num)
      (vecResetFused_boundOn R β)
      (IActNet.IFineBound.id (MaxHidden (ι ⊕ α)) inferInstance _)
    simpa [rest] using h
  have hblock := IActNet.IFineBound.relu (α := VecState ι α) (vecResetL1 R β) rest
    prev (Real.sqrt (1 + (Rstar R) ^ 2)) 1 (Real.sqrt_nonneg _) (by norm_num)
    (vecResetL1_boundOn R β prev) hinner
  simpa [vecResetBlock, rest] using hblock

lemma maskedBlock_hidden_fineBound {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (prev : Finset (Finset (MaxMid (ι ⊕ α)))) :
    IActNet.IFineBound (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev
      (Real.sqrt (1 + (MaskR c M) ^ 2)) := by
  classical
  let rest : IActNet (MaskHidden ι α) inferInstance
      (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance :=
    .relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M))
      (.id (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance)
  have hinner : IActNet.IFineBound rest
      (iAdmissibleSets (maskedL1 c t M β)) 1 := by
    have h := IActNet.IFineBound.relu (α := MaskHidden ι α)
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M))
      (.id (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance)
      (iAdmissibleSets (maskedL1 c t M β)) 1 1 (by norm_num) (by norm_num)
      (maskedFused_boundOn c t h M β)
      (IActNet.IFineBound.id (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance _)
    simpa [rest] using h
  have hblock := IActNet.IFineBound.relu (α := MaxMid (ι ⊕ α))
    (maskedL1 c t M β) rest prev
    (Real.sqrt (1 + (MaskR c M) ^ 2)) 1 (Real.sqrt_nonneg _) (by norm_num)
    (maskedL1_boundOn c t M β prev) hinner
  simpa [maskedBlock, rest] using hblock

lemma iMaxMinLayer2_normFactor_le_two {α : Type} [Fintype α] [DecidableEq α]
    (rho : ℝ) (hρ : rho = 1 ∨ rho = -1) : ILayer.normFactor (iMaxMinLayer2 rho α) ≤ 2 := by
  classical
  have hW : ‖(iMaxMinLayer2 rho α).W‖ ≤ 2 := by
    refine Matrix.norm_le_of_row_orth (iMaxMinLayer2 rho α).W (by norm_num) ?_ ?_
    · intro i j hij
      cases i with
      | inl u =>
          cases u
          cases j with
          | inl v =>
              cases v; exact absurd rfl hij
          | inr b =>
              exact iMaxMinW_top_dot_carried_on_T rho b Finset.univ
      | inr a =>
          cases j with
          | inl u =>
              cases u
              simpa [mul_comm] using iMaxMinW_top_dot_carried_on_T rho a Finset.univ
          | inr b =>
              exact iMaxMinW_carried_dot_on_T rho a b
                (fun h => hij (by rw [h])) Finset.univ
    · intro i
      cases i with
      | inl u =>
          cases u
          have hsq : ∑ j : MaxHidden α,
              ((iMaxMinLayer2 rho α).W (Sum.inl ()) j) ^ 2 ≤ (2 : ℝ) ^ 2 := by
            rw [sum_MaxHidden]
            simp_rw [iMaxMinW_top_sq_pointwise rho hρ]
            simp
            norm_num
          simpa using hsq
      | inr a =>
          have hsq : ∑ j : MaxHidden α,
              ((iMaxMinLayer2 rho α).W (Sum.inr a) j) ^ 2 ≤ (2 : ℝ) ^ 2 := by
            have h1 := iMaxMinW_carried_sum_sq_le_one rho a Finset.univ
            nlinarith
          simpa using hsq
  unfold ILayer.normFactor
  exact max_le (by norm_num) hW

lemma tentBlock_out_factor_le_one {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) (prev : Finset (Finset (MaxMid α))) (hprev : prev.Nonempty) :
    iLayerFactor (tentBlock (α := α) c t h).out
      (IActNet.tailFamily (tentBlock (α := α) c t h).hidden prev)
      (IActNet.tailFamily_nonempty (tentBlock (α := α) c t h).hidden prev hprev) ≤ 1 := by
  classical
  have hsub : IActNet.tailFamily (tentBlock (α := α) c t h).hidden prev ⊆
      iAdmissibleSets (iMaxMinLayer1 (Unit ⊕ α)) := by
    intro T hT
    rw [mem_iAdmissibleSets]
    have hT' : T ∈ iAdmissibleSets
        (ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α)) := by
      simpa [tentBlock, IActNet.tailFamily] using hT
    exact IAdmissible.of_comp _ _ ((mem_iAdmissibleSets _ T).mp hT')
  exact iLayerFactor_le_of_boundOn _ hsub (iMaxMinLayer2_boundOn (1 : ℝ) (by simp))

lemma vecResetBlock_out_factor_le_one {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (prev : Finset (Finset (VecState ι α))) (hprev : prev.Nonempty) :
    iLayerFactor (vecResetBlock (ι := ι) (α := α) R β).out
      (IActNet.tailFamily (vecResetBlock (ι := ι) (α := α) R β).hidden prev)
      (IActNet.tailFamily_nonempty (vecResetBlock (ι := ι) (α := α) R β).hidden prev hprev) ≤ 1 := by
  classical
  have hsub : IActNet.tailFamily (vecResetBlock (ι := ι) (α := α) R β).hidden prev ⊆
      iAdmissibleSets (iMaxMinLayer1 (ι ⊕ α)) := by
    intro T hT
    rw [mem_iAdmissibleSets]
    have hT' : T ∈ iAdmissibleSets
        (ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β)) := by
      simpa [vecResetBlock, IActNet.tailFamily] using hT
    exact IAdmissible.of_comp _ _ ((mem_iAdmissibleSets _ T).mp hT')
  exact iLayerFactor_le_of_boundOn _ hsub
    (iMaxMinLayer2_boundOn (-1 : ℝ) (by simp))

lemma maskedBlock_out_factor_le_one {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (prev : Finset (Finset (MaxMid (ι ⊕ α)))) (hprev : prev.Nonempty) :
    iLayerFactor (maskedBlock (ι := ι) (α := α) c t h M β).out
      (IActNet.tailFamily (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev)
      (IActNet.tailFamily_nonempty (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev hprev) ≤ 1 := by
  classical
  have hsub : IActNet.tailFamily (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev ⊆
      iAdmissibleSets (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) := by
    intro T hT
    rw [mem_iAdmissibleSets]
    have hT' : T ∈ iAdmissibleSets
        (ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M)) := by
      simpa [maskedBlock, IActNet.tailFamily] using hT
    exact IAdmissible.of_comp _ _ ((mem_iAdmissibleSets _ T).mp hT')
  exact iLayerFactor_le_of_boundOn _ hsub (iMaxMinLayer2_boundOn (1 : ℝ) (by simp))

lemma tentBlock_splitFactor_le {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) (prev : Finset (Finset (MaxMid α))) (hprev : prev.Nonempty) :
    IActNet.iHiddenProd (tentBlock (α := α) c t h).hidden prev hprev *
      iLayerFactor (tentBlock (α := α) c t h).out
        (IActNet.tailFamily (tentBlock (α := α) c t h).hidden prev)
        (IActNet.tailFamily_nonempty (tentBlock (α := α) c t h).hidden prev hprev) ≤
      Real.sqrt (1 + c ^ 2) := by
  have h1 := IActNet.iHiddenProd_le_fineBound
    (tentBlock (α := α) c t h).hidden prev hprev
    (tentBlock_hidden_fineBound c t h prev)
  have h2 := tentBlock_out_factor_le_one c t h prev hprev
  have h2nonneg : 0 ≤ iLayerFactor (tentBlock (α := α) c t h).out
      (IActNet.tailFamily (tentBlock (α := α) c t h).hidden prev)
      (IActNet.tailFamily_nonempty (tentBlock (α := α) c t h).hidden prev hprev) :=
    iLayerFactor_nonneg _ _ _
  calc
    _ ≤ Real.sqrt (1 + c ^ 2) * 1 :=
      mul_le_mul h1 h2 h2nonneg (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + c ^ 2) := by ring

lemma vecResetBlock_splitFactor_le {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (prev : Finset (Finset (VecState ι α))) (hprev : prev.Nonempty) :
    IActNet.iHiddenProd (vecResetBlock (ι := ι) (α := α) R β).hidden prev hprev *
      iLayerFactor (vecResetBlock (ι := ι) (α := α) R β).out
        (IActNet.tailFamily (vecResetBlock (ι := ι) (α := α) R β).hidden prev)
        (IActNet.tailFamily_nonempty (vecResetBlock (ι := ι) (α := α) R β).hidden prev hprev) ≤
      Real.sqrt (1 + (Rstar R) ^ 2) := by
  have h1 := IActNet.iHiddenProd_le_fineBound
    (vecResetBlock (ι := ι) (α := α) R β).hidden prev hprev
    (vecResetBlock_hidden_fineBound R β prev)
  have h2 := vecResetBlock_out_factor_le_one R β prev hprev
  have h2nonneg : 0 ≤ iLayerFactor (vecResetBlock (ι := ι) (α := α) R β).out
      (IActNet.tailFamily (vecResetBlock (ι := ι) (α := α) R β).hidden prev)
      (IActNet.tailFamily_nonempty (vecResetBlock (ι := ι) (α := α) R β).hidden prev hprev) :=
    iLayerFactor_nonneg _ _ _
  calc
    _ ≤ Real.sqrt (1 + (Rstar R) ^ 2) * 1 :=
      mul_le_mul h1 h2 h2nonneg (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + (Rstar R) ^ 2) := by ring

lemma maskedBlock_splitFactor_le {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (prev : Finset (Finset (MaxMid (ι ⊕ α)))) (hprev : prev.Nonempty) :
    IActNet.iHiddenProd (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev hprev *
      iLayerFactor (maskedBlock (ι := ι) (α := α) c t h M β).out
        (IActNet.tailFamily (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev)
        (IActNet.tailFamily_nonempty (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev hprev) ≤
      Real.sqrt (1 + (MaskR c M) ^ 2) := by
  have h1 := IActNet.iHiddenProd_le_fineBound
    (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev hprev
    (maskedBlock_hidden_fineBound c t h M β prev)
  have h2 := maskedBlock_out_factor_le_one c t h M β prev hprev
  have h2nonneg : 0 ≤ iLayerFactor (maskedBlock (ι := ι) (α := α) c t h M β).out
      (IActNet.tailFamily (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev)
      (IActNet.tailFamily_nonempty (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev hprev) :=
    iLayerFactor_nonneg _ _ _
  calc
    _ ≤ Real.sqrt (1 + (MaskR c M) ^ 2) * 1 :=
      mul_le_mul h1 h2 h2nonneg (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + (MaskR c M) ^ 2) := by ring

/-! ## Exact action of the fused masked second layer -/

lemma maskedL2_apply {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c h : ℝ) (M : ι → ℝ)
    (H x qp qm : ℝ) (z hz : ι → ℝ) (w : α → ℝ) :
    (maskedL2 c h M).apply
        (Sum.elim
          (fun k : Fin 4 =>
            if k = 0 then H
            else if k = 1 then x
            else if k = 2 then qp else qm)
          (Sum.elim z (Sum.elim hz w))) =
      Sum.elim
        (fun _ : Unit => H)
        (Sum.elim
          (fun _ : Unit =>
            c * h / 2 -
              (if MaskR c M = 0 then 0 else
                (c * qp + c * qm + ∑ j, M j * hz j) / MaskR c M))
          (Sum.elim (fun _ : Unit => x) (Sum.elim z w))) := by
  classical
  ext out
  rcases out with u | out'
  · cases u
    simp [maskedL2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, Fin.sum_univ_four]
  · rcases out' with u | out''
    · cases u
      by_cases hR : MaskR c M = 0
      · simp [maskedL2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four, hR]
      · simp only [maskedL2, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
          Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
          hR, if_false]
        rw [Fin.sum_univ_four]
        simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, zero_mul, add_zero,
          Sum.elim_inl, Sum.elim_inr]
        simp only [Finset.sum_add_distrib, Finset.sum_const_zero, zero_add, add_zero]
        have hsum : (∑ x, -(M x / MaskR c M) * hz x) =
            -(∑ x, M x * hz x) / MaskR c M := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl ?_
          intro x _
          ring
        rw [hsum]
        field_simp [hR]
        ring
    · rcases out'' with u | out'''
      · cases u
        simp [maskedL2, ILayer.apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, Fin.sum_univ_four, Sum.elim]
      · rcases out''' with j | a
        · simp only [maskedL2, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
            Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
            Sum.elim_inl, Sum.elim_inr]
          rw [Finset.sum_eq_single j]
          · simp [Sum.elim]
          · intro k _ hkj
            have hjk : j ≠ k := fun h => hkj h.symm
            simp [hjk]
          · intro hj
            exact False.elim (hj (Finset.mem_univ j))
        · simp only [maskedL2, ILayer.apply, Pi.add_apply, Pi.zero_apply, add_zero,
            Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
            Sum.elim_inl, Sum.elim_inr]
          rw [Finset.sum_eq_single a]
          · simp [Sum.elim]
          · intro b _ hba
            have hab : a ≠ b := fun h => hba h.symm
            simp [hab]
          · intro ha
            exact False.elim (ha (Finset.mem_univ a))

lemma vecReset_q_simplify {ι : Type} [Fintype ι] (R β z : ι → ℝ) :
    (if Rstar R = 0 then 0 else
      (∑ j, R j * (Rstar R * max (β j - z j) 0)) / Rstar R) =
    ∑ j, R j * max (β j - z j) 0 := by
  classical
  by_cases hR : Rstar R = 0
  · rw [if_pos hR]
    have hsq : ∑ j, (R j) ^ 2 = 0 := by
      have h := Rstar_sq R
      rw [hR] at h
      simpa using h.symm
    have hRj : ∀ j, R j = 0 := by
      intro j
      have hj : (R j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (R i))).mp hsq j
          (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    simp [hRj]
  · rw [if_neg hR]
    calc
      (∑ j, R j * (Rstar R * max (β j - z j) 0)) / Rstar R
          = (Rstar R * ∑ j, R j * max (β j - z j) 0) / Rstar R := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
      _ = ∑ j, R j * max (β j - z j) 0 := by field_simp [hR]

lemma maskedL2_q_simplify {ι : Type} [Fintype ι] (c h t : ℝ) (M β : ι → ℝ)
    (x : ℝ) (z : ι → ℝ) (hR : MaskR c M = 0 ∨ MaskR c M ≠ 0) :
    c * h / 2 -
      (if MaskR c M = 0 then 0 else
        (c * (MaskR c M * max (x - t) 0) +
          c * (MaskR c M * max (t - x) 0) +
          ∑ j, M j * (MaskR c M * max (β j - z j) 0)) / MaskR c M) =
    c * (h / 2 - max (x - t) 0 - max (t - x) 0) -
      ∑ j, M j * max (β j - z j) 0 := by
  classical
  by_cases hM : MaskR c M = 0
  · obtain ⟨hc, hMz⟩ := MaskR_eq_zero_imp c M hM
    simp [hM, hc, hMz]
  · rw [if_neg hM]
    have hsplit :
        c * (MaskR c M * max (x - t) 0) +
          c * (MaskR c M * max (t - x) 0) +
          ∑ j, M j * (MaskR c M * max (β j - z j) 0) =
        MaskR c M * (c * max (x - t) 0 + c * max (t - x) 0 +
          ∑ j, M j * max (β j - z j) 0) := by
      rw [mul_add, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl ?_
        intro j _
        ring
    rw [hsplit]
    field_simp [hM]
    ring

/-! ## Exact evaluation of the three scanner blocks -/

lemma tentBlock_eval {α : Type} [Fintype α] [DecidableEq α]
    (c t h H z : ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hz : 0 ≤ z) (hc : 0 ≤ c) (hw : ∀ a, 0 ≤ w a) :
    (tentBlock (α := α) c t h).evalVec
        (Sum.elim (fun _ : Unit => H) (Sum.elim (fun _ : Unit => z) w)) =
      Sum.elim
        (fun _ : Unit =>
          max H (c * (h / 2 - max (z - t) 0 - max (t - z) 0)))
        (Sum.elim (fun _ : Unit => z) w) := by
  classical
  let qp : ℝ := c * max (z - t) 0
  let qm : ℝ := c * max (t - z) 0
  let q : ℝ := c * h / 2 - qp - qm
  have h1 := tentL1_relu c t H z w hH hz hc hw
  change (iMaxMinLayer2 1 (Unit ⊕ α)).apply
      (irelu ((ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α)).apply
        (irelu ((tentL1 c t α).apply
          (Sum.elim (fun _ : Unit => H) (Sum.elim (fun _ : Unit => z) w)))))) = _
  rw [h1, ILayer.comp_apply]
  change (iMaxMinLayer2 1 (Unit ⊕ α)).apply
      (irelu ((iMaxMinLayer1 (Unit ⊕ α)).apply
        ((tentL2 c h α).apply
          (Sum.elim
            (fun k : Fin 4 => if k = 0 then H else if k = 1 then z
              else if k = 2 then qp else qm) w)))) = _
  rw [tentL2_apply c h H z qp qm w]
  have hcar : ∀ a : Unit ⊕ α, 0 ≤ (Sum.elim (fun _ : Unit => z) w) a := by
    intro a
    rcases a with u | a
    · cases u; exact hz
    · exact hw a
  have hmm := iMaxMinBlock_eval (α := Unit ⊕ α) 1 H q
    (Sum.elim (fun _ : Unit => z) w) hcar
  have heval :
      (iMaxMinLayer2 1 (Unit ⊕ α)).apply
          (irelu ((iMaxMinLayer1 (Unit ⊕ α)).apply
            (Sum.elim (fun _ : Unit => H)
              (Sum.elim (fun _ : Unit => q) (Sum.elim (fun _ : Unit => z) w))))) =
        Sum.elim (fun _ : Unit => (H + q + |H - q|) / 2)
          (Sum.elim (fun _ : Unit => z) w) := by
    simpa [iMaxMinBlock, IActBlock.evalVec, IActNet.evalVec] using hmm
  have hq : q = c * (h / 2 - max (z - t) 0 - max (t - z) 0) := by
    simp [q, qp, qm]
    ring
  calc
    _ = Sum.elim (fun _ : Unit => (H + q + |H - q|) / 2)
          (Sum.elim (fun _ : Unit => z) w) := heval
    _ = Sum.elim
          (fun _ : Unit => max H (c * (h / 2 - max (z - t) 0 - max (t - z) 0)))
          (Sum.elim (fun _ : Unit => z) w) := by
      rw [max_eq_half_add_abs, hq]

lemma vecResetBlock_eval {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (H : ℝ) (z : ι → ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a) :
    (vecResetBlock (ι := ι) (α := α) R β).evalVec
        (Sum.elim (fun _ : Unit => H) (Sum.elim z w)) =
      Sum.elim
        (fun _ : Unit => min H (∑ j, R j * max (β j - z j) 0))
        (Sum.elim z w) := by
  classical
  let hs : ι → ℝ := fun j => Rstar R * max (β j - z j) 0
  let q : ℝ := ∑ j, R j * max (β j - z j) 0
  have h1 := vecResetL1_relu R β H z w hH hz hw
  change (iMaxMinLayer2 (-1) (ι ⊕ α)).apply
      (irelu ((ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β)).apply
        (irelu ((vecResetL1 R β).apply
          (Sum.elim (fun _ : Unit => H) (Sum.elim z w)))))) = _
  rw [h1, ILayer.comp_apply]
  change (iMaxMinLayer2 (-1) (ι ⊕ α)).apply
      (irelu ((iMaxMinLayer1 (ι ⊕ α)).apply
        ((vecResetL2 R β).apply
          (Sum.elim (fun _ : Unit => H) (Sum.elim z (Sum.elim hs w)))))) = _
  rw [vecResetL2_apply R β H z hs w]
  have hqif :
      (if Rstar R = 0 then 0 else (∑ j, R j * hs j) / Rstar R) = q := by
    simpa [hs, q] using vecReset_q_simplify R β z
  rw [hqif]
  have hcar : ∀ a : ι ⊕ α, 0 ≤ (Sum.elim z w) a := by
    intro a
    rcases a with j | a
    · exact hz j
    · exact hw a
  have hmm := iMaxMinBlock_eval (α := ι ⊕ α) (-1) H q
    (Sum.elim z w) hcar
  have heval :
      (iMaxMinLayer2 (-1) (ι ⊕ α)).apply
          (irelu ((iMaxMinLayer1 (ι ⊕ α)).apply
            (Sum.elim (fun _ : Unit => H)
              (Sum.elim (fun _ : Unit => q) (Sum.elim z w))))) =
        Sum.elim (fun _ : Unit => (H + q - |H - q|) / 2) (Sum.elim z w) := by
    have hmm' := hmm
    simp only [neg_one_mul, sub_eq_add_neg] at hmm'
    simpa [iMaxMinBlock, IActBlock.evalVec, IActNet.evalVec, add_assoc, sub_eq_add_neg]
      using hmm'
  calc
    _ = Sum.elim (fun _ : Unit => (H + q - |H - q|) / 2) (Sum.elim z w) := heval
    _ = Sum.elim (fun _ : Unit => min H q) (Sum.elim z w) := by
      rw [min_eq_half_sub_abs]

lemma maskedBlock_eval {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (H x : ℝ) (z : ι → ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a) :
    (maskedBlock (ι := ι) (α := α) c t h M β).evalVec
        (Sum.elim (fun _ : Unit => H)
          (Sum.elim (fun _ : Unit => x) (Sum.elim z w))) =
      Sum.elim
        (fun _ : Unit =>
          max H (c * (h / 2 - max (x - t) 0 - max (t - x) 0) -
            ∑ j, M j * max (β j - z j) 0))
        (Sum.elim (fun _ : Unit => x) (Sum.elim z w)) := by
  classical
  let qp : ℝ := MaskR c M * max (x - t) 0
  let qm : ℝ := MaskR c M * max (t - x) 0
  let hzvec : ι → ℝ := fun j => MaskR c M * max (β j - z j) 0
  let q0 : ℝ := c * h / 2 -
    (if MaskR c M = 0 then 0 else
      (c * qp + c * qm + ∑ j, M j * hzvec j) / MaskR c M)
  let q : ℝ := c * (h / 2 - max (x - t) 0 - max (t - x) 0) -
    ∑ j, M j * max (β j - z j) 0
  have h1 := maskedL1_relu c t M β H x z w hH hx hz hw
  change (iMaxMinLayer2 1 (Unit ⊕ (ι ⊕ α))).apply
      (irelu ((ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M)).apply
        (irelu ((maskedL1 c t M β).apply
          (Sum.elim (fun _ : Unit => H)
            (Sum.elim (fun _ : Unit => x) (Sum.elim z w))))))) = _
  rw [h1, ILayer.comp_apply]
  let state : MaskHidden ι α → ℝ :=
    Sum.elim
      (fun k : Fin 4 => if k = 0 then H else if k = 1 then x
        else if k = 2 then qp else qm)
      (Sum.elim z (Sum.elim hzvec w))
  change (iMaxMinLayer2 1 (Unit ⊕ (ι ⊕ α))).apply
      (irelu ((iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))).apply
        ((maskedL2 c h M).apply state))) = _
  rw [maskedL2_apply c h M H x qp qm z hzvec w]
  have hqif' : c * h / 2 -
      (if MaskR c M = 0 then 0 else
        (c * qp + c * qm + ∑ j, M j * hzvec j) / MaskR c M) = q := by
    by_cases hzero : MaskR c M = 0
    · obtain ⟨hc0, hM0⟩ := MaskR_eq_zero_imp c M hzero
      simp [q, hzero, hc0, hM0]
    · rw [if_neg hzero]
      have hsplit :
          c * qp + c * qm + ∑ j, M j * hzvec j =
            MaskR c M * (c * max (x - t) 0 + c * max (t - x) 0 +
              ∑ j, M j * max (β j - z j) 0) := by
        simp only [qp, qm, hzvec]
        have hsumM : (∑ j, M j * (MaskR c M * max (β j - z j) 0)) =
            MaskR c M * ∑ j, M j * max (β j - z j) 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
        rw [hsumM, mul_add, mul_add]
        ring
      rw [hsplit]
      field_simp [hzero]
      simp [q]
      ring
  rw [show c * h / 2 -
      (if MaskR c M = 0 then 0 else
        (c * qp + c * qm + ∑ j, M j * hzvec j) / MaskR c M) = q from hqif']
  have hcar : ∀ a : Unit ⊕ (ι ⊕ α),
      0 ≤ (Sum.elim (fun _ : Unit => x) (Sum.elim z w)) a := by
    intro a
    rcases a with u | a
    · cases u; exact hx
    · rcases a with j | a
      · exact hz j
      · exact hw a
  have hmm := iMaxMinBlock_eval (α := Unit ⊕ (ι ⊕ α)) 1 H q
    (Sum.elim (fun _ : Unit => x) (Sum.elim z w)) hcar
  have heval :
      (iMaxMinLayer2 1 (Unit ⊕ (ι ⊕ α))).apply
          (irelu ((iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))).apply
            (Sum.elim (fun _ : Unit => H)
              (Sum.elim (fun _ : Unit => q)
                (Sum.elim (fun _ : Unit => x) (Sum.elim z w)))))) =
        Sum.elim (fun _ : Unit => (H + q + |H - q|) / 2)
          (Sum.elim (fun _ : Unit => x) (Sum.elim z w)) := by
    simpa [iMaxMinBlock, IActBlock.evalVec, IActNet.evalVec] using hmm
  calc
    _ = Sum.elim (fun _ : Unit => (H + q + |H - q|) / 2)
          (Sum.elim (fun _ : Unit => x) (Sum.elim z w)) := heval
    _ = Sum.elim
          (fun _ : Unit =>
            max H (c * (h / 2 - max (x - t) 0 - max (t - x) 0) -
              ∑ j, M j * max (β j - z j) 0))
          (Sum.elim (fun _ : Unit => x) (Sum.elim z w)) := by
      rw [max_eq_half_add_abs]

/-! ## Nonnegativity, range preservation, and boundary behavior -/

lemma tentBlock_nonneg {α : Type} [Fintype α] [DecidableEq α]
    (c t h H z : ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hz : 0 ≤ z) (hc : 0 ≤ c) (hw : ∀ a, 0 ≤ w a) :
    ∀ out, 0 ≤ (tentBlock (α := α) c t h).evalVec
      (Sum.elim (fun _ : Unit => H) (Sum.elim (fun _ : Unit => z) w)) out := by
  intro out
  rw [tentBlock_eval c t h H z w hH hz hc hw]
  rcases out with u | out'
  · cases u
    simp only [Sum.elim_inl]
    exact hH0.trans (le_max_left H (c * (h / 2 - max (z - t) 0 - max (t - z) 0)))
  · rcases out' with u | a
    · cases u; exact hz
    · exact hw a

lemma tentBlock_range {α : Type} [Fintype α] [DecidableEq α]
    (c t h H z B : ℝ) (w : α → ℝ)
    (hH0 : 0 ≤ H) (hz0 : 0 ≤ z) (hc : 0 ≤ c) (hw0 : ∀ a, 0 ≤ w a)
    (hH : H ≤ B) (hz : z ≤ B) (hw : ∀ a, w a ≤ B) (hh : 0 ≤ h) (hch : c * h / 2 ≤ B) :
    ∀ out, (tentBlock (α := α) c t h).evalVec
        (Sum.elim (fun _ : Unit => H) (Sum.elim (fun _ : Unit => z) w)) out ≤ B := by
  intro out
  rw [tentBlock_eval c t h H z w hH0 hz0 hc hw0]
  rcases out with u | out'
  · cases u
    simp only [Sum.elim_inl]
    apply max_le hH
    have hmax₁ : 0 ≤ max (z - t) 0 := le_max_right _ _
    have hmax₂ : 0 ≤ max (t - z) 0 := le_max_right _ _
    have hsub : max (z - t) 0 + max (t - z) 0 ≥ 0 := add_nonneg hmax₁ hmax₂
    have htau : h / 2 - max (z - t) 0 - max (t - z) 0 ≤ h / 2 := by linarith
    have hmul : c * (h / 2 - max (z - t) 0 - max (t - z) 0) ≤ c * (h / 2) :=
      mul_le_mul_of_nonneg_left htau hc
    have hch' : c * (h / 2) ≤ B := by
      linarith [show c * h / 2 = c * (h / 2) by ring]
    exact hmul.trans hch'
  · rcases out' with u | a
    · cases u; exact hz
    · exact hw a

lemma vecResetBlock_nonneg {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (H : ℝ) (z : ι → ℝ) (w : α → ℝ)
    (hR : ∀ j, 0 ≤ R j) (hH : 0 ≤ H) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a) :
    ∀ out, 0 ≤ (vecResetBlock (ι := ι) (α := α) R β).evalVec
      (Sum.elim (fun _ : Unit => H) (Sum.elim z w)) out := by
  intro out
  rw [vecResetBlock_eval R β H z w hH hz hw]
  rcases out with u | out'
  · cases u
    simp only [Sum.elim_inl]
    apply le_min hH
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hR j) (le_max_right _ _)
  · rcases out' with j | a
    · exact hz j
    · exact hw a

lemma vecResetBlock_range {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (H : ℝ) (z : ι → ℝ) (w : α → ℝ) (B : ℝ)
    (hR : ∀ j, 0 ≤ R j) (hH0 : 0 ≤ H) (hz0 : ∀ j, 0 ≤ z j)
    (hw0 : ∀ a, 0 ≤ w a) (hH : H ≤ B) (hz : ∀ j, z j ≤ B) (hw : ∀ a, w a ≤ B) :
    ∀ out, (vecResetBlock (ι := ι) (α := α) R β).evalVec
        (Sum.elim (fun _ : Unit => H) (Sum.elim z w)) out ≤ B := by
  intro out
  rw [vecResetBlock_eval R β H z w hH0 hz0 hw0]
  rcases out with u | out'
  · cases u
    simp only [Sum.elim_inl]
    exact (min_le_left H _).trans hH
  · rcases out' with j | a
    · exact hz j
    · exact hw a

lemma vecResetBlock_eq_H_of_exists_le {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (H : ℝ) (z : ι → ℝ) (w : α → ℝ) (r : ι)
    (hR : ∀ j, 0 ≤ R j) (hH : 0 ≤ H) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a)
    (hzr : z r ≤ β r) (hterm : H ≤ R r * (β r - z r)) :
    (vecResetBlock (ι := ι) (α := α) R β).evalVec
      (Sum.elim (fun _ : Unit => H) (Sum.elim z w)) =
    Sum.elim (fun _ : Unit => H) (Sum.elim z w) := by
  rw [vecResetBlock_eval R β H z w hH hz hw]
  have hsum : H ≤ ∑ j, R j * max (β j - z j) 0 := by
    have hsingle : R r * max (β r - z r) 0 = R r * (β r - z r) := by
      rw [max_eq_left (sub_nonneg.mpr hzr)]
    have hle := Finset.single_le_sum (f := fun j => R j * max (β j - z j) 0)
      (fun j _ => mul_nonneg (hR j) (le_max_right _ _)) (Finset.mem_univ r)
    exact hterm.trans (by simpa [hsingle] using hle)
  simp [min_eq_left hsum]

lemma vecResetBlock_eq_zero_of_all_ge {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (H : ℝ) (z : ι → ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a)
    (hzβ : ∀ j, β j ≤ z j) :
    (vecResetBlock (ι := ι) (α := α) R β).evalVec
      (Sum.elim (fun _ : Unit => H) (Sum.elim z w)) =
    Sum.elim (fun _ : Unit => 0) (Sum.elim z w) := by
  rw [vecResetBlock_eval R β H z w hH hz hw]
  have hsum : (∑ j, R j * max (β j - z j) 0) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [max_eq_right (sub_nonpos.mpr (hzβ j)), mul_zero]
  have hmin : min H 0 = 0 := min_eq_right hH
  simp [hsum, hmin]

lemma maskedBlock_nonneg {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (H x : ℝ) (z : ι → ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a) :
    ∀ out, 0 ≤ (maskedBlock (ι := ι) (α := α) c t h M β).evalVec
      (Sum.elim (fun _ : Unit => H)
        (Sum.elim (fun _ : Unit => x) (Sum.elim z w))) out := by
  intro out
  rw [maskedBlock_eval c t h M β H x z w hH hx hz hw]
  rcases out with u | out'
  · cases u
    simp only [Sum.elim_inl]
    exact hH0.trans (le_max_left H (c * (h / 2 - max (x - t) 0 - max (t - x) 0) -
      ∑ j, M j * max (β j - z j) 0))
  · rcases out' with u | out''
    · cases u; exact hx
    · rcases out'' with j | a
      · exact hz j
      · exact hw a

lemma maskedBlock_range {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (H x : ℝ) (z : ι → ℝ) (w : α → ℝ) (B : ℝ)
    (hc : 0 ≤ c) (hM : ∀ j, 0 ≤ M j) (hH0 : 0 ≤ H) (hx0 : 0 ≤ x)
    (hz0 : ∀ j, 0 ≤ z j) (hw0 : ∀ a, 0 ≤ w a)
    (hH : H ≤ B) (hx : x ≤ B) (hz : ∀ j, z j ≤ B) (hw : ∀ a, w a ≤ B)
    (hh : 0 ≤ h) (hch : c * h / 2 ≤ B) :
    ∀ out, (maskedBlock (ι := ι) (α := α) c t h M β).evalVec
        (Sum.elim (fun _ : Unit => H)
          (Sum.elim (fun _ : Unit => x) (Sum.elim z w))) out ≤ B := by
  intro out
  rw [maskedBlock_eval c t h M β H x z w hH0 hx0 hz0 hw0]
  rcases out with u | out'
  · cases u
    simp only [Sum.elim_inl]
    apply max_le hH
    have hsum_nonneg : 0 ≤ ∑ j, M j * max (β j - z j) 0 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hM j) (le_max_right _ _)
    have hmax₁ : 0 ≤ max (x - t) 0 := le_max_right _ _
    have hmax₂ : 0 ≤ max (t - x) 0 := le_max_right _ _
    have hsub : max (x - t) 0 + max (t - x) 0 ≥ 0 := add_nonneg hmax₁ hmax₂
    have htau : h / 2 - max (x - t) 0 - max (t - x) 0 ≤ h / 2 := by linarith
    have hmul : c * (h / 2 - max (x - t) 0 - max (t - x) 0) ≤ c * (h / 2) :=
      mul_le_mul_of_nonneg_left htau hc
    have hq : c * (h / 2 - max (x - t) 0 - max (t - x) 0) -
        ∑ j, M j * max (β j - z j) 0 ≤ c * h / 2 := by
      linarith
    exact hq.trans hch
  · rcases out' with u | out''
    · cases u; exact hx
    · rcases out'' with j | a
      · exact hz j
      · exact hw a

lemma maskedBlock_eq_H_of_exists_le {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (H x : ℝ) (z : ι → ℝ) (w : α → ℝ) (r : ι)
    (hM : ∀ j, 0 ≤ M j) (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ j, 0 ≤ z j)
    (hw : ∀ a, 0 ≤ w a) (hzr : z r ≤ β r)
    (hterm : c * (h / 2 - max (x - t) 0 - max (t - x) 0) ≤ M r * (β r - z r)) :
    (maskedBlock (ι := ι) (α := α) c t h M β).evalVec
      (Sum.elim (fun _ : Unit => H)
        (Sum.elim (fun _ : Unit => x) (Sum.elim z w))) =
    Sum.elim (fun _ : Unit => H)
      (Sum.elim (fun _ : Unit => x) (Sum.elim z w)) := by
  rw [maskedBlock_eval c t h M β H x z w hH hx hz hw]
  have hsum : c * (h / 2 - max (x - t) 0 - max (t - x) 0) ≤
      ∑ j, M j * max (β j - z j) 0 := by
    have hsingle : M r * max (β r - z r) 0 = M r * (β r - z r) := by
      rw [max_eq_left (sub_nonneg.mpr hzr)]
    have hle := Finset.single_le_sum (f := fun j => M j * max (β j - z j) 0)
      (fun j _ => mul_nonneg (hM j) (le_max_right _ _)) (Finset.mem_univ r)
    exact hterm.trans (by simpa [hsingle] using hle)
  have hqle : c * (h / 2 - max (x - t) 0 - max (t - x) 0) -
      ∑ j, M j * max (β j - z j) 0 ≤ H := by linarith
  simp [max_eq_left hqle]

lemma maskedBlock_eq_max_of_all_ge {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (H x : ℝ) (z : ι → ℝ) (w : α → ℝ)
    (hH : 0 ≤ H) (hx : 0 ≤ x) (hz : ∀ j, 0 ≤ z j) (hw : ∀ a, 0 ≤ w a)
    (hzβ : ∀ j, β j ≤ z j) :
    (maskedBlock (ι := ι) (α := α) c t h M β).evalVec
      (Sum.elim (fun _ : Unit => H)
        (Sum.elim (fun _ : Unit => x) (Sum.elim z w))) =
    Sum.elim
      (fun _ : Unit => max H (c * (h / 2 - max (x - t) 0 - max (t - x) 0)))
      (Sum.elim (fun _ : Unit => x) (Sum.elim z w)) := by
  rw [maskedBlock_eval c t h M β H x z w hH hx hz hw]
  have hsum : (∑ j, M j * max (β j - z j) 0) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [max_eq_right (sub_nonpos.mpr (hzβ j)), mul_zero]
  simp [hsum]

end LipschitzNN
