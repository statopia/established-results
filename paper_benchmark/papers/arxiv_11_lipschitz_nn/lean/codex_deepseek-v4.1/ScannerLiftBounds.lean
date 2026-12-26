import ScannerLiftCertificates
import ScannerNet
import ScannerProduct

set_option maxHeartbeats 8000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

lemma IBoundOn.mono {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) {prev₁ prev₂ : Finset (Finset α)} {g : ℝ}
    (hsub : prev₁ ⊆ prev₂) (h : IBoundOn L prev₂ g) :
    IBoundOn L prev₁ g := by
  intro S T hS hT
  exact h S T hS (hsub hT)

lemma one_le_sqrt_one_add_sq (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) := by
  apply Real.one_le_sqrt.mpr
  nlinarith [sq_nonneg x]

namespace Scan

lemma iAdmissibleSets_blockDiag_id {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) :
    iAdmissibleSets (ILayer.blockDiag (ILayer.id P) L) =
      liftPrevFamily P (iAdmissibleSets L) := by
  classical
  ext S
  rw [mem_iAdmissibleSets, mem_liftPrevFamily, mem_iAdmissibleSets]
  exact iAdmissible_blockDiag_id_iff L S

end Scan

namespace IActNet

lemma tentBlock_hidden_ifineBoundOne {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) (prev : Finset (Finset (MaxMid α))) :
    IFineBoundOne (tentBlock (α := α) c t h).hidden prev (Real.sqrt (1 + c ^ 2)) := by
  classical
  let rest : IActNet (MaxHidden α) inferInstance (MaxHidden (Unit ⊕ α)) inferInstance :=
    .relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α))
      (.id (MaxHidden (Unit ⊕ α)) inferInstance)
  have hinner : IFineBoundOne rest (iAdmissibleSets (tentL1 c t α)) 1 := by
    have h := IFineBoundOne.relu (α := MaxHidden α)
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ α)) (tentL2 c h α))
      (.id (MaxHidden (Unit ⊕ α)) inferInstance)
      (iAdmissibleSets (tentL1 c t α)) 1 1 (by norm_num) (by norm_num)
      (tentFused_boundOn c t h)
      (IFineBoundOne.id (MaxHidden (Unit ⊕ α)) inferInstance _)
    simpa [rest] using h
  have hsqrt : 1 ≤ Real.sqrt (1 + c ^ 2) := one_le_sqrt_one_add_sq c
  have hblock := IFineBoundOne.relu (α := MaxMid α) (tentL1 c t α) rest
    prev (Real.sqrt (1 + c ^ 2)) 1 hsqrt (by norm_num)
    (tentL1_boundOn c t prev) hinner
  simpa [tentBlock, rest] using hblock

lemma vecResetBlock_hidden_ifineBoundOne {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (prev : Finset (Finset (VecState ι α))) :
    IFineBoundOne (vecResetBlock (ι := ι) (α := α) R β).hidden prev
      (Real.sqrt (1 + (Rstar R) ^ 2)) := by
  classical
  let rest : IActNet (ResetHidden ι α) inferInstance (MaxHidden (ι ⊕ α)) inferInstance :=
    .relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β))
      (.id (MaxHidden (ι ⊕ α)) inferInstance)
  have hinner : IFineBoundOne rest (iAdmissibleSets (vecResetL1 R β)) 1 := by
    have h := IFineBoundOne.relu (α := ResetHidden ι α)
      (ILayer.comp (iMaxMinLayer1 (ι ⊕ α)) (vecResetL2 R β))
      (.id (MaxHidden (ι ⊕ α)) inferInstance)
      (iAdmissibleSets (vecResetL1 R β)) 1 1 (by norm_num) (by norm_num)
      (vecResetFused_boundOn R β)
      (IFineBoundOne.id (MaxHidden (ι ⊕ α)) inferInstance _)
    simpa [rest] using h
  have hsqrt : 1 ≤ Real.sqrt (1 + (Rstar R) ^ 2) := one_le_sqrt_one_add_sq _
  have hblock := IFineBoundOne.relu (α := VecState ι α) (vecResetL1 R β) rest
    prev (Real.sqrt (1 + (Rstar R) ^ 2)) 1 hsqrt (by norm_num)
    (vecResetL1_boundOn R β prev) hinner
  simpa [vecResetBlock, rest] using hblock

lemma maskedBlock_hidden_ifineBoundOne {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (prev : Finset (Finset (MaxMid (ι ⊕ α)))) :
    IFineBoundOne (maskedBlock (ι := ι) (α := α) c t h M β).hidden prev
      (Real.sqrt (1 + (MaskR c M) ^ 2)) := by
  classical
  let rest : IActNet (MaskHidden ι α) inferInstance
      (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance :=
    .relu inferInstance inferInstance inferInstance
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M))
      (.id (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance)
  have hinner : IFineBoundOne rest (iAdmissibleSets (maskedL1 c t M β)) 1 := by
    have h := IFineBoundOne.relu (α := MaskHidden ι α)
      (ILayer.comp (iMaxMinLayer1 (Unit ⊕ (ι ⊕ α))) (maskedL2 c h M))
      (.id (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance)
      (iAdmissibleSets (maskedL1 c t M β)) 1 1 (by norm_num) (by norm_num)
      (maskedFused_boundOn c t h M β)
      (IFineBoundOne.id (MaxHidden (Unit ⊕ (ι ⊕ α))) inferInstance _)
    simpa [rest] using h
  have hsqrt : 1 ≤ Real.sqrt (1 + (MaskR c M) ^ 2) := one_le_sqrt_one_add_sq _
  have hblock := IFineBoundOne.relu (α := MaxMid (ι ⊕ α))
    (maskedL1 c t M β) rest prev
    (Real.sqrt (1 + (MaskR c M) ^ 2)) 1 hsqrt (by norm_num)
    (maskedL1_boundOn c t M β prev) hinner
  simpa [maskedBlock, rest] using hblock

lemma tentBlock_out_iboundOn {α : Type} [Fintype α] [DecidableEq α]
    (c t h : ℝ) (prev : Finset (Finset (MaxHidden (Unit ⊕ α)))) :
    IBoundOn (tentBlock (α := α) c t h).out prev 2 := by
  classical
  intro S T _ _
  exact (ILayer.iSubmatrixNorm_le_normFactor (tentBlock (α := α) c t h).out S T).trans
    (iMaxMinLayer2_normFactor_le_two 1 (Or.inl rfl))

lemma vecResetBlock_out_iboundOn {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (R β : ι → ℝ)
    (prev : Finset (Finset (MaxHidden (ι ⊕ α)))) :
    IBoundOn (vecResetBlock (ι := ι) (α := α) R β).out prev 2 := by
  classical
  intro S T _ _
  exact (ILayer.iSubmatrixNorm_le_normFactor (vecResetBlock (ι := ι) (α := α) R β).out S T).trans
    (iMaxMinLayer2_normFactor_le_two (-1) (Or.inr rfl))

lemma maskedBlock_out_iboundOn {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (c t h : ℝ) (M β : ι → ℝ)
    (prev : Finset (Finset (MaxHidden (Unit ⊕ (ι ⊕ α))))) :
    IBoundOn (maskedBlock (ι := ι) (α := α) c t h M β).out prev 2 := by
  classical
  intro S T _ _
  exact (ILayer.iSubmatrixNorm_le_normFactor (maskedBlock (ι := ι) (α := α) c t h M β).out S T).trans
    (iMaxMinLayer2_normFactor_le_two 1 (Or.inl rfl))

end IActNet

end LipschitzNN
