import ScannerLift
import ScannerSSNP
import SharedParallel

set_option maxHeartbeats 8000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

/-! ## Projection families for lifted indexed layers -/

noncomputable def projL {P α : Type} [Fintype P]
    (S : Finset (P ⊕ α)) : Finset P := by
  classical
  exact Finset.univ.filter (fun p => Sum.inl p ∈ S)

noncomputable def projR {P α : Type} [Fintype α]
    (S : Finset (P ⊕ α)) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => Sum.inr a ∈ S)

@[simp] lemma mem_projL {P α : Type} [Fintype P] [DecidableEq P]
    (S : Finset (P ⊕ α)) (p : P) :
    p ∈ projL (α := α) S ↔ Sum.inl p ∈ S := by
  classical
  simp [projL]

@[simp] lemma mem_projR {P α : Type} [Fintype α] [DecidableEq α]
    (S : Finset (P ⊕ α)) (a : α) :
    a ∈ projR (P := P) S ↔ Sum.inr a ∈ S := by
  classical
  simp [projR]

lemma mapFinSet_proj_eq_split {P α : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] (eP : P ≃ Fin (Fintype.card P))
    (eα : α ≃ Fin (Fintype.card α))
    (S : Finset (P ⊕ α)) :
    let e := (Equiv.sumCongr eP eα).trans finSumFinEquiv
    sumSplitLeft (mapFinSet e S) = mapFinSet eP (projL (α := α) S) ∧
    sumSplitRight (mapFinSet e S) = mapFinSet eα (projR (P := P) S) := by
  classical
  let e : P ⊕ α ≃ Fin (Fintype.card P + Fintype.card α) :=
    (Equiv.sumCongr eP eα).trans finSumFinEquiv
  change sumSplitLeft (mapFinSet e S) = mapFinSet eP (projL (α := α) S) ∧
    sumSplitRight (mapFinSet e S) = mapFinSet eα (projR (P := P) S)
  constructor <;> ext i
  · rw [mem_sumSplitLeft]
    simp only [mapFinSet, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, hmap⟩
      have hsum : Sum.map eP eα x = Sum.inl i := finSumFinEquiv.injective hmap
      cases x with
      | inl p =>
          have hp : eP p = i := by simpa using hsum
          exact ⟨p, by simpa [projL] using hx, hp⟩
      | inr a => simp at hsum
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Sum.inl p, by simpa [projL] using hp, by simp [e]⟩
  · rw [mem_sumSplitRight]
    simp only [mapFinSet, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, hmap⟩
      have hsum : Sum.map eP eα x = Sum.inr i := finSumFinEquiv.injective hmap
      cases x with
      | inl p => simp at hsum
      | inr a =>
          have ha : eα a = i := by simpa using hsum
          exact ⟨a, by simpa [projR] using hx, ha⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Sum.inr a, by simpa [projR] using ha, by simp [e]⟩

noncomputable def liftPrevFamily (P : Type) [Fintype P]
    {α : Type} [Fintype α] (prev : Finset (Finset α)) :
    Finset (Finset (P ⊕ α)) := by
  classical
  exact Finset.univ.filter (fun S => projR S ∈ prev)

@[simp] lemma mem_liftPrevFamily {P α : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] (prev : Finset (Finset α))
    (S : Finset (P ⊕ α)) :
    S ∈ liftPrevFamily P prev ↔ projR (P := P) S ∈ prev := by
  classical
  simp [liftPrevFamily]

lemma liftPrevFamily_nonempty {P α : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] {prev : Finset (Finset α)} (hprev : prev.Nonempty) :
    (liftPrevFamily P prev).Nonempty := by
  classical
  obtain ⟨T, hT⟩ := hprev
  refine ⟨T.image Sum.inr, ?_⟩
  rw [mem_liftPrevFamily]
  have hproj : projR (P := P) (T.image (Sum.inr : α → P ⊕ α)) = T := by
    ext a
    simp [projR]
  rw [hproj]
  exact hT

lemma mapFinSet_liftPrev {P α : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] (eP : P ≃ Fin (Fintype.card P))
    (eα : α ≃ Fin (Fintype.card α)) (prev : Finset (Finset α))
    (S : Finset (P ⊕ α)) :
    let e := (Equiv.sumCongr eP eα).trans finSumFinEquiv
    S ∈ liftPrevFamily P prev ↔
      sumSplitLeft (mapFinSet e S) ∈
        (Finset.univ : Finset (Finset (Fin (Fintype.card P)))) ∧
      sumSplitRight (mapFinSet e S) ∈ mapFinFamily eα prev := by
  classical
  let e : P ⊕ α ≃ Fin (Fintype.card P + Fintype.card α) :=
    (Equiv.sumCongr eP eα).trans finSumFinEquiv
  change S ∈ liftPrevFamily P prev ↔
    sumSplitLeft (mapFinSet e S) ∈
      (Finset.univ : Finset (Finset (Fin (Fintype.card P)))) ∧
    sumSplitRight (mapFinSet e S) ∈ mapFinFamily eα prev
  rw [mem_liftPrevFamily]
  have hsp := mapFinSet_proj_eq_split eP eα S
  rw [hsp.1, hsp.2]
  simp only [Finset.mem_univ, true_and, mem_mapFinSet, Equiv.symm_apply_apply]
  constructor
  · intro h
    rw [mem_mapFinFamily]
    simpa using h
  · intro h
    rw [mem_mapFinFamily] at h
    simpa using h

lemma iAdmissible_sumMap_iff {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (S : Finset (P ⊕ β)) :
    IAdmissible (ILayer.sumMap (P := P) L) S ↔
      IAdmissible L (projR (P := P) S) := by
  classical
  constructor
  · intro hS i hi j hj hij hop
    have hi' : Sum.inr i ∈ S := (mem_projR S i).mp hi
    have hj' : Sum.inr j ∈ S := (mem_projR S j).mp hj
    have hij' : (Sum.inr i : P ⊕ β) ≠ Sum.inr j := by
      intro h
      exact hij (Sum.inr.inj h)
    apply hS (Sum.inr i) hi' (Sum.inr j) hj' hij'
    constructor
    · funext a
      cases a with
      | inl p => simp [ILayer.sumMap, Matrix.fromBlocks]
      | inr x =>
          have hrow := congrArg (fun row : α → ℝ => row x) hop.1
          simpa [ILayer.sumMap, Matrix.fromBlocks] using hrow
    · simpa [ILayer.sumMap, ILayer.apply, Matrix.mulVec, dotProduct, hop.1, hop.2] using hop.2
  · intro hR x hx y hy hxy hop
    rcases x with p | i <;> rcases y with q | j
    · have hpne : p ≠ q := by
        intro hpq; apply hxy; simp [hpq]
      have hrow := congrArg (fun row : P ⊕ α → ℝ => row (Sum.inl p)) hop.1
      simp [ILayer.sumMap, Matrix.fromBlocks, Matrix.one_apply, hpne.symm] at hrow
    · have hrow := congrArg (fun row : P ⊕ α → ℝ => row (Sum.inl p)) hop.1
      simp [ILayer.sumMap, Matrix.fromBlocks, Matrix.one_apply] at hrow
    · have hrow := congrArg (fun row : P ⊕ α → ℝ => row (Sum.inl q)) hop.1
      simp [ILayer.sumMap, Matrix.fromBlocks, Matrix.one_apply] at hrow
    · have hij : i ≠ j := by
        intro hij; apply hxy; simp [hij]
      have hi : i ∈ projR (P := P) S := (mem_projR S i).mpr (by simpa using hx)
      have hj : j ∈ projR (P := P) S := (mem_projR S j).mpr (by simpa using hy)
      apply hR i hi j hj hij
      constructor
      · funext a
        have hrow := congrArg (fun row : P ⊕ α → ℝ => row (Sum.inr a)) hop.1
        simpa [ILayer.sumMap, Matrix.fromBlocks] using hrow
      · simpa [ILayer.sumMap] using hop.2

lemma iAdmissibleSets_sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) :
    iAdmissibleSets (ILayer.sumMap (P := P) L) =
      liftPrevFamily P (iAdmissibleSets L) := by
  classical
  ext S
  rw [mem_iAdmissibleSets, mem_liftPrevFamily, mem_iAdmissibleSets]
  exact iAdmissible_sumMap_iff L S

lemma blockDiag_id_eq_sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    (L : ILayer α β) :
    ILayer.blockDiag (ILayer.id P) L = ILayer.sumMap (P := P) L := by
  rfl

lemma iAdmissible_blockDiag_id_iff {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (S : Finset (P ⊕ β)) :
    IAdmissible (ILayer.blockDiag (ILayer.id P) L) S ↔
      IAdmissible L (projR (P := P) S) := by
  rw [blockDiag_id_eq_sumMap]
  exact iAdmissible_sumMap_iff L S

/-! ## Matrix inequalities for lifted layers -/

lemma iSubmatrixNorm_toFinLayer {α β : Type} [Fintype α] [Fintype β]
    {m n : ℕ} (eα : α ≃ Fin n) (eβ : β ≃ Fin m)
    (L : ILayer α β) (S : Finset β) (T : Finset α) :
    submatrixNorm (L.toFinLayer eα eβ).W (mapFinSet eβ S) (mapFinSet eα T) =
      iSubmatrixNorm L S T := by
  classical
  change iSubmatrixNorm (L.reindex eα eβ) (mapFinSet eβ S) (mapFinSet eα T) =
    iSubmatrixNorm L S T
  rw [ILayer.iSubmatrixNorm_reindex]
  simp

lemma sumMap_reindex_eq_blockDiagLayer {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (eP : P ≃ Fin (Fintype.card P)) (eα : α ≃ Fin (Fintype.card α))
    (eβ : β ≃ Fin (Fintype.card β)) (L : ILayer α β) :
    let eIn := (Equiv.sumCongr eP eα).trans finSumFinEquiv
    let eOut := (Equiv.sumCongr eP eβ).trans finSumFinEquiv
    (ILayer.sumMap (P := P) L).toFinLayer eIn eOut =
      Layer.blockDiagLayer (Layer.id (Fintype.card P)) (L.toFinLayer eα eβ) := by
  classical
  let eIn : P ⊕ α ≃ Fin (Fintype.card P + Fintype.card α) :=
    (Equiv.sumCongr eP eα).trans finSumFinEquiv
  let eOut : P ⊕ β ≃ Fin (Fintype.card P + Fintype.card β) :=
    (Equiv.sumCongr eP eβ).trans finSumFinEquiv
  change (ILayer.sumMap (P := P) L).toFinLayer eIn eOut =
    Layer.blockDiagLayer (Layer.id (Fintype.card P)) (L.toFinLayer eα eβ)
  have hW : ((ILayer.sumMap (P := P) L).toFinLayer eIn eOut).W =
      (Layer.blockDiagLayer (Layer.id (Fintype.card P)) (L.toFinLayer eα eβ)).W := by
    ext i j
    cases hi : finSumFinEquiv.symm i with
    | inl p =>
        have hi' : i = finSumFinEquiv (Sum.inl p) := by
          rw [← hi, Equiv.apply_symm_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl q =>
            have hj' : j = finSumFinEquiv (Sum.inl q) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [hi', hj', ILayer.toFinLayer, ILayer.sumMap, Layer.blockDiagLayer,
              Layer.blockDiagFin, Matrix.fromBlocks, Matrix.one_apply, Layer.id, eOut, eIn]
        | inr a =>
            have hj' : j = finSumFinEquiv (Sum.inr a) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [hi', hj', ILayer.toFinLayer, ILayer.sumMap, Layer.blockDiagLayer,
              Layer.blockDiagFin, Matrix.fromBlocks, Layer.id, eOut, eIn]
    | inr b =>
        have hi' : i = finSumFinEquiv (Sum.inr b) := by
          rw [← hi, Equiv.apply_symm_apply]
        cases hj : finSumFinEquiv.symm j with
        | inl q =>
            have hj' : j = finSumFinEquiv (Sum.inl q) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [hi', hj', ILayer.toFinLayer, ILayer.sumMap, Layer.blockDiagLayer,
              Layer.blockDiagFin, Matrix.fromBlocks, Layer.id, eOut, eIn]
        | inr a =>
            have hj' : j = finSumFinEquiv (Sum.inr a) := by
              rw [← hj, Equiv.apply_symm_apply]
            simp [hi', hj', ILayer.toFinLayer, ILayer.sumMap, Layer.blockDiagLayer,
              Layer.blockDiagFin, Matrix.fromBlocks, Layer.id, eOut, eIn]
  have hb : ((ILayer.sumMap (P := P) L).toFinLayer eIn eOut).b =
      (Layer.blockDiagLayer (Layer.id (Fintype.card P)) (L.toFinLayer eα eβ)).b := by
    funext i
    cases hi : finSumFinEquiv.symm i with
    | inl p =>
        have hi' : i = finSumFinEquiv (Sum.inl p) := by
          rw [← hi, Equiv.apply_symm_apply]
        simp [hi', ILayer.toFinLayer, ILayer.sumMap, Layer.blockDiagLayer,
          Layer.finConcat, Layer.id, eOut, eIn]
    | inr b =>
        have hi' : i = finSumFinEquiv (Sum.inr b) := by
          rw [← hi, Equiv.apply_symm_apply]
        simp [hi', ILayer.toFinLayer, ILayer.sumMap, Layer.blockDiagLayer,
          Layer.finConcat, Layer.id, eOut, eIn]
  change Layer.mk _ _ = Layer.mk _ _
  congr 1

lemma iLayerFactor_sumMap_le {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (prev : Finset (Finset α)) (hprev : prev.Nonempty) :
    iLayerFactor (ILayer.sumMap (P := P) L) (liftPrevFamily P prev)
        (liftPrevFamily_nonempty hprev) ≤
      max 1 (iLayerFactor L prev hprev) := by
  classical
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let eIn : P ⊕ α ≃ Fin (Fintype.card P + Fintype.card α) :=
    (Equiv.sumCongr eP eα).trans finSumFinEquiv
  let eOut : P ⊕ β ≃ Fin (Fintype.card P + Fintype.card β) :=
    (Equiv.sumCongr eP eβ).trans finSumFinEquiv
  let Lf : Layer (Fintype.card β) (Fintype.card α) := L.toFinLayer eα eβ
  let B : Layer (Fintype.card P + Fintype.card β)
      (Fintype.card P + Fintype.card α) :=
    Layer.blockDiagLayer (Layer.id (Fintype.card P)) Lf
  let g : ℝ := iLayerFactor L prev hprev
  have hEq : (ILayer.sumMap (P := P) L).toFinLayer eIn eOut = B :=
    sumMap_reindex_eq_blockDiagLayer eP eα eβ L
  have hId : Layer.BoundOn (Layer.id (Fintype.card P)).W
      (Layer.id (Fintype.card P)).b (Finset.univ : Finset (Finset (Fin (Fintype.card P)))) 1 :=
    Layer.boundOn_of_bound
      (Layer.fullBound_to_bound (Layer.fullBound_id (Fintype.card P)) _) Finset.univ
  have hIB : IBoundOn (L.reindex eα eβ) (mapFinFamily eα prev) g :=
    (ILayer.iBoundOn_reindex_iff eα eβ L prev g).mpr
      (fun S T hS hT => Scan.iSubmatrixNorm_le_iLayerFactor L S T hS prev hprev hT)
  have hL : Layer.BoundOn Lf.W Lf.b (mapFinFamily eα prev) g := by
    intro S T hS hT
    have hS' : IAdmissible (L.reindex eα eβ) S := by
      simpa [Lf, ILayer.toFinLayer, ILayer.reindex, Admissible, IAdmissible,
        OppositeRow] using hS
    have hle := hIB S T hS' hT
    simpa [Lf, ILayer.toFinLayer, ILayer.reindex, iSubmatrixNorm, submatrixNorm] using hle
  have hB : Layer.BoundOn B.W B.b
      (prodPrevFamily (Finset.univ : Finset (Finset (Fin (Fintype.card P))))
        (mapFinFamily eα prev)) (max 1 g) :=
    Layer.boundOn_blockDiagLayer (Layer.id (Fintype.card P)) Lf hId hL (le_refl (max 1 g))
  unfold iLayerFactor
  refine Finset.sup'_le _ _ ?_
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨⟨S, T⟩, hST, rfl⟩
  rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
  have hSad : IAdmissible (ILayer.sumMap (P := P) L) S :=
    (mem_iAdmissibleSets _ S).mp hS
  have hTproj : projR (P := P) T ∈ prev := (mem_liftPrevFamily (P := P) prev T).mp hT
  have hspT := mapFinSet_proj_eq_split eP eα T
  have hAdmRe : IAdmissible ((ILayer.sumMap (P := P) L).reindex eIn eOut)
      (mapFinSet eOut S) :=
    (ILayer.IAdmissible_reindex_mapFinSet eIn eOut (ILayer.sumMap (P := P) L) S).mpr hSad
  have hAdmB : Admissible B.W B.b (mapFinSet eOut S) := by
    rw [← hEq]
    simpa [ILayer.toFinLayer, ILayer.reindex, Admissible, IAdmissible,
      OppositeRow] using hAdmRe
  have hTmap : mapFinSet eα (projR (P := P) T) ∈ mapFinFamily eα prev := by
    rw [mem_mapFinFamily]
    simpa using hTproj
  have hTprod : mapFinSet eIn T ∈
      prodPrevFamily (Finset.univ : Finset (Finset (Fin (Fintype.card P))))
        (mapFinFamily eα prev) := by
    rw [mem_prodPrevFamily]
    rw [hspT.1, hspT.2]
    exact ⟨Finset.mem_univ _, hTmap⟩
  have hleB := hB (mapFinSet eOut S) (mapFinSet eIn T) hAdmB hTprod
  have hnorm := iSubmatrixNorm_toFinLayer eIn eOut (ILayer.sumMap (P := P) L) S T
  calc
    iSubmatrixNorm (ILayer.sumMap (P := P) L) S T
        = submatrixNorm ((ILayer.sumMap (P := P) L).toFinLayer eIn eOut).W
            (mapFinSet eOut S) (mapFinSet eIn T) := hnorm.symm
    _ = submatrixNorm B.W (mapFinSet eOut S) (mapFinSet eIn T) := by rw [hEq]
    _ ≤ max 1 g := hleB

/-! ## Lifted indexed networks and block factor bounds -/

lemma ILayer.sumMap_id (P α : Type) [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] :
    ILayer.sumMap (P := P) (ILayer.id α) = ILayer.id (P ⊕ α) := by
  classical
  change ILayer.mk _ _ = ILayer.mk _ _
  congr 1
  · ext i j
    cases i <;> cases j <;>
      simp [ILayer.sumMap, ILayer.id, Matrix.fromBlocks, Matrix.one_apply]
  · funext i
    cases i <;> simp [ILayer.sumMap, ILayer.id]

lemma ILayer.sumMap_comp {P α β γ : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [Fintype β] [Fintype γ]
    (L₂ : ILayer β γ) (L₁ : ILayer α β) :
    ILayer.sumMap (P := P) (ILayer.comp L₂ L₁) =
      ILayer.comp (ILayer.sumMap (P := P) L₂) (ILayer.sumMap (P := P) L₁) := by
  classical
  change ILayer.mk _ _ = ILayer.mk _ _
  congr 1
  · change Matrix.fromBlocks (1 : Matrix P P ℝ) 0 0 (L₂.W * L₁.W) =
        Matrix.fromBlocks (1 : Matrix P P ℝ) 0 0 L₂.W *
          Matrix.fromBlocks (1 : Matrix P P ℝ) 0 0 L₁.W
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero]
  · funext i
    simp only [ILayer.comp, ILayer.sumMap, Matrix.fromBlocks_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply,
      zero_add]
    cases i <;> simp

lemma IActNet.sumMap_comp {P α β γ : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} {iγ : Fintype γ}
    (a : IActNet α iα β iβ) (b : IActNet β iβ γ iγ) :
    (IActNet.sumMap (P := P) (IActNet.comp a b) :
        IActNet (P ⊕ α) inferInstance (P ⊕ γ) inferInstance) =
      IActNet.comp (IActNet.sumMap (P := P) a) (IActNet.sumMap (P := P) b) := by
  induction a with
  | id α iα =>
      simp [IActNet.sumMap, IActNet.comp]
  | @relu α β μ iα iμ iβ L rest ih =>
      simp only [IActNet.comp, IActNet.sumMap]
      rw [ih b]

lemma IActNet.sumMap_prefixLayer {P α β γ : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [Fintype β] [Fintype γ]
    (iα : Fintype α) (iβ : Fintype β) (iγ : Fintype γ)
    (L : ILayer α β) (net : IActNet β iβ γ iγ) :
    (IActNet.sumMap (P := P) (prefixLayer iα iβ iγ L net) :
        IActNet (P ⊕ α) inferInstance (P ⊕ γ) inferInstance) =
      prefixLayer inferInstance inferInstance inferInstance
        (ILayer.sumMap (P := P) L) (IActNet.sumMap (P := P) net) := by
  cases net with
  | id β iβ =>
      simp [prefixLayer, IActNet.sumMap]
  | relu iβ' iμ iγ' L₂ rest =>
      letI : Fintype β := iβ
      letI : Fintype _ := iμ
      letI : Fintype γ := iγ
      simp only [prefixLayer, IActNet.sumMap]
      rw [ILayer.sumMap_comp]

lemma IActNet.tailFamily_sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    (iα : Fintype α) (iβ : Fintype β)
    (net : IActNet α iα β iβ) (prev : Finset (Finset α)) :
    @IActNet.tailFamily (P ⊕ α)
        (@instFintypeSum P α inferInstance iα)
        (P ⊕ β)
        (@instFintypeSum P β inferInstance iβ)
        (@IActNet.sumMap P α β inferInstance inferInstance iα iβ net)
        (@liftPrevFamily P inferInstance α iα prev) =
      @liftPrevFamily P inferInstance β iβ
        (@IActNet.tailFamily α iα β iβ net prev) := by
  classical
  induction net with
  | id α iα => simp [IActNet.sumMap, IActNet.tailFamily]
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype α := iα
      letI : Fintype μ := iμ
      letI : Fintype β := iβ
      simp only [IActNet.sumMap, IActNet.tailFamily]
      rw [iAdmissibleSets_sumMap]
      exact ih (iAdmissibleSets L)

end Scan

lemma IBoundOn.sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : ILayer α β) (prev : Finset (Finset α))
    {g : ℝ} (hg : 1 ≤ g) (hL : IBoundOn L prev g) :
    IBoundOn (ILayer.sumMap (P := P) L) (Scan.liftPrevFamily P prev)
      g := by
  classical
  by_cases hprev : prev.Nonempty
  · intro S T hS hT
    have hfac := Scan.iLayerFactor_sumMap_le (P := P) L prev hprev
    have hLfac := iLayerFactor_le_of_boundOn hprev subset_rfl hL
    have hbase := Scan.iSubmatrixNorm_le_iLayerFactor (ILayer.sumMap (P := P) L)
      S T hS (Scan.liftPrevFamily P prev) (Scan.liftPrevFamily_nonempty hprev) hT
    calc
      iSubmatrixNorm (ILayer.sumMap (P := P) L) S T
          ≤ iLayerFactor (ILayer.sumMap (P := P) L) (Scan.liftPrevFamily P prev)
              (Scan.liftPrevFamily_nonempty hprev) := hbase
      _ ≤ max 1 (iLayerFactor L prev hprev) := hfac
      _ ≤ max 1 g := max_le_max (le_refl (1 : ℝ)) hLfac
      _ = g := max_eq_right hg
  · intro S T hS hT
    rw [Scan.mem_liftPrevFamily] at hT
    exact absurd ⟨Scan.projR T, hT⟩ hprev

namespace IActNet

/-- A fine bound whose every layer bound is at least one.  This hypothesis is
preserved by `sumMap` without inflation. -/
inductive IFineBoundOne : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → (prev : Finset (Finset α)) → ℝ → Prop
  | id (α : Type) (iα : Fintype α) (prev : Finset (Finset α)) :
      IFineBoundOne (.id α iα) prev 1
  | relu {α β μ : Type} {iα : Fintype α} {iμ : Fintype μ} {iβ : Fintype β}
      (L : ILayer α μ) (rest : IActNet μ iμ β iβ)
      (prev : Finset (Finset α)) (g₁ g₂ : ℝ) :
      1 ≤ g₁ → 1 ≤ g₂ →
      @IBoundOn α _ iα iμ L prev g₁ →
      IFineBoundOne rest (@iAdmissibleSets α _ iμ L) g₂ →
      IFineBoundOne (.relu iα iμ iβ L rest) prev (g₁ * g₂)

lemma IFineBoundOne.toIFineBound : {α : Type} → {iα : Fintype α} → {β : Type} →
    {iβ : Fintype β} → {net : IActNet α iα β iβ} → {prev : Finset (Finset α)} →
    {g : ℝ} → IFineBoundOne net prev g → IFineBound net prev g
  | _, _, _, _, _, _, _, .id _ _ _ => by
      exact IFineBound.id _ _ _
  | _, _, _, _, _, _, _, .relu _ _ _ g₁ g₂ hg₁ hg₂ hL hRest => by
      exact IFineBound.relu _ _ _ g₁ g₂ (by linarith) (by linarith)
        hL (IFineBoundOne.toIFineBound hRest)

lemma IFineBoundOne.sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β}
    {net : IActNet α iα β iβ} {prev : Finset (Finset α)} {g : ℝ}
    (h : IFineBoundOne net prev g) :
    letI : Fintype α := iα
    letI : Fintype β := iβ
    IFineBoundOne (IActNet.sumMap (P := P) net) (Scan.liftPrevFamily P prev) g := by
  induction h with
  | id α iα prev =>
      simpa [IActNet.sumMap] using
        (IFineBoundOne.id (P ⊕ α) inferInstance (Scan.liftPrevFamily P prev))
  | @relu α β μ iα iμ iβ L rest prev g₁ g₂ hg₁ hg₂ hL hRest ih =>
      letI : DecidableEq α := Classical.decEq α
      letI : DecidableEq μ := Classical.decEq μ
      letI : DecidableEq β := Classical.decEq β
      have hL' := IBoundOn.sumMap (P := P) L prev hg₁ hL
      have hRest' : IFineBoundOne (IActNet.sumMap (P := P) rest)
          (iAdmissibleSets (ILayer.sumMap (P := P) L)) g₂ := by
        rw [Scan.iAdmissibleSets_sumMap]
        exact ih
      simpa [IActNet.sumMap] using
        (IFineBoundOne.relu (ILayer.sumMap (P := P) L)
          (IActNet.sumMap (P := P) rest) (Scan.liftPrevFamily P prev) g₁ g₂
          hg₁ hg₂ hL' hRest')

end IActNet

end LipschitzNN
