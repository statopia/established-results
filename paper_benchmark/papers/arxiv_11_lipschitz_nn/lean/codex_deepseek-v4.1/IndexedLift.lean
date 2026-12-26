import IndexedOps
import Support

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Matrix

lemma l2_opNorm_one_le {α : Type} [Fintype α] [DecidableEq α] :
    ‖(1 : Matrix α α ℝ)‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro x
  change ‖Matrix.toEuclideanLin (1 : Matrix α α ℝ) x‖ ≤ 1 * ‖x‖
  have hx : Matrix.toEuclideanLin (1 : Matrix α α ℝ) x = x := by
    ext i
    simp [Matrix.toEuclideanLin_apply]
  rw [hx, one_mul]

end Matrix

namespace ILayer

/-- A global operator-norm bound for every row/column submatrix. -/
def IFullBound {α β : Type} [Fintype α] [Fintype β] (L : ILayer α β) (g : ℝ) : Prop :=
  0 ≤ g ∧ ∀ (S : Finset β) (T : Finset α), iSubmatrixNorm L S T ≤ g

lemma iSubmatrixNorm_le_norm {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ILayer α β) (S : Finset β) (T : Finset α) :
    iSubmatrixNorm L S T ≤ ‖L.W‖ := by
  classical
  have h1 : ‖L.W.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id‖ ≤ ‖L.W‖ :=
    Matrix.norm_rowsub_le L.W S
  have h2 := Matrix.norm_colsub_le
    (L.W.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id) T
  have heq : (L.W.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id).submatrix
      _root_.id (fun j : {j // j ∈ T} => j.1) =
      L.W.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    rfl
  unfold iSubmatrixNorm
  rw [← heq]
  exact h2.trans h1

lemma iFullBound_of_norm_le {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (L : ILayer α β) {g : ℝ}
    (hg : 0 ≤ g) (h : ‖L.W‖ ≤ g) : IFullBound L g := by
  refine ⟨hg, ?_⟩
  intro S T
  exact (iSubmatrixNorm_le_norm L S T).trans h

lemma iBoundOn_of_iFullBound {α β : Type} [Fintype α] [Fintype β]
    {L : ILayer α β} {g : ℝ} (h : IFullBound L g)
    (prev : Finset (Finset α)) : IBoundOn L prev g := by
  intro S T _ _
  exact h.2 S T

/-- Reindexing by a permutation, with matrix rows selected by `e.symm`. -/
noncomputable def perm {α β : Type} [DecidableEq β] (e : α ≃ β) : ILayer α β where
  W := Matrix.of fun i j => if i = e j then (1 : ℝ) else 0
  b := 0

lemma perm_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (x : α → ℝ) :
    (ILayer.perm e).apply x = fun i => x (e.symm i) := by
  ext i
  simp only [ILayer.apply, ILayer.perm, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, Pi.zero_apply, add_zero]
  rw [Finset.sum_eq_single (e.symm i)]
  · have heq : i = e (e.symm i) := (e.apply_symm_apply i).symm
    rw [if_pos heq, one_mul]
  · intro j _ hj
    have hne : i ≠ e j := by
      intro h
      apply hj
      rw [h]
      simp
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma perm_norm_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : ‖(ILayer.perm e).W‖ ≤ 1 := by
  classical
  let Q : Matrix β α ℝ := (1 : Matrix α α ℝ).reindex e (Equiv.refl α)
  have hQ : ‖Q‖ ≤ 1 := by
    rw [Matrix.norm_reindex_eq]
    exact Matrix.l2_opNorm_one_le
  have heq : (ILayer.perm e).W = Q := by
    ext i j
    simp only [Q, ILayer.perm, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Equiv.refl_symm, Equiv.refl_apply]
    by_cases h : i = e j
    · have h2 : e.symm i = j := by simpa using congrArg e.symm h
      simp [h, h2]
    · have h2 : e.symm i ≠ j := by
        intro hs
        apply h
        rw [← hs]
        simp
      simp [h, h2]
  rw [heq]
  exact hQ

lemma perm_iFullBound {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : IFullBound (ILayer.perm e) 1 :=
  iFullBound_of_norm_le _ (by norm_num) (perm_norm_le e)

/-- Apply a layer to one summand of a disjoint union, keeping the other summand fixed. -/
noncomputable def sumMap {P α β : Type} [Fintype P] [DecidableEq P]
    (L : ILayer α β) : ILayer (P ⊕ α) (P ⊕ β) where
  W := Matrix.fromBlocks (1 : Matrix P P ℝ) 0 0 L.W
  b := Sum.elim (fun _ => 0) L.b

lemma sumMap_apply {P α β : Type} [Fintype P] [DecidableEq P] [Fintype α] [Fintype β]
    (L : ILayer α β) (p : P → ℝ) (a : α → ℝ) :
    (ILayer.sumMap (P := P) L).apply (Sum.elim p a) = Sum.elim p (L.apply a) := by
  ext i
  cases i with
  | inl x =>
      simp only [ILayer.apply, ILayer.sumMap, Sum.elim_inl, Matrix.fromBlocks_mulVec,
        Matrix.one_mulVec, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero]
      rfl
  | inr y =>
      simp only [ILayer.apply, ILayer.sumMap, Sum.elim_inr, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, zero_add]
      rfl

lemma sumMap_norm_le {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (L : ILayer α β) {g : ℝ} (hg : 1 ≤ g) (hL : ‖L.W‖ ≤ g) :
    ‖(ILayer.sumMap (P := P) L).W‖ ≤ g := by
  classical
  have hblock := Matrix.norm_fromBlocks_diag_le (1 : Matrix P P ℝ) L.W
  have h1 : ‖(1 : Matrix P P ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  exact hblock.trans (max_le (h1.trans hg) hL)

/-- Block diagonal layer between two summands. -/
noncomputable def blockDiag {α₁ β₁ α₂ β₂ : Type}
    (L₁ : ILayer α₁ β₁) (L₂ : ILayer α₂ β₂) : ILayer (α₁ ⊕ α₂) (β₁ ⊕ β₂) where
  W := Matrix.fromBlocks L₁.W 0 0 L₂.W
  b := Sum.elim L₁.b L₂.b

lemma blockDiag_apply {α₁ β₁ α₂ β₂ : Type} [Fintype α₁] [Fintype α₂]
    (L₁ : ILayer α₁ β₁) (L₂ : ILayer α₂ β₂) (x₁ : α₁ → ℝ) (x₂ : α₂ → ℝ) :
    (ILayer.blockDiag L₁ L₂).apply (Sum.elim x₁ x₂) =
      Sum.elim (L₁.apply x₁) (L₂.apply x₂) := by
  ext i
  cases i with
  | inl y =>
      simp only [ILayer.apply, ILayer.blockDiag, Sum.elim_inl, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero]
      rfl
  | inr y =>
      simp only [ILayer.apply, ILayer.blockDiag, Sum.elim_inr, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, zero_add]
      rfl

lemma blockDiag_norm_le {α₁ β₁ α₂ β₂ : Type}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂]
    (L₁ : ILayer α₁ β₁) (L₂ : ILayer α₂ β₂) {g : ℝ}
    (hL₁ : ‖L₁.W‖ ≤ g) (hL₂ : ‖L₂.W‖ ≤ g) :
    ‖(ILayer.blockDiag L₁ L₂).W‖ ≤ g := by
  classical
  exact (Matrix.norm_fromBlocks_diag_le L₁.W L₂.W).trans (max_le hL₁ hL₂)

end ILayer

end LipschitzNN

namespace LipschitzNN

namespace ILayer

noncomputable def normFactor {α β : Type} [Fintype α] [Fintype β] (L : ILayer α β) : ℝ := by
  classical
  exact max 1 ‖L.W‖

lemma one_le_normFactor {α β : Type} [Fintype α] [Fintype β] (L : ILayer α β) :
    1 ≤ normFactor L := by
  classical
  unfold normFactor
  simp

lemma iSubmatrixNorm_le_normFactor {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (S : Finset β) (T : Finset α) :
    iSubmatrixNorm L S T ≤ normFactor L := by
  classical
  have h := iSubmatrixNorm_le_norm L S T
  unfold normFactor
  exact h.trans (le_max_right _ _)

lemma iLayerFactor_le_normFactor {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (prev : Finset (Finset α)) (hprev : prev.Nonempty) :
    iLayerFactor L prev hprev ≤ normFactor L := by
  classical
  unfold iLayerFactor
  refine Finset.sup'_le _ _ ?_
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨⟨S, T⟩, hST, rfl⟩
  exact iSubmatrixNorm_le_normFactor L S T

lemma normFactor_nonneg {α β : Type} [Fintype α] [Fintype β] (L : ILayer α β) :
    0 ≤ normFactor L := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_normFactor L)

lemma sumMap_normFactor_le {P α β : Type} [Fintype P] [DecidableEq P]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (L : ILayer α β) :
    normFactor (ILayer.sumMap (P := P) L) ≤ normFactor L := by
  classical
  have h1 := one_le_normFactor L
  have h2 : ‖(ILayer.sumMap (P := P) L).W‖ ≤ normFactor L := by
    unfold normFactor at h1 ⊢
    have hnorm := ILayer.sumMap_norm_le (P := P) L h1 (le_max_right (1 : ℝ) ‖L.W‖)
    exact hnorm
  unfold normFactor
  exact max_le h1 h2

lemma perm_normFactor_eq {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : normFactor (ILayer.perm e) = 1 := by
  classical
  unfold normFactor
  exact max_eq_left (perm_norm_le e)

lemma blockDiag_normFactor_le {α₁ β₁ α₂ β₂ : Type}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂]
    (L₁ : ILayer α₁ β₁) (L₂ : ILayer α₂ β₂) :
    normFactor (ILayer.blockDiag L₁ L₂) ≤ max (normFactor L₁) (normFactor L₂) := by
  classical
  let g := max (normFactor L₁) (normFactor L₂)
  have hg1 : normFactor L₁ ≤ g := le_max_left _ _
  have hg2 : normFactor L₂ ≤ g := le_max_right _ _
  have hnorm₁ : ‖L₁.W‖ ≤ g := by
    have := iSubmatrixNorm_le_normFactor L₁ Finset.univ Finset.univ
    -- replace via submatrix norm ≤ normFactor directly
    exact (by
      have h2 := iSubmatrixNorm_le_norm L₁ Finset.univ Finset.univ
      -- fallback via max
      have : ‖L₁.W‖ ≤ normFactor L₁ := by
        unfold normFactor
        simpa using le_max_right (1 : ℝ) ‖L₁.W‖
      exact this.trans hg1)
  have hnorm₂ : ‖L₂.W‖ ≤ g := by
    have : ‖L₂.W‖ ≤ normFactor L₂ := by
      unfold normFactor
      simpa using le_max_right (1 : ℝ) ‖L₂.W‖
    exact this.trans hg2
  have hnorm : ‖(ILayer.blockDiag L₁ L₂).W‖ ≤ g :=
    blockDiag_norm_le L₁ L₂ hnorm₁ hnorm₂
  have hgpos : 1 ≤ g := (one_le_normFactor L₁).trans hg1
  unfold normFactor
  exact max_le hgpos hnorm

end ILayer

namespace IActNet

noncomputable def normProd : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → ℝ
  | _, _, _, _, .id _ _ => 1
  | _, _, _, _, .relu _ _ _ L rest => ILayer.normFactor L * normProd rest

@[simp] lemma normProd_id (α : Type) (iα : Fintype α) : normProd (.id α iα) = 1 := rfl

@[simp] lemma normProd_relu {α μ β : Type} {iα : Fintype α} {iμ : Fintype μ} {iβ : Fintype β}
    (L : ILayer α μ) (rest : IActNet μ iμ β iβ) :
    normProd (.relu iα iμ iβ L rest) = ILayer.normFactor L * normProd rest := rfl

lemma one_le_normProd : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → 1 ≤ normProd net
  | _, _, _, _, .id _ _ => by rw [normProd_id]
  | _, _, _, _, .relu _ _ _ L rest => by
      rw [normProd_relu]
      have h1 : 1 ≤ ILayer.normFactor L := ILayer.one_le_normFactor L
      have h2 : 1 ≤ normProd rest := one_le_normProd rest
      have h2n : 0 ≤ normProd rest := (by norm_num : (0 : ℝ) ≤ 1).trans h2
      nlinarith [ILayer.normFactor_nonneg L]

lemma normProd_nonneg : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → 0 ≤ normProd net :=
  fun net => (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_normProd net)

lemma iHiddenProd_le_normProd : {α : Type} → {iα : Fintype α} →
    {β : Type} → {iβ : Fintype β} → (net : IActNet α iα β iβ) →
    (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    iHiddenProd net prev hprev ≤ normProd net
  | _, _, _, _, .id _ _, _, _ => by rw [iHiddenProd, normProd_id]
  | α, iα, _, _, .relu _ iμ _ L rest, prev, hprev => by
      letI : Fintype α := iα
      letI : Fintype _ := iμ
      have hL : iLayerFactor L prev hprev ≤ ILayer.normFactor L :=
        ILayer.iLayerFactor_le_normFactor L prev hprev
      have hRest : iHiddenProd rest (@iAdmissibleSets α _ iμ L)
          (@iAdmissibleSets_nonempty α _ iμ L) ≤ normProd rest :=
        iHiddenProd_le_normProd rest _ _
      have hRestNonneg : 0 ≤ iHiddenProd rest (@iAdmissibleSets α _ iμ L)
          (@iAdmissibleSets_nonempty α _ iμ L) :=
        iHiddenProd_nonneg rest _ _
      rw [iHiddenProd, normProd_relu]
      exact mul_le_mul hL hRest hRestNonneg (ILayer.normFactor_nonneg L)

/-- Append an affine-plus-ReLU layer at the end. -/
def append : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → {γ : Type} → (iγ : Fintype γ) → ILayer β γ → IActNet α iα γ iγ
  | _, _, _, _, .id _ iβ, γ, iγ, L => .relu iβ iγ iγ L (.id γ iγ)
  | _, _, _, _, .relu iα iμ iβ L rest, γ, iγ, A =>
      .relu iα iμ iγ L (append rest iγ A)

@[simp] lemma evalVec_append : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → {γ : Type} → (iγ : Fintype γ) → (A : ILayer β γ) →
    (x : α → ℝ) →
    evalVec (append net iγ A) x = irelu (A.apply (evalVec net x))
  | _, iα, _, _, .id _ _, _, iγ, A, x => by
      letI : Fintype _ := iα
      letI : Fintype _ := iγ
      rfl
  | _, iα, _, _, .relu _ iμ _ L rest, _, iγ, A, x => by
      letI : Fintype _ := iα
      letI : Fintype _ := iμ
      letI : Fintype _ := iγ
      simp only [append, evalVec]
      exact evalVec_append rest iγ A (irelu (L.apply x))

/-- Compose two activation networks. -/
def comp : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {γ : Type} → {iγ : Fintype γ} →
    IActNet α iα β iβ → IActNet β iβ γ iγ → IActNet α iα γ iγ
  | _, _, _, _, _, _, .id _ _, b => b
  | _, _, _, _, _, _, .relu iα iμ iβ L rest, b => .relu iα iμ _ L (comp rest b)

@[simp] lemma evalVec_comp : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {γ : Type} → {iγ : Fintype γ} →
    (a : IActNet α iα β iβ) → (b : IActNet β iβ γ iγ) → (x : α → ℝ) →
    evalVec (comp a b) x = evalVec b (evalVec a x)
  | _, _, _, _, _, _, .id _ _, _, x => by simp [comp, evalVec]
  | _, iα, _, _, _, _, .relu _ iμ _ L rest, b, x => by
      letI : Fintype _ := iα
      letI : Fintype _ := iμ
      simp only [comp, evalVec]
      exact evalVec_comp rest b (irelu (L.apply x))

lemma depth_append : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → {γ : Type} → (iγ : Fintype γ) → (A : ILayer β γ) →
    depth (append net iγ A) = depth net + 1
  | _, _, _, _, .id _ _, _, _, _ => by simp [append, depth]
  | _, _, _, _, .relu _ _ _ L rest, _, iγ, A => by
      simp [append, depth, depth_append rest iγ A]

lemma depth_comp : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {γ : Type} → {iγ : Fintype γ} →
    (a : IActNet α iα β iβ) → (b : IActNet β iβ γ iγ) →
    depth (comp a b) = depth a + depth b
  | _, _, _, _, _, _, .id _ _, _ => by simp [comp, depth]
  | _, _, _, _, _, _, .relu _ _ _ _ rest, _ => by
      simp only [comp, depth, depth_comp rest]
      omega

lemma width_comp_le : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {γ : Type} → {iγ : Fintype γ} →
    (a : IActNet α iα β iβ) → (b : IActNet β iβ γ iγ) →
    width (comp a b) ≤ max (width a) (width b)
  | _, _, _, _, _, _, .id _ _, _ => by simp [comp]
  | _, _, _, _, _, _, .relu _ _ _ _ rest, b => by
      have h := width_comp_le rest b
      simp only [comp, width]
      omega

lemma normProd_append_eq : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → {γ : Type} → (iγ : Fintype γ) → (A : ILayer β γ) →
    normProd (append net iγ A) = normProd net * ILayer.normFactor A
  | _, _, _, _, .id _ _, _, _, A => by
      simp [append, normProd_relu, normProd_id, mul_comm]
  | _, _, _, _, .relu _ _ _ L rest, _, iγ, A => by
      simp only [append, normProd_relu, normProd_append_eq rest iγ A]
      ring

lemma normProd_comp_le : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {γ : Type} → {iγ : Fintype γ} →
    (a : IActNet α iα β iβ) → (b : IActNet β iβ γ iγ) →
    normProd (comp a b) ≤ normProd a * normProd b
  | _, _, _, _, _, _, .id _ _, b => by
      simpa [comp, normProd_id] using one_le_normProd b
  | _, _, _, _, _, _, .relu _ _ _ L rest, b => by
      have ih := normProd_comp_le rest b
      have hn : 0 ≤ ILayer.normFactor L := ILayer.normFactor_nonneg L
      simp only [comp, normProd_relu]
      calc
        ILayer.normFactor L * normProd (comp rest b)
            ≤ ILayer.normFactor L * (normProd rest * normProd b) :=
              mul_le_mul_of_nonneg_left ih hn
        _ = (ILayer.normFactor L * normProd rest) * normProd b := by ring

end IActNet

end LipschitzNN

namespace LipschitzNN

namespace IActNet

def toINet : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {ρ : Type} → (iρ : Fintype ρ) → IActNet α iα β iβ → ILayer β ρ →
    INet α iα ρ iρ
  | _, iα, _, _, _, iρ, .id _ _, Lout => .affine iα iρ Lout
  | _, iα, _, _, _, iρ, .relu _ iμ _ L rest, Lout =>
      .relu iα iμ iρ L (toINet iρ rest Lout)

@[simp] lemma evalVec_toINet : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {ρ : Type} → (iρ : Fintype ρ) → (net : IActNet α iα β iβ) → (Lout : ILayer β ρ) →
    (x : α → ℝ) →
    letI : Fintype α := iα
    letI : Fintype β := iβ
    letI : Fintype ρ := iρ
    INet.evalVec (toINet iρ net Lout) x = Lout.apply (evalVec net x) := by
  intro α iα β iβ ρ iρ net Lout x
  letI : Fintype α := iα
  letI : Fintype β := iβ
  letI : Fintype ρ := iρ
  induction net with
  | id α iα =>
      simp only [toINet, INet.evalVec, evalVec]
  | relu iα iμ iβ L rest ih =>
      letI : Fintype _ := iμ
      simp only [toINet, INet.evalVec, evalVec]
      exact ih Lout (irelu (L.apply x))

lemma toNetWith_eq_toINet {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (net : IActNet α iα β iβ) :
    ∀ {ρ : Type} (iρ : Fintype ρ) (Lout : ILayer β ρ),
      toNetWith ρ iρ net Lout = INet.toNet (toINet iρ net Lout) := by
  induction net with
  | id α' iα' =>
      intro ρ iρ Lout
      simp only [toNetWith, INet.toNet, toINet]
      rfl
  | relu iα' iμ iβ' L rest ih =>
      intro ρ iρ Lout
      letI : Fintype _ := iα'
      letI : Fintype _ := iμ
      letI : Fintype ρ := iρ
      simp only [toNetWith, INet.toNet, toINet]
      congr 1
      exact ih iρ Lout

lemma INet.iHiddenProd_toINet {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (net : IActNet α iα β iβ) :
    ∀ {ρ : Type} (iρ : Fintype ρ) (Lout : ILayer β ρ)
      (prev : Finset (Finset α)) (hprev : prev.Nonempty),
      @INet.iHiddenProd α iα ρ iρ (toINet iρ net Lout) prev hprev =
        iHiddenProd net prev hprev *
          iLayerFactor Lout (tailFamily net prev) (tailFamily_nonempty net prev hprev) := by
  induction net with
  | id α' iα' =>
      intro ρ iρ Lout prev hprev
      letI : Fintype α' := iα'
      letI : Fintype ρ := iρ
      simp [toINet, INet.iHiddenProd, iHiddenProd, tailFamily]
  | relu iα' iμ iβ' L rest ih =>
      intro ρ iρ Lout prev hprev
      letI : Fintype _ := iα'
      letI : Fintype _ := iμ
      letI : Fintype ρ := iρ
      simp only [toINet, INet.iHiddenProd, iHiddenProd, tailFamily]
      rw [ih iρ Lout (iAdmissibleSets L) (iAdmissibleSets_nonempty L)]
      ring

lemma iHiddenProd_toINet_le {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (net : IActNet α iα β iβ) :
    ∀ {ρ : Type} (iρ : Fintype ρ) (Lout : ILayer β ρ)
      (prev : Finset (Finset α)) (hprev : prev.Nonempty),
      @INet.iHiddenProd α iα ρ iρ (toINet iρ net Lout) prev hprev ≤
        iHiddenProd net prev hprev * ILayer.normFactor Lout := by
  intro ρ iρ Lout prev hprev
  rw [INet.iHiddenProd_toINet]
  have hf : iLayerFactor Lout (tailFamily net prev) (tailFamily_nonempty net prev hprev) ≤
      ILayer.normFactor Lout :=
    ILayer.iLayerFactor_le_normFactor Lout _ _
  have hnonneg : 0 ≤ iHiddenProd net prev hprev := iHiddenProd_nonneg net prev hprev
  exact mul_le_mul_of_nonneg_left hf hnonneg

lemma ssnppAux_toNetWith_le_norm {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (net : IActNet α iα β iβ) :
    ∀ {ρ : Type} (iρ : Fintype ρ) (Lout : ILayer β ρ)
      (prev : Finset (Finset α)) (hprev : prev.Nonempty)
      (hfin : (mapFinFamily (inputEquiv net) prev).Nonempty),
    Net.ssnppAux (toNetWith ρ iρ net Lout) (mapFinFamily (inputEquiv net) prev) hfin ≤
      iHiddenProd net prev hprev * ILayer.normFactor Lout := by
  intro ρ iρ Lout prev hprev hfin
  rw [toNetWith_eq_toINet net iρ Lout]
  have h1 := INet.ssnppAux_toNet_le_iHiddenProd (toINet iρ net Lout) prev hprev hfin
  exact h1.trans (iHiddenProd_toINet_le net iρ Lout prev hprev)

noncomputable def toScalarNet {α : Type} (iα : Fintype α)
    (net : IActNet α iα (Fin 1) inferInstance) : Net (@Fintype.card α iα) 1 :=
  toNetWith (Fin 1) inferInstance net (ILayer.id (Fin 1))

lemma ssnpp_toScalarNet_le_norm {α : Type} (iα : Fintype α)
    (net : IActNet α iα (Fin 1) inferInstance) :
    Net.ssnpp (toScalarNet iα net) ≤ normProd net := by
  classical
  letI : Fintype α := iα
  letI : Fintype (Fin 1) := inferInstance
  have hfin : (mapFinFamily (inputEquiv net) ({Finset.univ} : Finset (Finset α))).Nonempty := by
    rw [mapFinFamily_univ]
    exact singleton_family_nonempty
  have h1 := ssnppAux_toNetWith_le_norm net (ρ := Fin 1) inferInstance (ILayer.id (Fin 1))
    {Finset.univ} singleton_family_nonempty hfin
  have hid : ILayer.normFactor (ILayer.id (Fin 1)) = 1 := by
    unfold ILayer.normFactor
    have hle : ‖(ILayer.id (Fin 1)).W‖ ≤ 1 := by
      simp [ILayer.id]
    rw [max_eq_left hle]
  have h2 : Net.ssnppAux (toNetWith (Fin 1) inferInstance net (ILayer.id (Fin 1)))
      (mapFinFamily (inputEquiv net) {Finset.univ}) hfin ≤
      iHiddenProd net {Finset.univ} singleton_family_nonempty := by
    calc Net.ssnppAux (toNetWith (Fin 1) inferInstance net (ILayer.id (Fin 1)))
          (mapFinFamily (inputEquiv net) {Finset.univ}) hfin
        ≤ iHiddenProd net {Finset.univ} singleton_family_nonempty * 1 := by
          rw [hid] at h1
          simpa using h1
      _ = iHiddenProd net {Finset.univ} singleton_family_nonempty := mul_one _
  have hass : Net.ssnpp (toScalarNet iα net) =
      Net.ssnppAux (toScalarNet iα net) (mapFinFamily (inputEquiv net) {Finset.univ}) hfin := by
    have huniv : mapFinFamily (inputEquiv net) ({Finset.univ} : Finset (Finset α)) =
        {Finset.univ} := mapFinFamily_univ _
    exact Net.ssnpp_eq_ssnppAux (toScalarNet iα net) _ hfin huniv
  rw [hass]
  exact h2.trans (iHiddenProd_le_normProd net _ _)

end IActNet

end LipschitzNN
