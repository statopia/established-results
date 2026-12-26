import ScannerBlocks
import Tight
import UBlock

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

/-! ## Generic gadget reindexing and iteration -/

lemma ILayer.normFactor_comp_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (L₂ : ILayer β γ) (L₁ : ILayer α β) :
    ILayer.normFactor (ILayer.comp L₂ L₁) ≤
      ILayer.normFactor L₂ * ILayer.normFactor L₁ := by
  classical
  have hnf₂ : (1 : ℝ) ≤ ILayer.normFactor L₂ := ILayer.one_le_normFactor L₂
  have hnf₁ : (1 : ℝ) ≤ ILayer.normFactor L₁ := ILayer.one_le_normFactor L₁
  have h₂ : ‖L₂.W‖ ≤ ILayer.normFactor L₂ := by
    unfold ILayer.normFactor
    exact le_max_right _ _
  have h₁ : ‖L₁.W‖ ≤ ILayer.normFactor L₁ := by
    unfold ILayer.normFactor
    exact le_max_right _ _
  have hmul : ‖L₂.W * L₁.W‖ ≤ ILayer.normFactor L₂ * ILayer.normFactor L₁ :=
    (Matrix.l2_opNorm_mul L₂.W L₁.W).trans
      (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity))
  unfold ILayer.normFactor
  have hprod : (1 : ℝ) ≤ ILayer.normFactor L₂ * ILayer.normFactor L₁ := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ILayer.normFactor L₂ * ILayer.normFactor L₁ :=
        mul_le_mul hnf₂ hnf₁ (by norm_num) (by linarith)
  exact max_le hprod hmul

noncomputable def prefixLayer {α β γ : Type} (iα : Fintype α) (iβ : Fintype β)
    (iγ : Fintype γ) (L : ILayer α β) (net : IActNet β iβ γ iγ) :
    IActNet α iα γ iγ :=
  match net with
  | .id _ _ => .relu iα iβ iβ L (.id β iβ)
  | .relu _ iμ _ L2 rest => .relu iα iμ iγ (ILayer.comp L2 L) rest

lemma evalVec_prefixLayer_relu {α β γ τ : Type} (iα : Fintype α) (iβ : Fintype β)
    (iγ : Fintype γ) (iτ : Fintype τ) (L : ILayer α β) (L2 : ILayer β τ)
    (rest : IActNet τ iτ γ iγ) (x : α → ℝ) :
    IActNet.evalVec (prefixLayer iα iβ iγ L (.relu iβ iτ iγ L2 rest)) x =
      IActNet.evalVec rest (irelu (L2.apply (L.apply x))) := by
  letI : Fintype α := iα
  letI : Fintype β := iβ
  letI : Fintype τ := iτ
  letI : Fintype γ := iγ
  simp [prefixLayer, IActNet.evalVec, ILayer.comp_apply]

lemma evalVec_prefixLayer_id {α β : Type} (iα : Fintype α) (iβ : Fintype β)
    (L : ILayer α β) (x : α → ℝ) :
    IActNet.evalVec (prefixLayer iα iβ iβ L (.id β iβ)) x = irelu (L.apply x) := by
  letI : Fintype α := iα
  letI : Fintype β := iβ
  simp [prefixLayer, IActNet.evalVec]

lemma evalVec_prefixLayer_of_nonneg {α β γ : Type} (iα : Fintype α) (iβ : Fintype β)
    (iγ : Fintype γ) (L : ILayer α β) (net : IActNet β iβ γ iγ) (x : α → ℝ)
    (hx : ∀ a, 0 ≤ L.apply x a) :
    IActNet.evalVec (prefixLayer iα iβ iγ L net) x =
      IActNet.evalVec net (L.apply x) := by
  cases net with
  | id _ _ =>
      rw [evalVec_prefixLayer_id]
      funext a
      simp [irelu, max_eq_left (hx a)]
  | relu iβ' iτ iγ' L2 rest =>
      rw [evalVec_prefixLayer_relu]
      rfl

lemma depth_prefixLayer_le {α β γ : Type} (iα : Fintype α) (iβ : Fintype β)
    (iγ : Fintype γ) (L : ILayer α β) (net : IActNet β iβ γ iγ) :
    IActNet.depth (prefixLayer iα iβ iγ L net) ≤ IActNet.depth net + 1 := by
  cases net with
  | id _ _ => simp [prefixLayer, IActNet.depth]
  | relu iβ' iμ iγ' L2 rest =>
      simp [prefixLayer, IActNet.depth]

lemma depth_prefixLayer_of_pos {α β γ : Type} (iα : Fintype α) (iβ : Fintype β)
    (iγ : Fintype γ) (L : ILayer α β) (net : IActNet β iβ γ iγ)
    (hpos : 0 < IActNet.depth net) :
    IActNet.depth (prefixLayer iα iβ iγ L net) = IActNet.depth net := by
  cases net with
  | id _ _ => simp [IActNet.depth] at hpos
  | relu iβ' iτ iγ' L2 rest =>
      simp [prefixLayer, IActNet.depth]

lemma width_prefixLayer_le {α β γ : Type} (iα : Fintype α) (iβ : Fintype β)
    (iγ : Fintype γ) (L : ILayer α β) :
    ∀ (net : IActNet β iβ γ iγ),
      IActNet.width (prefixLayer iα iβ iγ L net) ≤
        max (Fintype.card α) (IActNet.width net)
  | .id _ _ => by
      simp only [prefixLayer, IActNet.width]
      omega
  | .relu iβ' iμ iγ' L2 rest => by
      simp only [prefixLayer, IActNet.width]
      have h : Fintype.card β ≤ IActNet.width (.relu iβ' iμ iγ' L2 rest) := by
        simp [IActNet.width]
      omega

lemma normProd_prefixLayer_le {α β γ : Type} (iα : Fintype α) (iβ : Fintype β)
    (iγ : Fintype γ) (L : ILayer α β) (net : IActNet β iβ γ iγ) :
    IActNet.normProd (prefixLayer iα iβ iγ L net) ≤
      ILayer.normFactor L * IActNet.normProd net := by
  letI : Fintype α := iα
  letI : Fintype β := iβ
  letI : Fintype γ := iγ
  cases net with
  | id β' iβ' =>
      simp [prefixLayer, IActNet.normProd]
  | relu iβ' iτ iγ' L2 rest =>
      have hcomp := ILayer.normFactor_comp_le L2 L
      have hrest := IActNet.normProd_nonneg rest
      have hL : 0 ≤ ILayer.normFactor L := ILayer.normFactor_nonneg L
      simp only [prefixLayer, IActNet.normProd_relu]
      calc
        ILayer.normFactor (ILayer.comp L2 L) * IActNet.normProd rest
            ≤ (ILayer.normFactor L2 * ILayer.normFactor L) * IActNet.normProd rest :=
              mul_le_mul_of_nonneg_right hcomp hrest
        _ = ILayer.normFactor L * (ILayer.normFactor L2 * IActNet.normProd rest) := by ring

lemma card_output_le_width {α β : Type} {iα : Fintype α} {iβ : Fintype β}
    (net : IActNet α iα β iβ) :
    @Fintype.card β iβ ≤ IActNet.width net := by
  induction net with
  | id α iα => simp [IActNet.width]
  | relu iα iμ iβ L rest ih =>
      simp only [IActNet.width]
      exact le_trans ih (le_max_right _ _)

/-- Embed an indexed block into an ambient state, preserving its hidden depth. -/
noncomputable def embedBlock {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A) : IActBlock S μ S where
  hidden := prefixLayer inferInstance inferInstance inferInstance (ILayer.perm e) B.hidden
  out := ILayer.comp (ILayer.perm e.symm) B.out

lemma evalVec_embedBlock {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A) (x : S → ℝ) (hx : ∀ s, 0 ≤ x s) :
    IActBlock.evalVec (embedBlock e B) x =
      fun s => IActBlock.evalVec B (fun a => x (e.symm a)) (e s) := by
  classical
  unfold embedBlock IActBlock.evalVec
  simp only [ILayer.comp_apply]
  have hpre : IActNet.evalVec
      (prefixLayer inferInstance inferInstance inferInstance (ILayer.perm e) B.hidden) x =
      IActNet.evalVec B.hidden (fun a => x (e.symm a)) := by
    have hnonneg : ∀ a, 0 ≤ (ILayer.perm e).apply x a := by
      intro a
      rw [ILayer.perm_apply]
      exact hx (e.symm a)
    rw [evalVec_prefixLayer_of_nonneg _ _ _ _ _ _ hnonneg, ILayer.perm_apply]
  rw [hpre]
  funext s
  rw [ILayer.perm_apply]
  rfl

lemma depth_embedBlock_of_pos {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A) (hpos : 0 < B.hidden.depth) :
    (embedBlock e B).hidden.depth = B.hidden.depth := by
  unfold embedBlock
  exact depth_prefixLayer_of_pos _ _ _ _ _ hpos

lemma width_embedBlock_le {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A) :
    (embedBlock e B).hidden.width ≤
      max (Fintype.card S) (IActNet.width B.hidden) := by
  unfold embedBlock
  exact width_prefixLayer_le _ _ _ _ _

lemma normProd_embedBlock_le {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A) :
    IActNet.normProd (embedBlock e B).hidden ≤ IActNet.normProd B.hidden := by
  unfold embedBlock
  have h := normProd_prefixLayer_le (α := S) (β := A) (γ := μ)
    (inferInstance : Fintype S) (inferInstance : Fintype A) (inferInstance : Fintype μ)
    (ILayer.perm e) B.hidden
  rwa [ILayer.perm_normFactor_eq, one_mul] at h

/-- Chain two state blocks without inserting an extra hidden layer. -/
noncomputable def chainBlock {α μ ν : Type} [Fintype α] [Fintype μ] [Fintype ν]
    (A : IActBlock α μ α) (B : IActBlock α ν α) : IActBlock α ν α where
  hidden := IActNet.comp A.hidden
    (prefixLayer inferInstance inferInstance inferInstance A.out B.hidden)
  out := B.out

lemma evalVec_chainBlock {α μ ν : Type} [Fintype α] [Fintype μ] [Fintype ν]
    (A : IActBlock α μ α) (B : IActBlock α ν α) (x : α → ℝ)
    (hA : ∀ a, 0 ≤ IActBlock.evalVec A x a) :
    IActBlock.evalVec (chainBlock A B) x = IActBlock.evalVec B (IActBlock.evalVec A x) := by
  unfold chainBlock IActBlock.evalVec
  rw [IActNet.evalVec_comp]
  have hpre := evalVec_prefixLayer_of_nonneg inferInstance inferInstance inferInstance
    A.out B.hidden (IActNet.evalVec A.hidden x) hA
  rw [hpre]

lemma depth_chainBlock_le {α μ ν : Type} [Fintype α] [Fintype μ] [Fintype ν]
    (A : IActBlock α μ α) (B : IActBlock α ν α) :
    (chainBlock A B).hidden.depth ≤ A.hidden.depth + B.hidden.depth + 1 := by
  unfold chainBlock
  rw [IActNet.depth_comp]
  have := depth_prefixLayer_le inferInstance inferInstance inferInstance A.out B.hidden
  omega

lemma depth_chainBlock_of_pos {α μ ν : Type} [Fintype α] [Fintype μ] [Fintype ν]
    (A : IActBlock α μ α) (B : IActBlock α ν α) (hB : 0 < B.hidden.depth) :
    (chainBlock A B).hidden.depth = A.hidden.depth + B.hidden.depth := by
  unfold chainBlock
  rw [IActNet.depth_comp, depth_prefixLayer_of_pos _ _ _ _ _ hB]

lemma width_chainBlock_le {α μ ν : Type} [Fintype α] [Fintype μ] [Fintype ν]
    (A : IActBlock α μ α) (B : IActBlock α ν α) :
    (chainBlock A B).hidden.width ≤
      max (IActNet.width A.hidden) (IActNet.width B.hidden) := by
  unfold chainBlock
  have hcomp := IActNet.width_comp_le A.hidden
    (prefixLayer inferInstance inferInstance inferInstance A.out B.hidden)
  have hpre := width_prefixLayer_le inferInstance inferInstance inferInstance A.out B.hidden
  have hcard : Fintype.card μ ≤ IActNet.width A.hidden := card_output_le_width A.hidden
  calc
    (IActNet.comp A.hidden
        (prefixLayer inferInstance inferInstance inferInstance A.out B.hidden)).width
        ≤ max (IActNet.width A.hidden)
            (IActNet.width (prefixLayer inferInstance inferInstance inferInstance A.out B.hidden)) :=
          hcomp
    _ ≤ max (IActNet.width A.hidden)
          (max (Fintype.card μ) (IActNet.width B.hidden)) :=
        max_le_max le_rfl hpre
    _ ≤ max (IActNet.width A.hidden) (IActNet.width B.hidden) := by
        refine max_le (le_max_left _ _) ?_
        exact max_le (hcard.trans (le_max_left _ _)) (le_max_right _ _)

lemma normProd_chainBlock_le {α μ ν : Type} [Fintype α] [Fintype μ] [Fintype ν]
    (A : IActBlock α μ α) (B : IActBlock α ν α) :
    IActNet.normProd (chainBlock A B).hidden ≤
      IActNet.normProd A.hidden *
        (ILayer.normFactor A.out * IActNet.normProd B.hidden) := by
  unfold chainBlock
  have hcomp := IActNet.normProd_comp_le A.hidden
    (prefixLayer inferInstance inferInstance inferInstance A.out B.hidden)
  have hpre := normProd_prefixLayer_le inferInstance inferInstance inferInstance A.out B.hidden
  have hA0 : 0 ≤ IActNet.normProd A.hidden := IActNet.normProd_nonneg A.hidden
  exact hcomp.trans (mul_le_mul_of_nonneg_left hpre hA0)

/-! ## Finite-state sum splitting equivalences -/

noncomputable def splitTwoEquiv {σ : Type} [DecidableEq σ] (s c : σ) (hsc : s ≠ c) :
    σ ≃ Unit ⊕ (Unit ⊕ {t : σ // t ≠ s ∧ t ≠ c}) where
  toFun t := by
    by_cases ht : t = s
    · exact Sum.inl ()
    · by_cases hc : t = c
      · exact Sum.inr (Sum.inl ())
      · exact Sum.inr (Sum.inr ⟨t, ht, hc⟩)
  invFun u := match u with
    | Sum.inl _ => s
    | Sum.inr (Sum.inl _) => c
    | Sum.inr (Sum.inr t) => t.1
  left_inv t := by
    by_cases ht : t = s
    · subst ht; simp
    · by_cases hc : t = c
      · subst hc; simp [ht]
      · simp [ht, hc]
  right_inv u := by
    rcases u with u | u
    · cases u; simp
    · rcases u with u | t
      · cases u; simp [hsc.symm]
      · have ht1 : t.1 ≠ s := t.2.1
        have ht2 : t.1 ≠ c := t.2.2
        simp [ht1, ht2]

noncomputable def splitVecEquiv {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s : σ) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) :
    σ ≃ Unit ⊕ (ι ⊕ {t : σ // t ≠ s ∧ ∀ i, coords i ≠ t}) where
  toFun t := by
    by_cases ht : t = s
    · exact Sum.inl ()
    · by_cases h : ∃ i, coords i = t
      · exact Sum.inr (Sum.inl (Classical.choose h))
      · exact Sum.inr (Sum.inr ⟨t, ht, fun i hi => h ⟨i, hi⟩⟩)
  invFun u := match u with
    | Sum.inl _ => s
    | Sum.inr (Sum.inl i) => coords i
    | Sum.inr (Sum.inr t) => t.1
  left_inv t := by
    by_cases ht : t = s
    · subst ht; simp
    · by_cases h : ∃ i, coords i = t
      · have hc := Classical.choose_spec h
        simp [ht, h, hc]
      · simp [ht, h]
  right_inv u := by
    rcases u with u | u
    · cases u; simp
    · rcases u with i | t
      · have hnot_i := hnot i
        have h : ∃ i', coords i' = coords i := ⟨i, rfl⟩
        have hchoose : Classical.choose h = i := by
          apply hinj
          exact Classical.choose_spec h
        simp [hnot_i, h, hchoose]
      · have ht1 : t.1 ≠ s := t.2.1
        have ht2 : ∀ i, coords i ≠ t.1 := t.2.2
        have hno : ¬ ∃ i, coords i = t.1 := by
          intro h; obtain ⟨i, hi⟩ := h; exact ht2 i hi
        simp [ht1, hno]

noncomputable def splitMaskEquiv {σ ι : Type} [DecidableEq σ] [DecidableEq ι]
    (s c : σ) (hsc : s ≠ c) (coords : ι → σ) (hinj : Function.Injective coords)
    (hnotS : ∀ i, coords i ≠ s) (hnotC : ∀ i, coords i ≠ c) :
    σ ≃ Unit ⊕ (Unit ⊕ (ι ⊕ {t : σ // t ≠ s ∧ t ≠ c ∧ ∀ i, coords i ≠ t})) where
  toFun t := by
    by_cases ht : t = s
    · exact Sum.inl ()
    · by_cases hc : t = c
      · exact Sum.inr (Sum.inl ())
      · by_cases h : ∃ i, coords i = t
        · exact Sum.inr (Sum.inr (Sum.inl (Classical.choose h)))
        · exact Sum.inr (Sum.inr (Sum.inr ⟨t, ht, hc, fun i hi => h ⟨i, hi⟩⟩))
  invFun u := match u with
    | Sum.inl _ => s
    | Sum.inr (Sum.inl _) => c
    | Sum.inr (Sum.inr (Sum.inl i)) => coords i
    | Sum.inr (Sum.inr (Sum.inr t)) => t.1
  left_inv t := by
    by_cases ht : t = s
    · subst ht; simp
    · by_cases hc : t = c
      · subst hc; simp [ht]
      · by_cases h : ∃ i, coords i = t
        · have hch := Classical.choose_spec h
          simp [ht, hc, h, hch]
        · simp [ht, hc, h]
  right_inv u := by
    match u with
    | Sum.inl _ => simp
    | Sum.inr (Sum.inl _) => simp [hsc.symm]
    | Sum.inr (Sum.inr (Sum.inl i)) =>
        have hnot_i := hnotS i
        have hnot_ic := hnotC i
        have h : ∃ i', coords i' = coords i := ⟨i, rfl⟩
        have hchoose : Classical.choose h = i := by
          apply hinj
          exact Classical.choose_spec h
        simp [hnot_i, hnot_ic, h, hchoose]
    | Sum.inr (Sum.inr (Sum.inr t)) =>
        have ht1 : t.1 ≠ s := t.2.1
        have ht2 : t.1 ≠ c := t.2.2.1
        have ht3 : ∀ i, coords i ≠ t.1 := t.2.2.2
        have hno : ¬ ∃ i, coords i = t.1 := by
          intro h; obtain ⟨i, hi⟩ := h; exact ht3 i hi
        simp [ht1, ht2, hno]

end Scan

end LipschitzNN
