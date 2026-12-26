import ScanCore

set_option maxHeartbeats 4000000
open BigOperators

namespace LipschitzNN

namespace Scan

noncomputable def identityActBlock (S : Type) [Fintype S] [DecidableEq S] :
    IActBlock S S S where
  hidden := .id S inferInstance
  out := ILayer.id S

@[simp] lemma evalVec_identityActBlock (S : Type) [Fintype S] [DecidableEq S] (x : S → ℝ) :
    IActBlock.evalVec (identityActBlock S) x = x := by
  simp [identityActBlock, IActBlock.evalVec]

@[simp] lemma depth_identityActBlock (S : Type) [Fintype S] [DecidableEq S] :
    (identityActBlock S).hidden.depth = 0 := rfl

@[simp] lemma width_identityActBlock (S : Type) [Fintype S] [DecidableEq S] :
    (identityActBlock S).hidden.width = Fintype.card S := rfl

@[simp] lemma normProd_identityActBlock (S : Type) [Fintype S] [DecidableEq S] :
    IActNet.normProd (identityActBlock S).hidden = 1 := by
  simp [identityActBlock, IActNet.normProd]

lemma embedBlock_nonneg {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A) {x : S → ℝ} (hx : ∀ s, 0 ≤ x s)
    (hB : ∀ a, 0 ≤ IActBlock.evalVec B (fun a => x (e.symm a)) a) :
    ∀ s, 0 ≤ IActBlock.evalVec (embedBlock e B) x s := by
  intro s
  rw [evalVec_embedBlock e B x hx]
  exact hB (e s)

lemma normFactor_out_embedBlock_le_one {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A)
    (hout : ILayer.normFactor B.out ≤ 1) :
    ILayer.normFactor (embedBlock e B).out ≤ 1 := by
  classical
  unfold embedBlock
  have hperm : ILayer.normFactor (ILayer.perm e.symm) = 1 := ILayer.perm_normFactor_eq _
  have hcomp := ILayer.normFactor_comp_le (ILayer.perm e.symm) B.out
  rw [hperm, one_mul] at hcomp
  exact hcomp.trans hout

/-- Existentially package a state block with its hidden finite type. -/
structure SigBlock (S : Type) [Fintype S] where
  μ : Type
  iμ : Fintype μ
  block : @IActBlock S inferInstance μ iμ S

noncomputable def SigBlock.evalVec {S : Type} [Fintype S] (B : SigBlock S) (x : S → ℝ) :
    S → ℝ :=
  letI : Fintype B.μ := B.iμ
  IActBlock.evalVec B.block x

noncomputable def SigBlock.depth {S : Type} [Fintype S] (B : SigBlock S) : ℕ :=
  letI : Fintype B.μ := B.iμ
  B.block.hidden.depth

noncomputable def SigBlock.width {S : Type} [Fintype S] (B : SigBlock S) : ℕ :=
  letI : Fintype B.μ := B.iμ
  B.block.hidden.width

noncomputable def SigBlock.normProd {S : Type} [Fintype S] (B : SigBlock S) : ℝ :=
  letI : Fintype B.μ := B.iμ
  IActNet.normProd B.block.hidden

noncomputable def SigBlock.outFactor {S : Type} [Fintype S] (B : SigBlock S) : ℝ :=
  letI : Fintype B.μ := B.iμ
  ILayer.normFactor B.block.out

lemma SigBlock.one_le_outFactor {S : Type} [Fintype S] (B : SigBlock S) :
    1 ≤ B.outFactor := by
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  exact ILayer.one_le_normFactor BA.out

lemma SigBlock.one_le_normProd {S : Type} [Fintype S] (B : SigBlock S) :
    1 ≤ B.normProd := by
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  exact IActNet.one_le_normProd BA.hidden

noncomputable def SigBlock.chain {S : Type} [Fintype S] (A B : SigBlock S) : SigBlock S :=
  letI : Fintype A.μ := A.iμ
  letI : Fintype B.μ := B.iμ
  { μ := B.μ
    iμ := B.iμ
    block := chainBlock A.block B.block }

lemma SigBlock.evalVec_chain {S : Type} [Fintype S] (A B : SigBlock S) (x : S → ℝ)
    (hA : ∀ s, 0 ≤ A.evalVec x s) :
    (A.chain B).evalVec x = B.evalVec (A.evalVec x) := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  exact evalVec_chainBlock BA BB x (by simpa [SigBlock.evalVec] using hA)

lemma SigBlock.depth_chain {S : Type} [Fintype S] (A B : SigBlock S)
    (hB : 0 < B.depth) : (A.chain B).depth = A.depth + B.depth := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  exact depth_chainBlock_of_pos BA BB (by simpa [SigBlock.depth] using hB)

lemma SigBlock.width_chain {S : Type} [Fintype S] (A B : SigBlock S) :
    (A.chain B).width ≤ max A.width B.width := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  exact width_chainBlock_le BA BB

lemma SigBlock.outFactor_chain {S : Type} [Fintype S] (A B : SigBlock S) :
    (A.chain B).outFactor = B.outFactor := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  simp [SigBlock.outFactor, SigBlock.chain, chainBlock]

lemma SigBlock.normProd_chain {S : Type} [Fintype S] (A B : SigBlock S) :
    (A.chain B).normProd ≤ A.normProd * (A.outFactor * B.normProd) := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  exact normProd_chainBlock_le BA BB

noncomputable def chainList {S : Type} [Fintype S] :
    SigBlock S → List (SigBlock S) → SigBlock S
  | B, [] => B
  | B, C :: Cs => chainList (B.chain C) Cs

lemma evalVec_chainList {S : Type} [Fintype S] :
    (B : SigBlock S) → (Cs : List (SigBlock S)) → (x : S → ℝ) →
    (∀ s, 0 ≤ x s) →
    (∀ s, 0 ≤ B.evalVec x s) →
    (∀ C ∈ Cs, ∀ y : S → ℝ, (∀ s, 0 ≤ y s) → ∀ s, 0 ≤ C.evalVec y s) →
    (chainList B Cs).evalVec x = Cs.foldl (fun y C => C.evalVec y) (B.evalVec x)
  | B, [], x, _, _, _ => by simp [chainList]
  | B, C :: Cs, x, hx, hB, hpos => by
      have hBC := SigBlock.evalVec_chain B C x hB
      have hBCnonneg : ∀ s, 0 ≤ (B.chain C).evalVec x s := by
        rw [hBC]
        exact hpos C (by simp) (B.evalVec x) hB
      have hrest : ∀ D ∈ Cs, ∀ y : S → ℝ, (∀ s, 0 ≤ y s) → ∀ s, 0 ≤ D.evalVec y s := by
        intro D hD
        exact hpos D (by simp [hD])
      simp only [chainList, List.foldl_cons]
      rw [evalVec_chainList (B.chain C) Cs x hx hBCnonneg hrest]
      change Cs.foldl (fun y D => D.evalVec y) ((B.chain C).evalVec x) = _
      rw [hBC]

lemma depth_chainList {S : Type} [Fintype S] :
    (B : SigBlock S) → (Cs : List (SigBlock S)) →
    (∀ C ∈ Cs, 0 < C.depth) →
    (chainList B Cs).depth = B.depth + (Cs.map SigBlock.depth).sum
  | B, [], _ => by simp [chainList]
  | B, C :: Cs, hpos => by
      have hC : 0 < C.depth := hpos C (by simp)
      have hrest : ∀ D ∈ Cs, 0 < D.depth := by
        intro D hD
        exact hpos D (by simp [hD])
      simp only [chainList, List.map_cons, List.sum_cons]
      rw [depth_chainList (B.chain C) Cs hrest, SigBlock.depth_chain B C hC]
      omega

noncomputable def listWidth {α : Type*} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => max (f a) (listWidth f l)

lemma width_chainList {S : Type} [Fintype S] :
    (B : SigBlock S) → (Cs : List (SigBlock S)) →
    (chainList B Cs).width ≤ max B.width (listWidth SigBlock.width Cs)
  | B, [] => by simp [chainList, listWidth]
  | B, C :: Cs => by
      have h := width_chainList (B.chain C) Cs
      have hc := SigBlock.width_chain B C
      simp only [chainList, listWidth]
      let Lw := listWidth SigBlock.width Cs
      have hCtarget : C.width ≤ max B.width (max C.width Lw) :=
        le_trans (le_max_left C.width Lw) (le_max_right B.width _)
      have hBtarget : (B.chain C).width ≤ max B.width (max C.width Lw) :=
        hc.trans (max_le (le_max_left _ _) hCtarget)
      have hLtarget : Lw ≤ max B.width (max C.width Lw) :=
        le_trans (le_max_right C.width Lw) (le_max_right B.width _)
      exact h.trans (max_le hBtarget hLtarget)

lemma outFactor_chainList {S : Type} [Fintype S] :
    (B : SigBlock S) → (Cs : List (SigBlock S)) →
    (chainList B Cs).outFactor =
      Cs.foldl (fun _ C => C.outFactor) B.outFactor
  | B, [] => by simp [chainList]
  | B, C :: Cs => by
      simp only [chainList, List.foldl_cons]
      rw [outFactor_chainList (B.chain C) Cs, SigBlock.outFactor_chain B C]

lemma normProd_chainList_le {S : Type} [Fintype S] :
    (B : SigBlock S) → (Cs : List (SigBlock S)) →
    B.outFactor ≤ 1 →
    (∀ C ∈ Cs, C.outFactor ≤ 1 ∧ 0 ≤ C.normProd) →
    (chainList B Cs).normProd ≤ B.normProd * (Cs.map (fun C => C.normProd)).prod
  | B, [], _, _ => by simp [chainList]
  | B, C :: Cs, hB, h => by
      have hC := h C (by simp)
      have hrest : ∀ D ∈ Cs, D.outFactor ≤ 1 ∧ 0 ≤ D.normProd := by
        intro D hD; exact h D (by simp [hD])
      have ih := normProd_chainList_le (B.chain C) Cs
        (by rw [SigBlock.outFactor_chain]; exact hC.1) hrest
      have h1 := SigBlock.normProd_chain B C
      have hB0 : 0 ≤ B.normProd := by
        rcases B with ⟨μ, iμ, BA⟩
        letI : Fintype μ := iμ
        exact IActNet.normProd_nonneg BA.hidden
      have hprod0 : 0 ≤ (Cs.map (fun D => D.normProd)).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨D, hD, rfl⟩
        exact (hrest D hD).2
      have hBout1 : B.outFactor = 1 := le_antisymm hB (SigBlock.one_le_outFactor B)
      calc
        (chainList B (C :: Cs)).normProd
            ≤ (B.chain C).normProd * (Cs.map (fun D => D.normProd)).prod := ih
        _ ≤ (B.normProd * (B.outFactor * C.normProd)) *
              (Cs.map (fun D => D.normProd)).prod :=
              mul_le_mul_of_nonneg_right h1 hprod0
        _ = B.normProd * (C.normProd * (Cs.map (fun D => D.normProd)).prod) := by
              rw [hBout1]; ring
        _ = B.normProd * ((C :: Cs).map (fun D => D.normProd)).prod := by simp

/-! ## Admissibility-preserving split norm products

The global operator norm of a scanner block is not small: its final max/min
readout may have a row of norm `√2`, for instance.  The paper instead charges
each layer against the admissible row/column submatrices exposed by the
preceding layer.  The following definitions and lemmas make that product
available when scanner blocks are chained. -/

lemma iSubmatrixNorm_le_iLayerFactor {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (S : Finset β) (T : Finset α)
    (hS : IAdmissible L S) (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (hT : T ∈ prev) : iSubmatrixNorm L S T ≤ iLayerFactor L prev hprev := by
  classical
  unfold iLayerFactor
  let vals := ((iAdmissibleSets L).product prev).image
    (fun ST => iSubmatrixNorm L ST.1 ST.2)
  have hmem : iSubmatrixNorm L S T ∈ vals := by
    refine Finset.mem_image.mpr ⟨(S, T), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨(mem_iAdmissibleSets L S).mpr hS, hT⟩
  exact Finset.le_sup' (s := vals) (f := id) hmem

lemma iLayerFactor_mono {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) {prev₁ prev₂ : Finset (Finset α)}
    (hsub : prev₁ ⊆ prev₂) (h₁ : prev₁.Nonempty) (h₂ : prev₂.Nonempty) :
    iLayerFactor L prev₁ h₁ ≤ iLayerFactor L prev₂ h₂ := by
  classical
  unfold iLayerFactor
  refine Finset.sup'_le _ _ ?_
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨⟨S, T⟩, hST, rfl⟩
  rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
  exact iSubmatrixNorm_le_iLayerFactor L S T ((mem_iAdmissibleSets L S).mp hS)
    prev₂ h₂ (hsub hT)

lemma iLayerFactor_comp_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (L₂ : ILayer β γ) (L₁ : ILayer α β)
    (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (h₁univ : iAdmissibleSets L₁ = Finset.univ) :
    iLayerFactor (ILayer.comp L₂ L₁) prev hprev ≤
      iLayerFactor L₂ (Finset.univ : Finset (Finset β)) ⟨∅, by simp⟩ *
        iLayerFactor L₁ prev hprev := by
  classical
  let g₂ : ℝ := iLayerFactor L₂ (Finset.univ : Finset (Finset β)) ⟨∅, by simp⟩
  let g₁ : ℝ := iLayerFactor L₁ prev hprev
  have hg₂ : 0 ≤ g₂ := iLayerFactor_nonneg L₂ _ _
  have hg₁ : 0 ≤ g₁ := iLayerFactor_nonneg L₁ prev hprev
  have hbound : IBoundOn (ILayer.comp L₂ L₁) prev (g₂ * g₁) := by
    intro S T hS hT
    have hS₂ : IAdmissible L₂ S := IAdmissible.of_comp L₂ L₁ hS
    have hS₁ : IAdmissible L₁ Finset.univ := by
      rw [← mem_iAdmissibleSets]
      rw [h₁univ]
      exact Finset.mem_univ _
    have h₂ := iSubmatrixNorm_le_iLayerFactor L₂ S Finset.univ hS₂
      (Finset.univ : Finset (Finset β)) ⟨∅, by simp⟩ (by simp)
    have h₁ := iSubmatrixNorm_le_iLayerFactor L₁ Finset.univ T hS₁ prev hprev hT
    exact iSubmatrixNorm_comp_le L₂ L₁ S T hg₂ hg₁ h₂ h₁
  exact iLayerFactor_le_of_boundOn hprev subset_rfl hbound

lemma tailFamily_mono : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → {prev₁ prev₂ : Finset (Finset α)} →
    prev₁ ⊆ prev₂ → IActNet.tailFamily net prev₁ ⊆ IActNet.tailFamily net prev₂
  | _, _, _, _, .id _ _, _, _, h => h
  | _, _, _, _, .relu _ _ _ _ _, _, _, _ => subset_rfl

lemma iHiddenProd_mono : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → {prev₁ prev₂ : Finset (Finset α)} →
    (hsub : prev₁ ⊆ prev₂) → (h₁ : prev₁.Nonempty) → (h₂ : prev₂.Nonempty) →
    IActNet.iHiddenProd net prev₁ h₁ ≤ IActNet.iHiddenProd net prev₂ h₂
  | _, _, _, _, .id _ _, _, _, _, _, _ => by simp [IActNet.iHiddenProd]
  | α, iα, _, _, .relu _ iμ _ L rest, prev₁, prev₂, hsub, h₁, h₂ => by
      letI : Fintype α := iα
      letI : Fintype _ := iμ
      have hL := iLayerFactor_mono L hsub h₁ h₂
      have hrest : IActNet.iHiddenProd rest (iAdmissibleSets L) (iAdmissibleSets_nonempty L) ≤
          IActNet.iHiddenProd rest (iAdmissibleSets L) (iAdmissibleSets_nonempty L) := le_rfl
      have hrest0 : 0 ≤ IActNet.iHiddenProd rest (iAdmissibleSets L)
          (iAdmissibleSets_nonempty L) :=
        IActNet.iHiddenProd_nonneg rest _ _
      simpa [IActNet.iHiddenProd] using
        mul_le_mul hL hrest hrest0 (iLayerFactor_nonneg L prev₂ h₂)

lemma iHiddenProd_comp_eq : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {γ : Type} → {iγ : Fintype γ} →
    (A : IActNet α iα β iβ) → (C : IActNet β iβ γ iγ) →
    (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    IActNet.iHiddenProd (IActNet.comp A C) prev hprev =
      IActNet.iHiddenProd A prev hprev *
        IActNet.iHiddenProd C (IActNet.tailFamily A prev)
          (IActNet.tailFamily_nonempty A prev hprev)
  | _, _, _, _, _, _, .id _ _, C, prev, hprev => by
      simp [IActNet.comp, IActNet.iHiddenProd, IActNet.tailFamily]
  | α, iα, _, _, _, _, .relu _ iμ _ L rest, C, prev, hprev => by
      letI : Fintype α := iα
      letI : Fintype _ := iμ
      rw [IActNet.comp, IActNet.iHiddenProd, IActNet.iHiddenProd]
      rw [iHiddenProd_comp_eq rest C (iAdmissibleSets L) (iAdmissibleSets_nonempty L)]
      simp only [IActNet.tailFamily, IActNet.iHiddenProd]
      ring

lemma tailFamily_comp : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {γ : Type} → {iγ : Fintype γ} →
    (A : IActNet α iα β iβ) → (C : IActNet β iβ γ iγ) →
    (prev : Finset (Finset α)) →
    IActNet.tailFamily (IActNet.comp A C) prev =
      IActNet.tailFamily C (IActNet.tailFamily A prev)
  | _, _, _, _, _, _, .id _ _, C, prev => by
      simp [IActNet.comp, IActNet.tailFamily]
  | α, iα, _, _, _, _, .relu _ iμ _ L rest, C, prev => by
      letI : Fintype α := iα
      letI : Fintype _ := iμ
      simp only [IActNet.comp, IActNet.tailFamily]
      exact tailFamily_comp rest C (iAdmissibleSets L)

lemma iAdmissibleSets_comp_subset {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (L₂ : ILayer β γ) (L₁ : ILayer α β) :
    iAdmissibleSets (ILayer.comp L₂ L₁) ⊆ iAdmissibleSets L₂ := by
  classical
  intro S hS
  rw [mem_iAdmissibleSets] at hS ⊢
  exact IAdmissible.of_comp L₂ L₁ hS

lemma noOppositeRows_iAdmissibleSets {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β)
    (h : ∀ i j, i ≠ j → ¬ (L.W i = -L.W j ∧ L.b i = -L.b j)) :
    iAdmissibleSets L = Finset.univ := by
  classical
  ext S
  simp only [Finset.mem_univ, iff_true]
  rw [mem_iAdmissibleSets]
  intro i _ j _ hij
  exact h i j hij

lemma comp_perm_W_apply {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (L : ILayer μ A) (i : S) (a : μ) :
    (ILayer.comp (ILayer.perm e.symm) L).W i a = L.W (e i) a := by
  classical
  simp only [ILayer.comp, ILayer.perm, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e i)]
  · rw [if_pos (by simp)]
    simp
  · intro j _ hj
    have hne : i ≠ e.symm j := by
      intro h
      exact hj (by simpa using (congrArg e h).symm)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma comp_perm_b_apply {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (L : ILayer μ A) (i : S) :
    (ILayer.comp (ILayer.perm e.symm) L).b i = L.b (e i) := by
  classical
  simp only [ILayer.comp, ILayer.perm, Matrix.mulVec, dotProduct, Matrix.of_apply,
    add_zero]
  rw [Finset.sum_eq_single (e i)]
  · rw [if_pos (by simp)]
    simp
  · intro j _ hj
    have hne : i ≠ e.symm j := by
      intro h
      exact hj (by simpa using (congrArg e h).symm)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma noOppositeRows_imp_comp_perm {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (L : ILayer μ A)
    (hL : ∀ i j, i ≠ j → ¬ (L.W i = -L.W j ∧ L.b i = -L.b j)) :
    ∀ i j : S, i ≠ j →
      ¬ ((ILayer.comp (ILayer.perm e.symm) L).W i =
          -(ILayer.comp (ILayer.perm e.symm) L).W j ∧
        (ILayer.comp (ILayer.perm e.symm) L).b i =
          -(ILayer.comp (ILayer.perm e.symm) L).b j) := by
  intro i j hij hneg
  apply hL (e i) (e j) (fun h => hij (e.injective h))
  constructor
  · funext a
    have := congrFun hneg.1 a
    simpa [comp_perm_W_apply] using this
  · simpa [comp_perm_b_apply] using hneg.2

lemma noOppositeRows_id (S : Type) [Fintype S] [DecidableEq S] :
    ∀ i j : S, i ≠ j → ¬ ((ILayer.id S).W i = -(ILayer.id S).W j ∧
      (ILayer.id S).b i = -(ILayer.id S).b j) := by
  intro i j hij hneg
  have hrow := congrFun hneg.1 i
  simp [ILayer.id, Matrix.one_apply] at hrow
  have hji := congrFun hneg.1 j
  simp [ILayer.id, Matrix.one_apply, hij, hij.symm] at hji

lemma noOppositeRows_perm {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) :
    ∀ i j : β, i ≠ j → ¬ ((ILayer.perm e).W i = -(ILayer.perm e).W j ∧
      (ILayer.perm e).b i = -(ILayer.perm e).b j) := by
  intro i j hij hneg
  have hrow := congrFun hneg.1 (e.symm i)
  simp [ILayer.perm, hij.symm] at hrow

lemma noOppositeRows_iMaxMinLayer2 (rho : ℝ) (α : Type) [Fintype α] :
    ∀ i j : TwoState α, i ≠ j →
      ¬ ((iMaxMinLayer2 rho α).W i = -(iMaxMinLayer2 rho α).W j ∧
        (iMaxMinLayer2 rho α).b i = -(iMaxMinLayer2 rho α).b j) := by
  classical
  intro i j hij hneg
  rcases i with u | a
  · cases u
    rcases j with u | b
    · cases u; exact hij rfl
    · have hval := congrFun hneg.1 (Sum.inr b)
      simp [iMaxMinLayer2] at hval
  · rcases j with u | b
    · cases u
      have hval := congrFun hneg.1 (Sum.inr a)
      simp [iMaxMinLayer2] at hval
    · have hab : a ≠ b := fun h => hij (by rw [h])
      have hval := congrFun hneg.1 (Sum.inr a)
      have hval2 := congrFun hneg.1 (Sum.inr b)
      simp [iMaxMinLayer2, hab, hab.symm] at hval hval2

lemma iMaxMinLayer2_iAdmissibleSets (rho : ℝ) (α : Type) [Fintype α] :
    iAdmissibleSets (iMaxMinLayer2 rho α) = Finset.univ :=
  noOppositeRows_iAdmissibleSets _ (noOppositeRows_iMaxMinLayer2 rho α)

lemma iAdmissibleSets_id (S : Type) [Fintype S] [DecidableEq S] :
    iAdmissibleSets (ILayer.id S) = Finset.univ :=
  noOppositeRows_iAdmissibleSets _ (noOppositeRows_id S)

noncomputable def SigBlock.splitFactor {S : Type} [Fintype S]
    (B : SigBlock S) (prev : Finset (Finset S)) (hprev : prev.Nonempty) : ℝ := by
  classical
  letI : Fintype B.μ := B.iμ
  exact IActNet.iHiddenProd B.block.hidden prev hprev *
    iLayerFactor B.block.out (IActNet.tailFamily B.block.hidden prev)
      (IActNet.tailFamily_nonempty B.block.hidden prev hprev)

lemma SigBlock.splitFactor_nonneg {S : Type} [Fintype S] (B : SigBlock S)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    0 ≤ B.splitFactor prev hprev := by
  classical
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  exact mul_nonneg (IActNet.iHiddenProd_nonneg BA.hidden prev hprev)
    (iLayerFactor_nonneg BA.out _ _)

lemma IActNet.splitFactor_mono {α β : Type} [Fintype α] [Fintype β]
    (net : IActNet α inferInstance β inferInstance) (out : ILayer β β)
    {prev₁ prev₂ : Finset (Finset α)} (hsub : prev₁ ⊆ prev₂)
    (h₁ : prev₁.Nonempty) (h₂ : prev₂.Nonempty) :
    IActNet.iHiddenProd net prev₁ h₁ *
        iLayerFactor out (IActNet.tailFamily net prev₁)
          (IActNet.tailFamily_nonempty net prev₁ h₁) ≤
      IActNet.iHiddenProd net prev₂ h₂ *
        iLayerFactor out (IActNet.tailFamily net prev₂)
          (IActNet.tailFamily_nonempty net prev₂ h₂) := by
  have hh := iHiddenProd_mono net hsub h₁ h₂
  have ht := tailFamily_mono net hsub
  have hf := iLayerFactor_mono out ht (IActNet.tailFamily_nonempty net prev₁ h₁)
    (IActNet.tailFamily_nonempty net prev₂ h₂)
  have hh0 : 0 ≤ IActNet.iHiddenProd net prev₁ h₁ :=
    IActNet.iHiddenProd_nonneg net prev₁ h₁
  have hf0 : 0 ≤ iLayerFactor out (IActNet.tailFamily net prev₁)
      (IActNet.tailFamily_nonempty net prev₁ h₁) :=
    iLayerFactor_nonneg out _ _
  exact mul_le_mul hh hf hf0 (IActNet.iHiddenProd_nonneg net prev₂ h₂)

lemma iHiddenProd_prefixLayer_mul_tail_le {α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (L₀ : ILayer α β) :
    (C : IActNet β inferInstance γ inferInstance) →
    (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    iAdmissibleSets L₀ = Finset.univ → (out : ILayer γ δ) →
    IActNet.iHiddenProd
        (prefixLayer inferInstance inferInstance inferInstance L₀ C) prev hprev *
      iLayerFactor out
        (IActNet.tailFamily (prefixLayer inferInstance inferInstance inferInstance L₀ C) prev)
        (IActNet.tailFamily_nonempty _ prev hprev) ≤
    iLayerFactor L₀ prev hprev *
      (IActNet.iHiddenProd C (Finset.univ : Finset (Finset β)) ⟨∅, by simp⟩ *
        iLayerFactor out (IActNet.tailFamily C (Finset.univ : Finset (Finset β)))
          (IActNet.tailFamily_nonempty C _ ⟨∅, by simp⟩))
  | .id _ _, prev, hprev, hL₀, out => by
      simp only [prefixLayer, IActNet.iHiddenProd, IActNet.tailFamily, hL₀]
      rw [mul_one, one_mul]
  | .relu _ iμ _ L₁ rest, prev, hprev, hL₀, out => by
      letI : Fintype _ := iμ
      simp only [prefixLayer, IActNet.iHiddenProd, IActNet.tailFamily]
      have hsub : iAdmissibleSets (ILayer.comp L₁ L₀) ⊆ iAdmissibleSets L₁ :=
        iAdmissibleSets_comp_subset L₁ L₀
      have hcompL := iLayerFactor_comp_le L₁ L₀ prev hprev hL₀
      have hrest := iHiddenProd_mono rest hsub
        (iAdmissibleSets_nonempty (ILayer.comp L₁ L₀))
        (iAdmissibleSets_nonempty L₁)
      have htailSub := tailFamily_mono rest hsub
      have houtF := iLayerFactor_mono out htailSub
        (IActNet.tailFamily_nonempty rest (iAdmissibleSets (ILayer.comp L₁ L₀))
          (iAdmissibleSets_nonempty (ILayer.comp L₁ L₀)))
        (IActNet.tailFamily_nonempty rest (iAdmissibleSets L₁)
          (iAdmissibleSets_nonempty L₁))
      let gComp := iLayerFactor (ILayer.comp L₁ L₀) prev hprev
      let g₂ := iLayerFactor L₁ (Finset.univ : Finset (Finset β)) ⟨∅, by simp⟩
      let g₁ := iLayerFactor L₀ prev hprev
      let rComp := IActNet.iHiddenProd rest (iAdmissibleSets (ILayer.comp L₁ L₀))
        (iAdmissibleSets_nonempty (ILayer.comp L₁ L₀))
      let r₂ := IActNet.iHiddenProd rest (iAdmissibleSets L₁) (iAdmissibleSets_nonempty L₁)
      let fComp := iLayerFactor out
        (IActNet.tailFamily rest (iAdmissibleSets (ILayer.comp L₁ L₀)))
        (IActNet.tailFamily_nonempty rest (iAdmissibleSets (ILayer.comp L₁ L₀))
          (iAdmissibleSets_nonempty (ILayer.comp L₁ L₀)))
      let f₂ := iLayerFactor out (IActNet.tailFamily rest (iAdmissibleSets L₁))
        (IActNet.tailFamily_nonempty rest (iAdmissibleSets L₁)
          (iAdmissibleSets_nonempty L₁))
      have hg₂0 : 0 ≤ g₂ := iLayerFactor_nonneg _ _ _
      have hg₁0 : 0 ≤ g₁ := iLayerFactor_nonneg _ _ _
      have hr₂0 : 0 ≤ r₂ := IActNet.iHiddenProd_nonneg _ _ _
      have hInner1 : gComp * rComp ≤ (g₂ * g₁) * r₂ := by
        exact mul_le_mul hcompL hrest (IActNet.iHiddenProd_nonneg _ _ _)
          (mul_nonneg hg₂0 hg₁0)
      have hInner : (gComp * rComp) * fComp ≤ ((g₂ * g₁) * r₂) * f₂ := by
        exact mul_le_mul hInner1 houtF (iLayerFactor_nonneg _ _ _)
          (mul_nonneg (mul_nonneg hg₂0 hg₁0) hr₂0)
      simpa [gComp, g₂, g₁, rComp, r₂, fComp, f₂, mul_assoc, mul_comm, mul_left_comm]
        using hInner

noncomputable def SigBlock.outAllAdmissible {S : Type} [Fintype S] (A : SigBlock S) : Prop := by
  classical
  letI : Fintype A.μ := A.iμ
  exact iAdmissibleSets A.block.out = Finset.univ

lemma SigBlock.splitFactor_chain_le {S : Type} [Fintype S]
    (A B : SigBlock S) (prev : Finset (Finset S)) (hprev : prev.Nonempty)
    (hAout : A.outAllAdmissible) :
    (A.chain B).splitFactor prev hprev ≤
      A.splitFactor prev hprev *
        B.splitFactor (Finset.univ : Finset (Finset S)) ⟨∅, by simp⟩ := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  have hAout' : iAdmissibleSets BA.out = Finset.univ := by
    simpa [SigBlock.outAllAdmissible, SigBlock] using hAout
  unfold SigBlock.splitFactor
  change IActNet.iHiddenProd
      (IActNet.comp BA.hidden
        (prefixLayer inferInstance inferInstance inferInstance BA.out BB.hidden)) prev hprev *
      iLayerFactor BB.out
        (IActNet.tailFamily
          (IActNet.comp BA.hidden
            (prefixLayer inferInstance inferInstance inferInstance BA.out BB.hidden)) prev)
        (IActNet.tailFamily_nonempty _ prev hprev) ≤ _
  rw [iHiddenProd_comp_eq BA.hidden
    (prefixLayer inferInstance inferInstance inferInstance BA.out BB.hidden) prev hprev]
  simp only [tailFamily_comp]
  have hq : (IActNet.tailFamily BA.hidden prev).Nonempty :=
    IActNet.tailFamily_nonempty BA.hidden prev hprev
  have hinner := iHiddenProd_prefixLayer_mul_tail_le BA.out BB.hidden
    (IActNet.tailFamily BA.hidden prev) hq hAout' BB.out
  have hInnonneg := IActNet.iHiddenProd_nonneg BA.hidden prev hprev
  have hfinal := mul_le_mul_of_nonneg_left hinner hInnonneg
  simpa [mul_assoc, mul_comm, mul_left_comm] using hfinal

lemma iLayerFactor_perm_le_one {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    iLayerFactor (ILayer.perm e) prev hprev ≤ 1 := by
  have h := ILayer.iLayerFactor_le_normFactor (ILayer.perm e) prev hprev
  rwa [ILayer.perm_normFactor_eq] at h

lemma embedBlock_splitFactor_le {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A)
    (hBout : iAdmissibleSets B.out = Finset.univ)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    IActNet.iHiddenProd (embedBlock e B).hidden prev hprev *
      iLayerFactor (embedBlock e B).out
        (IActNet.tailFamily (embedBlock e B).hidden prev)
        (IActNet.tailFamily_nonempty (embedBlock e B).hidden prev hprev) ≤
      IActNet.iHiddenProd B.hidden (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ *
        iLayerFactor B.out
          (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
          (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) := by
  classical
  let L₀ : ILayer S A := ILayer.perm e
  have hL₀ : iAdmissibleSets L₀ = Finset.univ := by
    simpa [L₀] using noOppositeRows_iAdmissibleSets L₀ (noOppositeRows_perm e)
  have hmain := iHiddenProd_prefixLayer_mul_tail_le
    (α := S) (β := A) (γ := μ) (δ := S) L₀ B.hidden prev hprev hL₀
    (ILayer.comp (ILayer.perm e.symm) B.out)
  have hperm1 := iLayerFactor_perm_le_one e prev hprev
  have hcomp := iLayerFactor_comp_le (ILayer.perm e.symm) B.out
    (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
    (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) hBout
  have hperm2 := iLayerFactor_perm_le_one e.symm
    (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩
  have hcomp1 : iLayerFactor (ILayer.comp (ILayer.perm e.symm) B.out)
      (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
      (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) ≤
      iLayerFactor B.out
        (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
        (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) := by
    calc
      _ ≤ iLayerFactor (ILayer.perm e.symm)
          (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ *
          iLayerFactor B.out
            (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
            (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) := hcomp
      _ ≤ 1 * iLayerFactor B.out
            (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
            (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) :=
          mul_le_mul_of_nonneg_right hperm2 (iLayerFactor_nonneg _ _ _)
      _ = _ := by ring
  have hBprod0 : 0 ≤ IActNet.iHiddenProd B.hidden
      (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ :=
    IActNet.iHiddenProd_nonneg _ _ _
  have hout0 := iLayerFactor_nonneg B.out
    (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
    (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩)
  have hright : IActNet.iHiddenProd B.hidden
        (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ *
        iLayerFactor (ILayer.comp (ILayer.perm e.symm) B.out)
          (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
          (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) ≤
      IActNet.iHiddenProd B.hidden
        (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ *
        iLayerFactor B.out
          (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
          (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) :=
    mul_le_mul_of_nonneg_left hcomp1 hBprod0
  have hleft1 : iLayerFactor L₀ prev hprev *
      (IActNet.iHiddenProd B.hidden (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ *
        iLayerFactor (ILayer.comp (ILayer.perm e.symm) B.out)
          (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
          (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩)) ≤
      1 * (IActNet.iHiddenProd B.hidden
        (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ *
        iLayerFactor B.out
          (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
          (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩)) := by
    refine mul_le_mul hperm1 hright ?_ (by norm_num)
    exact mul_nonneg hBprod0 (iLayerFactor_nonneg _ _ _)
  have hmain' : _ ≤ _
      := le_trans hmain hleft1
  simpa [embedBlock, L₀, one_mul] using hmain'

noncomputable def SigBlock.embed {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (B : SigBlock A) : SigBlock S :=
  letI : Fintype B.μ := B.iμ
  { μ := B.μ
    iμ := B.iμ
    block := embedBlock e B.block }

lemma SigBlock.splitFactor_embed_le {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (B : SigBlock A)
    (hBout : B.outAllAdmissible)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    (SigBlock.embed e B).splitFactor prev hprev ≤
      B.splitFactor (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ := by
  classical
  rcases B with ⟨μ, iμ, BA⟩
  letI : Fintype μ := iμ
  have hBout' : iAdmissibleSets BA.out = Finset.univ := by
    simpa [SigBlock.outAllAdmissible, SigBlock] using hBout
  have h := embedBlock_splitFactor_le e BA hBout' prev hprev
  simpa [SigBlock.splitFactor, SigBlock.embed] using h

end Scan

end LipschitzNN
