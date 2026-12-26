import ActNet

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-- A layer whose input and output coordinates are arbitrary finite index types. -/
structure ILayer (α β : Type) where
  W : Matrix β α ℝ
  b : β → ℝ

namespace ILayer

def apply {α β : Type} [Fintype α] (L : ILayer α β) (x : α → ℝ) : β → ℝ :=
  L.W.mulVec x + L.b

noncomputable def reindex {α β : Type} {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) : ILayer (Fin n) (Fin m) where
  W := Matrix.of fun i j => L.W (eβ.symm i) (eα.symm j)
  b := fun i => L.b (eβ.symm i)

noncomputable def toFinLayer {α β : Type} {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) : Layer m n where
  W := Matrix.of fun i j => L.W (eβ.symm i) (eα.symm j)
  b := fun i => L.b (eβ.symm i)

end ILayer

noncomputable def reindexVec {α : Type} {n : ℕ} (e : α ≃ Fin n) (x : α → ℝ) :
    Fin n → ℝ := fun i => x (e.symm i)

noncomputable def unindexVec {α : Type} {n : ℕ} (e : α ≃ Fin n) (x : Fin n → ℝ) :
    α → ℝ := fun a => x (e a)

@[simp] lemma unindexVec_reindex {α : Type} {n : ℕ} (e : α ≃ Fin n) (x : α → ℝ) :
    unindexVec e (reindexVec e x) = x := by
  funext a
  simp [unindexVec, reindexVec]

@[simp] lemma reindexVec_unindex {α : Type} {n : ℕ} (e : α ≃ Fin n) (x : Fin n → ℝ) :
    reindexVec e (unindexVec e x) = x := by
  funext i
  simp [unindexVec, reindexVec]

def irelu {ι : Type} (x : ι → ℝ) : ι → ℝ := fun i => max (x i) 0

lemma reindexVec_relu {α : Type} [Fintype α] {n : ℕ} (e : α ≃ Fin n) (x : α → ℝ) :
    reindexVec e (irelu x) = reluVec (reindexVec e x) := by
  funext i
  simp [reindexVec, reluVec, irelu]

lemma ILayer.reindex_apply {α β : Type} [Fintype α] {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) (x : Fin n → ℝ) :
    (L.toFinLayer eα eβ).apply x = reindexVec eβ (L.apply (unindexVec eα x)) := by
  funext i
  simp only [Layer.apply, ILayer.toFinLayer, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, reindexVec, unindexVec, ILayer.apply]
  congr 1
  symm
  refine Fintype.sum_equiv eα
    (fun a : α => L.W (eβ.symm i) a * x (eα a))
    (fun j : Fin n => L.W (eβ.symm i) (eα.symm j) * x j) ?_
  intro a
  simp

/-- Admissibility of a row set for an indexed layer. -/
def IAdmissible {α β : Type} (L : ILayer α β) (S : Finset β) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ (L.W i = -L.W j ∧ L.b i = -L.b j)

lemma IAdmissible_empty {α β : Type} (L : ILayer α β) : IAdmissible L ∅ := by
  intro i hi
  simp at hi

noncomputable def iAdmissibleSets {α β : Type} [Fintype β] (L : ILayer α β) :
    Finset (Finset β) := by
  classical
  exact Finset.univ.filter (fun S => IAdmissible L S)

lemma mem_iAdmissibleSets {α β : Type} [Fintype β] (L : ILayer α β) (S : Finset β) :
    S ∈ iAdmissibleSets L ↔ IAdmissible L S := by
  classical
  simp [iAdmissibleSets]

lemma iAdmissibleSets_nonempty {α β : Type} [Fintype β] (L : ILayer α β) :
    (iAdmissibleSets L).Nonempty :=
  ⟨∅, (mem_iAdmissibleSets L ∅).mpr (IAdmissible_empty L)⟩

noncomputable def iSubmatrixNorm {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (S : Finset β) (T : Finset α) : ℝ := by
  classical
  exact ‖L.W.submatrix (fun i : {i // i ∈ S} => i.1)
    (fun j : {j // j ∈ T} => j.1)‖

/-- Uniform bound on admissible row submatrices over a previous column-set family. -/
def IBoundOn {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (prev : Finset (Finset α)) (g : ℝ) : Prop :=
  ∀ S T, IAdmissible L S → T ∈ prev → iSubmatrixNorm L S T ≤ g

lemma iSubmatrixNorm_nonneg {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (S : Finset β) (T : Finset α) :
    0 ≤ iSubmatrixNorm L S T := by
  classical
  unfold iSubmatrixNorm
  exact norm_nonneg _

lemma iBoundOn_nonneg {α β : Type} [Fintype α] [Fintype β]
    {L : ILayer α β} {prev : Finset (Finset α)} {g : ℝ}
    (hprev : prev.Nonempty) (h : IBoundOn L prev g) : 0 ≤ g := by
  obtain ⟨T, hT⟩ := hprev
  have hS : IAdmissible L ∅ := IAdmissible_empty L
  have hle : iSubmatrixNorm L ∅ T ≤ g := h ∅ T hS hT
  exact (iSubmatrixNorm_nonneg L ∅ T).trans hle

noncomputable def iLayerFactor {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (prev : Finset (Finset α)) (hprev : prev.Nonempty) : ℝ := by
  classical
  let cur := iAdmissibleSets (α := α) (β := β) L
  let vals := (cur.product prev).image (fun ST => iSubmatrixNorm L ST.1 ST.2)
  have hvals : vals.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := iAdmissibleSets_nonempty L
    exact ⟨iSubmatrixNorm L S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  exact vals.sup' hvals id

lemma iLayerFactor_le_of_boundOn {α β : Type} [Fintype α] [Fintype β]
    {L : ILayer α β} {prev prev₂ : Finset (Finset α)} {g : ℝ}
    (hprev : prev.Nonempty) (hsub : prev ⊆ prev₂) (h : IBoundOn L prev₂ g) :
    iLayerFactor L prev hprev ≤ g := by
  classical
  unfold iLayerFactor
  refine Finset.sup'_le _ _ ?_
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨⟨S, T⟩, hST, rfl⟩
  rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
  have hT' : T ∈ prev₂ := hsub hT
  have hSad : IAdmissible L S := (mem_iAdmissibleSets L S).mp hS
  exact h S T hSad hT'

lemma iLayerFactor_nonneg {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (prev : Finset (Finset α)) (hprev : prev.Nonempty) :
    0 ≤ iLayerFactor L prev hprev := by
  classical
  unfold iLayerFactor
  let vals := ((iAdmissibleSets (α := α) (β := β) L).product prev).image
    (fun ST => iSubmatrixNorm L ST.1 ST.2)
  have hvals : vals.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := iAdmissibleSets_nonempty L
    exact ⟨iSubmatrixNorm L S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hvals id
  have hx0 : 0 ≤ x := by
    rcases Finset.mem_image.mp hx with ⟨⟨S, T⟩, hST, rfl⟩
    exact iSubmatrixNorm_nonneg L S T
  change 0 ≤ vals.sup' hvals id
  rw [hxeq]
  exact hx0

/-- Indexed ReLU network with coherent finite-type indices at every layer. -/
inductive INet : (α : Type) → Fintype α → (β : Type) → Fintype β → Type 1
  | affine {α β : Type} (iα : Fintype α) (iβ : Fintype β) (L : ILayer α β) :
      INet α iα β iβ
  | relu {α β γ : Type} (iα : Fintype α) (iγ : Fintype γ) (iβ : Fintype β)
      (L : ILayer α γ) (rest : INet γ iγ β iβ) : INet α iα β iβ

namespace INet

noncomputable def inputEquiv {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (_net : INet α iα β iβ) : α ≃ Fin (@Fintype.card α iα) := by
  letI : Fintype α := iα
  exact Fintype.equivFin α

noncomputable def outputEquiv {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (_net : INet α iα β iβ) : β ≃ Fin (@Fintype.card β iβ) := by
  letI : Fintype β := iβ
  exact Fintype.equivFin β

def evalVec : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    INet α iα β iβ → (α → ℝ) → (β → ℝ)
  | α, iα, _, _, .affine _ _ L, x =>
      letI : Fintype α := iα
      L.apply x
  | α, iα, _, _, .relu _ iγ _ L rest, x =>
      letI : Fintype α := iα
      letI : Fintype _ := iγ
      evalVec rest (irelu (L.apply x))

noncomputable def toNet : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    INet α iα β iβ → Net (@Fintype.card α iα) (@Fintype.card β iβ)
  | _, _, _, _, .affine iα iβ L =>
      Net.affine (L.toFinLayer (inputEquiv (.affine iα iβ L))
        (outputEquiv (.affine iα iβ L)))
  | α, iα, β, iβ, .relu _ iγ _ L rest => by
      letI : Fintype α := iα
      letI : Fintype β := iβ
      letI : Fintype _ := iγ
      exact Net.relu (L.toFinLayer (inputEquiv (.relu iα iγ iβ L rest)) (inputEquiv rest))
        (toNet rest)

lemma toNet_evalVec : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : INet α iα β iβ) → (x : α → ℝ) →
    Net.evalVec (toNet net) (reindexVec (inputEquiv net) x) =
      reindexVec (outputEquiv net) (evalVec net x)
  | α, iα, β, iβ, .affine _ _ L, x => by
      letI : Fintype α := iα
      letI : Fintype β := iβ
      simp only [toNet, Net.evalVec, evalVec]
      rw [ILayer.reindex_apply, unindexVec_reindex]
  | α, iα, β, iβ, .relu _ iγ _ L rest, x => by
      letI : Fintype α := iα
      letI : Fintype β := iβ
      letI : Fintype _ := iγ
      simp only [toNet, Net.evalVec, evalVec]
      rw [ILayer.reindex_apply, unindexVec_reindex]
      rw [← reindexVec_relu]
      rw [toNet_evalVec rest]
      rfl

end INet

/-- Map a finite set along an equivalence. -/
noncomputable def mapFinSet {α β : Type} (e : α ≃ β) (S : Finset α) : Finset β :=
  S.map e.toEmbedding

lemma mem_mapFinSet {α β : Type} (e : α ≃ β) (S : Finset α) (b : β) :
    b ∈ mapFinSet e S ↔ e.symm b ∈ S := by
  simp only [mapFinSet, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨e.symm b, h, by simp⟩

lemma mem_mapFinSet_apply {α β : Type} (e : α ≃ β) (S : Finset α) (a : α) :
    e a ∈ mapFinSet e S ↔ a ∈ S := by
  rw [mem_mapFinSet]
  simp

@[simp] lemma mapFinSet_symm_mapFinSet {α β : Type} (e : α ≃ β) (S : Finset α) :
    mapFinSet e.symm (mapFinSet e S) = S := by
  ext a
  simp only [mem_mapFinSet, Equiv.symm_symm]
  simp

@[simp] lemma mapFinSet_mapFinSet_symm {α β : Type} (e : α ≃ β) (S : Finset β) :
    mapFinSet e (mapFinSet e.symm S) = S := by
  ext b
  simp only [mem_mapFinSet, Equiv.symm_symm]
  simp

lemma mapFinSet_univ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    mapFinSet e (Finset.univ : Finset α) = Finset.univ := by
  ext b
  simp [mem_mapFinSet]

noncomputable def mapFinFamily {α β : Type} (e : α ≃ β)
    (F : Finset (Finset α)) : Finset (Finset β) := by
  classical
  exact F.image (mapFinSet e)

lemma mem_mapFinFamily {α β : Type} (e : α ≃ β)
    (F : Finset (Finset α)) (S : Finset β) :
    S ∈ mapFinFamily e F ↔ mapFinSet e.symm S ∈ F := by
  classical
  simp only [mapFinFamily, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, hTS⟩
    have : T = mapFinSet e.symm S := by
      rw [← mapFinSet_symm_mapFinSet e T, hTS]
    simpa [this] using hT
  · intro hS
    exact ⟨mapFinSet e.symm S, hS, mapFinSet_mapFinSet_symm e S⟩

@[simp] lemma mapFinFamily_symm_mapFinFamily {α β : Type} (e : α ≃ β)
    (F : Finset (Finset α)) : mapFinFamily e.symm (mapFinFamily e F) = F := by
  ext S
  rw [mem_mapFinFamily]
  rw [mem_mapFinFamily]
  simp

lemma mapFinFamily_univ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    mapFinFamily e ({Finset.univ} : Finset (Finset α)) =
      ({Finset.univ} : Finset (Finset β)) := by
  ext S
  rw [mem_mapFinFamily]
  simp only [Finset.mem_singleton]
  constructor
  · intro h
    have h' := congrArg (mapFinSet e) h
    simpa [mapFinSet_univ] using h'
  · intro h
    simp [h, mapFinSet_univ]

lemma singleton_family_nonempty {α : Type} [Fintype α] :
    ({Finset.univ} : Finset (Finset α)).Nonempty := by
  simp

namespace ILayer

lemma reindex_W_apply {α β : Type} {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) (i : β) (a : α) :
    (L.reindex eα eβ).W (eβ i) (eα a) = L.W i a := by
  simp [ILayer.reindex]

lemma reindex_row_neg_iff {α β : Type} {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) (i j : β) :
    (L.reindex eα eβ).W (eβ i) = -(L.reindex eα eβ).W (eβ j) ↔
      L.W i = -L.W j := by
  constructor
  · intro h
    funext a
    have := congrFun h (eα a)
    simpa [reindex_W_apply] using this
  · intro h
    funext k
    let a := eα.symm k
    have hk : eα a = k := Equiv.apply_symm_apply eα k
    have hrow := congrFun h a
    calc
      (L.reindex eα eβ).W (eβ i) k =
          (L.reindex eα eβ).W (eβ i) (eα a) := by rw [hk]
      _ = L.W i a := reindex_W_apply eα eβ L i a
      _ = (-L.W j) a := by rw [hrow]
      _ = -(L.W j a) := rfl
      _ = -((L.reindex eα eβ).W (eβ j) (eα a)) := by rw [reindex_W_apply]
      _ = -((L.reindex eα eβ).W (eβ j) k) := by rw [hk]

lemma reindex_bias_neg_iff {α β : Type} {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) (i j : β) :
    (L.reindex eα eβ).b (eβ i) = -(L.reindex eα eβ).b (eβ j) ↔
      L.b i = -L.b j := by
  simp [ILayer.reindex]

lemma IAdmissible_reindex_mapFinSet {α β : Type} {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) (S : Finset β) :
    IAdmissible (L.reindex eα eβ) (mapFinSet eβ S) ↔ IAdmissible L S := by
  constructor
  · intro h i hi j hj hij
    have him := (mem_mapFinSet_apply eβ S i).mpr hi
    have hjm := (mem_mapFinSet_apply eβ S j).mpr hj
    have hne : eβ i ≠ eβ j := fun h => hij (eβ.injective h)
    have hn := h (eβ i) him (eβ j) hjm hne
    rintro ⟨hW, hb⟩
    apply hn
    exact ⟨(reindex_row_neg_iff eα eβ L i j).mpr hW,
      (reindex_bias_neg_iff eα eβ L i j).mpr hb⟩
  · intro h i hi j hj hij
    have hi' : eβ.symm i ∈ S := (mem_mapFinSet eβ S i).mp hi
    have hj' : eβ.symm j ∈ S := (mem_mapFinSet eβ S j).mp hj
    have hne : eβ.symm i ≠ eβ.symm j := by
      intro h
      apply hij
      rw [← eβ.apply_symm_apply i, ← eβ.apply_symm_apply j, h]
    have hn := h (eβ.symm i) hi' (eβ.symm j) hj' hne
    rintro ⟨hW, hb⟩
    apply hn
    constructor
    · have hW' : (L.reindex eα eβ).W (eβ (eβ.symm i)) =
          -(L.reindex eα eβ).W (eβ (eβ.symm j)) := by
        simpa only [Equiv.apply_symm_apply] using hW
      exact (reindex_row_neg_iff eα eβ L (eβ.symm i) (eβ.symm j)).mp hW'
    · have hb' : (L.reindex eα eβ).b (eβ (eβ.symm i)) =
          -(L.reindex eα eβ).b (eβ (eβ.symm j)) := by
        simpa only [Equiv.apply_symm_apply] using hb
      exact (reindex_bias_neg_iff eα eβ L (eβ.symm i) (eβ.symm j)).mp hb'

lemma iAdmissibleSets_reindex {α β : Type} [Fintype α] [Fintype β] {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β) :
    iAdmissibleSets (L.reindex eα eβ) = mapFinFamily eβ (iAdmissibleSets L) := by
  classical
  ext S
  rw [mem_mapFinFamily, mem_iAdmissibleSets, mem_iAdmissibleSets]
  rw [← IAdmissible_reindex_mapFinSet eα eβ L (mapFinSet eβ.symm S)]
  simp

lemma iSubmatrixNorm_reindex {α β : Type} [Fintype α] [Fintype β] {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    iSubmatrixNorm (L.reindex eα eβ) S T =
      iSubmatrixNorm L (mapFinSet eβ.symm S) (mapFinSet eα.symm T) := by
  classical
  let S0 := mapFinSet eβ.symm S
  let T0 := mapFinSet eα.symm T
  let eS : {a // a ∈ S0} ≃ {i // i ∈ S} :=
    Equiv.subtypeEquiv eβ (by
      intro a
      simpa [S0] using (mem_mapFinSet eβ.symm S a))
  let eT : {b // b ∈ T0} ≃ {j // j ∈ T} :=
    Equiv.subtypeEquiv eα (by
      intro b
      simpa [T0] using (mem_mapFinSet eα.symm T b))
  let A0 : Matrix {a // a ∈ S0} {b // b ∈ T0} ℝ :=
    L.W.submatrix (fun a => a.1) (fun b => b.1)
  let A1 : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    (L.reindex eα eβ).W.submatrix (fun i => i.1) (fun j => j.1)
  have hA1 : A1 = A0.reindex eS eT := by
    ext i j
    simp only [A1, A0, Matrix.submatrix_apply, Matrix.reindex_apply, eS, eT,
      Equiv.subtypeEquiv_symm]
    simp [ILayer.reindex]
  unfold iSubmatrixNorm
  change ‖A1‖ = ‖A0‖
  rw [hA1, Matrix.norm_reindex_eq]

lemma iLayerFactor_reindex {α β : Type} [Fintype α] [Fintype β] {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β)
    (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (hprev' : (mapFinFamily eα prev).Nonempty) :
    iLayerFactor (L.reindex eα eβ) (mapFinFamily eα prev) hprev' =
      iLayerFactor L prev hprev := by
  classical
  unfold iLayerFactor
  let v0 := ((iAdmissibleSets L).product prev).image
    (fun ST => iSubmatrixNorm L ST.1 ST.2)
  let v1 := ((iAdmissibleSets (L.reindex eα eβ)).product
    (mapFinFamily eα prev)).image
    (fun ST => iSubmatrixNorm (L.reindex eα eβ) ST.1 ST.2)
  have hv0 : v0.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    obtain ⟨S, hS⟩ := iAdmissibleSets_nonempty L
    exact ⟨iSubmatrixNorm L S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hv1 : v1.Nonempty := by
    obtain ⟨T, hT⟩ := hprev'
    obtain ⟨S, hS⟩ := iAdmissibleSets_nonempty (L.reindex eα eβ)
    exact ⟨iSubmatrixNorm (L.reindex eα eβ) S T, Finset.mem_image.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  have hset : v1 = v0 := by
    apply Finset.ext
    intro x
    simp only [v1, v0, Finset.mem_image]
    constructor
    · rintro ⟨⟨S, T⟩, hST, rfl⟩
      rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
      have hS0 : mapFinSet eβ.symm S ∈ iAdmissibleSets L := by
        rw [mem_iAdmissibleSets]
        have hre := (IAdmissible_reindex_mapFinSet eα eβ L (mapFinSet eβ.symm S)).mp ?_
        · exact hre
        · simpa using (mem_iAdmissibleSets (L.reindex eα eβ) S).mp hS
      rw [mem_mapFinFamily] at hT
      refine ⟨(mapFinSet eβ.symm S, mapFinSet eα.symm T), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hS0, hT⟩
      · exact (iSubmatrixNorm_reindex eα eβ L S T).symm
    · rintro ⟨⟨S, T⟩, hST, rfl⟩
      rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
      have hS' : mapFinSet eβ S ∈ iAdmissibleSets (L.reindex eα eβ) := by
        rw [iAdmissibleSets_reindex, mem_mapFinFamily]
        simpa using hS
      have hT' : mapFinSet eα T ∈ mapFinFamily eα prev := by
        rw [mem_mapFinFamily]
        simpa using hT
      refine ⟨(mapFinSet eβ S, mapFinSet eα T), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hS', hT'⟩
      · rw [iSubmatrixNorm_reindex]
        simp
  calc
    iLayerFactor (L.reindex eα eβ) (mapFinFamily eα prev) hprev' =
        v1.sup' hv1 id := rfl
    _ = v0.sup' hv0 id := Finset.sup'_congr hv1 hset (fun x hx => rfl)
    _ = iLayerFactor L prev hprev := rfl

lemma iBoundOn_reindex_iff {α β : Type} [Fintype α] [Fintype β] {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : ILayer α β)
    (prev : Finset (Finset α)) (g : ℝ) :
    IBoundOn (L.reindex eα eβ) (mapFinFamily eα prev) g ↔ IBoundOn L prev g := by
  constructor
  · intro h S T hS hT
    have hS' : IAdmissible (L.reindex eα eβ) (mapFinSet eβ S) :=
      (IAdmissible_reindex_mapFinSet eα eβ L S).mpr hS
    have hT' : mapFinSet eα T ∈ mapFinFamily eα prev := by
      rw [mem_mapFinFamily]
      simpa using hT
    have hle := h (mapFinSet eβ S) (mapFinSet eα T) hS' hT'
    rw [iSubmatrixNorm_reindex] at hle
    simpa using hle
  · intro h S T hS hT
    rw [mem_mapFinFamily] at hT
    have hS0 : IAdmissible L (mapFinSet eβ.symm S) := by
      have h' := (IAdmissible_reindex_mapFinSet eα eβ L (mapFinSet eβ.symm S)).mp ?_
      · exact h'
      · simpa using hS
    have hle := h (mapFinSet eβ.symm S) (mapFinSet eα.symm T) hS0 hT
    rw [iSubmatrixNorm_reindex eα eβ L S T]
    exact hle

end ILayer

namespace INet

open ILayer

noncomputable def iHiddenProd : {α : Type} → {iα : Fintype α} →
    {β : Type} → {iβ : Fintype β} →
    INet α iα β iβ → (prev : Finset (Finset α)) → prev.Nonempty → ℝ
  | _, _, _, _, .affine iα iβ L, prev, hprev =>
      iLayerFactor L prev hprev
  | _, _, _, _, .relu iα iγ iβ L rest, prev, hprev =>
      letI : Fintype _ := iγ
      iLayerFactor L prev hprev *
        iHiddenProd rest (iAdmissibleSets L) (iAdmissibleSets_nonempty L)

inductive IFineBound : {α : Type} → {iα : Fintype α} →
    {β : Type} → {iβ : Fintype β} →
    INet α iα β iβ → (prev : Finset (Finset α)) → ℝ → Prop
  | affine {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
      (L : ILayer α β) (prev : Finset (Finset α)) (g : ℝ) :
      IBoundOn L prev g → IFineBound (.affine iα iβ L) prev g
  | relu {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β} {γ : Type}
      (iγ : Fintype γ) (L : ILayer α γ) (rest : INet γ iγ β iβ)
      (prev : Finset (Finset α)) (g₁ g₂ : ℝ) :
      letI : Fintype γ := iγ
      IBoundOn L prev g₁ →
      IFineBound rest (iAdmissibleSets L) g₂ →
      IFineBound (.relu iα iγ iβ L rest) prev (g₁ * g₂)

lemma iHiddenProd_nonneg : {α : Type} → {iα : Fintype α} →
    {β : Type} → {iβ : Fintype β} → (net : INet α iα β iβ) →
    (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    0 ≤ iHiddenProd net prev hprev
  | _, _, _, _, .affine iα iβ L, prev, hprev =>
      iLayerFactor_nonneg L prev hprev
  | _, _, _, _, .relu iα iγ iβ L rest, prev, hprev => by
      letI : Fintype _ := iγ
      exact mul_nonneg (iLayerFactor_nonneg L prev hprev)
        (iHiddenProd_nonneg rest (iAdmissibleSets L) (iAdmissibleSets_nonempty L))

lemma iHiddenProd_le_fineBound : {α : Type} → {iα : Fintype α} →
    {β : Type} → {iβ : Fintype β} → (net : INet α iα β iβ) →
    (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    {g : ℝ} → IFineBound net prev g → iHiddenProd net prev hprev ≤ g
  | _, _, _, _, .affine iα iβ L, prev, hprev, g, h => by
      cases h with
      | affine _ _ _ hL =>
          exact iLayerFactor_le_of_boundOn hprev subset_rfl hL
  | _, _, _, _, .relu iα iγ iβ L rest, prev, hprev, g, h => by
      letI : Fintype _ := iγ
      cases h with
      | relu _ _ _ _ g₁ g₂ hL hRest =>
          have h1 : iLayerFactor L prev hprev ≤ g₁ :=
            iLayerFactor_le_of_boundOn hprev subset_rfl hL
          have hg₁ : 0 ≤ g₁ := iBoundOn_nonneg hprev hL
          have h2 : iHiddenProd rest (iAdmissibleSets L)
              (iAdmissibleSets_nonempty L) ≤ g₂ :=
            iHiddenProd_le_fineBound rest (iAdmissibleSets L)
              (iAdmissibleSets_nonempty L) hRest
          have h2n : 0 ≤ iHiddenProd rest (iAdmissibleSets L)
              (iAdmissibleSets_nonempty L) :=
            iHiddenProd_nonneg rest (iAdmissibleSets L) (iAdmissibleSets_nonempty L)
          exact mul_le_mul h1 h2 h2n hg₁

lemma ssnppAux_eq_of_prev_eq {n m : ℕ} (net : Net n m)
    {p q : Finset (Finset (Fin n))} (hp : p.Nonempty) (hq : q.Nonempty)
    (h : p = q) :
    Net.ssnppAux net p hp = Net.ssnppAux net q hq := by
  subst h
  rfl

lemma ssnppAux_toNet_le_iHiddenProd : {α : Type} → {iα : Fintype α} →
    {β : Type} → {iβ : Fintype β} → (net : INet α iα β iβ) →
    (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    (hprevFin : (mapFinFamily (inputEquiv net) prev).Nonempty) →
    Net.ssnppAux (toNet net) (mapFinFamily (inputEquiv net) prev) hprevFin ≤
      iHiddenProd net prev hprev
  | α, iα, β, iβ, .affine _ _ L, prev, hprev, hprevFin => by
      classical
      letI : Fintype α := iα
      letI : Fintype β := iβ
      let eα := inputEquiv (INet.affine iα iβ L)
      let eβ := outputEquiv (INet.affine iα iβ L)
      have hfac : layerFactor (L.toFinLayer eα eβ).W (L.toFinLayer eα eβ).b
          (mapFinFamily eα prev) hprevFin = iLayerFactor L prev hprev :=
        iLayerFactor_reindex eα eβ L prev hprev hprevFin
      change Net.ssnppAux (toNet (INet.affine iα iβ L)) (mapFinFamily eα prev) hprevFin ≤
        iLayerFactor L prev hprev
      simp only [toNet, Net.ssnppAux]
      rw [hfac]
  | α, iα, β, iβ, .relu _ iγ _ L rest, prev, hprev, hprevFin => by
      classical
      letI : Fintype α := iα
      letI : Fintype β := iβ
      letI : Fintype _ := iγ
      let eα := inputEquiv (INet.relu iα iγ iβ L rest)
      let eγ := inputEquiv rest
      have hne : (mapFinFamily eα prev).Nonempty := hprevFin
      have hAdmSet : admissibleSets
          (L.toFinLayer eα eγ).W (L.toFinLayer eα eγ).b =
          mapFinFamily eγ (iAdmissibleSets L) := by
        have hAQ : admissibleSets (L.toFinLayer eα eγ).W (L.toFinLayer eα eγ).b =
            iAdmissibleSets (L.reindex eα eγ) := by
          apply Finset.ext
          intro S
          rw [admissibleSets, iAdmissibleSets]
          simp [Admissible, IAdmissible, OppositeRow, ILayer.reindex, ILayer.toFinLayer,
            not_and, and_comm]
        rw [hAQ, iAdmissibleSets_reindex]
      have hfac : layerFactor (L.toFinLayer eα eγ).W (L.toFinLayer eα eγ).b
          (mapFinFamily eα prev) hne = iLayerFactor L prev hprev :=
        iLayerFactor_reindex eα eγ L prev hprev hne
      have hne' : (mapFinFamily eγ (iAdmissibleSets L)).Nonempty := by
        rw [← hAdmSet]
        exact admissibleSets_nonempty _ _
      change Net.ssnppAux (toNet (INet.relu iα iγ iβ L rest)) (mapFinFamily eα prev) hne ≤
        iLayerFactor L prev hprev *
          iHiddenProd rest (iAdmissibleSets L) (iAdmissibleSets_nonempty L)
      simp only [toNet, Net.ssnppAux]
      have hrest := ssnppAux_toNet_le_iHiddenProd rest (iAdmissibleSets L)
        (iAdmissibleSets_nonempty L) hne'
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (iLayerFactor_nonneg L prev hprev)
      exact (ssnppAux_eq_of_prev_eq rest.toNet _ _ hAdmSet).trans_le hrest

lemma ssnpp_toNet_le_iHiddenProd {α : Type} {iα : Fintype α}
    (net : INet α iα (Fin 1) inferInstance) {g : ℝ}
    (h : IFineBound net ({Finset.univ} : Finset (Finset α)) g) :
    Net.ssnpp (toNet net) ≤ g := by
  classical
  letI : Fintype α := iα
  letI : Fintype (Fin 1) := inferInstance
  let eα := inputEquiv net
  have hprevFin : (mapFinFamily eα ({Finset.univ} : Finset (Finset α))).Nonempty := by
    rw [mapFinFamily_univ]
    exact singleton_family_nonempty
  have hprod := ssnppAux_toNet_le_iHiddenProd net {Finset.univ}
    singleton_family_nonempty hprevFin
  have hprod' : Net.ssnppAux (toNet net) ({Finset.univ} : Finset (Finset _))
      (singleton_univ_nonempty _) ≤ iHiddenProd net {Finset.univ}
        singleton_family_nonempty := by
    simpa [mapFinFamily_univ] using hprod
  simpa [Net.ssnpp] using hprod'.trans
    (iHiddenProd_le_fineBound net {Finset.univ} singleton_family_nonempty h)

end INet

end LipschitzNN
