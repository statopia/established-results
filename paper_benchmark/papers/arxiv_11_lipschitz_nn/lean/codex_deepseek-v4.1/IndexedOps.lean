import Indexed

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace ILayer

noncomputable def id (α : Type) [Fintype α] [DecidableEq α] : ILayer α α where
  W := 1
  b := 0

@[simp] lemma id_apply {α : Type} [Fintype α] [DecidableEq α] (x : α → ℝ) :
    (ILayer.id α).apply x = x := by
  ext i
  simp [ILayer.id, ILayer.apply]

end ILayer

/-- A typed ReLU activation network, whose final affine map is kept separate. -/
inductive IActNet : (α : Type) → Fintype α → (β : Type) → Fintype β → Type 1
  | id (α : Type) (iα : Fintype α) : IActNet α iα α iα
  | relu {α β μ : Type} (iα : Fintype α) (iμ : Fintype μ) (iβ : Fintype β)
      (L : ILayer α μ) (rest : IActNet μ iμ β iβ) : IActNet α iα β iβ

namespace IActNet

def evalVec : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → (α → ℝ) → (β → ℝ)
  | _, iα, _, _, @IActNet.id _ _, x => x
  | _, iα, _, _, @IActNet.relu _ _ _ _ iμ _ L rest, x =>
      letI := iα
      letI := iμ
      evalVec rest (irelu (L.apply x))

@[simp] lemma evalVec_id {α : Type} (iα : Fintype α) (x : α → ℝ) :
    evalVec (.id α iα) x = x := rfl

@[simp] lemma evalVec_relu {α μ β : Type} {iα : Fintype α} {iμ : Fintype μ} {iβ : Fintype β}
    (L : ILayer α μ) (rest : IActNet μ iμ β iβ) (x : α → ℝ) :
    letI := iα
    letI := iμ
    evalVec (.relu iα iμ iβ L rest) x = evalVec rest (irelu (L.apply x)) := rfl

def depth : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → ℕ
  | _, _, _, _, .id _ _ => 0
  | _, _, _, _, .relu _ _ _ _ rest => depth rest + 1

def width : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → ℕ
  | α, iα, _, _, .id _ _ => @Fintype.card α iα
  | _, iα, _, _, .relu _ _ _ _ rest =>
      max (@Fintype.card _ iα) (width rest)

@[simp] lemma depth_id (α : Type) (iα : Fintype α) : depth (.id α iα) = 0 := rfl
@[simp] lemma depth_relu {α μ β : Type} {iα : Fintype α} {iμ : Fintype μ} {iβ : Fintype β}
    (L : ILayer α μ) (rest : IActNet μ iμ β iβ) :
    depth (.relu iα iμ iβ L rest) = depth rest + 1 := rfl
@[simp] lemma width_id (α : Type) (iα : Fintype α) :
    width (.id α iα) = @Fintype.card α iα := rfl
@[simp] lemma width_relu {α μ β : Type} {iα : Fintype α} {iμ : Fintype μ} {iβ : Fintype β}
    (L : ILayer α μ) (rest : IActNet μ iμ β iβ) :
    width (.relu iα iμ iβ L rest) = max (@Fintype.card α iα) (width rest) := rfl

noncomputable def inputEquiv {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (_net : IActNet α iα β iβ) : α ≃ Fin (@Fintype.card α iα) := by
  letI : Fintype α := iα
  exact Fintype.equivFin α

noncomputable def outputEquiv {α : Type} {iα : Fintype α} {β : Type} {iβ : Fintype β}
    (_net : IActNet α iα β iβ) : β ≃ Fin (@Fintype.card β iβ) := by
  letI : Fintype β := iβ
  exact Fintype.equivFin β

noncomputable def toNetWith : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (ρ : Type) → (iρ : Fintype ρ) → IActNet α iα β iβ → ILayer β ρ →
      Net (@Fintype.card α iα) (@Fintype.card ρ iρ)
  | _, _, _, iβ, ρ, iρ, @IActNet.id _ _, Lout => by
      letI := iβ
      letI := iρ
      exact Net.affine (Lout.toFinLayer (Fintype.equivFin _) (Fintype.equivFin ρ))
  | _, iα, _, _, ρ, iρ, @IActNet.relu _ _ _ _ iμ _ L rest, Lout => by
      letI := iα
      letI := iμ
      letI := iρ
      let eα := inputEquiv (iα := iα) (@IActNet.relu _ _ _ _ iμ _ L rest)
      let eμ := inputEquiv rest
      exact Net.relu (L.toFinLayer eα eμ) (toNetWith ρ iρ rest Lout)

noncomputable def toNet : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → Net (@Fintype.card α iα) (@Fintype.card β iβ) := by
  intro α iα β iβ net
  classical
  letI := iβ
  exact toNetWith β iβ net (ILayer.id β)

lemma toNetWith_evalVec : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (ρ : Type) → (iρ : Fintype ρ) → (net : IActNet α iα β iβ) → (Lout : ILayer β ρ) →
    (x : α → ℝ) →
    letI := iρ
    Net.evalVec (toNetWith ρ iρ net Lout) (reindexVec (inputEquiv net) x) =
      reindexVec (Fintype.equivFin ρ) (Lout.apply (evalVec net x))
    := by
  intro α iα β iβ ρ iρ net Lout x
  letI := iρ
  induction net with
  | id α iα =>
      letI := iα
      simp only [toNetWith, Net.evalVec, evalVec, ILayer.reindex_apply,
        unindexVec_reindex]
      congr 1
      funext a
      simp [inputEquiv, Fintype.equivFin]
  | relu iα₁ iμ iβ₁ L rest ih =>
      letI := iα₁
      letI := iβ₁
      letI := iμ
      simp only [toNetWith, Net.evalVec, evalVec]
      rw [ILayer.reindex_apply, unindexVec_reindex]
      rw [← reindexVec_relu]
      rw [ih]

lemma inputEquiv_relu {α μ β : Type} {iα : Fintype α} {iμ : Fintype μ} {iβ : Fintype β}
    (L : ILayer α μ) (rest : IActNet μ iμ β iβ) :
    inputEquiv (.relu iα iμ iβ L rest) = inputEquiv (.id α iα) := rfl

end IActNet

end LipschitzNN

namespace LipschitzNN
namespace IActNet

noncomputable def tailFamily : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → Finset (Finset α) → Finset (Finset β)
  | _, _, _, _, .id _ _, prev => prev
  | _, _, _, iβ, .relu _ iμ _ L rest, prev =>
      tailFamily rest (@iAdmissibleSets _ _ iμ L)

lemma tailFamily_nonempty : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → (prev : Finset (Finset α)) → prev.Nonempty →
    (tailFamily net prev).Nonempty
  | _, _, _, _, .id _ _, _, h => h
  | _, _, _, _, .relu _ iμ _ L rest, prev, _ => by
      exact tailFamily_nonempty rest (@iAdmissibleSets _ _ iμ L)
        (@iAdmissibleSets_nonempty _ _ iμ L)

noncomputable def iHiddenProd : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → (prev : Finset (Finset α)) → prev.Nonempty → ℝ
  | _, _, _, _, .id _ _, _, _ => 1
  | α, iα, _, _, .relu _ iμ _ L rest, prev, hprev =>
      @iLayerFactor α _ iα iμ L prev hprev *
        iHiddenProd rest (@iAdmissibleSets α _ iμ L)
          (@iAdmissibleSets_nonempty α _ iμ L)

lemma iHiddenProd_nonneg : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    0 ≤ iHiddenProd net prev hprev
  | _, _, _, _, .id _ _, _, _ => by exact zero_le_one
  | α, iα, _, _, .relu _ iμ _ L rest, prev, hprev => by
      exact mul_nonneg (@iLayerFactor_nonneg α _ iα iμ L prev hprev)
        (iHiddenProd_nonneg rest (@iAdmissibleSets α _ iμ L)
          (@iAdmissibleSets_nonempty α _ iμ L))

inductive IFineBound : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    IActNet α iα β iβ → (prev : Finset (Finset α)) → ℝ → Prop
  | id (α : Type) (iα : Fintype α) (prev : Finset (Finset α)) :
      IFineBound (.id α iα) prev 1
  | relu {α β μ : Type} {iα : Fintype α} {iμ : Fintype μ} {iβ : Fintype β}
      (L : ILayer α μ) (rest : IActNet μ iμ β iβ)
      (prev : Finset (Finset α)) (g₁ g₂ : ℝ) :
      0 ≤ g₁ → 0 ≤ g₂ →
      @IBoundOn α _ iα iμ L prev g₁ →
      IFineBound rest (@iAdmissibleSets α _ iμ L) g₂ →
      IFineBound (.relu iα iμ iβ L rest) prev (g₁ * g₂)

lemma iFineBound_nonneg : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    {net : IActNet α iα β iβ} → {prev : Finset (Finset α)} → {g : ℝ} →
    IFineBound net prev g → 0 ≤ g
  | _, _, _, _, .id _ _, _, _, h => by
      cases h
      exact (zero_le_one : (0 : ℝ) ≤ 1)
  | _, _, _, _, .relu _ _ _ _ _, _, _, .relu _ _ _ _ _ h1 _ _ _ => by
      exact mul_nonneg h1 (iFineBound_nonneg ‹IFineBound _ _ _›)

lemma iHiddenProd_le_fineBound : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    {g : ℝ} → IFineBound net prev g → iHiddenProd net prev hprev ≤ g
  | _, _, _, _, .id _ _, prev, hprev, g, h => by
      cases h with
      | id _ _ _ => simp [iHiddenProd]
  | α, iα, _, _, .relu _ iμ _ L rest, prev, hprev, g, h => by
      letI : Fintype α := iα
      letI : Fintype _ := iμ
      cases h with
      | relu _ _ _ g₁ g₂ hg1 hg2 hL hRest =>
          have h1 : @iLayerFactor α _ iα iμ L prev hprev ≤ g₁ :=
            iLayerFactor_le_of_boundOn hprev subset_rfl hL
          have h2 := iHiddenProd_le_fineBound rest (@iAdmissibleSets α _ iμ L)
            (@iAdmissibleSets_nonempty α _ iμ L) hRest
          have hg2' : 0 ≤ iHiddenProd rest (@iAdmissibleSets α _ iμ L)
              (@iAdmissibleSets_nonempty α _ iμ L) :=
            iHiddenProd_nonneg rest _ _
          simpa [iHiddenProd] using mul_le_mul h1 h2 hg2' hg1

end IActNet
end LipschitzNN
