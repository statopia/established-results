import IBlocks

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace ILayer

noncomputable def comp {α β γ : Type} [Fintype β]
    (L₂ : ILayer β γ) (L₁ : ILayer α β) : ILayer α γ where
  W := L₂.W * L₁.W
  b := L₂.W.mulVec L₁.b + L₂.b

lemma comp_apply {α β γ : Type} [Fintype α] [Fintype β]
    (L₂ : ILayer β γ) (L₁ : ILayer α β) (x : α → ℝ) :
    (comp L₂ L₁).apply x = L₂.apply (L₁.apply x) := by
  ext i
  simp only [apply, comp, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
  abel

end ILayer

/-- An indexed ReLU network with its final affine readout kept separate. -/
structure IActBlock (α : Type) [iα : Fintype α] (μ : Type) [iμ : Fintype μ] (β : Type) where
  hidden : IActNet α iα μ iμ
  out : ILayer μ β

namespace IActBlock

def evalVec {α : Type} [iα : Fintype α] {μ : Type} [iμ : Fintype μ] {β : Type}
    (B : IActBlock α μ β) (x : α → ℝ) : β → ℝ :=
  B.out.apply (IActNet.evalVec B.hidden x)

noncomputable def toNetWith {α : Type} [iα : Fintype α] {μ : Type} [iμ : Fintype μ]
    {β : Type} [iβ : Fintype β] (B : IActBlock α μ β) :
    Net (Fintype.card α) (Fintype.card β) :=
  IActNet.toNetWith β iβ B.hidden B.out

lemma evalVec_toNetWith {α : Type} [iα : Fintype α] {μ : Type} [iμ : Fintype μ]
    {β : Type} [iβ : Fintype β] (B : IActBlock α μ β) (x : α → ℝ) :
    Net.evalVec B.toNetWith (reindexVec (Fintype.equivFin α) x) =
      reindexVec (Fintype.equivFin β) (B.evalVec x) := by
  classical
  simpa [toNetWith, evalVec, IActNet.evalVec] using
    IActNet.toNetWith_evalVec β iβ B.hidden B.out x

lemma depth_toNetWith_aux {α β μ : Type} (iα : Fintype α) (iμ : Fintype μ)
    (iβ : Fintype β) (net : IActNet α iα μ iμ) (Lout : ILayer μ β) :
    (IActNet.toNetWith β iβ net Lout).depth = IActNet.depth net := by
  induction net with
  | id α iα => rfl
  | relu iα iν iμ L rest ih =>
      simp only [IActNet.toNetWith, Net.depth, IActNet.depth]
      exact congrArg Nat.succ (ih Lout)

lemma depth_toNetWith {α : Type} [iα : Fintype α] {μ : Type} [iμ : Fintype μ]
    {β : Type} [iβ : Fintype β] (B : IActBlock α μ β) :
    B.toNetWith.depth = B.hidden.depth :=
  depth_toNetWith_aux iα iμ iβ B.hidden B.out

lemma width_toNetWith_aux {α β μ : Type} (iα : Fintype α) (iμ : Fintype μ)
    (iβ : Fintype β) :
    ∀ (net : IActNet α iα μ iμ) (Lout : ILayer μ β),
      (IActNet.toNetWith β iβ net Lout).width ≤
        max (Fintype.card α) (max (Fintype.card β) (IActNet.width net)) := by
  intro net
  induction net with
  | id α iα =>
      intro Lout
      classical
      simp only [IActNet.toNetWith, Net.width, IActNet.width]
      rw [max_comm (Fintype.card α)]
      simp [max_assoc]
  | @relu α β₁ ν iα iν iβ₁ L rest ih =>
      intro Lout
      classical
      letI : Fintype α := iα
      letI : Fintype ν := iν
      letI : Fintype β := iβ
      have hcardν : Fintype.card ν ≤ IActNet.width rest :=
        IActNet.card_input_le_width rest
      have hrec := ih Lout
      simp only [IActNet.toNetWith, Net.width, IActNet.width]
      omega

lemma width_toNetWith {α : Type} [iα : Fintype α] {μ : Type} [iμ : Fintype μ]
    {β : Type} [iβ : Fintype β] (B : IActBlock α μ β) :
    B.toNetWith.width ≤
      max (Fintype.card α) (max (Fintype.card β) (IActNet.width B.hidden)) :=
  width_toNetWith_aux iα iμ iβ B.hidden B.out

lemma ssnppAux_toNetWith_le {α : Type} [iα : Fintype α] {μ : Type} [iμ : Fintype μ]
    {β : Type} [iβ : Fintype β] (B : IActBlock α μ β)
    (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (hfin : (mapFinFamily (IActNet.inputEquiv B.hidden) prev).Nonempty) :
    Net.ssnppAux B.toNetWith (mapFinFamily (IActNet.inputEquiv B.hidden) prev) hfin ≤
      IActNet.iHiddenProd B.hidden prev hprev * ILayer.normFactor B.out := by
  classical
  simpa [toNetWith] using
    IActNet.ssnppAux_toNetWith_le_norm (ρ := β) (iρ := iβ) B.hidden B.out prev hprev hfin

lemma ssnppAux_univ_toNetWith_le {α : Type} [iα : Fintype α] {μ : Type} [iμ : Fintype μ]
    {β : Type} [iβ : Fintype β] (B : IActBlock α μ β)
    (hfin : (mapFinFamily (IActNet.inputEquiv B.hidden)
      ({Finset.univ} : Finset (Finset α))).Nonempty) :
    Net.ssnppAux B.toNetWith
      (mapFinFamily (IActNet.inputEquiv B.hidden) ({Finset.univ} : Finset (Finset α))) hfin ≤
      IActNet.iHiddenProd B.hidden {Finset.univ} singleton_family_nonempty *
        ILayer.normFactor B.out :=
  ssnppAux_toNetWith_le B {Finset.univ} singleton_family_nonempty hfin

lemma ssnpp_scalar_toNetWith_le {α : Type} [iα : Fintype α] {μ : Type} [iμ : Fintype μ]
    (B : IActBlock α μ (Fin 1)) :
    Net.ssnpp B.toNetWith ≤
      IActNet.iHiddenProd B.hidden {Finset.univ} singleton_family_nonempty *
        ILayer.normFactor B.out := by
  classical
  have hfin : (mapFinFamily (IActNet.inputEquiv B.hidden)
      ({Finset.univ} : Finset (Finset α))).Nonempty := by
    rw [mapFinFamily_univ]
    exact singleton_family_nonempty
  have h1 := ssnppAux_toNetWith_le B {Finset.univ} singleton_family_nonempty hfin
  have huniv : mapFinFamily (IActNet.inputEquiv B.hidden)
      ({Finset.univ} : Finset (Finset α)) = {Finset.univ} := mapFinFamily_univ _
  have hss : Net.ssnpp B.toNetWith =
      Net.ssnppAux B.toNetWith
        (mapFinFamily (IActNet.inputEquiv B.hidden)
          ({Finset.univ} : Finset (Finset α))) hfin := by
    exact Net.ssnpp_eq_ssnppAux _ _ hfin huniv
  rw [hss]
  exact h1

/-- Push a block through one further affine-plus-ReLU stage and a tail activation stack. -/
noncomputable def appendInputLayer {α : Type} [iα : Fintype α]
    {μ : Type} [iμ : Fintype μ] {β : Type} [iβ : Fintype β]
    (A : IActBlock α μ β) {ν : Type} [iν : Fintype ν] (L : ILayer β ν)
    {ρ : Type} [iρ : Fintype ρ] (rest : IActNet ν iν ρ iρ) (out : ILayer ρ β') :
    IActBlock α ρ β' where
  hidden := IActNet.comp
    (IActNet.append (α := α) (iα := iα) (β := μ) (iβ := iμ) (γ := ν) (iγ := iν)
      A.hidden (ILayer.comp L A.out))
    rest
  out := out

lemma evalVec_appendInputLayer {α : Type} [iα : Fintype α]
    {μ : Type} [iμ : Fintype μ] {β : Type} [iβ : Fintype β]
    (A : IActBlock α μ β) {ν : Type} [iν : Fintype ν] (L : ILayer β ν)
    {ρ : Type} [iρ : Fintype ρ] (rest : IActNet ν iν ρ iρ)
    {β' : Type} (out : ILayer ρ β') (x : α → ℝ) :
    evalVec (appendInputLayer A L rest out) x =
      out.apply (IActNet.evalVec rest (irelu (L.apply (A.evalVec x)))) := by
  simp [appendInputLayer, evalVec, IActNet.evalVec_comp, IActNet.evalVec_append,
    ILayer.comp_apply]

end IActBlock

end LipschitzNN
