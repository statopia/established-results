import Block
import BlockChain
import IndexedLift
import FactorChain

set_option maxHeartbeats 8000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace ILayer

lemma iBoundOn_iLayerFactor {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (prev : Finset (Finset α)) (hprev : prev.Nonempty) :
    IBoundOn L prev (iLayerFactor L prev hprev) := by
  intro S T hS hT
  exact Scan.iSubmatrixNorm_le_iLayerFactor L S T hS prev hprev hT

end ILayer

namespace IActNet

lemma card_output_le_width : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → @Fintype.card β iβ ≤ width net
  | _, _, _, _, .id _ iβ => by simp [width]
  | _, _, _, _, .relu _ _ _ _ rest => by
      have h := card_output_le_width rest
      simp only [width]
      omega

lemma iHiddenProd_append : {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → {γ : Type} → (iγ : Fintype γ) → (A : ILayer β γ) →
    (prev : Finset (Finset α)) → (hprev : prev.Nonempty) →
    iHiddenProd (append net iγ A) prev hprev =
      iHiddenProd net prev hprev *
        iLayerFactor A (tailFamily net prev)
          (tailFamily_nonempty net prev hprev)
  | _, iα, _, _, .id _ _, _, _, A, prev, hprev => by
      classical
      letI : Fintype _ := iα
      simp [append, iHiddenProd, tailFamily]
  | α, iα, _, _, .relu _ iμ _ L rest, _, iγ, A, prev, hprev => by
      classical
      letI : Fintype α := iα
      letI : Fintype _ := iμ
      simp only [append, iHiddenProd, tailFamily]
      rw [iHiddenProd_append rest iγ A (iAdmissibleSets L) (iAdmissibleSets_nonempty L)]
      ring

/-- Lower a scalar affine readout after an indexed activation map to an ordinary network. -/
noncomputable def toScalarNetWith {S : Type} {iS : Fintype S} {ν : Type} {iν : Fintype ν}
    (net : IActNet S iS ν iν) (Lout : ILayer ν (Fin 1)) : Net (Fintype.card S) 1 :=
  toNetWith (Fin 1) inferInstance net Lout

lemma depth_toScalarNetWith {S : Type} {iS : Fintype S} {ν : Type} {iν : Fintype ν}
    (net : IActNet S iS ν iν) (Lout : ILayer ν (Fin 1)) :
    (toScalarNetWith net Lout).depth = net.depth := by
  simpa [toScalarNetWith] using IActBlock.depth_toNetWith_aux iS iν inferInstance net Lout

lemma width_toScalarNetWith_le {S : Type} {iS : Fintype S} {ν : Type} {iν : Fintype ν}
    (net : IActNet S iS ν iν) (Lout : ILayer ν (Fin 1)) :
    (toScalarNetWith net Lout).width ≤
      max (Fintype.card S) (max 1 (net.width)) := by
  simpa [toScalarNetWith] using
    IActBlock.width_toNetWith_aux iS iν (inferInstance : Fintype (Fin 1)) net Lout

lemma ssnpp_toScalarNetWith_le {S : Type} {iS : Fintype S} {ν : Type} {iν : Fintype ν}
    (net : IActNet S iS ν iν) (Lout : ILayer ν (Fin 1)) :
    (toScalarNetWith net Lout).ssnpp ≤
      iHiddenProd net {Finset.univ} singleton_family_nonempty *
        ILayer.normFactor Lout := by
  classical
  letI : Fintype S := iS
  letI : Fintype ν := iν
  letI : Fintype (Fin 1) := inferInstance
  let e := inputEquiv net
  have hfin : (mapFinFamily e ({Finset.univ} : Finset (Finset S))).Nonempty := by
    rw [mapFinFamily_univ]
    exact singleton_family_nonempty
  have h1 := ssnppAux_toNetWith_le_norm net (ρ := Fin 1) inferInstance Lout
    {Finset.univ} singleton_family_nonempty hfin
  have huniv : mapFinFamily e ({Finset.univ} : Finset (Finset S)) = {Finset.univ} :=
    mapFinFamily_univ _
  have hss : (toScalarNetWith net Lout).ssnpp =
      Net.ssnppAux (toScalarNetWith net Lout)
        (mapFinFamily e ({Finset.univ} : Finset (Finset S))) hfin := by
    simpa [toScalarNetWith] using
      Net.ssnpp_eq_ssnppAux (toNetWith (Fin 1) inferInstance net Lout) _ hfin huniv
  calc
    (toScalarNetWith net Lout).ssnpp
        = Net.ssnppAux (toScalarNetWith net Lout)
            (mapFinFamily e ({Finset.univ} : Finset (Finset S))) hfin := hss
    _ ≤ iHiddenProd net {Finset.univ} singleton_family_nonempty *
          ILayer.normFactor Lout := by
          simpa [toScalarNetWith] using h1

end IActNet

namespace IActBlock

/-- Bound the hidden product of an extended block whose output layer is all-admissible. -/
lemma iHiddenProd_appendInputLayer_le {α : Type} [iα : Fintype α]
    {μ : Type} [iμ : Fintype μ] {β : Type} [iβ : Fintype β]
    (A : IActBlock α μ β) (hAout : iAdmissibleSets A.out = Finset.univ)
    {ν : Type} [iν : Fintype ν] (L : ILayer β ν)
    {ρ : Type} [iρ : Fintype ρ] (rest : IActNet ν iν ρ iρ)
    {β' : Type} (out : ILayer ρ β')
    (prev : Finset (Finset α)) (hprev : prev.Nonempty) :
    let block := appendInputLayer A L rest out
    letI : Fintype α := iα
    letI : Fintype β := iβ
    letI : Fintype ν := iν
    letI : Fintype ρ := iρ
    IActNet.iHiddenProd block.hidden prev hprev ≤
      (IActNet.iHiddenProd A.hidden prev hprev *
          iLayerFactor A.out (IActNet.tailFamily A.hidden prev)
            (IActNet.tailFamily_nonempty A.hidden prev hprev)) *
        ILayer.normFactor L *
        IActNet.normProd rest := by
  classical
  letI : Fintype α := iα
  letI : Fintype μ := iμ
  letI : Fintype β := iβ
  letI : Fintype ν := iν
  letI : Fintype ρ := iρ
  have hLnonneg : 0 ≤ ILayer.normFactor L := ILayer.normFactor_nonneg L
  have hHnonneg : 0 ≤ IActNet.iHiddenProd A.hidden prev hprev :=
    IActNet.iHiddenProd_nonneg _ _ _
  have houtnonneg : 0 ≤ iLayerFactor A.out (IActNet.tailFamily A.hidden prev)
      (IActNet.tailFamily_nonempty A.hidden prev hprev) := iLayerFactor_nonneg _ _ _
  have hrestnonneg : 0 ≤ IActNet.normProd rest := IActNet.normProd_nonneg rest
  let B' : ILayer μ ν := ILayer.comp L A.out
  have hAppend : IActNet.iHiddenProd (IActNet.append A.hidden (iγ := iν) B')
      prev hprev =
      IActNet.iHiddenProd A.hidden prev hprev *
        iLayerFactor B' (IActNet.tailFamily A.hidden prev)
          (IActNet.tailFamily_nonempty A.hidden prev hprev) :=
    IActNet.iHiddenProd_append A.hidden iν B' prev hprev
  have hB' : iLayerFactor B' (IActNet.tailFamily A.hidden prev)
      (IActNet.tailFamily_nonempty A.hidden prev hprev) ≤
      ILayer.normFactor L *
        iLayerFactor A.out (IActNet.tailFamily A.hidden prev)
          (IActNet.tailFamily_nonempty A.hidden prev hprev) := by
    have hcomp := Scan.iLayerFactor_comp_le L A.out
      (IActNet.tailFamily A.hidden prev)
      (IActNet.tailFamily_nonempty A.hidden prev hprev) hAout
    have hL : iLayerFactor L (Finset.univ : Finset (Finset β)) ⟨∅, by simp⟩ ≤
        ILayer.normFactor L := ILayer.iLayerFactor_le_normFactor L _ _
    exact hcomp.trans (mul_le_mul_of_nonneg_right hL houtnonneg)
  have hfirst : IActNet.iHiddenProd (IActNet.append A.hidden (iγ := iν) B')
      prev hprev ≤
      (IActNet.iHiddenProd A.hidden prev hprev *
          iLayerFactor A.out (IActNet.tailFamily A.hidden prev)
            (IActNet.tailFamily_nonempty A.hidden prev hprev)) *
        ILayer.normFactor L := by
    rw [hAppend]
    calc
      IActNet.iHiddenProd A.hidden prev hprev *
          iLayerFactor B' (IActNet.tailFamily A.hidden prev)
            (IActNet.tailFamily_nonempty A.hidden prev hprev)
          ≤ IActNet.iHiddenProd A.hidden prev hprev *
              (ILayer.normFactor L *
                iLayerFactor A.out (IActNet.tailFamily A.hidden prev)
                  (IActNet.tailFamily_nonempty A.hidden prev hprev)) :=
            mul_le_mul_of_nonneg_left hB' hHnonneg
      _ = (IActNet.iHiddenProd A.hidden prev hprev *
            iLayerFactor A.out (IActNet.tailFamily A.hidden prev)
              (IActNet.tailFamily_nonempty A.hidden prev hprev)) *
            ILayer.normFactor L := by ring
  let X := IActNet.append A.hidden (iγ := iν) B'
  have hcomp := Scan.iHiddenProd_comp_eq X rest prev hprev
  have hrestMono : IActNet.iHiddenProd rest (IActNet.tailFamily X prev)
      (IActNet.tailFamily_nonempty X prev hprev) ≤
      IActNet.normProd rest :=
    IActNet.iHiddenProd_le_normProd rest _ _
  have hrestTailNonneg : 0 ≤ IActNet.iHiddenProd rest (IActNet.tailFamily X prev)
      (IActNet.tailFamily_nonempty X prev hprev) :=
    IActNet.iHiddenProd_nonneg _ _ _
  have hXnonneg : 0 ≤ IActNet.iHiddenProd X prev hprev := IActNet.iHiddenProd_nonneg _ _ _
  show IActNet.iHiddenProd (appendInputLayer A L rest out).hidden prev hprev ≤ _
  change IActNet.iHiddenProd (IActNet.comp X rest) prev hprev ≤ _
  rw [hcomp]
  calc
    IActNet.iHiddenProd X prev hprev *
        IActNet.iHiddenProd rest (IActNet.tailFamily X prev)
          (IActNet.tailFamily_nonempty X prev hprev)
        ≤ ((IActNet.iHiddenProd A.hidden prev hprev *
              iLayerFactor A.out (IActNet.tailFamily A.hidden prev)
                (IActNet.tailFamily_nonempty A.hidden prev hprev)) *
            ILayer.normFactor L) *
          IActNet.normProd rest := by
          exact mul_le_mul hfirst hrestMono hrestTailNonneg
            (mul_nonneg (mul_nonneg hHnonneg houtnonneg) hLnonneg)
    _ = _ := by ring

lemma ssnpp_appendInputLayer_le {α : Type} [iα : Fintype α]
    {μ : Type} [iμ : Fintype μ] {β : Type} [iβ : Fintype β]
    (A : IActBlock α μ β) (hAout : iAdmissibleSets A.out = Finset.univ)
    {ν : Type} [iν : Fintype ν] (L : ILayer β ν)
    {ρ : Type} [iρ : Fintype ρ] (rest : IActNet ν iν ρ iρ)
    (out : ILayer ρ (Fin 1)) :
    letI : Fintype α := iα
    let block := appendInputLayer (β' := Fin 1) A L rest out
    block.toNetWith.ssnpp ≤
      (IActNet.iHiddenProd A.hidden {Finset.univ} singleton_family_nonempty *
          iLayerFactor A.out (IActNet.tailFamily A.hidden {Finset.univ})
            (IActNet.tailFamily_nonempty A.hidden {Finset.univ} singleton_family_nonempty)) *
        ILayer.normFactor L *
        IActNet.normProd rest *
        ILayer.normFactor out := by
  classical
  letI : Fintype α := iα
  letI : Fintype μ := iμ
  letI : Fintype β := iβ
  letI : Fintype ν := iν
  letI : Fintype ρ := iρ
  let blk := appendInputLayer (β' := Fin 1) A L rest out
  have hss := IActBlock.ssnpp_scalar_toNetWith_le blk
  have hhid := iHiddenProd_appendInputLayer_le A hAout L rest out
    {Finset.univ} singleton_family_nonempty
  have houtnonneg : 0 ≤ ILayer.normFactor out := ILayer.normFactor_nonneg out
  have hhidnonneg : 0 ≤ IActNet.iHiddenProd blk.hidden {Finset.univ} singleton_family_nonempty :=
    IActNet.iHiddenProd_nonneg _ _ _
  calc
    blk.toNetWith.ssnpp
        ≤ IActNet.iHiddenProd blk.hidden {Finset.univ} singleton_family_nonempty *
            ILayer.normFactor out := hss
    _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right hhid houtnonneg

end IActBlock

end LipschitzNN
