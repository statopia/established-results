import ScannerLiftNet
import ScannerLiftSSNP
import Assembly

set_option maxHeartbeats 8000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

open Scan

namespace IActNet

lemma toNet_eq_toNetAtWith_inputEquiv {α β : Type} [iα : Fintype α] [iβ : Fintype β]
    (net : IActNet α iα β iβ) :
    net.toNet = IActNet.toNetAtWith (inputEquiv net) (outputEquiv net) net
      (@ILayer.id β inferInstance (Classical.decEq β)) := by
  classical
  induction net with
  | id α iα =>
      simp only [IActNet.toNet, IActNet.toNetWith, IActNet.toNetAtWith,
        IActNet.inputEquiv, IActNet.outputEquiv]
  | @relu α β μ iα iμ iβ L rest ih =>
      simp only [IActNet.toNet, IActNet.toNetWith, IActNet.toNetAtWith,
        IActNet.inputEquiv]
      congr 1

lemma iHiddenProd_liftedBlock_eq {q m : ℕ} (B : SigBlock (CrossIdx m))
    (prev : Finset (Finset (Fin q ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    letI : Fintype B.μ := B.iμ
    IActNet.iHiddenProd
        (IActNet.append (IActNet.sumMap (P := Fin q) B.block.hidden) inferInstance
          (ILayer.blockDiag (ILayer.id (Fin q)) B.block.out)) prev hprev =
      (liftSig (Fin q) B).splitFactor prev hprev := by
  classical
  letI : Fintype B.μ := B.iμ
  unfold SigBlock.splitFactor liftSig
  dsimp only
  rw [iHiddenProd_append]
  rfl

lemma iHiddenProd_liftedScanIAct_eq {q m : ℕ} (B : SigBlock (CrossIdx m))
    (prev : Finset (Finset (Fin q ⊕ Fin (m + 1)))) (hprev : prev.Nonempty) :
    letI : Fintype B.μ := B.iμ
    let L0 : ILayer (Fin q ⊕ Fin (m + 1)) (Fin q ⊕ CrossIdx m) :=
      ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)
    IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B) prev hprev =
      iLayerFactor L0 prev hprev *
        (liftSig (Fin q) B).splitFactor
          (iAdmissibleSets L0) (iAdmissibleSets_nonempty L0) := by
  classical
  letI : Fintype B.μ := B.iμ
  simp only [liftedScanIAct, IActNet.comp, IActNet.iHiddenProd]
  exact congrArg
    (fun x => iLayerFactor
      (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)) prev hprev * x)
    (iHiddenProd_liftedBlock_eq (q := q) B
      (iAdmissibleSets (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)))
      (iAdmissibleSets_nonempty (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m))))

lemma mapFinFamily_nonempty {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) {F : Finset (Finset α)} (hF : F.Nonempty) :
    (mapFinFamily e F).Nonempty := by
  obtain ⟨S, hS⟩ := hF
  refine ⟨mapFinSet e S, ?_⟩
  rw [mem_mapFinFamily, mapFinSet_symm_mapFinSet]
  exact hS

lemma liftedScanIAct_fineBound {q m : ℕ} (B : SigBlock (CrossIdx m))
    (prev : Finset (Finset (Fin q ⊕ Fin (m + 1)))) (hprev : prev.Nonempty) :
    letI : Fintype B.μ := B.iμ
    letI : DecidableEq (Fin q ⊕ CrossIdx m) := Classical.decEq _
    Net.FineBound
      (liftedScanIAct (m := m) (q := q) B).toNet
      (mapFinFamily
        (IActNet.inputEquiv (liftedScanIAct (m := m) (q := q) B)) prev)
      (IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B) prev hprev *
        iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
          (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) B) prev)
          (IActNet.tailFamily_nonempty (liftedScanIAct (m := m) (q := q) B) prev hprev)) := by
  classical
  letI : Fintype B.μ := B.iμ
  letI : DecidableEq (Fin q ⊕ CrossIdx m) := Classical.decEq _
  let eIn := IActNet.inputEquiv (liftedScanIAct (m := m) (q := q) B)
  let eOut := IActNet.outputEquiv (liftedScanIAct (m := m) (q := q) B)
  have hfin : (mapFinFamily eIn prev).Nonempty := mapFinFamily_nonempty eIn hprev
  have hfb := IActNet.fineBoundToNetAtWith eIn eOut
    (liftedScanIAct (m := m) (q := q) B)
    (ILayer.id (Fin q ⊕ CrossIdx m)) prev hprev hfin
  have hnet : (liftedScanIAct (m := m) (q := q) B).toNet =
      IActNet.toNetAtWith eIn eOut (liftedScanIAct (m := m) (q := q) B)
      (ILayer.id (Fin q ⊕ CrossIdx m)) :=
    toNet_eq_toNetAtWith_inputEquiv (liftedScanIAct (m := m) (q := q) B)
  rw [← hnet] at hfb
  exact hfb

end IActNet

end LipschitzNN
