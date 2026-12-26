import ScannerScalar
import Assembly

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace IActNet

lemma iBoundOn_iLayerFactor {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (prev : Finset (Finset α)) (hprev : prev.Nonempty) :
    IBoundOn L prev (iLayerFactor L prev hprev) := by
  intro S T hS hT
  exact Scan.iSubmatrixNorm_le_iLayerFactor L S T hS prev hprev hT

/-- Every indexed activation network admits a fine bound equal to its exact split
hidden product. -/
lemma fineBoundToNetAtWith {α β ρ : Type} [iα : Fintype α]
    [iβ : Fintype β] [iρ : Fintype ρ] {n m : ℕ}
    (eα : α ≃ Fin n) (eρ : ρ ≃ Fin m)
    (net : IActNet α iα β iβ) (Lout : ILayer β ρ)
    (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (hfin : (mapFinFamily eα prev).Nonempty) :
    Net.FineBound (toNetAtWith eα eρ net Lout) (mapFinFamily eα prev)
      (IActNet.iHiddenProd net prev hprev *
        iLayerFactor Lout (IActNet.tailFamily net prev)
          (IActNet.tailFamily_nonempty net prev hprev)) := by
  classical
  induction net generalizing n m with
  | id α iα =>
      letI : Fintype α := iα
      have hfac : layerFactor (Lout.toFinLayer eα eρ).W (Lout.toFinLayer eα eρ).b
          (mapFinFamily eα prev) hfin = iLayerFactor Lout prev hprev :=
        ILayer.iLayerFactor_reindex eα eρ Lout prev hprev hfin
      have hb : Layer.BoundOn (Lout.toFinLayer eα eρ).W (Lout.toFinLayer eα eρ).b
          (mapFinFamily eα prev) (layerFactor (Lout.toFinLayer eα eρ).W
            (Lout.toFinLayer eα eρ).b (mapFinFamily eα prev) hfin) :=
        Layer.boundOn_layerFactor _ _ _ hfin
      simp only [toNetAtWith, IActNet.iHiddenProd, IActNet.tailFamily, one_mul]
      rw [hfac] at hb
      exact Net.FineBound.affine _ _ _ hb
  | @relu α β μ iα iμ iβ L rest ih =>
      letI : Fintype α := iα
      letI : Fintype μ := iμ
      let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
      have hAdm : admissibleSets (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b =
          mapFinFamily eμ (iAdmissibleSets L) :=
        ILayer.admissibleSets_toFinLayer eα eμ L
      have hfac : layerFactor (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b
          (mapFinFamily eα prev) hfin = iLayerFactor L prev hprev :=
        ILayer.iLayerFactor_reindex eα eμ L prev hprev hfin
      have hLb : Layer.BoundOn (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b
          (mapFinFamily eα prev) (iLayerFactor L prev hprev) := by
        have h := Layer.boundOn_layerFactor (L.toFinLayer eα eμ).W
          (L.toFinLayer eα eμ).b (mapFinFamily eα prev) hfin
        rwa [hfac] at h
      have hne' : (mapFinFamily eμ (iAdmissibleSets L)).Nonempty := by
        rw [← hAdm]
        exact admissibleSets_nonempty _ _
      have hrest := ih eμ eρ Lout (iAdmissibleSets L)
        (iAdmissibleSets_nonempty L) hne'
      have hrest' : Net.FineBound (toNetAtWith eμ eρ rest Lout)
          (admissibleSets (L.toFinLayer eα eμ).W (L.toFinLayer eα eμ).b)
          (IActNet.iHiddenProd rest (iAdmissibleSets L)
              (iAdmissibleSets_nonempty L) *
            iLayerFactor Lout (IActNet.tailFamily rest (iAdmissibleSets L))
              (IActNet.tailFamily_nonempty rest (iAdmissibleSets L)
                (iAdmissibleSets_nonempty L))) := by
        rw [hAdm]
        exact hrest
      simpa [toNetAtWith, IActNet.iHiddenProd, IActNet.tailFamily, mul_assoc] using
        (Net.FineBound.relu (L.toFinLayer eα eμ) (toNetAtWith eμ eρ rest Lout)
          (mapFinFamily eα prev) (iLayerFactor L prev hprev) _ hLb hrest')

end IActNet

namespace Scan

namespace SigBlock

lemma fineBound_toNetAtWith_split {S : Type} [Fintype S] {n : ℕ}
    (e : S ≃ Fin n) (B : SigBlock S)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty)
    (hfin : (mapFinFamily e prev).Nonempty) :
    Net.FineBound (B.toNetAtWith e) (mapFinFamily e prev)
      (B.splitFactor prev hprev) := by
  classical
  letI : Fintype B.μ := B.iμ
  simpa [toNetAtWith, SigBlock.splitFactor, Net.FineBound] using
    IActNet.fineBoundToNetAtWith e e B.block.hidden B.block.out prev hprev hfin

end SigBlock

end Scan

end LipschitzNN
