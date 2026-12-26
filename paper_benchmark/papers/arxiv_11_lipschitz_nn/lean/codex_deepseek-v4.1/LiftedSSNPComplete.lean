import LiftedDetailSSNP

set_option maxHeartbeats 16000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

noncomputable def liftedScanExpBound {m : ℕ} (lev : Fin (m + 1) → ℕ) (A E : ℝ) : ℝ :=
  Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A)

lemma liftedScanExpBound_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (A E : ℝ) :
    0 ≤ liftedScanExpBound lev A E := Real.exp_nonneg _

noncomputable def liftedScanCoreBound {q m : ℕ} (lev : Fin (m + 1) → ℕ) (A E : ℝ) : ℝ :=
  (1 + crossInitEntryBound m) * liftedScanExpBound lev A E

lemma liftedScanCoreBound_nonneg {q m : ℕ} (lev : Fin (m + 1) → ℕ) (A E : ℝ) :
    0 ≤ liftedScanCoreBound (q := q) lev A E := by
  unfold liftedScanCoreBound
  have h0 : 0 ≤ crossInitEntryBound m := crossInitEntryBound_nonneg m
  exact mul_nonneg (by linarith) (liftedScanExpBound_nonneg lev A E)

lemma iAdmissible_initILayer {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1)) :
    ∀ S : Finset (Fin q ⊕ Fin (m + 1)),
      IAdmissible (initILayer (m := m) coordEquiv) S := by
  intro S i hi j hj hij hop
  have hneq : coordEquiv.symm i ≠ coordEquiv.symm j := by
    intro h
    exact hij (coordEquiv.symm.injective h)
  have hdiag : (initILayer (m := m) coordEquiv).W i (coordEquiv.symm i) = 1 := by
    rcases i with p | p <;> simp [initILayer]
  have hoff : (initILayer (m := m) coordEquiv).W j (coordEquiv.symm i) = 0 := by
    rcases j with p | p <;> simp [initILayer, hneq]
  have hrow := congrFun hop.1 (coordEquiv.symm i)
  simp [hdiag, hoff] at hrow

lemma iAdmissibleSets_initILayer {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1)) :
    iAdmissibleSets (initILayer (m := m) coordEquiv) =
      (Finset.univ : Finset (Finset (Fin q ⊕ Fin (m + 1)))) := by
  classical
  ext S
  simp [iAdmissibleSets, iAdmissible_initILayer coordEquiv S]

lemma mapFinFamily_all {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    mapFinFamily e (Finset.univ : Finset (Finset α)) =
      (Finset.univ : Finset (Finset β)) := by
  classical
  ext S
  simp [mem_mapFinFamily]

lemma liftedScanIAct_iHiddenProd_le {q m : ℕ} (B : SigBlock (CrossIdx m))
    (prev : Finset (Finset (Fin q ⊕ Fin (m + 1)))) (hprev : prev.Nonempty) :
    letI : Fintype B.μ := B.iμ
    IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B) prev hprev ≤
      (1 + crossInitEntryBound m) *
        (letI : Fintype B.μ := B.iμ
         (liftSig (Fin q) B).splitFactor
           (iAdmissibleSets (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)))
           (iAdmissibleSets_nonempty _)) := by
  classical
  letI : Fintype B.μ := B.iμ
  let L0 : ILayer (Fin q ⊕ Fin (m + 1)) (Fin q ⊕ CrossIdx m) :=
    ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)
  have hih := IActNet.iHiddenProd_liftedScanIAct_eq (q := q) B prev hprev
  have hfac := crossInitBlock_iLayerFactor_le (q := q) (m := m) prev hprev
  have hsplit0 : 0 ≤ (liftSig (Fin q) B).splitFactor
      (iAdmissibleSets L0) (iAdmissibleSets_nonempty L0) :=
    SigBlock.splitFactor_nonneg _ _ _
  rw [hih]
  exact mul_le_mul hfac le_rfl hsplit0 (by linarith [crossInitEntryBound_nonneg m])

lemma liftedFullScan_liftSig_splitFactor_le {q m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (he : ∀ a a0, |e a a0| ≤ E)
    (prev : Finset (Finset (Fin q ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    (letI : Fintype (fullScan lev e A).μ := (fullScan lev e A).iμ
     (liftSig (Fin q) (fullScan lev e A)).splitFactor prev hprev) ≤
      liftedScanExpBound lev A E := by
  exact liftedFullScan_splitFactor_le_budget (P := Fin q) lev e A E hE hA he prev hprev

lemma liftedScanAfterInit_fineBound {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A E : ℝ} (hA : 0 < A) (hE : 0 ≤ E)
    (he : ∀ a a0, |e a a0| ≤ E) :
    let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
    let initFin : Layer (Fintype.card (Fin q ⊕ Fin (m + 1))) d :=
      (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
    let B := fullScan lev e A
    letI : DecidableEq (Fin q ⊕ CrossIdx m) := Classical.decEq _
    Net.FineBound
      (Net.relu initFin (liftedScanIAct (m := m) (q := q) B).toNet)
      ({Finset.univ} : Finset (Finset (Fin d)))
      ((d : ℝ) * Real.sqrt (Fintype.card (Fin q ⊕ Fin (m + 1)) : ℝ) *
        (letI : Fintype B.μ := B.iμ
         IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
           (Finset.univ : Finset (Finset (Fin q ⊕ Fin (m + 1))))
           Finset.univ_nonempty *
         iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
           (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) B)
             (Finset.univ : Finset (Finset (Fin q ⊕ Fin (m + 1)))))
           (IActNet.tailFamily_nonempty _ _ Finset.univ_nonempty))) := by
  classical
  let pType := Fin q ⊕ Fin (m + 1)
  let eIn := Fintype.equivFin pType
  let initFin : Layer (Fintype.card pType) d :=
    (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
  let B := fullScan lev e A
  letI : Fintype B.μ := B.iμ
  letI : DecidableEq (Fin q ⊕ CrossIdx m) := Classical.decEq _
  have hinit : Layer.BoundOn initFin.W initFin.b
      ({Finset.univ} : Finset (Finset (Fin d)))
      ((d : ℝ) * Real.sqrt (Fintype.card pType : ℝ)) := by
    simpa [initFin, pType, eIn] using
      liftedInitLayer_boundOn (d := d) (q := q) (m := m) coordEquiv
        ({Finset.univ} : Finset (Finset (Fin d)))
  have hFin0 := IActNet.liftedScanIAct_fineBound (q := q) (m := m) B
    (Finset.univ : Finset (Finset pType)) Finset.univ_nonempty
  have hFin : Net.FineBound
      (liftedScanIAct (m := m) (q := q) B).toNet
      (mapFinFamily eIn (Finset.univ : Finset (Finset pType)))
      (IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
        (Finset.univ : Finset (Finset pType))
        Finset.univ_nonempty *
       iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
        (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) B)
          (Finset.univ : Finset (Finset pType)))
        (IActNet.tailFamily_nonempty _ _ Finset.univ_nonempty)) := by
    simpa [pType, eIn, B] using hFin0
  have hAdm0 : iAdmissibleSets (initILayer (m := m) coordEquiv) = Finset.univ :=
    iAdmissibleSets_initILayer coordEquiv
  have hAdm : admissibleSets initFin.W initFin.b =
      (Finset.univ : Finset (Finset (Fin (Fintype.card pType)))) := by
    calc
      admissibleSets initFin.W initFin.b
          = mapFinFamily eIn (iAdmissibleSets (initILayer (m := m) coordEquiv)) := by
              simpa [initFin, eIn] using
                ILayer.admissibleSets_toFinLayer (Equiv.refl (Fin d)) eIn
                  (initILayer (m := m) coordEquiv)
      _ = mapFinFamily eIn (Finset.univ : Finset (Finset pType)) := by rw [hAdm0]
      _ = Finset.univ := mapFinFamily_all eIn
  have huniv : mapFinFamily eIn (Finset.univ : Finset (Finset pType)) =
      (Finset.univ : Finset (Finset (Fin (Fintype.card pType)))) :=
    mapFinFamily_all eIn
  have hFin' : Net.FineBound
      (liftedScanIAct (m := m) (q := q) B).toNet
      (admissibleSets initFin.W initFin.b)
      (IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
        (Finset.univ : Finset (Finset pType))
        Finset.univ_nonempty *
       iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
        (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) B)
          (Finset.univ : Finset (Finset pType)))
        (IActNet.tailFamily_nonempty _ _ Finset.univ_nonempty)) := by
    rw [hAdm, ← huniv]
    exact hFin
  have hres := Net.FineBound.relu initFin
    (liftedScanIAct (m := m) (q := q) B).toNet
    ({Finset.univ} : Finset (Finset (Fin d)))
    ((d : ℝ) * Real.sqrt (Fintype.card pType : ℝ))
    (IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
      (Finset.univ : Finset (Finset pType))
      Finset.univ_nonempty *
     iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
      (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) B)
        (Finset.univ : Finset (Finset pType)))
      (IActNet.tailFamily_nonempty _ _ Finset.univ_nonempty))
    hinit hFin'
  simpa [pType, eIn, initFin, B] using hres

lemma liftedScanAfterInit_evalBound_le {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A E : ℝ} (hA : 0 < A) (hE : 0 ≤ E)
    (he : ∀ a a0, |e a a0| ≤ E) :
    let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
    let initFin : Layer (Fintype.card (Fin q ⊕ Fin (m + 1))) d :=
      (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d)) eIn
    let B := fullScan lev e A
    letI : Fintype B.μ := B.iμ
    letI : DecidableEq (Fin q ⊕ CrossIdx m) := Classical.decEq _
    ((d : ℝ) * Real.sqrt (Fintype.card (Fin q ⊕ Fin (m + 1)) : ℝ) *
        (IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
          (Finset.univ : Finset (Finset (Fin q ⊕ Fin (m + 1))))
          Finset.univ_nonempty *
         iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
          (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) B)
            (Finset.univ : Finset (Finset (Fin q ⊕ Fin (m + 1)))))
          (IActNet.tailFamily_nonempty _ _ Finset.univ_nonempty))) ≤
      (d : ℝ) * Real.sqrt (Fintype.card (Fin q ⊕ Fin (m + 1)) : ℝ) *
        liftedScanCoreBound (q := q) (m := m) lev A E := by
  classical
  let pType := Fin q ⊕ Fin (m + 1)
  let B := fullScan lev e A
  letI : Fintype B.μ := B.iμ
  letI : DecidableEq (Fin q ⊕ CrossIdx m) := Classical.decEq _
  let L0 : ILayer pType (Fin q ⊕ CrossIdx m) :=
    ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)
  have hprev : (Finset.univ : Finset (Finset pType)).Nonempty :=
    ⟨Finset.univ, Finset.mem_univ _⟩
  have hih := liftedScanIAct_iHiddenProd_le (q := q) (m := m) B
    (Finset.univ : Finset (Finset pType)) hprev
  have hsplit := liftedFullScan_liftSig_splitFactor_le (q := q) (m := m) lev e
    hA.le hE he (iAdmissibleSets L0) (iAdmissibleSets_nonempty L0)
  have hih2 : IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
      (Finset.univ : Finset (Finset pType)) hprev ≤
        liftedScanCoreBound (q := q) lev A E := by
    calc
      IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
          (Finset.univ : Finset (Finset pType)) hprev
          ≤ (1 + crossInitEntryBound m) *
              (liftSig (Fin q) B).splitFactor
                (iAdmissibleSets L0) (iAdmissibleSets_nonempty L0) := hih
      _ ≤ (1 + crossInitEntryBound m) * liftedScanExpBound lev A E := by
          exact mul_le_mul_of_nonneg_left hsplit
            (by linarith [crossInitEntryBound_nonneg m])
      _ = liftedScanCoreBound (q := q) lev A E := rfl
  have hfac : iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
      (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) B)
        (Finset.univ : Finset (Finset pType)))
      (IActNet.tailFamily_nonempty _ _ hprev) ≤ 1 :=
    iLayerFactor_id_le_one _ _
  have hih0 : 0 ≤ IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
      (Finset.univ : Finset (Finset pType)) hprev :=
    IActNet.iHiddenProd_nonneg _ _ _
  have hmul : IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
      (Finset.univ : Finset (Finset pType)) hprev *
      iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
        (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) B)
          (Finset.univ : Finset (Finset pType)))
        (IActNet.tailFamily_nonempty _ _ hprev) ≤
      liftedScanCoreBound (q := q) lev A E := by
    calc
      _ ≤ IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
            (Finset.univ : Finset (Finset pType)) hprev * 1 :=
          mul_le_mul_of_nonneg_left hfac hih0
      _ = IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) B)
            (Finset.univ : Finset (Finset pType)) hprev := mul_one _
      _ ≤ liftedScanCoreBound (q := q) lev A E := hih2
  exact mul_le_mul_of_nonneg_left hmul (by positivity)

end Scan

end LipschitzNN
