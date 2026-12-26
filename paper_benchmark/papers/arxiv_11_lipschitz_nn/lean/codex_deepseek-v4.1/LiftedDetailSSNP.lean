import ScannerLiftSSNP3
import ScannerSSNP

set_option maxHeartbeats 16000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

/-! ## Width estimates for lifted detail networks -/

lemma IActNet.width_append_le {γ : Type} (iγ : Fintype γ) :
    {α : Type} → {iα : Fintype α} → {β : Type} → {iβ : Fintype β} →
    (net : IActNet α iα β iβ) → (A : ILayer β γ) →
    IActNet.width (IActNet.append net iγ A) ≤
      max (IActNet.width net) (Fintype.card γ) := by
  intro α iα β iβ net
  induction net with
  | id α iα =>
      intro A
      classical
      simp only [IActNet.append, IActNet.width]
      omega
  | @relu α β μ iα₁ iμ iβ₁ L rest ih =>
      intro A
      classical
      have h := ih A
      simp only [IActNet.append, IActNet.width]
      omega

noncomputable def liftedWidthBound (d q m : ℕ) : ℕ :=
  d + 12 * (Fintype.card (LiftedBranch m q) * d) +
    4 * Fintype.card (CrossIdx m) + q + 20

lemma liftedScanIAct_width_le {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1)) (B : SigBlock (CrossIdx m)) :
    letI : Fintype B.μ := B.iμ
    IActNet.width (liftedScanIAct (m := m) (q := q) B) ≤
      max d (max (q + Fintype.card (CrossIdx m)) (q + B.width)) := by
  classical
  letI : Fintype B.μ := B.iμ
  have hcardIn : Fintype.card (Fin q ⊕ Fin (m + 1)) = d := by
    simpa using (Fintype.card_congr coordEquiv).symm
  have hcardOut : Fintype.card (Fin q ⊕ CrossIdx m) =
      q + Fintype.card (CrossIdx m) := by
    rw [Fintype.card_sum, Fintype.card_fin]
  let initNet : IActNet (Fin q ⊕ Fin (m + 1)) inferInstance
      (Fin q ⊕ CrossIdx m) inferInstance :=
    IActNet.relu inferInstance inferInstance inferInstance
      (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m))
      (IActNet.id (Fin q ⊕ CrossIdx m) inferInstance)
  let blockNet : IActNet (Fin q ⊕ CrossIdx m) inferInstance
      (Fin q ⊕ CrossIdx m) inferInstance :=
    IActNet.append (IActNet.sumMap (P := Fin q) B.block.hidden) inferInstance
      (ILayer.blockDiag (ILayer.id (Fin q)) B.block.out)
  have hInit : IActNet.width initNet ≤
      max d (q + Fintype.card (CrossIdx m)) := by
    simp [initNet, IActNet.width, hcardIn, hcardOut]
  have hSumMap : IActNet.width (IActNet.sumMap (P := Fin q) B.block.hidden) ≤
      q + B.width := by
    have h1 := IActNet.width_sumMap_le (P := Fin q) B.block.hidden
    have h3 : IActNet.width B.block.hidden = B.width := by
      simp [SigBlock.width]
    rw [h3, Fintype.card_fin] at h1
    exact h1
  have hBlock : IActNet.width blockNet ≤
      max (q + Fintype.card (CrossIdx m)) (q + B.width) := by
    dsimp [blockNet]
    have h := IActNet.width_append_le (γ := Fin q ⊕ CrossIdx m) inferInstance
      (IActNet.sumMap (P := Fin q) B.block.hidden)
      (ILayer.blockDiag (ILayer.id (Fin q)) B.block.out)
    rw [hcardOut] at h
    refine h.trans ?_
    omega
  have hComp := IActNet.width_comp_le initNet blockNet
  refine hComp.trans ?_
  omega

lemma liftedScanCore_width_le {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1)) (B : SigBlock (CrossIdx m)) :
    letI : Fintype B.μ := B.iμ
    (IActNet.toNet (liftedScanIAct (m := m) (q := q) B)).width ≤
      max d (max (q + Fintype.card (CrossIdx m)) (q + B.width)) := by
  classical
  letI : Fintype B.μ := B.iμ
  have hcardIn : Fintype.card (Fin q ⊕ Fin (m + 1)) = d := by
    simpa using (Fintype.card_congr coordEquiv).symm
  have hcardOut : Fintype.card (Fin q ⊕ CrossIdx m) =
      q + Fintype.card (CrossIdx m) := by
    rw [Fintype.card_sum, Fintype.card_fin]
  let net := liftedScanIAct (m := m) (q := q) B
  have hwide := IActNet.width_toNetAtWith_le
    (IActNet.inputEquiv net) (IActNet.outputEquiv net)
    net (ILayer.id (Fin q ⊕ CrossIdx m))
  have heq : net.toNet =
      IActNet.toNetAtWith (IActNet.inputEquiv net) (IActNet.outputEquiv net)
        net (ILayer.id (Fin q ⊕ CrossIdx m)) :=
    IActNet.toNet_eq_toNetAtWith_inputEquiv net
  rw [heq]
  have hwide' : (IActNet.toNetAtWith (IActNet.inputEquiv net) (IActNet.outputEquiv net)
      net (ILayer.id (Fin q ⊕ CrossIdx m))).width ≤
      max d (max (q + Fintype.card (CrossIdx m)) (IActNet.width net)) := by
    simpa [hcardIn, hcardOut, IActNet.inputEquiv, IActNet.outputEquiv] using hwide
  have hact := liftedScanIAct_width_le (m := m) (q := q) coordEquiv B
  refine hwide'.trans ?_
  exact max_le (le_max_left _ _)
    (max_le ((le_max_left _ _).trans (le_max_right _ _)) hact)

lemma liftedProdNet_width_le {d m q B : ℕ} (hd : 2 ≤ d) :
    (liftedProdNet (m := m) (q := q) d B hd).width ≤
      10 * (Fintype.card (LiftedBranch m q) * d) := by
  classical
  let N := Fintype.card (LiftedBranch m q)
  dsimp [liftedProdNet]
  rw [ActNet.width_toNet]
  have hpar : (ActNet.par N (prodNet d B hd)).width ≤
      N * (prodNet d B hd).width :=
    ActNet.width_par_le (n := N) (prodNet d B hd)
  have hprod := width_prodNet_le_ten_mul d B hd
  have hmul : N * (prodNet d B hd).width ≤ N * (10 * d) :=
    Nat.mul_le_mul_left N hprod
  have hrew : N * (10 * d) = 10 * (N * d) := by ring
  exact hpar.trans (hmul.trans (le_of_eq hrew))

lemma liftedCoreNet_width_le {d q m : ℕ} (B : ℕ)
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (hd : 2 ≤ d) :
    (liftedCoreNet coordEquiv lev e A B hd).width ≤ liftedWidthBound d q m := by
  classical
  have hW : liftedWidthBound d q m =
      d + 12 * (Fintype.card (LiftedBranch m q) * d) +
        4 * Fintype.card (CrossIdx m) + q + 20 := rfl
  have hscanCoreSmall : (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet.width ≤
      max d (q + 3 * Fintype.card (CrossIdx m) + 5) := by
    have h := liftedScanCore_width_le (m := m) (q := q) coordEquiv (fullScan lev e A)
    have hbw := fullScan_width_le lev e A
    refine h.trans ?_
    omega
  have hscanNetSmall : (Net.relu
      ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
        (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet).width ≤
      max d (q + 3 * Fintype.card (CrossIdx m) + 5) := by
    simp only [Net.width]
    exact max_le (le_max_left _ _) hscanCoreSmall
  have hnormNet : (Net.appendLayer
      (Net.relu
        ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
          (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
        (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet)
      (liftedNormLayer (m := m) coordEquiv lev A)).width ≤
      liftedWidthBound d q m := by
    have h := Net.width_appendLayer_le
      (Net.relu
        ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
          (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
        (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet)
      (liftedNormLayer (m := m) coordEquiv lev A)
    rw [hW]
    omega
  have hprod : (liftedProdNet (m := m) (q := q) d B hd).width ≤
      liftedWidthBound d q m := by
    have h := liftedProdNet_width_le (m := m) (q := q) (B := B) (d := d) hd
    rw [hW]
    omega
  have hwith : (Net.comp
      (Net.appendLayer
        (Net.relu
          ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
            (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
          (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet)
        (liftedNormLayer (m := m) coordEquiv lev A))
      (liftedProdNet (m := m) (q := q) d B hd)).width ≤ liftedWidthBound d q m := by
    have h := Net.width_comp
      (Net.appendLayer
        (Net.relu
          ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
            (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
          (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet)
        (liftedNormLayer (m := m) coordEquiv lev A))
      (liftedProdNet (m := m) (q := q) d B hd)
    exact h.trans (max_le hnormNet hprod)
  simpa [liftedCoreNet] using hwith

lemma liftedDetailNet_eq_core_comp {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ) (hd : 2 ≤ d) :
    liftedDetailNet coordEquiv lev e A B hd =
      Net.comp (liftedCoreNet coordEquiv lev e A B hd)
        (Net.affine (liftedReadoutLayer (m := m) (q := q) A)) := rfl

lemma liftedDetailNet_width_le {d q m : ℕ} (B : ℕ)
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (hd : 2 ≤ d) :
    (liftedDetailNet coordEquiv lev e A B hd).width ≤ liftedWidthBound d q m := by
  classical
  rw [liftedDetailNet_eq_core_comp]
  have hcore := liftedCoreNet_width_le (q := q) (m := m) B coordEquiv lev e A hd
  have hread : (Net.affine (liftedReadoutLayer (m := m) (q := q) A)).width ≤
      liftedWidthBound d q m := by
    have hN1 : Fintype.card (LiftedBranch m q) * 1 ≤
        Fintype.card (LiftedBranch m q) * d :=
      Nat.mul_le_mul_left _ (by omega : 1 ≤ d)
    have hbase : Fintype.card (LiftedBranch m q) * d ≤ liftedWidthBound d q m := by
      unfold liftedWidthBound
      omega
    have h1 : 1 ≤ liftedWidthBound d q m := by
      unfold liftedWidthBound
      omega
    simp only [Net.width]
    exact max_le (hN1.trans hbase) h1
  have h := Net.width_comp (liftedCoreNet coordEquiv lev e A B hd)
    (Net.affine (liftedReadoutLayer (m := m) (q := q) A))
  exact h.trans (max_le hcore hread)

lemma liftedPinnedDetailNet_width_le {d q m : ℕ} (B : ℕ)
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (hd : 2 ≤ d) (eps : Parity q) :
    (liftedPinnedDetailNet coordEquiv lev e A B hd eps).width ≤
      liftedWidthBound d q m := by
  classical
  have hcore := liftedCoreNet_width_le (q := q) (m := m) B coordEquiv lev e A hd
  have hread : (Net.affine (liftedPinnedReadoutLayer (m := m) (q := q) A eps)).width ≤
      liftedWidthBound d q m := by
    have hN1 : Fintype.card (LiftedBranch m q) * 1 ≤
        Fintype.card (LiftedBranch m q) * d :=
      Nat.mul_le_mul_left _ (by omega : 1 ≤ d)
    have hbase : Fintype.card (LiftedBranch m q) * d ≤ liftedWidthBound d q m := by
      unfold liftedWidthBound
      omega
    have h1 : 1 ≤ liftedWidthBound d q m := by
      unfold liftedWidthBound
      omega
    simp only [Net.width]
    exact max_le (hN1.trans hbase) h1
  have h := Net.width_comp (liftedCoreNet coordEquiv lev e A B hd)
    (Net.affine (liftedPinnedReadoutLayer (m := m) (q := q) A eps))
  exact h.trans (max_le hcore hread)

end Scan

namespace Scan

/-! ## Coarse layer bounds for the lifted scanner -/

lemma liftedInitLayer_entry_bound {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1)) :
    ∀ i j, |(((initILayer (m := m) coordEquiv).toFinLayer
      (Equiv.refl (Fin d)) (Fintype.equivFin (Fin q ⊕ Fin (m + 1)))).W i j)| ≤ 1 := by
  classical
  intro i j
  let eIn := Fintype.equivFin (Fin q ⊕ Fin (m + 1))
  change |(initILayer (m := m) coordEquiv).W (eIn.symm i) (Equiv.refl (Fin d) j)| ≤ 1
  rcases hout : eIn.symm i with p | i'
  · simp only [initILayer, Matrix.of_apply, Equiv.refl_apply]
    split_ifs <;> norm_num
  · simp only [initILayer, Matrix.of_apply, Equiv.refl_apply]
    split_ifs <;> norm_num

lemma liftedInitLayer_boundOn {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (prev : Finset (Finset (Fin d))) :
    Layer.BoundOn ((initILayer (m := m) coordEquiv).toFinLayer
      (Equiv.refl (Fin d)) (Fintype.equivFin (Fin q ⊕ Fin (m + 1)))).W
      ((initILayer (m := m) coordEquiv).toFinLayer
      (Equiv.refl (Fin d)) (Fintype.equivFin (Fin q ⊕ Fin (m + 1)))).b
      prev ((d : ℝ) * Real.sqrt (Fintype.card (Fin q ⊕ Fin (m + 1)) : ℝ)) := by
  classical
  have h := Scan.layerBoundOn_of_entry_bound
    ((initILayer (m := m) coordEquiv).toFinLayer
      (Equiv.refl (Fin d)) (Fintype.equivFin (Fin q ⊕ Fin (m + 1)))).W
    ((initILayer (m := m) coordEquiv).toFinLayer
      (Equiv.refl (Fin d)) (Fintype.equivFin (Fin q ⊕ Fin (m + 1)))).b
    prev (M := 1) (by norm_num) (liftedInitLayer_entry_bound coordEquiv)
  simpa using h

lemma abs_crossFactorScale_le {m : ℕ} (lev : Fin (m + 1) → ℕ) {A : ℝ}
    (hA : 0 < A) (g : Branch m) (i : Fin (m + 1)) :
    |crossFactorScale lev A g i| ≤ max 1 (crossNormScale lev A) := by
  classical
  have hAinv : A⁻¹ ≤ max 1 (crossNormScale lev A) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hGinv : ∀ r : Fin m, (geomB lev r)⁻¹ ≤ max 1 (crossNormScale lev A) := by
    intro r
    have hsum : (geomB lev r)⁻¹ ≤ ∑ q : Fin m, (geomB lev q)⁻¹ :=
      Finset.single_le_sum (fun q _ => inv_nonneg.mpr (geomB_nonneg lev q))
        (Finset.mem_univ r)
    exact (hsum.trans (le_max_right _ _)).trans (le_max_right _ _)
  rcases g with η | η <;> induction i using Fin.cases with
  | zero =>
      simp [crossFactorScale, abs_of_pos (inv_pos.mpr hA), hAinv]
  | succ r =>
      simp only [crossFactorScale, Fin.cases_succ]
      rw [one_div]
      simpa [abs_of_nonneg (inv_nonneg.mpr (geomB_nonneg lev r))] using hGinv r

lemma liftedNormLayer_entry_bound {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ i j, |(liftedNormLayer (m := m) coordEquiv lev A).W i j| ≤
      max 1 (crossNormScale lev A) := by
  classical
  intro i j
  let eOut := Fintype.equivFin (Fin q ⊕ CrossIdx m)
  let eb := Fintype.equivFin (LiftedBranch m q)
  let eFac : (LiftedBranch m q × Fin d) ≃
      Fin (Fintype.card (LiftedBranch m q) * d) :=
    (Equiv.prodCongr eb (Equiv.refl (Fin d))).trans finProdFinEquiv
  change |(liftedFactorILayer (m := m) coordEquiv lev A).W
      (eFac.symm i) (eOut.symm j)| ≤ max 1 (crossNormScale lev A)
  rcases hi : eFac.symm i with ⟨b, jj⟩
  rcases hcoord : coordEquiv jj with p | idx
  · rcases hj : eOut.symm j with r | s
    · simp only [liftedFactorILayer, Matrix.of_apply, hcoord]
      by_cases hr : r = p
      · rw [if_pos hr]
        split_ifs <;> norm_num
      · rw [if_neg hr]
        simp
    · simp only [liftedFactorILayer, Matrix.of_apply, hcoord]
      rcases s with r | s
      · simp
      · simp
  · rcases hj : eOut.symm j with r | s
    · simp only [liftedFactorILayer, Matrix.of_apply, hcoord]
      simp
    · simp only [liftedFactorILayer, Matrix.of_apply, hcoord]
      by_cases hs : s = crossFactorTarget b.1 idx
      · rw [if_pos hs]
        exact abs_crossFactorScale_le lev hA b.1 idx
      · rw [if_neg hs]
        simp

lemma liftedNormLayer_boundOn {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ) {A : ℝ} (hA : 0 < A)
    (prev : Finset (Finset (Fin (Fintype.card (Fin q ⊕ CrossIdx m))))) :
    Layer.BoundOn (liftedNormLayer (m := m) coordEquiv lev A).W
      (liftedNormLayer (m := m) coordEquiv lev A).b prev
      (max 1 (crossNormScale lev A) *
        (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ) *
        Real.sqrt ((Fintype.card (LiftedBranch m q) * d : ℕ) : ℝ)) := by
  classical
  have h := Scan.layerBoundOn_of_entry_bound
    (liftedNormLayer (m := m) coordEquiv lev A).W
    (liftedNormLayer (m := m) coordEquiv lev A).b prev
    (M := max 1 (crossNormScale lev A)) (le_trans (by norm_num) (le_max_left _ _))
    (liftedNormLayer_entry_bound coordEquiv lev hA)
  simpa using h

lemma liftedReadoutLayer_entry_bound {m q : ℕ} {A : ℝ} (hA : 0 < A) :
    ∀ i j, |(liftedReadoutLayer (m := m) (q := q) A).W i j| ≤ A := by
  classical
  intro i j
  let eb := Fintype.equivFin (LiftedBranch m q)
  change |scanSign A ((eb.symm (finProdFinEquiv.symm j).1).1)| ≤ A
  rcases hbr : (eb.symm (finProdFinEquiv.symm j).1).1 with η | η
  · simp [scanSign, abs_of_pos hA]
  · simp [scanSign, abs_of_pos hA]

lemma liftedReadoutLayer_boundOn {d q m : ℕ} {A : ℝ} (hA : 0 < A)
    (prev : Finset (Finset (Fin (Fintype.card (LiftedBranch m q) * 1)))) :
    Layer.BoundOn (liftedReadoutLayer (m := m) (q := q) A).W
      (liftedReadoutLayer (m := m) (q := q) A).b prev
      (A * (Fintype.card (LiftedBranch m q) : ℝ) * Real.sqrt (1 : ℝ)) := by
  classical
  have h := Scan.layerBoundOn_of_entry_bound
    (liftedReadoutLayer (m := m) (q := q) A).W
    (liftedReadoutLayer (m := m) (q := q) A).b prev
    (M := A) hA.le (liftedReadoutLayer_entry_bound (m := m) (q := q) hA)
  simpa using h

lemma liftedPinnedReadoutLayer_entry_bound {m q : ℕ} {A : ℝ} (hA : 0 < A)
    (eps : Parity q) :
    ∀ i j, |(liftedPinnedReadoutLayer (m := m) (q := q) A eps).W i j| ≤ A := by
  classical
  intro i j
  let eb := Fintype.equivFin (LiftedBranch m q)
  let b := eb.symm (finProdFinEquiv.symm j).1
  change |(if b.2 = eps then scanSign A b.1 else 0)| ≤ A
  by_cases hb : b.2 = eps
  · rw [if_pos hb]
    rcases hbr : b.1 with η | η
    · simp [scanSign, abs_of_pos hA]
    · simp [scanSign, abs_of_pos hA]
  · rw [if_neg hb]
    simpa using hA.le

lemma liftedPinnedReadoutLayer_boundOn {d q m : ℕ} {A : ℝ} (hA : 0 < A)
    (eps : Parity q)
    (prev : Finset (Finset (Fin (Fintype.card (LiftedBranch m q) * 1)))) :
    Layer.BoundOn (liftedPinnedReadoutLayer (m := m) (q := q) A eps).W
      (liftedPinnedReadoutLayer (m := m) (q := q) A eps).b prev
      (A * (Fintype.card (LiftedBranch m q) : ℝ) * Real.sqrt (1 : ℝ)) := by
  classical
  have h := Scan.layerBoundOn_of_entry_bound
    (liftedPinnedReadoutLayer (m := m) (q := q) A eps).W
    (liftedPinnedReadoutLayer (m := m) (q := q) A eps).b prev
    (M := A) hA.le (liftedPinnedReadoutLayer_entry_bound (m := m) (q := q) hA eps)
  simpa using h

lemma crossInitLayer_norm_le (m : ℕ) :
    ‖(crossInitLayer m).W‖ ≤ crossInitEntryBound m := by
  classical
  have hentry : ∀ i j, |(crossInitLayer m).W i j| ≤ 1 := by
    intro i j
    rcases i with η | i
    · simp [crossInitLayer, Matrix.of_apply]
    · rcases i with η | i
      · simp [crossInitLayer, Matrix.of_apply]
      · rcases i with q | i'
        · simp [crossInitLayer, Matrix.of_apply]
        · simp only [crossInitLayer, Matrix.of_apply]
          split_ifs <;> norm_num
  have h := matrix_l2_opNorm_le_entry_bound (crossInitLayer m).W (M := 1)
    (by norm_num) hentry
  simpa [crossInitEntryBound] using h

lemma crossInitBlock_iLayerFactor_le {q m : ℕ}
    (prev : Finset (Finset (Fin q ⊕ Fin (m + 1)))) (hprev : prev.Nonempty) :
    iLayerFactor (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)) prev hprev ≤
      1 + crossInitEntryBound m := by
  classical
  have hle := ILayer.iLayerFactor_le_normFactor
    (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)) prev hprev
  have hblock := Matrix.norm_fromBlocks_diag_le
    (1 : Matrix (Fin q) (Fin q) ℝ) (crossInitLayer m).W
  have h1 : ‖(1 : Matrix (Fin q) (Fin q) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have h0 : 0 ≤ crossInitEntryBound m := crossInitEntryBound_nonneg m
  have hmax1 : (1 : ℝ) ≤ 1 + crossInitEntryBound m := by linarith
  have hmax2 : crossInitEntryBound m ≤ 1 + crossInitEntryBound m := by linarith
  have hnorm : ‖(ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)).W‖ ≤
      1 + crossInitEntryBound m := by
    calc
      ‖(ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)).W‖
          ≤ max ‖(1 : Matrix (Fin q) (Fin q) ℝ)‖ ‖(crossInitLayer m).W‖ := hblock
      _ ≤ max 1 (crossInitEntryBound m) :=
          max_le (h1.trans (le_max_left _ _)) ((crossInitLayer_norm_le m).trans (le_max_right _ _))
      _ ≤ 1 + crossInitEntryBound m := max_le hmax1 hmax2
  have hnf : ILayer.normFactor (ILayer.blockDiag (ILayer.id (Fin q)) (crossInitLayer m)) ≤
      1 + crossInitEntryBound m := by
    unfold ILayer.normFactor
    exact max_le hmax1 hnorm
  exact hle.trans hnf

lemma iLayerFactor_id_le_one {α : Type} [Fintype α] [DecidableEq α]
    (prev : Finset (Finset α)) (hprev : prev.Nonempty) :
    iLayerFactor (ILayer.id α) prev hprev ≤ 1 := by
  classical
  have hle := ILayer.iLayerFactor_le_normFactor (ILayer.id α) prev hprev
  have hid : ILayer.normFactor (ILayer.id α) = 1 := by
    unfold ILayer.normFactor
    have h : ‖(ILayer.id α).W‖ ≤ 1 := Matrix.l2_opNorm_one_le
    exact max_eq_left h
  simpa [hid] using hle

end Scan

end LipschitzNN
