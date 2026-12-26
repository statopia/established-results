import LiftedSSNPComplete

set_option maxHeartbeats 16000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

lemma liftedAllFamily_nonempty (α : Type) [Fintype α] :
    (Finset.univ : Finset (Finset α)).Nonempty :=
  ⟨Finset.univ, Finset.mem_univ _⟩

noncomputable def liftedScanRawFactor {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) : ℝ := by
  classical
  let pType := Fin q ⊕ Fin (m + 1)
  let S := fullScan lev e A
  letI : Fintype S.μ := S.iμ
  letI : DecidableEq (Fin q ⊕ CrossIdx m) := Classical.decEq _
  exact (d : ℝ) * Real.sqrt (Fintype.card pType : ℝ) *
    (IActNet.iHiddenProd (liftedScanIAct (m := m) (q := q) S)
        (Finset.univ : Finset (Finset pType)) (liftedAllFamily_nonempty pType) *
      iLayerFactor (ILayer.id (Fin q ⊕ CrossIdx m))
        (IActNet.tailFamily (liftedScanIAct (m := m) (q := q) S)
          (Finset.univ : Finset (Finset pType)))
        (IActNet.tailFamily_nonempty _ _ (liftedAllFamily_nonempty pType)))

noncomputable def liftedNormCoarseBound (d q m : ℕ)
    (lev : Fin (m + 1) → ℕ) (A : ℝ) : ℝ :=
  max 1 (crossNormScale lev A) *
    (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ) *
    Real.sqrt ((Fintype.card (LiftedBranch m q) * d : ℕ) : ℝ)

lemma liftedNormCoarseBound_nonneg {d q m : ℕ}
    (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    0 ≤ liftedNormCoarseBound d q m lev A := by
  unfold liftedNormCoarseBound
  have h1 : (0 : ℝ) ≤ max 1 (crossNormScale lev A) :=
    le_trans (by norm_num) (le_max_left _ _)
  positivity

noncomputable def liftedProdCoarseBound (d : ℕ) (B : ℕ) : ℝ :=
  binFactor B ^ Nat.clog 2 d

lemma liftedProdCoarseBound_nonneg (d B : ℕ) :
    0 ≤ liftedProdCoarseBound d B := by
  unfold liftedProdCoarseBound
  exact pow_nonneg (binFactor_nonneg B) _

noncomputable def liftedReadoutCoarseBound (m q : ℕ) (A : ℝ) : ℝ :=
  A * (Fintype.card (LiftedBranch m q) : ℝ) * Real.sqrt (1 : ℝ)

lemma liftedReadoutCoarseBound_nonneg {m q : ℕ} {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ liftedReadoutCoarseBound m q A := by
  unfold liftedReadoutCoarseBound
  positivity

noncomputable def liftedDetailSSNPFactor {d q m : ℕ}
    (lev : Fin (m + 1) → ℕ) (A E : ℝ) (B : ℕ) : ℝ :=
  let W : ℝ := (liftedWidthBound d q m : ℝ)
  let gInit : ℝ := (d : ℝ) * Real.sqrt (d : ℝ)
  let gScan := liftedScanCoreBound (q := q) lev A E
  let gNorm := liftedNormCoarseBound d q m lev A
  let gProd := liftedProdCoarseBound d B
  let gRead := liftedReadoutCoarseBound m q A
  (((gInit * gScan * gNorm * W *
      Real.sqrt (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ)) *
    gProd * W * Real.sqrt ((Fintype.card (LiftedBranch m q) * d : ℕ) : ℝ)) *
    gRead * W * Real.sqrt ((Fintype.card (LiftedBranch m q) * 1 : ℕ) : ℝ))

lemma liftedDetailSSNPFactor_nonneg {d q m : ℕ}
    (lev : Fin (m + 1) → ℕ) {A E : ℝ} (hA : 0 ≤ A) (B : ℕ) :
    0 ≤ liftedDetailSSNPFactor (d := d) (q := q) (m := m) lev A E B := by
  unfold liftedDetailSSNPFactor
  have hW : (0 : ℝ) ≤ (liftedWidthBound d q m : ℝ) := by positivity
  have hInit : 0 ≤ (d : ℝ) * Real.sqrt (d : ℝ) := by positivity
  have hScan := liftedScanCoreBound_nonneg (q := q) (m := m) lev A E
  have hNorm := liftedNormCoarseBound_nonneg (d := d) (q := q) (m := m) lev A
  have hProd := liftedProdCoarseBound_nonneg d B
  have hRead := liftedReadoutCoarseBound_nonneg (m := m) (q := q) hA
  positivity

lemma liftedScanNet_width_small {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    (Net.relu
      ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
        (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet).width ≤
      max d (q + 3 * Fintype.card (CrossIdx m) + 5) := by
  classical
  have hscan : (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet.width ≤
      max d (q + 3 * Fintype.card (CrossIdx m) + 5) := by
    have h := liftedScanCore_width_le (m := m) (q := q) coordEquiv (fullScan lev e A)
    have hbw := fullScan_width_le lev e A
    refine h.trans ?_
    omega
  have hnet : (Net.relu
      ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
        (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet).width ≤
      max d (q + 3 * Fintype.card (CrossIdx m) + 5) := by
    simp only [Net.width]
    exact max_le (le_max_left _ _) hscan
  exact hnet

lemma liftedScanNet_width_le {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (hd : 2 ≤ d) :
    (Net.relu
      ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
        (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet).width ≤
      liftedWidthBound d q m := by
  have hnet := liftedScanNet_width_small (m := m) (q := q) coordEquiv lev e A
  unfold liftedWidthBound
  omega

lemma liftedNormNet_width_le {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (hd : 2 ≤ d) :
    (Net.appendLayer
      (Net.relu
        ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
          (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
        (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet)
      (liftedNormLayer (m := m) coordEquiv lev A)).width ≤
      liftedWidthBound d q m := by
  classical
  have hs := liftedScanNet_width_small (m := m) (q := q) coordEquiv lev e A
  have h := Net.width_appendLayer_le
    (Net.relu
      ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
        (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet)
    (liftedNormLayer (m := m) coordEquiv lev A)
  have h' : (Net.appendLayer
      (Net.relu
        ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
          (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
        (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet)
      (liftedNormLayer (m := m) coordEquiv lev A)).width ≤
      max d (max d (q + 3 * Fintype.card (CrossIdx m) + 5) +
        Fintype.card (LiftedBranch m q) * d) := by
    refine h.trans ?_
    omega
  unfold liftedWidthBound
  omega

lemma liftedCoreCompReadout_ssnpp_le {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A E : ℝ}
    (hA : 0 < A) (hd : 2 ≤ d) {B : ℕ} (hB : 1 ≤ B)
    (hE : 0 ≤ E) (he : ∀ a a0, |e a a0| ≤ E)
    (R : Layer 1 (Fintype.card (LiftedBranch m q) * 1))
    (hR : Layer.BoundOn R.W R.b
      ({Finset.univ} : Finset (Finset (Fin (Fintype.card (LiftedBranch m q) * 1))))
      (liftedReadoutCoarseBound m q A)) :
    Net.ssnpp (Net.comp (liftedCoreNet coordEquiv lev e A B hd) (Net.affine R)) ≤
      liftedDetailSSNPFactor (d := d) (q := q) (m := m) lev A E B := by
  classical
  let pType := Fin q ⊕ Fin (m + 1)
  let outType := Fin q ⊕ CrossIdx m
  let N := Fintype.card (LiftedBranch m q)
  let cardOut := Fintype.card outType
  let nd := N * d
  let n1 := N * 1
  let initLayer : Layer (Fintype.card pType) d :=
    (initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
      (Fintype.equivFin pType)
  let Sscan := fullScan lev e A
  let scanAct := liftedScanIAct (m := m) (q := q) Sscan
  let scanNet : Net d (Fintype.card outType) := Net.relu initLayer scanAct.toNet
  let normLayer := liftedNormLayer (m := m) coordEquiv lev A
  let normNet : Net d nd := Net.appendLayer scanNet normLayer
  let prodAll : Net nd n1 := liftedProdNet (m := m) (q := q) d B hd
  let withProd : Net d n1 := Net.comp normNet prodAll
  let final : Net d 1 := Net.comp withProd (Net.affine R)
  let gInit : ℝ := (d : ℝ) * Real.sqrt (d : ℝ)
  let gScanCore := liftedScanCoreBound (q := q) (m := m) lev A E
  let gScanRaw := liftedScanRawFactor (d := d) (q := q) (m := m) coordEquiv lev e A
  let gNorm := liftedNormCoarseBound d q m lev A
  let gProd := liftedProdCoarseBound d B
  let gRead := liftedReadoutCoarseBound m q A
  let W : ℝ := (liftedWidthBound d q m : ℝ)
  have hcardP : Fintype.card pType = d := by
    have h := Fintype.card_congr coordEquiv
    simpa [pType] using h.symm
  have hcardNat : q + (m + 1) = d := by
    simpa [pType, Fintype.card_sum] using hcardP
  have hcardPR : (q : ℝ) + ((m : ℝ) + 1) = (d : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hcardNat
    norm_num at h ⊢
    exact h
  have hcardOut : cardOut = Fintype.card (Fin q ⊕ CrossIdx m) := rfl

  have hScanFB0 := liftedScanAfterInit_fineBound (d := d) (q := q) (m := m)
    coordEquiv lev e hA hE he
  have hScanFB : Net.FineBound scanNet
      ({Finset.univ} : Finset (Finset (Fin d))) gScanRaw := by
    simpa [scanNet, scanAct, initLayer, pType, outType, gScanRaw,
      liftedScanRawFactor, Sscan] using hScanFB0
  have hScanRaw0 := liftedScanAfterInit_evalBound_le (d := d) (q := q) (m := m)
    coordEquiv lev e hA hE he
  have hScanLe : gScanRaw ≤ gInit * gScanCore := by
    simpa [gScanRaw, liftedScanRawFactor, gInit, gScanCore, pType, outType,
      scanAct, initLayer, Sscan, hcardPR] using hScanRaw0

  have hNorm : Layer.BoundOn normLayer.W normLayer.b
      (Finset.univ : Finset (Finset (Fin cardOut))) gNorm := by
    simpa [normLayer, gNorm, cardOut, outType, liftedNormCoarseBound] using
      liftedNormLayer_boundOn (d := d) (q := q) (m := m) coordEquiv lev hA
        (Finset.univ : Finset (Finset (Fin (Fintype.card (Fin q ⊕ CrossIdx m)))))
  have hNormNetFB : Net.FineBound normNet
      ({Finset.univ} : Finset (Finset (Fin d)))
      (gScanRaw * gNorm * (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ)) := by
    simpa [normNet, nd, cardOut, N] using
      Net.fineBound_appendLayer scanNet normLayer (singleton_univ_nonempty d)
        hScanFB hNorm

  have hProdBase := fineBound_prodNet d B hd hB
  have hProdPar0 := ActNet.fineBound_par N (prodNet d B hd) hProdBase
    (singleton_univ_nonempty d)
  rw [parPrevFamily_univ N d] at hProdPar0
  have hProdAct : ActNet.FineBound (ActNet.par N (prodNet d B hd))
      ({Finset.univ} : Finset (Finset (Fin (N * d)))) gProd := by
    simpa [gProd, liftedProdCoarseBound] using hProdPar0
  have hProdFB : Net.FineBound prodAll
      ({Finset.univ} : Finset (Finset (Fin nd))) gProd := by
    simpa [prodAll, nd, liftedProdNet, N] using
      ActNet.fineBound_toNet (ActNet.par N (prodNet d B hd)) hProdAct

  have hNormNetWidth : (normNet.width : ℝ) ≤ W := by
    have h := liftedNormNet_width_le (m := m) (q := q) coordEquiv lev e A hd
    have hcast : (normNet.width : ℝ) ≤ (liftedWidthBound d q m : ℝ) := by
      exact_mod_cast h
    simpa [normNet, W, scanNet, initLayer, pType, normLayer] using hcast
  have hWithFB : Net.FineBound withProd
      ({Finset.univ} : Finset (Finset (Fin d)))
      (((gScanRaw * gNorm * (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ)) *
        gProd * W * Real.sqrt (nd : ℝ))) := by
    simpa [withProd, nd, n1] using
      Net.fineBound_comp_width
        (g₁ := gScanRaw * gNorm * (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ))
        (g₂ := gProd) (W := W) normNet prodAll
        ({Finset.univ} : Finset (Finset (Fin d))) (singleton_univ_nonempty d)
        hNormNetWidth hNormNetFB hProdFB

  have hReadFB : Net.FineBound (Net.affine R)
      ({Finset.univ} : Finset (Finset (Fin n1))) gRead := by
    simpa [gRead, n1] using
      Net.FineBound.affine R
        ({Finset.univ} : Finset (Finset (Fin (Fintype.card (LiftedBranch m q) * 1))))
        (liftedReadoutCoarseBound m q A) hR
  have hWithWidth : (withProd.width : ℝ) ≤ W := by
    have h := liftedCoreNet_width_le (q := q) (m := m) B coordEquiv lev e A hd
    have hcast : (withProd.width : ℝ) ≤ (liftedWidthBound d q m : ℝ) := by
      exact_mod_cast (by simpa [withProd, normNet, prodAll, scanNet, initLayer,
        pType, liftedCoreNet] using h)
    simpa [W] using hcast
  have hFinalFB : Net.FineBound final
      ({Finset.univ} : Finset (Finset (Fin d)))
      ((((gScanRaw * gNorm * (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ)) *
          gProd * W * Real.sqrt (nd : ℝ)) *
        gRead * W * Real.sqrt (n1 : ℝ))) := by
    simpa [final] using
      Net.fineBound_comp_width
        (g₁ := (gScanRaw * gNorm * (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ)) *
          gProd * W * Real.sqrt (nd : ℝ))
        (g₂ := gRead) (W := W) withProd (Net.affine R)
        ({Finset.univ} : Finset (Finset (Fin d))) (singleton_univ_nonempty d)
        hWithWidth hWithFB hReadFB

  have hss0 := Net.ssnppAux_le_of_fineBound hFinalFB (singleton_univ_nonempty d)
  have hss : Net.ssnpp final ≤
      ((((gScanRaw * gNorm * (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ)) *
          gProd * W * Real.sqrt (nd : ℝ)) *
        gRead * W * Real.sqrt (n1 : ℝ))) := by
    simpa [Net.ssnpp] using hss0

  have hScanFBnonneg : 0 ≤ gScanRaw :=
    Net.fineBound_nonneg hScanFB (singleton_univ_nonempty d)
  have hInit0 : 0 ≤ gInit := by dsimp [gInit]; positivity
  have hScanCore0 : 0 ≤ gScanCore :=
    liftedScanCoreBound_nonneg (q := q) (m := m) lev A E
  have hNorm0 : 0 ≤ gNorm := liftedNormCoarseBound_nonneg lev A
  have hProd0 : 0 ≤ gProd := by
    dsimp [gProd]
    exact liftedProdCoarseBound_nonneg d B
  have hRead0 : 0 ≤ gRead := by
    dsimp [gRead]
    exact liftedReadoutCoarseBound_nonneg (m := m) (q := q) hA.le
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hScanWidth : ((scanNet.width : ℕ) : ℝ) ≤ W := by
    have h := liftedScanNet_width_le (m := m) (q := q) coordEquiv lev e A hd
    have hcast : (scanNet.width : ℝ) ≤ (liftedWidthBound d q m : ℝ) := by
      exact_mod_cast (by simpa [scanNet, initLayer, pType] using h)
    simpa [W] using hcast
  have hcardOut0 : 0 ≤ Real.sqrt (cardOut : ℝ) := Real.sqrt_nonneg _
  have hnd0 : 0 ≤ Real.sqrt (nd : ℝ) := Real.sqrt_nonneg _
  have hn10 : 0 ≤ Real.sqrt (n1 : ℝ) := Real.sqrt_nonneg _

  let L : ℝ := gScanRaw * gNorm * (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ)
  let Bnd : ℝ := (gInit * gScanCore) * gNorm * W * Real.sqrt (cardOut : ℝ)
  have hL : L ≤ Bnd := by
    have hLeft : gScanRaw * gNorm ≤ (gInit * gScanCore) * gNorm :=
      mul_le_mul_of_nonneg_right hScanLe hNorm0
    have hRight : (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ) ≤
        W * Real.sqrt (cardOut : ℝ) :=
      mul_le_mul_of_nonneg_right hScanWidth hcardOut0
    have hnonnegL : 0 ≤ (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ) := by positivity
    have hnonnegB : 0 ≤ (gInit * gScanCore) * gNorm :=
      mul_nonneg (mul_nonneg hInit0 hScanCore0) hNorm0
    calc
      L = (gScanRaw * gNorm) * ((scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ)) := by
        dsimp [L]; ring
      _ ≤ ((gInit * gScanCore) * gNorm) * (W * Real.sqrt (cardOut : ℝ)) :=
        mul_le_mul hLeft hRight hnonnegL hnonnegB
      _ = Bnd := by dsimp [Bnd]; ring
  have hRest0 : 0 ≤ gProd * W * Real.sqrt (nd : ℝ) *
      gRead * W * Real.sqrt (n1 : ℝ) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hProd0 hW0)
      hnd0) hRead0) hW0) hn10
  have hRawBound : Net.ssnpp final ≤
      (gInit * gScanCore * gNorm * W * Real.sqrt (cardOut : ℝ)) *
        gProd * W * Real.sqrt (nd : ℝ) * gRead * W * Real.sqrt (n1 : ℝ) := by
    let Rest : ℝ := gProd * W * Real.sqrt (nd : ℝ) *
      gRead * W * Real.sqrt (n1 : ℝ)
    have hssL : Net.ssnpp final ≤ L * Rest := by
      calc
        Net.ssnpp final ≤
            ((((gScanRaw * gNorm * (scanNet.width : ℝ) * Real.sqrt (cardOut : ℝ)) *
                gProd * W * Real.sqrt (nd : ℝ)) *
              gRead * W * Real.sqrt (n1 : ℝ))) := hss
        _ = L * Rest := by dsimp [L, Rest]; ring
    have h1 : L * Rest ≤ Bnd * Rest := mul_le_mul_of_nonneg_right hL hRest0
    calc
      Net.ssnpp final ≤ L * Rest := hssL
      _ ≤ Bnd * Rest := h1
      _ = (gInit * gScanCore * gNorm * W * Real.sqrt (cardOut : ℝ)) *
            gProd * W * Real.sqrt (nd : ℝ) * gRead * W * Real.sqrt (n1 : ℝ) := by
          dsimp [Bnd, Rest]; ring
  have hRawLeFactor :
      (gInit * gScanCore * gNorm * W * Real.sqrt (cardOut : ℝ)) *
        gProd * W * Real.sqrt (nd : ℝ) * gRead * W * Real.sqrt (n1 : ℝ) ≤
        liftedDetailSSNPFactor (d := d) (q := q) (m := m) lev A E B := by
    have hnd : nd = N * d := rfl
    have hn1 : n1 = N * 1 := rfl
    have hcardOut' : cardOut = Fintype.card (Fin q ⊕ CrossIdx m) := rfl
    simp [liftedDetailSSNPFactor, gInit, gScanCore, gNorm, gProd, gRead, W,
      N, nd, n1, cardOut, outType, hcardOut', liftedNormCoarseBound,
      liftedProdCoarseBound, liftedReadoutCoarseBound]
    try ring
  have hFinal : Net.ssnpp final ≤
      liftedDetailSSNPFactor (d := d) (q := q) (m := m) lev A E B :=
    hRawBound.trans hRawLeFactor
  simpa [final, withProd, normNet, prodAll, scanNet, initLayer, pType,
    liftedCoreNet, scanAct, Sscan] using hFinal

lemma liftedDetailNet_ssnpp_le {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A E : ℝ}
    (hA : 0 < A) (hd : 2 ≤ d) {B : ℕ} (hB : 1 ≤ B)
    (hE : 0 ≤ E) (he : ∀ a a0, |e a a0| ≤ E) :
    Net.ssnpp (liftedDetailNet coordEquiv lev e A B hd) ≤
      liftedDetailSSNPFactor (d := d) (q := q) (m := m) lev A E B := by
  classical
  have hR : Layer.BoundOn (liftedReadoutLayer (m := m) (q := q) A).W
      (liftedReadoutLayer (m := m) (q := q) A).b
      ({Finset.univ} : Finset (Finset (Fin (Fintype.card (LiftedBranch m q) * 1))))
      (liftedReadoutCoarseBound m q A) := by
    simpa [liftedReadoutCoarseBound] using
      liftedReadoutLayer_boundOn (m := m) (q := q) (d := d) hA
        ({Finset.univ} :
          Finset (Finset (Fin (Fintype.card (LiftedBranch m q) * 1))))
  have h := liftedCoreCompReadout_ssnpp_le coordEquiv lev e hA hd hB hE he
    (liftedReadoutLayer (m := m) (q := q) A) hR
  simpa [liftedDetailNet, liftedDetailNet_eq_core_comp] using h

lemma liftedPinnedDetailNet_ssnpp_le {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A E : ℝ}
    (hA : 0 < A) (hd : 2 ≤ d) {B : ℕ} (hB : 1 ≤ B)
    (hE : 0 ≤ E) (he : ∀ a a0, |e a a0| ≤ E) (eps : Parity q) :
    Net.ssnpp (liftedPinnedDetailNet coordEquiv lev e A B hd eps) ≤
      liftedDetailSSNPFactor (d := d) (q := q) (m := m) lev A E B := by
  classical
  have hR : Layer.BoundOn (liftedPinnedReadoutLayer (m := m) (q := q) A eps).W
      (liftedPinnedReadoutLayer (m := m) (q := q) A eps).b
      ({Finset.univ} : Finset (Finset (Fin (Fintype.card (LiftedBranch m q) * 1))))
      (liftedReadoutCoarseBound m q A) := by
    simpa [liftedReadoutCoarseBound] using
      liftedPinnedReadoutLayer_boundOn (m := m) (q := q) (d := d) hA eps
        ({Finset.univ} :
          Finset (Finset (Fin (Fintype.card (LiftedBranch m q) * 1))))
  have h := liftedCoreCompReadout_ssnpp_le coordEquiv lev e hA hd hB hE he
    (liftedPinnedReadoutLayer (m := m) (q := q) A eps) hR
  simpa [liftedPinnedDetailNet] using h

end Scan

end LipschitzNN
