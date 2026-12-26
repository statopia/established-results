import ZeroLiftBound
import LiftedSSNP

set_option maxHeartbeats 16000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

namespace Scan

noncomputable def zeroLiftedNormReadoutBound (d : ℕ) : ℝ :=
  max ((2 : ℝ) ^ d) (max 1 ((d : ℝ) * (2 : ℝ) ^ (d + 1)))

lemma zeroLiftedNormReadoutBound_nonneg (d : ℕ) :
    0 ≤ zeroLiftedNormReadoutBound d := by
  unfold zeroLiftedNormReadoutBound
  exact le_trans (by positivity) (le_max_left _ _)

noncomputable def zeroLiftedScanCoreConst (d : ℕ) : ℝ :=
  (1 + crossInitEntryBound d) *
    Real.exp ((d : ℝ) + (2 : ℝ) ^ (2 * d) * (5 * (d : ℝ)))

lemma zeroLiftedScanCoreConst_nonneg (d : ℕ) :
    0 ≤ zeroLiftedScanCoreConst d := by
  unfold zeroLiftedScanCoreConst
  have h1 : 0 ≤ 1 + crossInitEntryBound d := by
    have := crossInitEntryBound_nonneg d
    linarith
  exact mul_nonneg h1 (Real.exp_nonneg _)

def zeroLiftedCardBound (d : ℕ) : ℕ :=
  2 ^ d + 4 * d + 1

def zeroLiftedWidthBound (d : ℕ) : ℕ :=
  12 * (2 ^ d * d) + 4 * 2 ^ d + 14 * d + 24

noncomputable def zeroLiftedProdBound (d : ℕ) : ℝ :=
  (3 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 d

lemma zeroLiftedProdBound_nonneg (d : ℕ) : 0 ≤ zeroLiftedProdBound d := by
  unfold zeroLiftedProdBound
  exact pow_nonneg (by positivity) _

noncomputable def zeroLiftedDetailSSNPConst (d : ℕ) : ℝ :=
  (d : ℝ) * Real.sqrt d * zeroLiftedScanCoreConst d *
    (zeroLiftedNormReadoutBound d * (zeroLiftedCardBound d : ℝ) *
      Real.sqrt ((2 : ℝ) ^ d * (d : ℝ)) * (2 : ℝ) ^ d) *
    Real.sqrt (zeroLiftedCardBound d : ℝ) * zeroLiftedProdBound d *
    (zeroLiftedWidthBound d : ℝ) ^ 3 * Real.sqrt ((2 : ℝ) ^ d * (d : ℝ)) *
    Real.sqrt ((2 : ℝ) ^ d)

lemma zeroLiftedDetailSSNPConst_nonneg (d : ℕ) :
    0 ≤ zeroLiftedDetailSSNPConst d := by
  unfold zeroLiftedDetailSSNPConst
  have hscan := zeroLiftedScanCoreConst_nonneg d
  have hnr := zeroLiftedNormReadoutBound_nonneg d
  have hprod := zeroLiftedProdBound_nonneg d
  positivity

lemma zeroCoord_card_sum {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    (inactiveList σ).length + ((activeList σ).length - 1 + 1) = d := by
  classical
  have h := Fintype.card_congr (zeroCoordEquiv σ hr)
  simp only [Fintype.card_fin, Fintype.card_sum] at h
  omega

lemma zeroCoord_card_liftedBranch {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    Fintype.card (LiftedBranch ((activeList σ).length - 1) (inactiveList σ).length) =
      (2 : ℕ) ^ d := by
  rw [card_liftedBranch]
  have h := zeroCoord_card_sum σ hr
  congr 1
  omega

lemma card_crossIdx_le_of_succ_le {m d : ℕ} (hm : m + 1 ≤ d) :
    Fintype.card (CrossIdx m) ≤ 2 ^ d + 3 * d + 1 := by
  rw [card_crossIdx]
  have hpow : 2 ^ (m + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hm
  omega

lemma card_out_le_zeroLiftedCardBound {d q m : ℕ} (hqm : q + (m + 1) = d) :
    Fintype.card (Fin q ⊕ CrossIdx m) ≤ zeroLiftedCardBound d := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have hm : m + 1 ≤ d := by omega
  have hc := card_crossIdx_le_of_succ_le hm
  have hq : q ≤ d := by omega
  unfold zeroLiftedCardBound
  omega

lemma liftedWidthBound_zero_le {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    liftedWidthBound d (inactiveList σ).length ((activeList σ).length - 1) ≤
      zeroLiftedWidthBound d := by
  classical
  let r := (activeList σ).length
  let m := r - 1
  let q := (inactiveList σ).length
  have hcard := zeroCoord_card_sum σ hr
  have hcardLift := zeroCoord_card_liftedBranch σ hr
  have hm : m + 1 ≤ d := by omega
  have hc := card_crossIdx_le_of_succ_le hm
  have hq : q ≤ d := by omega
  have hfour : 4 * Fintype.card (CrossIdx m) ≤ 4 * 2 ^ d + 12 * d + 4 := by
    have h0 := Nat.mul_le_mul_left 4 hc
    nlinarith
  unfold liftedWidthBound
  dsimp only [r, m, q] at *
  rw [hcardLift]
  unfold zeroLiftedWidthBound
  omega

lemma crossInitEntryBound_mono {m d : ℕ} (hm : m ≤ d) :
    crossInitEntryBound m ≤ crossInitEntryBound d := by
  have hcard : Fintype.card (CrossIdx m) ≤ Fintype.card (CrossIdx d) := by
    rw [card_crossIdx, card_crossIdx]
    have hpow : 2 ^ (m + 1) ≤ 2 ^ (d + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3 * m ≤ 3 * d := Nat.mul_le_mul_left 3 hm
    omega
  unfold crossInitEntryBound
  have hmR : (m : ℝ) + 1 ≤ (d : ℝ) + 1 := by
    have hm0 : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm
    linarith
  have hsqrt : Real.sqrt (Fintype.card (CrossIdx m) : ℝ) ≤
      Real.sqrt (Fintype.card (CrossIdx d) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hcard)
  exact mul_le_mul hmR hsqrt (Real.sqrt_nonneg _) (by positivity)

lemma liftedScanCoreBound_zero_le {d J : ℕ} {s : ℝ}
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    liftedScanCoreBound (q := (inactiveList σ).length) (zeroLev σ hr)
        (zeroEnvelope s σ hr) (zeroEnvelope s σ hr) ≤
      zeroLiftedScanCoreConst d := by
  classical
  let r := (activeList σ).length
  let m := r - 1
  let A := zeroEnvelope s σ hr
  have hrle : r ≤ d := by
    dsimp [r]
    simpa using List.length_filter_le (fun i : Fin d => Option.isSome (σ i))
      (List.finRange d)
  have hmle : m ≤ d := by omega
  have hInit := crossInitEntryBound_mono hmle
  have hw := writeBudget_zero_le σ hr hd hs
  have hrst := resetBudget_zero_le σ hr hd hs
  have hrR : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrle
  have hmR : ((r - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (by omega : r - 1 ≤ d)
  have hw' : writeBudget (zeroLev σ hr) A ≤
      (2 : ℝ) ^ (2 * d) * (4 * (d : ℝ)) := by
    refine hw.trans ?_
    gcongr
  have hrst' : resetBudget (zeroLev σ hr) A ≤
      (2 : ℝ) ^ (2 * d) * (d : ℝ) := by
    refine hrst.trans ?_
    gcongr
  have hpowm : 0 ≤ (2 : ℝ) ^ (2 * d) := by positivity
  have hExpr : ((m : ℝ) + writeBudget (zeroLev σ hr) A + resetBudget (zeroLev σ hr) A) ≤
      (d : ℝ) + (2 : ℝ) ^ (2 * d) * (5 * (d : ℝ)) := by
    dsimp [m]
    nlinarith
  have hExp := Real.exp_le_exp.mpr hExpr
  unfold liftedScanCoreBound liftedScanExpBound
  apply mul_le_mul
  · linarith
  · exact hExp
  · exact Real.exp_nonneg _
  · exact le_trans (by positivity : (0 : ℝ) ≤ 1) (by linarith [crossInitEntryBound_nonneg d])

lemma zeroEnvelope_mul_max_one_crossNormScale_le {d J : ℕ} {s : ℝ}
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    zeroEnvelope s σ hr *
        max 1 (crossNormScale (zeroLev σ hr) (zeroEnvelope s σ hr)) ≤
      zeroLiftedNormReadoutBound d := by
  classical
  let A := zeroEnvelope s σ hr
  have hApos : 0 < A := zeroEnvelope_pos σ hr
  have hmul : A * max 1 (crossNormScale (zeroLev σ hr) A) =
      max A (A * crossNormScale (zeroLev σ hr) A) := by
    rw [mul_max_of_nonneg _ _ hApos.le, mul_one]
  rw [hmul]
  apply max_le
  · exact (zeroEnvelope_le_two_pow s σ hr hd hs).trans (le_max_left _ _)
  · have hc := zeroEnvelope_mul_crossNormScale_le σ hr hd hs
    refine hc.trans ?_
    unfold zeroLiftedNormReadoutBound
    apply max_le
    · exact le_max_left _ _
    · apply max_le
      · exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)
      · have hcast : (((activeList σ).length - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
          have hlen : (activeList σ).length ≤ d := by
            simpa [activeList] using List.length_filter_le
              (fun i : Fin d => Option.isSome (σ i)) (List.finRange d)
          exact_mod_cast (by omega : (activeList σ).length - 1 ≤ d)
        exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans
          ((le_max_right (1 : ℝ) _).trans (le_max_right ((2 : ℝ) ^ d) _))

lemma liftedProdBound_zero_le (d B : ℕ) (hB : 1 ≤ B) :
    liftedProdCoarseBound d B ≤ zeroLiftedProdBound d := by
  unfold liftedProdCoarseBound zeroLiftedProdBound
  have hbase := binFactor_le hB
  have hbase0 : 0 ≤ binFactor B := binFactor_nonneg B
  exact pow_le_pow_left₀ hbase0 hbase _

lemma liftedNormCoarseBound_mul_readout_zero_le {d J : ℕ} {s : ℝ}
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    let q := (inactiveList σ).length
    let m := (activeList σ).length - 1
    liftedNormCoarseBound d q m (zeroLev σ hr) (zeroEnvelope s σ hr) *
        liftedReadoutCoarseBound m q (zeroEnvelope s σ hr) ≤
      zeroLiftedNormReadoutBound d * (zeroLiftedCardBound d : ℝ) *
        Real.sqrt (((2 : ℝ) ^ d) * (d : ℝ)) * ((2 : ℝ) ^ d) := by
  classical
  let q := (inactiveList σ).length
  let m := (activeList σ).length - 1
  let lev := zeroLev σ hr
  let A := zeroEnvelope s σ hr
  have hsum := zeroCoord_card_sum σ hr
  have hqm : q + (m + 1) = d := by dsimp [q, m]; omega
  have hcardLift := zeroCoord_card_liftedBranch σ hr
  have hcardOutNat : Fintype.card (Fin q ⊕ CrossIdx m) ≤ zeroLiftedCardBound d :=
    card_out_le_zeroLiftedCardBound hqm
  have hcardOut : (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ) ≤
      (zeroLiftedCardBound d : ℝ) := by exact_mod_cast hcardOutNat
  have hscale := zeroEnvelope_mul_max_one_crossNormScale_le σ hr hd hs
  have hsqrt1 : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
  unfold liftedNormCoarseBound liftedReadoutCoarseBound
  dsimp only
  rw [hcardLift, hsqrt1, mul_one]
  calc
    ((max 1 (crossNormScale lev A) *
          (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ) *
          Real.sqrt (((2 : ℕ) ^ d * d : ℕ) : ℝ)) *
        (A * (((2 : ℕ) ^ d : ℕ) : ℝ)))
        = (A * max 1 (crossNormScale lev A)) *
            (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ) *
            Real.sqrt ((((2 : ℕ) ^ d : ℕ) : ℝ) * (d : ℝ)) *
            (((2 : ℕ) ^ d : ℕ) : ℝ) := by
              norm_num
              ring
    _ ≤ zeroLiftedNormReadoutBound d * (zeroLiftedCardBound d : ℝ) *
          Real.sqrt (((2 : ℝ) ^ d) * (d : ℝ)) * ((2 : ℝ) ^ d) := by
      have hN : (((2 : ℕ) ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
      rw [hN] at *
      have hnr0 := zeroLiftedNormReadoutBound_nonneg d
      have hsqrt0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ d * (d : ℝ)) := Real.sqrt_nonneg _
      have hN0 : 0 ≤ (2 : ℝ) ^ d := by positivity
      have hXC : (A * max 1 (crossNormScale lev A)) *
          (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ) ≤
          zeroLiftedNormReadoutBound d * (zeroLiftedCardBound d : ℝ) :=
        mul_le_mul hscale hcardOut (by positivity) hnr0
      have hXCS := mul_le_mul_of_nonneg_right hXC hsqrt0
      exact mul_le_mul_of_nonneg_right hXCS hN0

lemma liftedDetailSSNPFactor_zero_le {d J : ℕ} {s : ℝ}
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) (B : ℕ) (hB : 1 ≤ B) :
    let q := (inactiveList σ).length
    let m := (activeList σ).length - 1
    liftedDetailSSNPFactor (d := d) (q := q) (m := m) (zeroLev σ hr)
        (zeroEnvelope s σ hr) (zeroEnvelope s σ hr) B ≤
      zeroLiftedDetailSSNPConst d := by
  classical
  let q := (inactiveList σ).length
  let m := (activeList σ).length - 1
  let lev := zeroLev σ hr
  let A := zeroEnvelope s σ hr
  let W : ℝ := (liftedWidthBound d q m : ℝ)
  let Wb : ℝ := (zeroLiftedWidthBound d : ℝ)
  let gInit : ℝ := (d : ℝ) * Real.sqrt d
  let gScan : ℝ := liftedScanCoreBound (q := q) lev A A
  let gNorm : ℝ := liftedNormCoarseBound d q m lev A
  let gProd : ℝ := liftedProdCoarseBound d B
  let gRead : ℝ := liftedReadoutCoarseBound m q A
  let cOut : ℝ := (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ)
  let N : ℝ := (2 : ℝ) ^ d
  let NRB : ℝ := zeroLiftedNormReadoutBound d * (zeroLiftedCardBound d : ℝ) *
    Real.sqrt (N * (d : ℝ)) * N
  let scanC : ℝ := zeroLiftedScanCoreConst d
  let prodC : ℝ := zeroLiftedProdBound d
  change liftedDetailSSNPFactor (d := d) (q := q) (m := m) lev A A B ≤
    zeroLiftedDetailSSNPConst d
  have hsum := zeroCoord_card_sum σ hr
  have hqm : q + (m + 1) = d := by dsimp [q, m]; omega
  have hcardLift : Fintype.card (LiftedBranch m q) = 2 ^ d := by
    simpa [q, m] using zeroCoord_card_liftedBranch σ hr
  have hcardOutNat : Fintype.card (Fin q ⊕ CrossIdx m) ≤ zeroLiftedCardBound d :=
    card_out_le_zeroLiftedCardBound hqm
  have hcardOut : cOut ≤ (zeroLiftedCardBound d : ℝ) := by
    change (Fintype.card (Fin q ⊕ CrossIdx m) : ℝ) ≤ (zeroLiftedCardBound d : ℝ)
    exact_mod_cast hcardOutNat
  have hcardSqrt : Real.sqrt cOut ≤ Real.sqrt (zeroLiftedCardBound d : ℝ) :=
    Real.sqrt_le_sqrt hcardOut
  have hWnat : liftedWidthBound d q m ≤ zeroLiftedWidthBound d := by
    simpa [q, m] using liftedWidthBound_zero_le σ hr
  have hW : W ≤ Wb := by
    change (liftedWidthBound d q m : ℝ) ≤ (zeroLiftedWidthBound d : ℝ)
    exact_mod_cast hWnat
  have hW0 : 0 ≤ W := by positivity
  have hScan : gScan ≤ scanC := by
    simpa [q, m, lev, A, gScan, scanC] using
      liftedScanCoreBound_zero_le σ hr hd hs
  have hProd : gProd ≤ prodC := by
    simpa [gProd, prodC] using liftedProdBound_zero_le d B hB
  have hNR : gNorm * gRead ≤ NRB := by
    simpa [q, m, lev, A, gNorm, gRead, NRB, cOut, N] using
      liftedNormCoarseBound_mul_readout_zero_le σ hr hd hs
  have hW3 : W ^ 3 ≤ Wb ^ 3 := pow_le_pow_left₀ hW0 hW 3
  have hN0 : 0 ≤ N := by positivity
  have hsqrtN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hsqrtS0 : 0 ≤ Real.sqrt (N * (d : ℝ)) := Real.sqrt_nonneg _
  have hInit0 : 0 ≤ gInit := by positivity
  have hWb0 : 0 ≤ Wb := by positivity
  have hCardSqrt0 : 0 ≤ Real.sqrt (zeroLiftedCardBound d : ℝ) := Real.sqrt_nonneg _
  have hProd0 : 0 ≤ prodC := by simpa [prodC] using zeroLiftedProdBound_nonneg d
  have hNR0 : 0 ≤ NRB := by
    dsimp [NRB]
    have hnr := zeroLiftedNormReadoutBound_nonneg d
    positivity
  have hGScan0 : 0 ≤ gScan := by
    simpa [gScan, lev, A] using liftedScanCoreBound_nonneg (q := q) lev A A
  have hGNorm0 : 0 ≤ gNorm := by
    simpa [gNorm] using liftedNormCoarseBound_nonneg (d := d) (q := q) (m := m) lev A
  have hGRead0 : 0 ≤ gRead := by
    simpa [gRead, A] using
      liftedReadoutCoarseBound_nonneg (m := m) (q := q) (zeroEnvelope_nonneg σ hr)
  have hProdGn0 : 0 ≤ gProd := by
    simpa [gProd] using liftedProdCoarseBound_nonneg d B
  have hSqrtC0 : 0 ≤ Real.sqrt cOut := Real.sqrt_nonneg _
  have hScan0 : 0 ≤ scanC := by simpa [scanC] using zeroLiftedScanCoreConst_nonneg d
  have hWbpow0 : 0 ≤ Wb ^ 3 := pow_nonneg hWb0 _
  have hcardC0 : 0 ≤ (zeroLiftedCardBound d : ℝ) := by positivity
  have hNnorm : (((2 : ℕ) ^ d : ℕ) : ℝ) = N := by dsimp [N]; norm_num
  have hF_eq : liftedDetailSSNPFactor (d := d) (q := q) (m := m) lev A A B =
      gInit * gScan * (gNorm * gRead) * W ^ 3 * Real.sqrt cOut * gProd *
        Real.sqrt (N * (d : ℝ)) * Real.sqrt N := by
    unfold liftedDetailSSNPFactor
    dsimp only [gInit, gScan, gNorm, gProd, gRead, W, cOut, N]
    rw [hcardLift]
    push_cast
    ring_nf
  rw [hF_eq]
  have hbound : gInit * gScan * (gNorm * gRead) * W ^ 3 * Real.sqrt cOut *
        gProd * Real.sqrt (N * (d : ℝ)) * Real.sqrt N ≤
      gInit * scanC * NRB * Wb ^ 3 * Real.sqrt (zeroLiftedCardBound d : ℝ) *
        prodC * Real.sqrt (N * (d : ℝ)) * Real.sqrt N := by
    gcongr
  refine hbound.trans ?_
  have hConst : zeroLiftedDetailSSNPConst d =
      gInit * scanC * NRB * Wb ^ 3 * Real.sqrt (zeroLiftedCardBound d : ℝ) *
        prodC * Real.sqrt (N * (d : ℝ)) * Real.sqrt N := by
    unfold zeroLiftedDetailSSNPConst
    dsimp only [gInit, scanC, NRB, Wb, prodC, N]
    ring
  rw [hConst]

lemma IActNet.toNet_depth {α β : Type} [iα : Fintype α] [iβ : Fintype β]
    (net : IActNet α iα β iβ) :
    net.toNet.depth = IActNet.depth net := by
  classical
  letI : Fintype β := iβ
  unfold IActNet.toNet
  exact IActBlock.depth_toNetWith_aux iα iβ iβ net (ILayer.id β)

lemma liftedScanIAct_depth {m q : ℕ} (B : SigBlock (CrossIdx m)) :
    IActNet.depth (liftedScanIAct (m := m) (q := q) B) =
      B.depth + 2 := by
  classical
  letI : Fintype B.μ := B.iμ
  change IActNet.depth (liftedScanIAct (m := m) (q := q) B) =
    IActNet.depth B.block.hidden + 2
  unfold liftedScanIAct
  dsimp only
  rw [IActNet.depth_comp]
  have hsum : IActNet.depth
      (IActNet.sumMap (P := Fin q) B.block.hidden) =
      IActNet.depth B.block.hidden := IActNet.depth_sumMap (P := Fin q) B.block.hidden
  have hblock : IActNet.depth
      (IActNet.append (IActNet.sumMap (P := Fin q) B.block.hidden) inferInstance
        (ILayer.blockDiag (ILayer.id (Fin q)) B.block.out)) =
      IActNet.depth B.block.hidden + 1 := by
    rw [IActNet.depth_append, hsum]
  simp [IActNet.depth, hblock]
  omega

lemma liftedProdNet_depth {d m q B : ℕ} (hd : 2 ≤ d) (hB : 1 ≤ B) :
    (liftedProdNet (d := d) (m := m) (q := q) B hd).depth =
      Nat.clog 2 d * (B + 2) + 1 := by
  classical
  unfold liftedProdNet
  rw [ActNet.depth_toNet, ActNet.depth_par, depth_prodNet d B hd hB]

lemma liftedCoreNet_depth {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ) (hd : 2 ≤ d)
    (hB : 1 ≤ B) :
    (liftedCoreNet coordEquiv lev e A B hd).depth =
      (fullScan lev e A).depth + Nat.clog 2 d * (B + 2) + 5 := by
  classical
  unfold liftedCoreNet
  dsimp only
  rw [Net.depth_comp]
  have hscanAct : (liftedScanIAct (m := m) (q := q)
      (fullScan lev e A)).toNet.depth = (fullScan lev e A).depth + 2 := by
    rw [IActNet.toNet_depth, liftedScanIAct_depth]
  have hscanNet : (Net.relu
      ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
        (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
      (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet).depth =
      (fullScan lev e A).depth + 3 := by
    simp [Net.depth, hscanAct]
  have hnormNet : (Net.appendLayer
      (Net.relu
        ((initILayer (m := m) coordEquiv).toFinLayer (Equiv.refl (Fin d))
          (Fintype.equivFin (Fin q ⊕ Fin (m + 1))))
        (liftedScanIAct (m := m) (q := q) (fullScan lev e A)).toNet)
      (liftedNormLayer (m := m) coordEquiv lev A)).depth =
      (fullScan lev e A).depth + 4 := by
    rw [Net.depth_appendLayer, hscanNet]
  rw [hnormNet, liftedProdNet_depth hd hB]
  ring

lemma liftedPinnedDetailNet_depth {d q m : ℕ}
    (coordEquiv : Fin d ≃ Fin q ⊕ Fin (m + 1))
    (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ) (hd : 2 ≤ d)
    (hB : 1 ≤ B) (eps : Parity q) :
    (liftedPinnedDetailNet coordEquiv lev e A B hd eps).depth =
      (fullScan lev e A).depth + Nat.clog 2 d * (B + 2) + 5 := by
  classical
  unfold liftedPinnedDetailNet
  rw [Net.depth_comp]
  simp only [Net.depth, add_zero]
  exact liftedCoreNet_depth coordEquiv lev e A B hd hB

lemma fullScan_depth_zero_le {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length)
    (e : OuterCell (zeroLev σ hr) → InnerCell (zeroLev σ hr) → ℝ) (A : ℝ) :
    (fullScan (zeroLev σ hr) e A).depth ≤
      (2 * d + 6) *
        (∏ i : Fin ((activeList σ).length - 1 + 1),
          (2 : ℕ) ^ zeroLev σ hr i) := by
  classical
  let r := (activeList σ).length
  let m := r - 1
  let lev := zeroLev σ hr
  let K0 := (2 : ℕ) ^ lev 0
  let P := ∏ q : Fin m, (2 : ℕ) ^ lev q.succ
  let T := K0 * P
  change (fullScan lev e A).depth ≤
    (2 * d + 6) * ∏ i : Fin (m + 1), (2 : ℕ) ^ lev i
  have hlen : r ≤ d := by
    dsimp [r]
    simpa [activeList] using List.length_filter_le
      (fun i : Fin d => Option.isSome (σ i)) (List.finRange d)
  have hm : m ≤ d := by omega
  have hTprod : T = ∏ i : Fin (m + 1), (2 : ℕ) ^ lev i := by
    dsimp [T, K0, P]
    exact (Fin.prod_univ_succ (fun i : Fin (m + 1) => (2 : ℕ) ^ lev i)).symm
  have hPpos : 0 < P := by
    dsimp [P]
    positivity
  have hK0pos : 0 < K0 := by dsimp [K0]; positivity
  have hP_le_T : P ≤ T := by
    dsimp [T]
    exact Nat.le_mul_of_pos_left P hK0pos
  have hfac : ∀ q : Fin m, (2 : ℕ) ^ lev q.succ ≤ P := by
    intro q
    have h := Finset.single_le_prod'
      (s := (Finset.univ : Finset (Fin m)))
      (f := fun q : Fin m => (2 : ℕ) ^ lev q.succ)
      (fun i _ => by
        have hpos : 0 < (2 : ℕ) ^ lev i.succ := pow_pos (by norm_num) _
        exact Nat.succ_le_of_lt hpos) (Finset.mem_univ q)
    simpa [P] using h
  have hsum_le : (∑ q : Fin m, (2 : ℕ) ^ lev q.succ) ≤ m * P := by
    calc
      (∑ q : Fin m, (2 : ℕ) ^ lev q.succ)
          ≤ ∑ _q : Fin m, P := Finset.sum_le_sum (fun q _ => hfac q)
      _ = m * P := by simp
  have hmP_le : 2 * (m * P) ≤ 2 * (d * T) := by
    have hmP : m * P ≤ d * T := Nat.mul_le_mul hm hP_le_T
    exact Nat.mul_le_mul_left 2 hmP
  have hsecond : 2 * (K0 + 2) * P ≤ 6 * T := by
    have hT : T = K0 * P := rfl
    have h4P : 4 * P ≤ 4 * T := Nat.mul_le_mul_left 4 hP_le_T
    have heq : 2 * (K0 + 2) * P = 2 * T + 4 * P := by
      rw [hT]
      ring
    omega
  have hD := fullScan_depth lev e A
  rw [hD]
  have hmain : 2 * (∑ q : Fin m, (2 : ℕ) ^ lev q.succ) +
      2 * (K0 + 2) * P ≤ (2 * d + 6) * T := by
    have h1 : 2 * (∑ q : Fin m, (2 : ℕ) ^ lev q.succ) ≤ 2 * (m * P) :=
      Nat.mul_le_mul_left 2 hsum_le
    calc
      2 * (∑ q : Fin m, (2 : ℕ) ^ lev q.succ) + 2 * (K0 + 2) * P
          ≤ 2 * (m * P) + 2 * (K0 + 2) * P := Nat.add_le_add_right h1 _
      _ ≤ 2 * (d * T) + 6 * T := Nat.add_le_add hmP_le hsecond
      _ = (2 * d + 6) * T := by ring
  calc
    2 * (∑ q : Fin m, (2 : ℕ) ^ lev q.succ) + 2 * (K0 + 2) * P
        ≤ (2 * d + 6) * T := hmain
    _ = (2 * d + 6) * ∏ i : Fin (m + 1), (2 : ℕ) ^ lev i := by rw [hTprod]


lemma zeroLev_lt {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length)
    (i : Fin ((activeList σ).length - 1 + 1)) :
    zeroLev σ hr i < J := by
  classical
  rw [zeroLev_apply]
  have hsome := zeroLev_coord_isSome σ hr i
  cases h : σ ((zeroCoordEquiv σ hr).symm (Sum.inr i)) with
  | none => simp [h] at hsome
  | some l => simpa [h] using l.isLt

lemma zeroLev_prod_le {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    (∏ i : Fin ((activeList σ).length - 1 + 1), (2 : ℕ) ^ zeroLev σ hr i) ≤
      ((2 : ℕ) ^ J) ^ d := by
  classical
  let r := (activeList σ).length
  have hlen : r ≤ d := by
    dsimp [r]
    simpa [activeList] using List.length_filter_le
      (fun i : Fin d => Option.isSome (σ i)) (List.finRange d)
  have hfactor : ∀ i : Fin (r - 1 + 1), (2 : ℕ) ^ zeroLev σ hr i ≤ (2 : ℕ) ^ J :=
    fun i => Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt (zeroLev_lt σ hr i))
  have hprod : (∏ i : Fin (r - 1 + 1), (2 : ℕ) ^ zeroLev σ hr i) ≤
      ∏ _i : Fin (r - 1 + 1), (2 : ℕ) ^ J :=
    Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => hfactor i)
  calc
    (∏ i : Fin (r - 1 + 1), (2 : ℕ) ^ zeroLev σ hr i)
        ≤ ∏ _i : Fin (r - 1 + 1), (2 : ℕ) ^ J := hprod
    _ = ((2 : ℕ) ^ J) ^ (r - 1 + 1) := by simp
    _ ≤ ((2 : ℕ) ^ J) ^ d := Nat.pow_le_pow_right (by positivity) (by omega)

lemma liftedPinnedDetailNet_depth_zero_le {d J B : ℕ} {s : ℝ}
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length)
    (e : Scan.OuterCell (zeroLev σ hr) → Scan.InnerCell (zeroLev σ hr) → ℝ)
    (A : ℝ) (hd : 2 ≤ d) (hB : 1 ≤ B)
    (eps : Parity (inactiveList σ).length) :
    (Scan.liftedPinnedDetailNet (zeroCoordEquiv σ hr) (zeroLev σ hr) e A B hd eps).depth ≤
      (2 * d + 6) * ((2 : ℕ) ^ J) ^ d + Nat.clog 2 d * (B + 2) + 5 := by
  classical
  have hdepth := Scan.liftedPinnedDetailNet_depth
    (zeroCoordEquiv σ hr) (zeroLev σ hr) e A B hd hB eps
  rw [hdepth]
  have hscan := Scan.fullScan_depth_zero_le σ hr e A
  have hprod := zeroLev_prod_le σ hr
  have hmul := Nat.mul_le_mul_left (2 * d + 6) hprod
  calc
    (Scan.fullScan (zeroLev σ hr) e A).depth + Nat.clog 2 d * (B + 2) + 5
        ≤ (2 * d + 6) *
              (∏ i : Fin ((activeList σ).length - 1 + 1),
                (2 : ℕ) ^ zeroLev σ hr i) +
            Nat.clog 2 d * (B + 2) + 5 :=
          Nat.add_le_add_right (Nat.add_le_add_right hscan _) 5
    _ ≤ (2 * d + 6) * ((2 : ℕ) ^ J) ^ d +
            Nat.clog 2 d * (B + 2) + 5 :=
          Nat.add_le_add_right (Nat.add_le_add_right hmul _) 5

lemma liftedPinnedDetailNet_zero_ssnpp_le {d J B : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hne : σ ≠ fun _ => none)
    (hr : 1 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (hB : 1 ≤ B) :
    Net.ssnpp
      (Scan.liftedPinnedDetailNet (zeroCoordEquiv σ hr) (zeroLev σ hr)
        (zeroScannerCoeff (s := s) (f := f) σ hr ε)
        (zeroEnvelope s σ hr) B hd (Scan.parityOfInactive σ ε)) ≤
      zeroLiftedDetailSSNPConst d := by
  classical
  let q := (inactiveList σ).length
  let m := (activeList σ).length - 1
  let lev := zeroLev σ hr
  let A := zeroEnvelope s σ hr
  let e := zeroScannerCoeff (s := s) (f := f) σ hr ε
  have hApos : 0 < A := zeroEnvelope_pos σ hr
  have hE0 : 0 ≤ A := hApos.le
  have he : ∀ a a0, |e a a0| ≤ A := fun a a0 =>
    zeroScannerCoeff_bound hf hd hs σ hne hr ε a a0
  have hss := Scan.liftedPinnedDetailNet_ssnpp_le
    (zeroCoordEquiv σ hr) lev e hApos hd hB hE0 he (Scan.parityOfInactive σ ε)
  exact hss.trans (liftedDetailSSNPFactor_zero_le σ hr hd hs B hB)

end Scan

end LipschitzNN
