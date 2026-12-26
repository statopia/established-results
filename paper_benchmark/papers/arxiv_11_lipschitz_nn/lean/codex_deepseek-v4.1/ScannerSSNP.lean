import ScannerBounds
import NetCompose

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

lemma layerBoundOn_of_entry_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (prev : Finset (Finset (Fin n))) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) :
    Layer.BoundOn A b prev (M * (n : ℝ) * Real.sqrt (m : ℝ)) := by
  classical
  intro S T hS hT
  let B : Matrix {i : Fin m // i ∈ S} {j : Fin n // j ∈ T} ℝ :=
    A.submatrix (fun i => i.1) (fun j => j.1)
  have hB : ‖B‖ ≤ M * (T.card : ℝ) * Real.sqrt (S.card : ℝ) := by
    have h := matrix_l2_opNorm_le_entry_bound B hM ?_
    · simpa [Fintype.card_coe] using h
    · intro i j
      exact hA i.1 j.1
  have hTc : (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by simpa using Finset.card_le_univ T)
  have hSc : Real.sqrt (S.card : ℝ) ≤ Real.sqrt (m : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (by simpa using Finset.card_le_univ S)
  have hS0 : 0 ≤ Real.sqrt (S.card : ℝ) := Real.sqrt_nonneg _
  have hT0 : 0 ≤ (T.card : ℝ) := by positivity
  calc
    submatrixNorm A S T = ‖B‖ := rfl
    _ ≤ M * (T.card : ℝ) * Real.sqrt (S.card : ℝ) := hB
    _ ≤ M * (n : ℝ) * Real.sqrt (m : ℝ) := by
      gcongr

noncomputable def crossInitEntryBound (m : ℕ) : ℝ :=
  ((m + 1 : ℝ) * Real.sqrt (Fintype.card (CrossIdx m) : ℝ))

noncomputable def crossNormScale {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) : ℝ :=
  max A⁻¹ (∑ q : Fin m, (geomB lev q)⁻¹)

noncomputable def crossNormBound {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) : ℝ :=
  crossNormScale lev A * (Fintype.card (CrossIdx m) : ℝ) *
    Real.sqrt ((Fintype.card (Branch m) * (m + 1) : ℕ) : ℝ)

noncomputable def crossReadoutBound {m : ℕ} (A : ℝ) : ℝ :=
  |A| * (Fintype.card (Branch m) : ℝ)

noncomputable def crossNetWidth (m : ℕ) : ℕ :=
  max (m + 1)
    (max (Fintype.card (CrossIdx m))
      (max (3 * Fintype.card (CrossIdx m) + 5 + Fintype.card (Branch m) * (m + 1))
        (10 * Fintype.card (Branch m) * (m + 1))))

noncomputable def crossSqrtBound (m : ℕ) : ℝ :=
  Real.sqrt ((Fintype.card (CrossIdx m) +
    Fintype.card (Branch m) * (m + 1) + Fintype.card (Branch m) + 1 : ℕ) : ℝ)

noncomputable def crossDetailSSNPConst {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (A : ℝ) (B : ℕ) : ℝ :=
  crossInitEntryBound m * crossNormBound lev A * crossReadoutBound (m := m) A *
    (binFactor B ^ Nat.clog 2 (m + 1)) *
    (((crossNetWidth m : ℝ) * crossSqrtBound m) ^ 3)

lemma crossNormScale_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    0 ≤ crossNormScale lev A := by
  unfold crossNormScale
  exact le_max_of_le_right (Finset.sum_nonneg (fun q _ =>
    inv_nonneg.mpr (geomB_nonneg lev q)))

lemma crossInitEntryBound_nonneg (m : ℕ) : 0 ≤ crossInitEntryBound m := by
  unfold crossInitEntryBound
  positivity

lemma crossNormBound_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ) (A : ℝ) :
    0 ≤ crossNormBound lev A := by
  unfold crossNormBound
  exact mul_nonneg (mul_nonneg (crossNormScale_nonneg lev A) (by positivity)) (Real.sqrt_nonneg _)

lemma crossReadoutBound_nonneg {m : ℕ} (A : ℝ) : 0 ≤ crossReadoutBound (m := m) A := by
  unfold crossReadoutBound
  positivity

lemma crossSqrtBound_nonneg (m : ℕ) : 0 ≤ crossSqrtBound m := by
  unfold crossSqrtBound
  exact Real.sqrt_nonneg _

lemma crossNetWidth_nonneg (m : ℕ) : 0 ≤ crossNetWidth m := by
  unfold crossNetWidth
  omega

lemma crossInitLayer_entry_bound (m : ℕ)
    (eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) :
    ∀ i j, |(ILayer.toFinLayer (Equiv.refl (Fin (m + 1))) eIdx
      (crossInitLayer m)).W i j| ≤ 1 := by
  classical
  intro i j
  change |(crossInitLayer (m := m)).W (eIdx.symm i) j| ≤ 1
  rcases hout : eIdx.symm i with η | out
  · simp [crossInitLayer]
  · rcases out with η | out
    · simp [crossInitLayer]
    · rcases out with q | i'
      · simp [crossInitLayer]
      · simp only [crossInitLayer, Matrix.of_apply]
        split_ifs <;> norm_num

lemma crossInitLayer_boundOn (m : ℕ)
    (eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m)))
    (prev : Finset (Finset (Fin (m + 1)))) :
    Layer.BoundOn (ILayer.toFinLayer (Equiv.refl (Fin (m + 1))) eIdx
      (crossInitLayer m)).W
      (ILayer.toFinLayer (Equiv.refl (Fin (m + 1))) eIdx
        (crossInitLayer m)).b
      prev (crossInitEntryBound m) := by
  have h := layerBoundOn_of_entry_bound
    (ILayer.toFinLayer (Equiv.refl (Fin (m + 1))) eIdx (crossInitLayer m)).W
    (ILayer.toFinLayer (Equiv.refl (Fin (m + 1))) eIdx (crossInitLayer m)).b
    prev (M := 1) (by norm_num) (crossInitLayer_entry_bound m eIdx)
  simpa [crossInitEntryBound, one_mul] using h

lemma scanNormLayer_entry_bound {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) {A : ℝ} (hA : 0 < A) :
    ∀ i j, |(scanNormLayer lev e A).W i j| ≤ crossNormScale lev A := by
  classical
  intro i j
  let p := finProdFinEquiv.symm i
  let g : Branch m := (Fintype.equivFin (Branch m)).symm p.1
  let jj : Fin (m + 1) := p.2
  change |(match g with
    | Sum.inl η =>
        Fin.cases (if e (idxP η) = j then (1 : ℝ) / A else 0)
          (fun q => if e (idxY q (η q)) = j then (1 : ℝ) / geomB lev q else 0) jj
    | Sum.inr η =>
        Fin.cases (if e (idxN η) = j then (1 : ℝ) / A else 0)
          (fun q => if e (idxY q (η q)) = j then (1 : ℝ) / geomB lev q else 0) jj)| ≤
      crossNormScale lev A
  have hAinv : |A⁻¹| ≤ crossNormScale lev A := by
    rw [abs_of_pos (inv_pos.mpr hA)]
    unfold crossNormScale
    exact le_max_left _ _
  have hGinv : ∀ q : Fin m, |(geomB lev q)⁻¹| ≤ crossNormScale lev A := by
    intro q
    have hq0 : 0 ≤ (geomB lev q)⁻¹ := inv_nonneg.mpr (geomB_nonneg lev q)
    rw [abs_of_nonneg hq0]
    unfold crossNormScale
    calc
      (geomB lev q)⁻¹ ≤ ∑ r : Fin m, (geomB lev r)⁻¹ := by
        exact Finset.single_le_sum (fun r _ => inv_nonneg.mpr (geomB_nonneg lev r))
          (Finset.mem_univ q)
      _ ≤ max A⁻¹ (∑ r : Fin m, (geomB lev r)⁻¹) := le_max_right _ _
  change |(match (Fintype.equivFin (Branch m)).symm p.1 with
    | Sum.inl η =>
        Fin.cases (if e (idxP η) = j then (1 : ℝ) / A else 0)
          (fun q => if e (idxY q (η q)) = j then (1 : ℝ) / geomB lev q else 0) jj
    | Sum.inr η =>
        Fin.cases (if e (idxN η) = j then (1 : ℝ) / A else 0)
          (fun q => if e (idxY q (η q)) = j then (1 : ℝ) / geomB lev q else 0) jj)| ≤
      crossNormScale lev A
  rcases (Fintype.equivFin (Branch m)).symm p.1 with η | η
  · refine Fin.cases ?_ (fun q => ?_) jj
    · simp only [Fin.cases]
      by_cases h : e (idxP η) = j
      · rw [if_pos h]
        simpa [one_div] using hAinv
      · rw [if_neg h]
        simpa using crossNormScale_nonneg lev A
    · simp only [Fin.cases]
      change |(if e (idxY q (η q)) = j then (1 : ℝ) / geomB lev q else 0)| ≤ crossNormScale lev A
      by_cases h : e (idxY q (η q)) = j
      · rw [if_pos h]
        simpa [one_div] using hGinv q
      · rw [if_neg h]
        simpa using crossNormScale_nonneg lev A
  · refine Fin.cases ?_ (fun q => ?_) jj
    · simp only [Fin.cases]
      by_cases h : e (idxN η) = j
      · rw [if_pos h]
        simpa [one_div] using hAinv
      · rw [if_neg h]
        simpa using crossNormScale_nonneg lev A
    · simp only [Fin.cases]
      change |(if e (idxY q (η q)) = j then (1 : ℝ) / geomB lev q else 0)| ≤ crossNormScale lev A
      by_cases h : e (idxY q (η q)) = j
      · rw [if_pos h]
        simpa [one_div] using hGinv q
      · rw [if_neg h]
        simpa using crossNormScale_nonneg lev A

lemma scanNormLayer_boundOn {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) {A : ℝ} (hA : 0 < A) :
    Layer.BoundOn (scanNormLayer lev e A).W (scanNormLayer lev e A).b
      (Finset.univ : Finset (Finset (Fin (Fintype.card (CrossIdx m)))))
      (crossNormBound lev A) := by
  have hM : 0 ≤ crossNormScale lev A := crossNormScale_nonneg lev A
  have h := layerBoundOn_of_entry_bound (scanNormLayer lev e A).W
    (scanNormLayer lev e A).b Finset.univ hM (scanNormLayer_entry_bound lev e hA)
  simpa [crossNormBound, Nat.cast_mul, Nat.cast_add] using h

lemma scanReadoutLayer_entry_bound {m : ℕ} (A : ℝ) :
    ∀ i j, |(scanReadoutLayer (m := m) A).W i j| ≤ |A| := by
  classical
  intro i j
  let g : Fin (Fintype.card (Branch m)) := (finProdFinEquiv.symm j).1
  change |(match (Fintype.equivFin (Branch m)).symm g with
    | Sum.inl _ => A | Sum.inr _ => -A)| ≤ |A|
  rcases (Fintype.equivFin (Branch m)).symm g <;> simp

lemma scanReadoutLayer_boundOn {m : ℕ} (A : ℝ) :
    Layer.BoundOn (scanReadoutLayer (m := m) A).W (scanReadoutLayer (m := m) A).b
      ({Finset.univ} : Finset (Finset (Fin (Fintype.card (Branch m) * 1))))
      (crossReadoutBound (m := m) A) := by
  have h := layerBoundOn_of_entry_bound (scanReadoutLayer (m := m) A).W
    (scanReadoutLayer (m := m) A).b {Finset.univ} (abs_nonneg A)
    (scanReadoutLayer_entry_bound (m := m) A)
  simpa [crossReadoutBound] using h

lemma crossDim_le_sqrtBound (m : ℕ) :
    Real.sqrt ((Fintype.card (CrossIdx m) + 1 : ℕ) : ℝ) ≤ crossSqrtBound m := by
  unfold crossSqrtBound
  apply Real.sqrt_le_sqrt
  have hle : Fintype.card (CrossIdx m) + 1 ≤
      Fintype.card (CrossIdx m) + Fintype.card (Branch m) * (m + 1) +
        Fintype.card (Branch m) + 1 := by omega
  exact_mod_cast hle

lemma prodDim_le_sqrtBound (m : ℕ) :
    Real.sqrt ((Fintype.card (Branch m) * (m + 1) : ℕ) : ℝ) ≤ crossSqrtBound m := by
  unfold crossSqrtBound
  apply Real.sqrt_le_sqrt
  have hle : Fintype.card (Branch m) * (m + 1) ≤
      Fintype.card (CrossIdx m) + Fintype.card (Branch m) * (m + 1) +
        Fintype.card (Branch m) + 1 := by omega
  exact_mod_cast hle

lemma readDim_le_sqrtBound (m : ℕ) :
    Real.sqrt ((Fintype.card (Branch m) * 1 : ℕ) : ℝ) ≤ crossSqrtBound m := by
  unfold crossSqrtBound
  apply Real.sqrt_le_sqrt
  have hle : Fintype.card (Branch m) * 1 ≤
      Fintype.card (CrossIdx m) + Fintype.card (Branch m) * (m + 1) +
        Fintype.card (Branch m) + 1 := by omega
  exact_mod_cast hle

lemma crossInitAffineWidth_le (m : ℕ) :
    max (m + 1) (Fintype.card (CrossIdx m)) ≤ crossNetWidth m := by
  unfold crossNetWidth
  omega

end Scan

end LipschitzNN

namespace LipschitzNN

namespace Scan

lemma le_crossNetWidth_left (m : ℕ) : m + 1 ≤ crossNetWidth m := by
  unfold crossNetWidth
  exact le_max_left _ _

lemma le_crossNetWidth_card (m : ℕ) : Fintype.card (CrossIdx m) ≤ crossNetWidth m := by
  unfold crossNetWidth
  exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma le_crossNetWidth_term3 (m : ℕ) :
    3 * Fintype.card (CrossIdx m) + 5 + Fintype.card (Branch m) * (m + 1) ≤
      crossNetWidth m := by
  unfold crossNetWidth
  exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)

lemma le_crossNetWidth_term4 (m : ℕ) :
    10 * Fintype.card (Branch m) * (m + 1) ≤ crossNetWidth m := by
  unfold crossNetWidth
  exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

lemma fullScan_toNet_width_le (m : ℕ) (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) :
    ((fullScan lev e A).toNetAtWith eIdx).width ≤ crossNetWidth m := by
  have h1 := SigBlock.width_toNetAtWith_le eIdx (fullScan lev e A)
  have h2 := fullScan_width_le lev e A
  exact h1.trans (max_le (le_crossNetWidth_card m)
    ((h2.trans (Nat.le_add_right _ _)).trans (le_crossNetWidth_term3 m)))

lemma normNet_width_le (m : ℕ) (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) :
    (Net.appendLayer ((fullScan lev e A).toNetAtWith eIdx)
      (scanNormLayer lev eIdx A)).width ≤ crossNetWidth m := by
  have h := Net.width_appendLayer_le ((fullScan lev e A).toNetAtWith eIdx)
    (scanNormLayer lev eIdx A)
  have hcore : ((fullScan lev e A).toNetAtWith eIdx).width ≤
      3 * Fintype.card (CrossIdx m) + 5 := by
    exact (SigBlock.width_toNetAtWith_le eIdx (fullScan lev e A)).trans
      (max_le (by omega) (fullScan_width_le lev e A))
  have hsum : ((fullScan lev e A).toNetAtWith eIdx).width +
      Fintype.card (Branch m) * (m + 1) ≤
      3 * Fintype.card (CrossIdx m) + 5 + Fintype.card (Branch m) * (m + 1) :=
    Nat.add_le_add_right hcore _
  exact h.trans (max_le (le_crossNetWidth_card m)
    (hsum.trans (le_crossNetWidth_term3 m)))

lemma prodNet0_width_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ)
    (eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) (hk : 2 ≤ m + 1) :
    ((ActNet.par (Fintype.card (Branch m)) (prodNet (m + 1) B hk)).toNet).width ≤
      crossNetWidth m := by
  rw [ActNet.width_toNet]
  have hpar : (ActNet.par (Fintype.card (Branch m))
      (prodNet (m + 1) B hk)).width ≤
      Fintype.card (Branch m) * (prodNet (m + 1) B hk).width :=
    ActNet.width_par_le (n := Fintype.card (Branch m)) (prodNet (m + 1) B hk)
  have hprod := width_prodNet_le_ten_mul (m + 1) B hk
  have hmul : Fintype.card (Branch m) * (prodNet (m + 1) B hk).width ≤
      Fintype.card (Branch m) * (10 * (m + 1)) :=
    Nat.mul_le_mul_left _ hprod
  have heq : Fintype.card (Branch m) * (10 * (m + 1)) =
      10 * Fintype.card (Branch m) * (m + 1) := by ring
  exact (hpar.trans hmul).trans (le_trans (le_of_eq heq) (le_crossNetWidth_term4 m))

lemma withProd_width_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ)
    (eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) (hk : 2 ≤ m + 1) :
    (Net.comp
      (Net.appendLayer ((fullScan lev e A).toNetAtWith eIdx) (scanNormLayer lev eIdx A))
      ((ActNet.par (Fintype.card (Branch m)) (prodNet (m + 1) B hk)).toNet)).width ≤
        crossNetWidth m := by
  have h := Net.width_comp
    (Net.appendLayer ((fullScan lev e A).toNetAtWith eIdx) (scanNormLayer lev eIdx A))
    ((ActNet.par (Fintype.card (Branch m)) (prodNet (m + 1) B hk)).toNet)
  exact h.trans (max_le (normNet_width_le m lev e A eIdx)
    (prodNet0_width_le lev e A B eIdx hk))

lemma final_width_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ)
    (eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m))) (hk : 2 ≤ m + 1) :
    (Net.comp
      (Net.comp
        (Net.appendLayer ((fullScan lev e A).toNetAtWith eIdx) (scanNormLayer lev eIdx A))
        ((ActNet.par (Fintype.card (Branch m)) (prodNet (m + 1) B hk)).toNet))
      (Net.affine (scanReadoutLayer (m := m) A))).width ≤ crossNetWidth m := by
  have h := Net.width_comp
    (Net.comp
      (Net.appendLayer ((fullScan lev e A).toNetAtWith eIdx) (scanNormLayer lev eIdx A))
      ((ActNet.par (Fintype.card (Branch m)) (prodNet (m + 1) B hk)).toNet))
    (Net.affine (scanReadoutLayer (m := m) A))
  have h2 : (Net.affine (scanReadoutLayer (m := m) A)).width ≤ crossNetWidth m := by
    simp only [Net.width_affine]
    have hq : Fintype.card (Branch m) ≤ crossNetWidth m := by
      exact (show Fintype.card (Branch m) ≤ 10 * Fintype.card (Branch m) * (m + 1) by
        calc
          Fintype.card (Branch m) = Fintype.card (Branch m) * 1 := by rw [Nat.mul_one]
          _ ≤ Fintype.card (Branch m) * (10 * (m + 1)) := by
            exact Nat.mul_le_mul_left _ (by omega)
          _ = 10 * Fintype.card (Branch m) * (m + 1) := by ring).trans
        (le_crossNetWidth_term4 m)
    refine max_le ?_ ?_
    · simpa using hq
    · exact (Nat.succ_le_succ (Nat.zero_le m)).trans (le_crossNetWidth_left m)
  exact h.trans (max_le (withProd_width_le lev e A B eIdx hk) h2)

lemma crossDetailNet_width_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (B : ℕ)
    (hk : 2 ≤ m + 1) :
    (crossDetailNet lev e A B hk).width ≤ crossNetWidth m := by
  classical
  unfold crossDetailNet
  dsimp only
  rw [Net.width_relu]
  exact max_le (le_crossNetWidth_left m)
    (final_width_le lev e A B (Fintype.equivFin (CrossIdx m)) hk)

noncomputable def crossDetailSSNPFactor {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (A : ℝ) (B : ℕ) (gCore : ℝ) : ℝ :=
  crossInitEntryBound m * crossNormBound lev A * crossReadoutBound (m := m) A *
    gCore * binFactor B ^ Nat.clog 2 (m + 1) *
    (((crossNetWidth m : ℝ) * crossSqrtBound m) ^ 3)

lemma crossDetailSSNPFactor_nonneg {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (A : ℝ) (B : ℕ) {gCore : ℝ} (hg : 0 ≤ gCore) :
    0 ≤ crossDetailSSNPFactor lev A B gCore := by
  unfold crossDetailSSNPFactor
  have hW : 0 ≤ (crossNetWidth m : ℝ) := by exact_mod_cast Nat.zero_le _
  have hprod : 0 ≤ ((crossNetWidth m : ℝ) * crossSqrtBound m) ^ 3 :=
    pow_nonneg (mul_nonneg hW (crossSqrtBound_nonneg m)) 3
  have hpow : 0 ≤ binFactor B ^ Nat.clog 2 (m + 1) :=
    pow_nonneg (binFactor_nonneg B) _
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (crossInitEntryBound_nonneg m) (crossNormBound_nonneg lev A))
          (crossReadoutBound_nonneg (m := m) A))
        hg)
      hpow)
    hprod

lemma crossDetailNet_ssnpp_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) {A E : ℝ} (hA : 0 < A)
    {B : ℕ} (hB : 1 ≤ B) (hk : 2 ≤ m + 1) (he : ∀ a a0, |e a a0| ≤ E)
    (hE : 0 ≤ E) :
    Net.ssnpp (crossDetailNet lev e A B hk) ≤
      crossDetailSSNPFactor lev A B 1 *
        Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
  classical
  let eIdx : CrossIdx m ≃ Fin (Fintype.card (CrossIdx m)) := Fintype.equivFin (CrossIdx m)
  let initFin : Layer (Fintype.card (CrossIdx m)) (m + 1) :=
    (crossInitLayer m).toFinLayer (Equiv.refl (Fin (m + 1))) eIdx
  let scanCore : Net (Fintype.card (CrossIdx m)) (Fintype.card (CrossIdx m)) :=
    (fullScan lev e A).toNetAtWith eIdx
  let q := Fintype.card (Branch m)
  let normFin : Layer (q * (m + 1)) (Fintype.card (CrossIdx m)) :=
    scanNormLayer lev eIdx A
  let normNet := Net.appendLayer scanCore normFin
  let prodNet0 : Net (q * (m + 1)) (q * 1) :=
    (ActNet.par q (prodNet (m + 1) B hk)).toNet
  let withProd := Net.comp normNet prodNet0
  let readFin : Layer 1 (q * 1) := scanReadoutLayer (m := m) A
  let final := Net.comp withProd (Net.affine readFin)
  let prevInit := admissibleSets initFin.W initFin.b
  let prevCross := mapFinFamily eIdx.symm prevInit
  have hprevInit : prevInit.Nonempty := admissibleSets_nonempty _ _
  have hprevCross : prevCross.Nonempty := by
    obtain ⟨S, hS⟩ := hprevInit
    refine ⟨mapFinSet eIdx.symm S, ?_⟩
    exact (mem_mapFinFamily eIdx.symm prevInit _).mpr (by simpa using hS)
  have hcoreMap : mapFinFamily eIdx prevCross = prevInit := by
    simpa [prevCross] using (mapFinFamily_symm_mapFinFamily eIdx.symm prevInit)
  have hfinCore : (mapFinFamily eIdx prevCross).Nonempty := by
    rw [hcoreMap]
    exact hprevInit
  let gCore := (fullScan lev e A).splitFactor prevCross hprevCross
  have hCore0 : Net.FineBound scanCore (mapFinFamily eIdx prevCross) gCore := by
    simpa [scanCore, gCore] using
      SigBlock.fineBound_toNetAtWith_split eIdx (fullScan lev e A)
        prevCross hprevCross hfinCore
  have hCore : Net.FineBound scanCore prevInit gCore := by
    simpa [hcoreMap] using hCore0
  have hNorm : Layer.BoundOn normFin.W normFin.b
      (Finset.univ : Finset (Finset (Fin (Fintype.card (CrossIdx m)))))
      (crossNormBound lev A) := by
    simpa [normFin] using scanNormLayer_boundOn lev eIdx hA
  have hNormNet : Net.FineBound normNet prevInit
      (gCore * crossNormBound lev A * (scanCore.width : ℝ) *
        Real.sqrt (Fintype.card (CrossIdx m) : ℝ)) := by
    simpa [normNet, gCore] using
      Net.fineBound_appendLayer scanCore normFin hprevInit hCore hNorm
  have hProd : ActNet.FineBound (ActNet.par q (prodNet (m + 1) B hk))
      ({Finset.univ} : Finset (Finset (Fin (q * (m + 1)))))
      (binFactor B ^ Nat.clog 2 (m + 1)) := by
    have hbase := fineBound_prodNet (m + 1) B hk hB
    have hpar := ActNet.fineBound_par q (prodNet (m + 1) B hk) hbase
      (singleton_univ_nonempty (m + 1))
    have huniv : parPrevFamily q ({Finset.univ} : Finset (Finset (Fin (m + 1)))) =
        ({Finset.univ} : Finset (Finset (Fin (q * (m + 1))))) :=
      parPrevFamily_univ q (m + 1)
    simpa [q, huniv] using hpar
  have hProdNet : Net.FineBound prodNet0
      ({Finset.univ} : Finset (Finset (Fin (q * (m + 1)))))
      (binFactor B ^ Nat.clog 2 (m + 1)) := by
    simpa [prodNet0, q] using
      ActNet.fineBound_toNet (ActNet.par q (prodNet (m + 1) B hk)) hProd
  have hNormWidth : (normNet.width : ℝ) ≤ (crossNetWidth m : ℝ) := by
    have := normNet_width_le m lev e A eIdx
    exact_mod_cast this
  have hWith : Net.FineBound withProd prevInit
      ((gCore * crossNormBound lev A * (scanCore.width : ℝ) *
          Real.sqrt (Fintype.card (CrossIdx m) : ℝ)) *
        (binFactor B ^ Nat.clog 2 (m + 1)) *
        (crossNetWidth m : ℝ) *
        Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) := by
    simpa [withProd, q] using
      Net.fineBound_comp_width (g₁ := gCore * crossNormBound lev A * (scanCore.width : ℝ) *
          Real.sqrt (Fintype.card (CrossIdx m) : ℝ))
        (g₂ := binFactor B ^ Nat.clog 2 (m + 1)) (W := (crossNetWidth m : ℝ))
        normNet prodNet0 prevInit hprevInit hNormWidth hNormNet hProdNet
  have hRead : Layer.BoundOn readFin.W readFin.b
      ({Finset.univ} : Finset (Finset (Fin (q * 1))))
      (crossReadoutBound (m := m) A) := by
    simpa [readFin, q] using scanReadoutLayer_boundOn (m := m) A
  have hReadFB : Net.FineBound (Net.affine readFin) ({Finset.univ} : Finset (Finset (Fin (q * 1))))
      (crossReadoutBound (m := m) A) :=
    Net.FineBound.affine readFin ({Finset.univ} : Finset (Finset (Fin (q * 1))))
      (crossReadoutBound (m := m) A) hRead
  have hWithWidth : (withProd.width : ℝ) ≤ (crossNetWidth m : ℝ) := by
    have := withProd_width_le lev e A B eIdx hk
    exact_mod_cast this
  have hFinal : Net.FineBound final prevInit
      (((gCore * crossNormBound lev A * (scanCore.width : ℝ) *
          Real.sqrt (Fintype.card (CrossIdx m) : ℝ)) *
        (binFactor B ^ Nat.clog 2 (m + 1)) *
        (crossNetWidth m : ℝ) *
        Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
        crossReadoutBound (m := m) A *
        (crossNetWidth m : ℝ) *
        Real.sqrt ((q * 1 : ℕ) : ℝ)) := by
    simpa [final, q] using
      Net.fineBound_comp_width
        (g₁ := (gCore * crossNormBound lev A * (scanCore.width : ℝ) *
          Real.sqrt (Fintype.card (CrossIdx m) : ℝ)) *
          (binFactor B ^ Nat.clog 2 (m + 1)) *
          (crossNetWidth m : ℝ) *
          Real.sqrt ((q * (m + 1) : ℕ) : ℝ))
        (g₂ := crossReadoutBound (m := m) A) (W := (crossNetWidth m : ℝ))
        withProd (Net.affine readFin) prevInit hprevInit hWithWidth hWith hReadFB
  have hInit : Layer.BoundOn initFin.W initFin.b
      ({Finset.univ} : Finset (Finset (Fin (m + 1)))) (crossInitEntryBound m) := by
    simpa [initFin] using crossInitLayer_boundOn m eIdx {Finset.univ}
  let rawBound : ℝ :=
    crossInitEntryBound m *
      (((gCore * crossNormBound lev A * (scanCore.width : ℝ) *
          Real.sqrt (Fintype.card (CrossIdx m) : ℝ)) *
        (binFactor B ^ Nat.clog 2 (m + 1)) *
        (crossNetWidth m : ℝ) *
        Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
        crossReadoutBound (m := m) A *
        (crossNetWidth m : ℝ) *
        Real.sqrt ((q * 1 : ℕ) : ℝ))
  have hWholeRaw : Net.FineBound (Net.relu initFin final)
      ({Finset.univ} : Finset (Finset (Fin (m + 1)))) rawBound :=
    Net.FineBound.relu initFin final
      ({Finset.univ} : Finset (Finset (Fin (m + 1))))
      (crossInitEntryBound m) _ hInit hFinal
  have hss := Net.ssnppAux_le_of_fineBound hWholeRaw (singleton_univ_nonempty (m + 1))
  change Net.ssnpp (Net.relu initFin final) ≤
    crossDetailSSNPFactor lev A B 1 *
      Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A)
  have hss' : Net.ssnpp (Net.relu initFin final) ≤ rawBound := by
    simpa [Net.ssnpp, rawBound] using hss
  refine hss'.trans ?_
  have hCoreBound : gCore ≤ Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
    simpa [gCore, prevCross, prevInit, initFin, eIdx] using
      fullScan_splitFactor_le_budget lev e A E hE hA.le he prevCross hprevCross
  have hW0 : 0 ≤ (crossNetWidth m : ℝ) := by exact_mod_cast Nat.zero_le _
  have hS0 : 0 ≤ crossSqrtBound m := crossSqrtBound_nonneg m
  have hWfac0 : 0 ≤ ((crossNetWidth m : ℝ) * crossSqrtBound m) ^ 3 :=
    pow_nonneg (mul_nonneg hW0 hS0) 3
  have hExp0 : 0 ≤ Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by positivity
  have hwCore : (scanCore.width : ℝ) ≤ (crossNetWidth m : ℝ) := by
    have := fullScan_toNet_width_le m lev e A eIdx
    exact_mod_cast this
  have hwNorm : (normNet.width : ℝ) ≤ (crossNetWidth m : ℝ) := hNormWidth
  have hwWith : (withProd.width : ℝ) ≤ (crossNetWidth m : ℝ) := hWithWidth
  have hsCross : Real.sqrt (Fintype.card (CrossIdx m) : ℝ) ≤ crossSqrtBound m := by
    have h := crossDim_le_sqrtBound m
    have hcard : (Fintype.card (CrossIdx m) : ℝ) ≤
        ((Fintype.card (CrossIdx m) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    exact (Real.sqrt_le_sqrt hcard).trans h
  have hsProd : Real.sqrt ((q * (m + 1) : ℕ) : ℝ) ≤ crossSqrtBound m := by
    have hq : q = Fintype.card (Branch m) := rfl
    rw [hq]
    simpa using prodDim_le_sqrtBound m
  have hsRead : Real.sqrt ((q * 1 : ℕ) : ℝ) ≤ crossSqrtBound m := by
    have hq : q = Fintype.card (Branch m) := rfl
    rw [hq]
    simpa using readDim_le_sqrtBound m
  have hprodLe :
      (scanCore.width : ℝ) * Real.sqrt (Fintype.card (CrossIdx m) : ℝ) *
      ((crossNetWidth m : ℝ) * Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
      ((crossNetWidth m : ℝ) * Real.sqrt ((q * 1 : ℕ) : ℝ)) ≤
      ((crossNetWidth m : ℝ) * crossSqrtBound m) ^ 3 := by
    have h1 : (scanCore.width : ℝ) * Real.sqrt (Fintype.card (CrossIdx m) : ℝ) ≤
        (crossNetWidth m : ℝ) * crossSqrtBound m :=
      mul_le_mul hwCore hsCross (Real.sqrt_nonneg _) hW0
    have h2 : (crossNetWidth m : ℝ) * Real.sqrt ((q * (m + 1) : ℕ) : ℝ) ≤
        (crossNetWidth m : ℝ) * crossSqrtBound m :=
      mul_le_mul le_rfl hsProd (Real.sqrt_nonneg _) hW0
    have h3 : (crossNetWidth m : ℝ) * Real.sqrt ((q * 1 : ℕ) : ℝ) ≤
        (crossNetWidth m : ℝ) * crossSqrtBound m :=
      mul_le_mul le_rfl hsRead (Real.sqrt_nonneg _) hW0
    have h12 := mul_le_mul h1 h2 (by positivity) (mul_nonneg hW0 hS0)
    have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
    calc
      _ ≤ ((crossNetWidth m : ℝ) * crossSqrtBound m) *
          ((crossNetWidth m : ℝ) * crossSqrtBound m) *
          ((crossNetWidth m : ℝ) * crossSqrtBound m) := h123
      _ = ((crossNetWidth m : ℝ) * crossSqrtBound m) ^ 3 := by ring
  have hRewrite :
      crossInitEntryBound m *
        (((gCore * crossNormBound lev A * (scanCore.width : ℝ) *
            Real.sqrt (Fintype.card (CrossIdx m) : ℝ)) *
          (binFactor B ^ Nat.clog 2 (m + 1)) *
          (crossNetWidth m : ℝ) *
          Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
          crossReadoutBound (m := m) A *
          (crossNetWidth m : ℝ) *
          Real.sqrt ((q * 1 : ℕ) : ℝ)) =
      (crossInitEntryBound m * crossNormBound lev A *
        crossReadoutBound (m := m) A * gCore *
        binFactor B ^ Nat.clog 2 (m + 1)) *
      ((scanCore.width : ℝ) * Real.sqrt (Fintype.card (CrossIdx m) : ℝ) *
        ((crossNetWidth m : ℝ) * Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
        ((crossNetWidth m : ℝ) * Real.sqrt ((q * 1 : ℕ) : ℝ))) := by
    ring
  dsimp only [rawBound]
  rw [hRewrite]
  have hsplit0 : 0 ≤ gCore := by
    unfold gCore
    exact SigBlock.splitFactor_nonneg (fullScan lev e A) prevCross hprevCross
  have hBin0 : 0 ≤ binFactor B ^ Nat.clog 2 (m + 1) :=
    pow_nonneg (binFactor_nonneg B) _
  have hBase0 : 0 ≤ crossInitEntryBound m * crossNormBound lev A *
      crossReadoutBound (m := m) A * binFactor B ^ Nat.clog 2 (m + 1) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (crossInitEntryBound_nonneg m) (crossNormBound_nonneg lev A))
        (crossReadoutBound_nonneg (m := m) A))
      hBin0
  let Bbase : ℝ := crossInitEntryBound m * crossNormBound lev A *
    crossReadoutBound (m := m) A * binFactor B ^ Nat.clog 2 (m + 1)
  let Wfac : ℝ := ((crossNetWidth m : ℝ) * crossSqrtBound m) ^ 3
  have hbase0 : 0 ≤ Bbase * gCore :=
    mul_nonneg (by simpa [Bbase] using hBase0) hsplit0
  have hstep1 :
      (crossInitEntryBound m * crossNormBound lev A *
        crossReadoutBound (m := m) A * gCore *
        binFactor B ^ Nat.clog 2 (m + 1)) *
      ((scanCore.width : ℝ) * Real.sqrt (Fintype.card (CrossIdx m) : ℝ) *
        ((crossNetWidth m : ℝ) * Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
        ((crossNetWidth m : ℝ) * Real.sqrt ((q * 1 : ℕ) : ℝ))) ≤
      crossDetailSSNPFactor lev A B 1 *
        Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
    have hA1 : (Bbase * gCore) *
        ((scanCore.width : ℝ) * Real.sqrt (Fintype.card (CrossIdx m) : ℝ) *
          ((crossNetWidth m : ℝ) * Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
          ((crossNetWidth m : ℝ) * Real.sqrt ((q * 1 : ℕ) : ℝ))) ≤
        (Bbase * gCore) * Wfac := by
      exact mul_le_mul_of_nonneg_left hprodLe (by simpa [Bbase] using hbase0)
    have hcoreFinal : (Bbase * gCore) * Wfac ≤ (Bbase * Real.exp
        ((m : ℝ) + writeBudget lev E + resetBudget lev A)) * Wfac := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCoreBound (by simpa [Bbase] using hBase0))
        (by simpa [Wfac] using hWfac0)
    calc
      (crossInitEntryBound m * crossNormBound lev A *
          crossReadoutBound (m := m) A * gCore *
          binFactor B ^ Nat.clog 2 (m + 1)) *
        ((scanCore.width : ℝ) * Real.sqrt (Fintype.card (CrossIdx m) : ℝ) *
          ((crossNetWidth m : ℝ) * Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
          ((crossNetWidth m : ℝ) * Real.sqrt ((q * 1 : ℕ) : ℝ)))
          = (Bbase * gCore) *
            ((scanCore.width : ℝ) * Real.sqrt (Fintype.card (CrossIdx m) : ℝ) *
              ((crossNetWidth m : ℝ) * Real.sqrt ((q * (m + 1) : ℕ) : ℝ)) *
              ((crossNetWidth m : ℝ) * Real.sqrt ((q * 1 : ℕ) : ℝ))) := by
            dsimp only [Bbase]
            ac_rfl
      _ ≤ (Bbase * gCore) * Wfac := hA1
      _ ≤ (Bbase * Real.exp
            ((m : ℝ) + writeBudget lev E + resetBudget lev A)) * Wfac := hcoreFinal
      _ = crossDetailSSNPFactor lev A B 1 *
            Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
            dsimp only [Bbase, Wfac]
            unfold crossDetailSSNPFactor
            simp only [mul_one]
            ac_rfl
  exact hstep1

end Scan

end LipschitzNN
