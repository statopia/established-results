import IntermediateIdentity

set_option maxHeartbeats 16000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

lemma cross_scale_arith (K q r : ℕ) (hK : 0 < K) (hqr : q ≤ r) :
    (2 * (K : ℝ)) ^ q * (((2 : ℝ) ^ q)⁻¹ * ((K : ℝ)⁻¹) ^ (r : ℝ)) =
      ((K : ℝ)⁻¹) ^ ((r : ℝ) - (q : ℝ)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hsub : (r : ℝ) - (q : ℝ) = ((r - q : ℕ) : ℝ) := by
    rw [Nat.cast_sub hqr]
  rw [hsub, Real.rpow_natCast, Real.rpow_natCast]
  rw [mul_pow, inv_pow, inv_pow_sub₀ hKne hqr]
  field_simp [hKne]

lemma intermediateScale_theta_inactive_crossDetailValue {d J : ℕ} (α : MultiIndex d)
    (f : E d → ℝ) (s : ℝ) (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (hq : 1 ≤ alphaQ α) (x : E d) (hx : x ∈ cube d)
    (hApos : 0 < intermediateEnvelope α f J s η σ ε) :
    intermediateScale s α σ *
      interpTheta (2 ^ J) α η (alphaActiveVec α x) *
      inactiveProduct σ ε (alphaInactiveVec α x) *
      Scan.crossDetailValue (intermediateCrossLev α σ hq)
        (intermediateScannerCoeff α f s η σ ε hq)
        (intermediateEnvelope α f J s η σ ε)
        (intermediateCrossPoint α σ hq x) =
    (intermediateH J) ^ ((multiOrder α : ℝ) - (alphaQ α : ℝ)) *
      ULambda α f (2 ^ J) η σ ε x := by
  classical
  let K : ℕ := 2 ^ J
  have hK : 0 < K := Nat.two_pow_pos J
  let lev := intermediateCrossLev α σ hq
  let H := Scan.coordH lev
  let e := intermediateScannerCoeff α f s η σ ε hq
  let A := intermediateEnvelope α f J s η σ ε
  let z := intermediateCrossPoint α σ hq x
  let xA := alphaActiveVec α x
  let xZ := alphaInactiveVec α x
  have hxZ : xZ ∈ cube (alphaM α) := alphaInactiveVec_mem_cube α hx
  let a := intermediateOuterCellOf α σ hq x hx
  let a0 := intermediateInnerCellOf α σ hq x hx
  have hA0 : 0 ≤ A := intermediateEnvelope_nonneg α f J η σ ε
  have he : ∀ aa bb, |e aa bb| ≤ A := fun aa bb =>
    abs_intermediateScannerCoeff_le_envelope α f s η σ ε hq aa bb
  have hz_nonneg : ∀ i, 0 ≤ z i := by
    intro i
    simpa [z, intermediateCrossPoint] using
      (intermediateScannerVec_mem_Icc α σ x hx
        (Fin.cast (by unfold intermediateN; omega) i)).1
  have ha : Scan.inOuterCell lev a z := intermediateOuterCellOf_mem α σ hq x hx
  have hstrict := Scan.crossDetailValue_strict lev e he hA0 hApos hz_nonneg a ha
  have hH0 : H 0 = intermediateH J := by
    dsimp [H, lev]
    unfold Scan.coordH intermediateH
    rw [intermediateCrossLev_zero α σ hq]
    simp [Nat.cast_pow]
  have ha0_mem : ((a0 : ℕ) : ℝ) * H 0 ≤ z 0 ∧
      z 0 ≤ (((a0 : ℕ) : ℝ) + 1) * H 0 := by
    have hspec := Scan.cellOf_spec (2 ^ lev 0) (Nat.two_pow_pos _) (z 0)
      (hz_nonneg 0) (by
        simpa [z, intermediateCrossPoint] using
          (intermediateScannerVec_mem_Icc α σ x hx
            (Fin.cast (by unfold intermediateN; omega) (0 : Fin (intermediateN α σ - 1 + 1)))).2)
    simpa [H, Scan.coordH, a0, intermediateInnerCellOf, lev, div_eq_mul_inv] using hspec
  have hsum_inner :
      (∑ b : Scan.InnerCell lev, e a b * Scan.tentV (H 0) b.val (z 0)) =
        e a a0 * Scan.tentV (H 0) a0.val (z 0) := by
    refine Finset.sum_eq_single a0 ?_ ?_
    · intro b _ hba
      have hzero : Scan.tentV (H 0) b.val (z 0) = 0 := by
        refine tentV_eq_zero_of_mem_cell_ne (a := a0.val) (Scan.coordH_pos lev 0)
          ha0_mem ?_
        intro hval
        apply hba
        exact Fin.ext hval
      rw [hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have ha0val : (a0 : ℕ) = (activeCellVec α hK hx ⟨0, hq⟩ : ℕ) := by
    have hc := intermediateInnerCellOf_cast α σ hq x hx
    simpa [a0, Fin.val_cast] using congrArg Fin.val hc
  have hz0 : z 0 = xA ⟨0, hq⟩ := by
    simpa [z, xA] using intermediateCrossPoint_zero α σ hq x
  have hinner_eq :
      (∑ b : Scan.InnerCell lev, e a b * Scan.tentV (H 0) b.val (z 0)) =
        intermediateCoeff α f J s η σ ε
            (activeCellVec α hK hx) (detailCellOfX σ hxZ) *
          activeCellFactor K (activeCellVec α hK hx ⟨0, hq⟩) (xA ⟨0, hq⟩) := by
    rw [hsum_inner]
    change intermediateScannerCoeff α f s η σ ε hq
        (intermediateOuterCellOf α σ hq x hx)
        (intermediateInnerCellOf α σ hq x hx) *
        Scan.tentV (H 0) a0.val (z 0) = _
    rw [intermediateScannerCoeff_at_X α f s η σ ε hq x hx]
    rw [hH0, hz0, ha0val]
    rfl
  -- Split the tail product into the remaining active coordinates and detail coordinates.
  let tail := intermediateTailIndexEquiv α σ hq
  let F : Fin (intermediateN α σ - 1) → ℝ := fun q =>
    (2 / H q.succ) * Scan.tentV (H q.succ) (a q).val (z q.succ)
  have htail_split :
      (∏ q : Fin (intermediateN α σ - 1), F q) =
        (∏ j : Fin (alphaQ α - 1), F (tail.symm (Sum.inl j))) *
          (∏ p : Fin (intermediateP σ), F (tail.symm (Sum.inr p))) := by
    calc
      (∏ q : Fin (intermediateN α σ - 1), F q)
          = ∏ s : Fin (alphaQ α - 1) ⊕ Fin (intermediateP σ), F (tail.symm s) := by
              simpa using Equiv.prod_comp tail (fun s => F (tail.symm s))
      _ = _ := by rw [Fintype.prod_sum_type]
  have hf_active : ∀ j : Fin (alphaQ α - 1),
      F (tail.symm (Sum.inl j)) =
        (2 / intermediateH J) *
          activeCellFactor K (activeCellVec α hK hx
            ⟨j.val + 1, by have := j.isLt; omega⟩)
            (xA ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    intro j
    let idx : Fin (intermediateN α σ - 1) := intermediateActiveTailIndex α σ hq j
    let i : Fin (alphaQ α) := ⟨j.val + 1, by have := j.isLt; omega⟩
    change F idx = _
    dsimp [F]
    have hH : H idx.succ = intermediateH J := by
      dsimp [H, lev, idx]
      unfold Scan.coordH intermediateH
      rw [intermediateCrossLev_succ_activeTail α σ hq j]
      simp [Nat.cast_pow]
    have hcast := intermediateOuterCellOf_activeTail_cast α σ hq x hx j
    have hval : (a idx).val = (activeCellVec α hK hx i).val := by
      simpa [a, idx, i] using congrArg Fin.val hcast
    have hz : z idx.succ = xA i := by
      simpa [z, xA, idx, i] using intermediateCrossPoint_succ_activeTail α σ hq x j
    rw [hH, hval, hz]
    rfl
  have hf_detail : ∀ p : Fin (intermediateP σ),
      F (tail.symm (Sum.inr p)) =
        detailCellFactor σ (intermediateActiveEquiv α σ p).1
          (detailCellOfX σ hxZ) (xZ.ofLp (intermediateActiveEquiv α σ p).1) := by
    intro p
    let idx : Fin (intermediateN α σ - 1) := intermediateDetailTailIndex α σ hq p
    let i : Fin (alphaM α) := (intermediateActiveEquiv α σ p).1
    change F idx = _
    dsimp [F]
    have hH : H idx.succ = activeH σ i := by
      dsimp [H, lev, idx]
      unfold Scan.coordH
      rw [intermediateCrossLev_succ_detailTail α σ hq p]
      rw [activeH_eq_inv_two_pow_sigmaLevel σ i]
    have ha_val : (a idx).val = (detailCellOfX σ hxZ i).val := by
      have hd := intermediateDetailTailEquiv_apply_active α σ
        (fun p => Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p])
          (a (intermediateDetailTailIndex α σ hq p))) p
      have hbEq := congrFun (intermediateOuterDetailCell_eq α σ hq x hx) i
      have hEq : Fin.cast (by rw [detailLev_succ])
          (Fin.cast (by rw [intermediateCrossLev_succ_detailTail α σ hq p]) (a idx)) =
          detailCellOfX σ hxZ i := hd.symm.trans hbEq
      simpa [a, idx, Fin.val_cast] using congrArg Fin.val hEq
    have hz : z idx.succ = xZ.ofLp i := by
      simpa [z, xZ, idx, i] using intermediateCrossPoint_succ_detailTail α σ hq x p
    rw [hH, ha_val, hz]
    unfold detailCellFactor
    rfl
  let C : ℝ := 2 / intermediateH J
  let k0 : Fin (alphaQ α) → Fin K := activeCellVec α hK hx
  let b0 : DetailCell σ := detailCellOfX σ hxZ
  have hC_eq : C = 2 * (K : ℝ) := by
    dsimp [C, intermediateH, K]
    have hKpos : (0 : ℝ) < (((2 : ℕ) ^ J : ℕ) : ℝ) := by positivity
    field_simp [ne_of_gt hKpos]
  have hprod_active_tail :
      (∏ j : Fin (alphaQ α - 1),
          C * activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
            (xA ⟨j.val + 1, by have := j.isLt; omega⟩)) =
        C ^ (alphaQ α - 1) *
          ∏ j : Fin (alphaQ α - 1),
            activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
              (xA ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    rw [Finset.prod_mul_distrib]
    simp
  have hcross_reform :
      Scan.crossDetailValue lev e A z =
        C * (intermediateCoeff α f J s η σ ε k0 b0 *
            activeCellFactor K (k0 ⟨0, hq⟩) (xA ⟨0, hq⟩)) *
          ((∏ j : Fin (alphaQ α - 1),
              C * activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
                (xA ⟨j.val + 1, by have := j.isLt; omega⟩)) *
            ∏ p : Fin (intermediateP σ),
              detailCellFactor σ (intermediateActiveEquiv α σ p).1
                (detailCellOfX σ hxZ) (xZ.ofLp (intermediateActiveEquiv α σ p).1)) := by
    rw [hstrict]
    have hsum' := hinner_eq
    have htail' := htail_split
    have hAprod : (∏ j : Fin (alphaQ α - 1), F (tail.symm (Sum.inl j))) =
        ∏ j : Fin (alphaQ α - 1), C *
          activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
            (xA ⟨j.val + 1, by have := j.isLt; omega⟩) :=
      Finset.prod_congr rfl (fun j _ => hf_active j)
    have hDprod : (∏ p : Fin (intermediateP σ), F (tail.symm (Sum.inr p))) =
        ∏ p : Fin (intermediateP σ),
          detailCellFactor σ (intermediateActiveEquiv α σ p).1
            (detailCellOfX σ hxZ) (xZ.ofLp (intermediateActiveEquiv α σ p).1) :=
      Finset.prod_congr rfl (fun p _ => hf_detail p)
    dsimp [H] at hsum'
    dsimp [H] at hH0
    rw [hsum', hH0]
    change (2 / intermediateH J * (intermediateCoeff α f J s η σ ε k0 b0 *
          activeCellFactor K (k0 ⟨0, hq⟩) (xA ⟨0, hq⟩))) *
        (∏ q : Fin (intermediateN α σ - 1), F q) = _
    rw [htail', hAprod, hDprod]
  let eDetail : Fin (intermediateP σ) ≃
      {i : Fin (alphaM α) // i ∈ activeList σ} :=
    (intermediateActiveEquiv α σ).trans
      (Equiv.subtypeEquivRight (fun i => by simp [activeFinset]))
  have hdetail_product :
      (∏ p : Fin (intermediateP σ),
          detailCellFactor σ (intermediateActiveEquiv α σ p).1
            (detailCellOfX σ hxZ) (xZ.ofLp (intermediateActiveEquiv α σ p).1)) =
        detailProduct σ b0 xZ := by
    unfold detailProduct
    change (∏ p : Fin (intermediateP σ),
        detailCellFactor σ (eDetail p).1 b0 (xZ.ofLp (eDetail p).1)) =
      ∏ j : {j : Fin (alphaM α) // j ∈ activeList σ},
        detailCellFactor σ j.1 b0 (xZ.ofLp j.1)
    exact Equiv.prod_comp eDetail
      (fun j : {j : Fin (alphaM α) // j ∈ activeList σ} =>
        detailCellFactor σ j.1 b0 (xZ.ofLp j.1))
  let eqv : Fin (alphaQ α - 1 + 1) ≃ Fin (alphaQ α) :=
    finCongr (by omega)
  have hactive_product :
      activeProduct α K k0 xA =
        activeCellFactor K (k0 ⟨0, hq⟩) (xA ⟨0, hq⟩) *
          ∏ j : Fin (alphaQ α - 1),
            activeCellFactor K (k0 ⟨j.val + 1, by have := j.isLt; omega⟩)
              (xA ⟨j.val + 1, by have := j.isLt; omega⟩) := by
    unfold activeProduct
    rw [← Equiv.prod_comp eqv
      (fun i : Fin (alphaQ α) => activeCellFactor K (k0 i) (xA i))]
    rw [Fin.prod_univ_succ]
    congr 1
  have hcross_combined :
      Scan.crossDetailValue lev e A z =
        C ^ (alphaQ α) * intermediateCoeff α f J s η σ ε k0 b0 *
          activeProduct α K k0 xA * detailProduct σ b0 xZ := by
    rw [hcross_reform, hprod_active_tail, hdetail_product, hactive_product]
    have hCpow : C * C ^ (alphaQ α - 1) = C ^ (alphaQ α) := by
      calc
        C * C ^ (alphaQ α - 1) = C ^ (alphaQ α - 1) * C := by ring
        _ = C ^ ((alphaQ α - 1) + 1) := (pow_succ C (alphaQ α - 1)).symm
        _ = C ^ (alphaQ α) := by rw [show (alphaQ α - 1) + 1 = alphaQ α by omega]
    rw [← hCpow]
    ring
  have hscale_arith :
      C ^ (alphaQ α) *
          (((2 : ℝ) ^ (alphaQ α))⁻¹ * (intermediateH J) ^ (multiOrder α : ℝ)) =
        (intermediateH J) ^ ((multiOrder α : ℝ) - (alphaQ α : ℝ)) := by
    rw [hC_eq]
    have hHK : intermediateH J = (K : ℝ)⁻¹ := by rfl
    rw [hHK]
    exact cross_scale_arith K (alphaQ α) (multiOrder α) hK (alphaQ_le_multiOrder α)
  have hcross_final :
      Scan.crossDetailValue lev e A z =
        (intermediateH J) ^ ((multiOrder α : ℝ) - (alphaQ α : ℝ)) /
            intermediateScale s α σ *
          (detailCoeff α f K η σ ε k0 b0 * activeProduct α K k0 xA *
            detailProduct σ b0 xZ) := by
    rw [hcross_combined]
    unfold intermediateCoeff
    calc
      C ^ (alphaQ α) *
            ((((2 : ℝ) ^ (alphaQ α))⁻¹ * (intermediateH J) ^ (multiOrder α : ℝ) /
              intermediateScale s α σ) * detailCoeff α f K η σ ε k0 b0) *
          activeProduct α K k0 xA * detailProduct σ b0 xZ
          = (C ^ (alphaQ α) *
                (((2 : ℝ) ^ (alphaQ α))⁻¹ * (intermediateH J) ^ (multiOrder α : ℝ))) /
              intermediateScale s α σ *
              (detailCoeff α f K η σ ε k0 b0 * activeProduct α K k0 xA *
                detailProduct σ b0 xZ) := by ring
      _ = _ := by rw [hscale_arith]
  have hsum_b : ∀ k : Fin (alphaQ α) → Fin K,
      (∑ b : DetailCell σ,
          detailCoeff α f K η σ ε k b * activeProduct α K k xA *
            detailProduct σ b xZ) =
        detailCoeff α f K η σ ε k b0 * activeProduct α K k xA *
          detailProduct σ b0 xZ := by
    intro k
    refine Finset.sum_eq_single b0 ?_ ?_
    · intro b _ hb
      rw [detailProduct_eq_zero_of_ne_detailCellOfX σ hxZ hb]
      ring
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hsum_k :
      (∑ k : Fin (alphaQ α) → Fin K,
          detailCoeff α f K η σ ε k b0 * activeProduct α K k xA *
            detailProduct σ b0 xZ) =
        detailCoeff α f K η σ ε k0 b0 * activeProduct α K k0 xA *
          detailProduct σ b0 xZ := by
    calc
      (∑ k : Fin (alphaQ α) → Fin K,
          detailCoeff α f K η σ ε k b0 * activeProduct α K k xA *
            detailProduct σ b0 xZ)
          = ∑ k : Fin (alphaQ α) → Fin K,
              activeProduct α K k xA *
                (detailCoeff α f K η σ ε k b0 * detailProduct σ b0 xZ) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            ring
      _ = activeProduct α K k0 xA *
            (detailCoeff α f K η σ ε k0 b0 * detailProduct σ b0 xZ) :=
          sum_activeProduct_eq α hK hx
            (fun k => detailCoeff α f K η σ ε k b0 * detailProduct σ b0 xZ)
      _ = _ := by ring
  have hULambda :
      ULambda α f K η σ ε x =
        interpTheta K α η xA *
          (inactiveProduct σ ε xZ *
            (detailCoeff α f K η σ ε k0 b0 * activeProduct α K k0 xA *
              detailProduct σ b0 xZ)) := by
    unfold ULambda
    dsimp only [xA, xZ, k0, b0, K] at hsum_b hsum_k ⊢
    simp_rw [hsum_b]
    rw [hsum_k]
    ring
  rw [hcross_final, hULambda]
  have hscale_ne : intermediateScale s α σ ≠ 0 :=
    ne_of_gt (intermediateScale_pos α σ)
  field_simp [hscale_ne]
  ring

end LipschitzNN
