import ZeroComponent
import ScannerProduct

set_option maxHeartbeats 8000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

/-! ## Evaluation of the zero-order scanner component -/

lemma activeK_zeroCoord (d J : ℕ) (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length)
    (i : Fin ((activeList σ).length - 1 + 1)) :
    activeK σ ((zeroCoordEquiv σ hr).symm (Sum.inr i)) = 2 ^ zeroLev σ hr i := by
  classical
  have hsome := zeroLev_coord_isSome σ hr i
  rw [zeroLev_apply]
  cases h : σ ((zeroCoordEquiv σ hr).symm (Sum.inr i)) with
  | none => simp [h] at hsome
  | some l => simp [activeK, h]

noncomputable def zeroOuterCellOf {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (x : E d) (hx : x ∈ cube d) :
    Scan.OuterCell (zeroLev σ hr) :=
  fun q =>
    let i : Fin ((activeList σ).length - 1 + 1) := q.succ
    let j := (zeroCoordEquiv σ hr).symm (Sum.inr i)
    Fin.cast (activeK_zeroCoord d J σ hr i) (activeCell σ x j hx)

noncomputable def zeroInnerCellOf {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (x : E d) (hx : x ∈ cube d) :
    Scan.InnerCell (zeroLev σ hr) :=
  let j := (zeroCoordEquiv σ hr).symm (Sum.inr 0)
  Fin.cast (activeK_zeroCoord d J σ hr 0) (activeCell σ x j hx)

lemma cellOf_midpoint (K : ℕ) (hK : 0 < K) (a : Fin K) :
    Scan.cellOf K hK (((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ))
      (by positivity) (by
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
        have hle : ((a : ℝ) + (1 / 2 : ℝ)) ≤ (K : ℝ) := by
          have : a.val + 1 ≤ K := Nat.succ_le_of_lt a.isLt
          have hcast : (a : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
          linarith
        exact (div_le_one hKpos).2 hle) = a := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let z : ℝ := ((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    have hle : ((a : ℝ) + (1 / 2 : ℝ)) ≤ (K : ℝ) := by
      have : a.val + 1 ≤ K := Nat.succ_le_of_lt a.isLt
      have hcast : (a : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    exact (div_le_one hKpos).2 hle
  let b : Fin K := Scan.cellOf K hK z hz0 hz1
  have hspec := Scan.cellOf_spec K hK z hz0 hz1
  have h1' : (b : ℝ) ≤ (a : ℝ) + (1 / 2 : ℝ) := by
    have h1 : (b : ℝ) / (K : ℝ) ≤ ((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ) := by
      simpa [b, z] using hspec.1
    exact (div_le_div_iff_of_pos_right hKpos).mp h1
  have h2' : (a : ℝ) + (1 / 2 : ℝ) ≤ (b : ℝ) + 1 := by
    have h2 : ((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ) ≤ ((b : ℝ) + 1) / (K : ℝ) := by
      simpa [b, z] using hspec.2
    exact (div_le_div_iff_of_pos_right hKpos).mp h2
  have hba : (b : ℕ) ≤ a.val := by
    by_contra hnot
    have hlt : a.val < b.val := Nat.lt_of_not_ge hnot
    have hcast : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    linarith
  have hab : a.val ≤ (b : ℕ) := by
    by_contra hnot
    have hlt : b.val < a.val := Nat.lt_of_not_ge hnot
    have hcast : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
    linarith
  exact Fin.ext (le_antisymm hba hab)

lemma activeCell_of_mid {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d)
    (j : Fin d) (hx : x ∈ cube d) (y : E d) (hy : y ∈ cube d)
    (hmid : y.ofLp j = activeMidCoord σ x j hx) :
    activeCell σ y j hy = activeCell σ x j hx := by
  unfold activeCell
  have hKpos := activeK_pos σ j
  have hKposR : (0 : ℝ) < (activeK σ j : ℝ) := by exact_mod_cast hKpos
  let w : ℝ := (((activeCell σ x j hx : ℕ) : ℝ) + (1 / 2 : ℝ)) / (activeK σ j : ℝ)
  have hval : y.ofLp j = w := by
    dsimp [w]
    rw [hmid]
    unfold activeMidCoord
    ring
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := by
    dsimp [w]
    have hle : ((activeCell σ x j hx : ℕ) : ℝ) + (1 / 2 : ℝ) ≤
        (activeK σ j : ℝ) := by
      have hlt := (activeCell σ x j hx).isLt
      have hcast : ((activeCell σ x j hx : ℕ) : ℝ) + 1 ≤ (activeK σ j : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
    exact (div_le_one hKposR).2 hle
  have hcong := cellOf_congr (K := activeK σ j) hKpos (hy j).1 (hy j).2
    hw0 hw1 hval
  rw [hcong]
  exact cellOf_midpoint (activeK σ j) hKpos (activeCell σ x j hx)

lemma zeroCellPoint_apply_active {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (x : E d) (hx : x ∈ cube d)
    (j : Fin d) (i : Fin ((activeList σ).length - 1 + 1))
    (hji : zeroCoordEquiv σ hr j = Sum.inr i) :
    (zeroCellPoint σ hr (zeroOuterCellOf σ hr x hx) (zeroInnerCellOf σ hr x hx)).ofLp j =
      activeMidCoord σ x j hx := by
  classical
  have hsymm : (zeroCoordEquiv σ hr).symm (Sum.inr i) = j := by
    rw [← hji]
    exact (zeroCoordEquiv σ hr).symm_apply_apply j
  have hH := coordH_zeroLev σ hr i
  rw [hsymm] at hH
  have hK := activeK_zeroCoord d J σ hr i
  rw [hsymm] at hK
  change (match zeroCoordEquiv σ hr j with
    | Sum.inl _ => (0 : ℝ)
    | Sum.inr i' =>
        if hi : i' = 0 then
          ((zeroInnerCellOf σ hr x hx : ℝ) + (1 / 2 : ℝ)) * Scan.coordH (zeroLev σ hr) 0
        else
          ((zeroOuterCellOf σ hr x hx (Fin.pred i' hi) : ℝ) + (1 / 2 : ℝ)) *
            Scan.coordH (zeroLev σ hr) i') = activeMidCoord σ x j hx
  rw [hji]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceDIte]
    unfold zeroInnerCellOf
    simp only [Fin.val_cast]
    rw [hsymm, hH]
    unfold activeMidCoord
    rw [activeH_eq_inv]
    ring
  · simp only [hi, ↓reduceDIte]
    let q : Fin ((activeList σ).length - 1) := ⟨i.val - 1, by
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hlt := i.isLt
      omega⟩
    have hqsucc : q.succ = i := by
      apply Fin.ext
      dsimp [q]
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      omega
    have hpred : Fin.pred i hi = q := by
      apply Fin.ext
      simp [q, Fin.pred]
    rw [hpred]
    unfold zeroOuterCellOf
    rw [hqsucc]
    simp only [Fin.val_cast]
    rw [hsymm, hH]
    unfold activeMidCoord
    rw [activeH_eq_inv]
    ring

lemma zeroCellPoint_activeCell_eq {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (x : E d) (hx : x ∈ cube d)
    (j : Fin d) (hj : j ∈ activeList σ) :
    activeCell σ (zeroCellPoint σ hr (zeroOuterCellOf σ hr x hx) (zeroInnerCellOf σ hr x hx))
        j (zeroCellPoint_mem_cube σ hr (zeroOuterCellOf σ hr x hx) (zeroInnerCellOf σ hr x hx)) =
      activeCell σ x j hx := by
  classical
  rcases hσ : zeroCoordEquiv σ hr j with p | i
  · exfalso
    have hp := zeroCoordEquiv_symm_inl_apply σ hr p
    have hsymm : (zeroCoordEquiv σ hr).symm (Sum.inl p) = j := by
      rw [← hσ]
      exact (zeroCoordEquiv σ hr).symm_apply_apply j
    rw [hsymm] at hp
    have hmem : j ∈ inactiveList σ := by
      have h := (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ) p).2
      simpa [hp] using h
    exact (not_mem_inactiveList_of_mem_active σ hj) hmem
  · apply activeCell_of_mid σ x j hx
    exact zeroCellPoint_apply_active σ hr x hx j i hσ

lemma zeroCoeff_zeroCellPoint_eq {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (f : E d → ℝ) (x : E d) (hx : x ∈ cube d) :
    zeroCoeff σ ε f
        (zeroCellPoint σ hr (zeroOuterCellOf σ hr x hx) (zeroInnerCellOf σ hr x hx))
        (zeroCellPoint_mem_cube σ hr (zeroOuterCellOf σ hr x hx) (zeroInnerCellOf σ hr x hx)) =
      zeroCoeff σ ε f x hx := by
  classical
  let y := zeroCellPoint σ hr (zeroOuterCellOf σ hr x hx) (zeroInnerCellOf σ hr x hx)
  let hy : y ∈ cube d :=
    zeroCellPoint_mem_cube σ hr (zeroOuterCellOf σ hr x hx) (zeroInnerCellOf σ hr x hx)
  have hy_eq : y = zeroCellPoint σ hr (zeroOuterCellOf σ hr x hx) (zeroInnerCellOf σ hr x hx) := rfl
  rw [deltaList_active_eq_mixed σ f y hy ε, deltaList_active_eq_mixed σ f x hx ε]
  congr 1
  ext k
  let e := activeEquiv σ
  let j := (e k).1
  have hjm : j ∈ activeList σ := by
    simpa [j, e] using activeEquiv_mem σ k
  change (activeMidPoint (activeList σ) σ y hy).ofLp j =
    (activeMidPoint (activeList σ) σ x hx).ofLp j
  simp only [activeMidPoint_apply_mem σ y hy hjm,
    activeMidPoint_apply_mem σ x hx hjm, activeMidCoord]
  rcases hσ : zeroCoordEquiv σ hr j with p | i
  · exfalso
    have hp := zeroCoordEquiv_symm_inl_apply σ hr p
    have hsymm : (zeroCoordEquiv σ hr).symm (Sum.inl p) = j := by
      rw [← hσ]
      exact (zeroCoordEquiv σ hr).symm_apply_apply j
    rw [hsymm] at hp
    have hmem : j ∈ inactiveList σ := by
      have h := (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ) p).2
      simpa [hp] using h
    exact (not_mem_inactiveList_of_mem_active σ hjm) hmem
  · have hmid : y.ofLp j = activeMidCoord σ x j hx :=
      zeroCellPoint_apply_active σ hr x hx j i hσ
    have hcell := activeCell_of_mid σ x j hx y hy hmid
    rw [hcell]

lemma tentV_eq_zero_of_mem_cell_ne {h : ℝ} (hh : 0 < h) {a b : ℕ} {z : ℝ}
    (hz : (a : ℝ) * h ≤ z ∧ z ≤ ((a : ℝ) + 1) * h) (hne : b ≠ a) :
    Scan.tentV h b z = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((b : ℝ) + 1) * h ≤ (a : ℝ) * h := by
      have hnat : b + 1 ≤ a := Nat.succ_le_of_lt hlt
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hh.le
    exact Scan.tentV_eq_zero_of_ge hh.le b (hle.trans hz.1)
  · have hle : ((a : ℝ) + 1) * h ≤ (b : ℝ) * h := by
      have hnat : a + 1 ≤ b := Nat.succ_le_of_lt hgt
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hh.le
    exact Scan.tentV_eq_zero_of_le hh.le b (hz.2.trans hle)

lemma activeCell_spec_mul {d J : ℕ} (σ : Fin d → Option (Fin J)) (x : E d)
    (j : Fin d) (hx : x ∈ cube d) :
    ((activeCell σ x j hx : ℕ) : ℝ) * activeH σ j ≤ x.ofLp j ∧
      x.ofLp j ≤ (((activeCell σ x j hx : ℕ) : ℝ) + 1) * activeH σ j := by
  have hspec := activeCell_spec σ x j hx
  rw [activeH_eq_inv]
  simpa [div_eq_mul_inv] using hspec

noncomputable def zeroCoordActiveEquiv {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    Fin ((activeList σ).length - 1 + 1) ≃ {i : Fin d // i ∈ activeList σ} :=
  (finCongr (Nat.sub_add_cancel hr)).trans
    (nodupFinListEquiv (activeList σ) (activeList_nodup σ))

lemma zeroCoordActiveEquiv_apply {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length)
    (k : Fin ((activeList σ).length - 1 + 1)) :
    (zeroCoordEquiv σ hr).symm (Sum.inr k) = (zeroCoordActiveEquiv σ hr k).1 := by
  classical
  unfold zeroCoordActiveEquiv
  exact zeroCoordEquiv_symm_inr σ hr k

theorem crossDetailValue_zeroScannerCoeff {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hne : σ ≠ fun _ => none)
    (hr : 1 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (x : E d) (hx : x ∈ cube d) :
    Scan.crossDetailValue (zeroLev σ hr)
        (zeroScannerCoeff (s := s) (f := f) σ hr ε)
        (zeroEnvelope s σ hr) (zeroActiveVec σ hr x) =
      (zeroScale s σ)⁻¹ *
        optOpList (activeList σ) σ (boundaryTerm σ ε f) x := by
  classical
  let lev := zeroLev σ hr
  let H := Scan.coordH lev
  let e : Scan.OuterCell lev → Scan.InnerCell lev → ℝ :=
    zeroScannerCoeff (s := s) (f := f) σ hr ε
  let A := zeroEnvelope s σ hr
  let a := zeroOuterCellOf σ hr x hx
  let a0 := zeroInnerCellOf σ hr x hx
  let xa := zeroActiveVec σ hr x
  have hApos : 0 < A := zeroEnvelope_pos σ hr
  have hA0 : 0 ≤ A := hApos.le
  have he : ∀ a b, |e a b| ≤ A := fun a b =>
    zeroScannerCoeff_bound hf hd hs σ hne hr ε a b
  have hx0 : ∀ i, 0 ≤ xa i := fun i => (hx _).1
  have ha : Scan.inOuterCell lev a xa := by
    intro q
    let i : Fin ((activeList σ).length - 1 + 1) := q.succ
    let j := (zeroCoordEquiv σ hr).symm (Sum.inr i)
    have hspec := activeCell_spec_mul σ x j hx
    have hH : Scan.coordH lev i = activeH σ j := by
      simpa [lev, j] using coordH_zeroLev σ hr i
    have hval : (a q).val = (activeCell σ x j hx).val := by
      simp [a, zeroOuterCellOf, i, j, Fin.val_cast]
    have hxa : xa i = x.ofLp j := rfl
    constructor
    · rw [hval, hH, hxa]
      exact hspec.1
    · rw [hval, hH, hxa]
      exact hspec.2
  have hcross := Scan.crossDetailValue_strict lev e he hA0 hApos hx0 a ha
  -- The inner sum selects the cell containing the first active coordinate.
  let i0 : Fin ((activeList σ).length - 1 + 1) := 0
  let j0 := (zeroCoordEquiv σ hr).symm (Sum.inr i0)
  have hH0 : H 0 = activeH σ j0 := by
    simpa [H, lev, i0, j0] using coordH_zeroLev σ hr 0
  have ha0val : (a0 : ℕ) = (activeCell σ x j0 hx : ℕ) := by
    simp [a0, zeroInnerCellOf, i0, j0, Fin.val_cast]
  have hxa0 : xa 0 = x.ofLp j0 := rfl
  have htent0 : Scan.tentV (H 0) a0.val (xa 0) = activeTent σ x j0 hx := by
    unfold activeTent
    rw [hH0, hxa0]
    simp [a0, zeroInnerCellOf, i0, j0, Fin.val_cast]
  have hsum : (∑ b : Scan.InnerCell lev, e a b * Scan.tentV (H 0) b.val (xa 0)) =
      e a a0 * activeTent σ x j0 hx := by
    rw [Finset.sum_eq_single a0]
    · rw [htent0]
    · intro b _ hba
      have hcell := activeCell_spec_mul σ x j0 hx
      have hxcell : ((a0 : ℝ)) * H 0 ≤ xa 0 ∧ xa 0 ≤ ((a0 : ℝ) + 1) * H 0 := by
        rw [hH0, hxa0, ha0val]
        simpa using hcell
      have hzero : Scan.tentV (H 0) b.val (xa 0) = 0 := by
        apply tentV_eq_zero_of_mem_cell_ne (a := a0.val) (Scan.coordH_pos lev 0)
        · simpa [H] using hxcell
        · intro hbval
          apply hba
          apply Fin.ext
          exact hbval
      rw [hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ a0))
  have hsucc : ∀ q : Fin ((activeList σ).length - 1),
      (2 / H q.succ) * Scan.tentV (H q.succ) (a q).val (xa q.succ) =
        (2 / activeH σ ((zeroCoordEquiv σ hr).symm (Sum.inr q.succ))) *
          activeTent σ x ((zeroCoordEquiv σ hr).symm (Sum.inr q.succ)) hx := by
    intro q
    let i : Fin ((activeList σ).length - 1 + 1) := q.succ
    let j := (zeroCoordEquiv σ hr).symm (Sum.inr i)
    have hH : H i = activeH σ j := by
      simpa [H, lev, i, j] using coordH_zeroLev σ hr i
    have hval : (a q).val = (activeCell σ x j hx).val := by
      simp [a, zeroOuterCellOf, i, j, Fin.val_cast]
    have hxa : xa i = x.ofLp j := rfl
    change (2 / H i) * Scan.tentV (H i) (a q).val (xa i) =
      (2 / activeH σ j) * activeTent σ x j hx
    rw [hH, hval, hxa]
    rfl
  have hprodEq :
      (2 / H 0) * (∑ b : Scan.InnerCell lev, e a b * Scan.tentV (H 0) b.val (xa 0)) *
          (∏ q : Fin ((activeList σ).length - 1),
            (2 / H q.succ) * Scan.tentV (H q.succ) (a q).val (xa q.succ)) =
        e a a0 * (∏ i : Fin ((activeList σ).length - 1 + 1),
          (2 / activeH σ ((zeroCoordEquiv σ hr).symm (Sum.inr i))) *
            activeTent σ x ((zeroCoordEquiv σ hr).symm (Sum.inr i)) hx) := by
    rw [Fin.prod_univ_succ]
    rw [hsum]
    have h0fac : (2 / H 0) * (e a a0 * activeTent σ x j0 hx) =
        e a a0 * ((2 / activeH σ j0) * activeTent σ x j0 hx) := by
      rw [hH0]; ring
    rw [h0fac]
    have htail : (∏ q : Fin ((activeList σ).length - 1),
          (2 / H q.succ) * Scan.tentV (H q.succ) (a q).val (xa q.succ)) =
        ∏ q : Fin ((activeList σ).length - 1),
          (2 / activeH σ ((zeroCoordEquiv σ hr).symm (Sum.inr q.succ))) *
            activeTent σ x ((zeroCoordEquiv σ hr).symm (Sum.inr q.succ)) hx := by
      refine Finset.prod_congr rfl ?_
      intro q _
      exact hsucc q
    rw [htail]
    ring
  rw [hcross, hprodEq]
  -- Reindex the product over the active subtype and insert the coefficient.
  let eax := zeroCoordActiveEquiv σ hr
  have hprodSub :
      (∏ i : Fin ((activeList σ).length - 1 + 1),
          (2 / activeH σ ((zeroCoordEquiv σ hr).symm (Sum.inr i))) *
            activeTent σ x ((zeroCoordEquiv σ hr).symm (Sum.inr i)) hx) =
        ∏ i : {i : Fin d // i ∈ activeList σ},
          (2 / activeH σ i.1) * activeTent σ x i.1 hx := by
    rw [← Equiv.prod_comp eax
      (fun i : {i : Fin d // i ∈ activeList σ} =>
        (2 / activeH σ i.1) * activeTent σ x i.1 hx)]
    refine Finset.prod_congr rfl ?_
    intro k _
    rw [zeroCoordActiveEquiv_apply σ hr k]
  rw [hprodSub]
  have heval : e a a0 = zeroCoeff σ ε f x hx / zeroScale s σ := by
    dsimp [e]
    unfold zeroScannerCoeff
    rw [zeroCoeff_zeroCellPoint_eq σ hr ε f x hx]
  rw [heval]
  have hcent := opDeltaList_active_eq_centered (activeList σ) σ (activeList_nodup σ)
    (fun i hi => (List.mem_filter.mp hi).2) (boundaryTerm σ ε f) x hx
  have hzeroCoeff : zeroCoeff σ ε f x hx =
      deltaList (fun i => activeH σ i) (activeList σ) (boundaryTerm σ ε f)
        (activeMidPoint (activeList σ) σ x hx) := rfl
  rw [hzeroCoeff, hcent]
  have hprod27 :
      (∏ i : {i : Fin d // i ∈ activeList σ},
          (2 / activeH σ i.1) * activeTent σ x i.1 hx) =
        (∏ i : {i : Fin d // i ∈ activeList σ}, 2 / activeH σ i.1) *
          ∏ i : {i : Fin d // i ∈ activeList σ}, activeTent σ x i.1 hx := by
    exact Finset.prod_mul_distrib
  rw [hprod27]
  ring

end LipschitzNN
