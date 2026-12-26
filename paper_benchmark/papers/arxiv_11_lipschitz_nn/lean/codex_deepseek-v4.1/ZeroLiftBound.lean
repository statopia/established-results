import ZeroLiftEval

set_option maxHeartbeats 8000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

namespace Scan

lemma geomB_inv_eq {m : ℕ} (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (geomB lev q)⁻¹ = 2 * ((coordH lev q.succ) ^ (-3 / 2 : ℝ)) := by
  unfold geomB
  have hh : 0 < coordH lev q.succ := coordH_pos lev q.succ
  have hhne : coordH lev q.succ ≠ 0 := ne_of_gt hh
  have hsqrt : Real.sqrt (coordH lev q.succ) = (coordH lev q.succ) ^ (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow _
  calc
    (Real.sqrt (coordH lev q.succ) * (coordH lev q.succ / 2))⁻¹
        = 2 * (Real.sqrt (coordH lev q.succ) * coordH lev q.succ)⁻¹ := by
          field_simp [ne_of_gt hh]
    _ = 2 * (((coordH lev q.succ) ^ (1 / 2 : ℝ)) *
          (coordH lev q.succ) ^ (1 : ℝ))⁻¹ := by
          rw [hsqrt, Real.rpow_one]
    _ = 2 * (((coordH lev q.succ) ^ ((1 / 2 : ℝ) + (1 : ℝ))))⁻¹ := by
          rw [Real.rpow_add hh]
    _ = 2 * ((coordH lev q.succ) ^ (-3 / 2 : ℝ)) := by
          have hexp : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
          rw [hexp, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
            Real.rpow_neg hh.le (3 / 2 : ℝ)]

lemma rpow_prod_mul_inv_three_half_le {n : ℕ} {η hmin : ℝ} (h : Fin n → ℝ)
    (hpos : ∀ i, 0 < h i) (hle1 : ∀ i, h i ≤ 1)
    (hmin_nonneg : 0 ≤ hmin) (hmin_le : ∀ i, hmin ≤ h i)
    (hη0 : 0 < η) (hηhalf : (1 / 2 : ℝ) < η) (i : Fin n) :
    hmin * (∏ j : Fin n, (h j) ^ η) * (h i) ^ (-3 / 2 : ℝ) ≤ 1 := by
  classical
  let hi := h i
  have hhipos : 0 < hi := hpos i
  have hsplit : (∏ j : Fin n, (h j) ^ η) =
      hi ^ η * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ η :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hrest_nonneg : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ η :=
    Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hpos j).le _)
  have hrest_le : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ η) ≤ 1 := by
    refine Finset.prod_le_one (fun j _ => Real.rpow_nonneg (hpos j).le _) ?_
    intro j _
    exact Real.rpow_le_one (hpos j).le (hle1 j) hη0.le
  have hcombine : hi ^ η * hi ^ (-3 / 2 : ℝ) = hi ^ (η - 3 / 2 : ℝ) := by
    rw [← Real.rpow_add hhipos]
    congr 1
    ring
  have hpower : hi ^ (1 : ℝ) * hi ^ (η - 3 / 2 : ℝ) = hi ^ (η - 1 / 2 : ℝ) := by
    rw [← Real.rpow_add hhipos]
    congr 1
    ring
  have hpow_nonneg : 0 ≤ hi ^ (η - 3 / 2 : ℝ) := Real.rpow_nonneg hhipos.le _
  have hinner : hmin * hi ^ (η - 3 / 2 : ℝ) ≤ 1 := by
    have hle1' : hmin * hi ^ (η - 3 / 2 : ℝ) ≤
        hi * hi ^ (η - 3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (hmin_le i) hpow_nonneg
    have hbase : hi ^ (η - 1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hhipos.le (hle1 i) (by linarith)
    calc
      hmin * hi ^ (η - 3 / 2 : ℝ) ≤ hi * hi ^ (η - 3 / 2 : ℝ) := hle1'
      _ = hi ^ (1 : ℝ) * hi ^ (η - 3 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = hi ^ (η - 1 / 2 : ℝ) := hpower
      _ ≤ 1 := hbase
  have hrew : hmin * (∏ j : Fin n, (h j) ^ η) * hi ^ (-3 / 2 : ℝ) =
      (hmin * hi ^ (η - 3 / 2 : ℝ)) *
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ η := by
    rw [hsplit]
    calc
      hmin * (hi ^ η * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ η) *
          hi ^ (-3 / 2 : ℝ)
          = hmin * ((hi ^ η * hi ^ (-3 / 2 : ℝ)) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ η) := by ring
      _ = hmin * (hi ^ (η - 3 / 2 : ℝ) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ η) := by
            rw [hcombine]
      _ = _ := by ring
  rw [hrew]
  exact (mul_le_mul hinner hrest_le hrest_nonneg (by norm_num)).trans (by norm_num)

lemma rpow_prod_sq_inv_three_le {n : ℕ} {η hmin : ℝ} (h : Fin n → ℝ)
    (hpos : ∀ i, 0 < h i) (hle1 : ∀ i, h i ≤ 1)
    (hmin_nonneg : 0 ≤ hmin) (hmin_le : ∀ i, hmin ≤ h i)
    (hηhalf : (1 / 2 : ℝ) < η) (i : Fin n) :
    hmin ^ (2 : ℝ) * (∏ j : Fin n, (h j) ^ (2 * η : ℝ)) *
        (h i) ^ (-3 : ℝ) ≤ 1 := by
  classical
  let β : ℝ := 2 * η
  let hi := h i
  have hhipos : 0 < hi := hpos i
  have hmin0 : 0 ≤ hmin := hmin_nonneg
  have hβ0 : 0 < β - 1 := by dsimp [β]; linarith
  have hsplit : (∏ j : Fin n, (h j) ^ β) =
      hi ^ β * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hrest_nonneg : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β :=
    Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hpos j).le _)
  have hrest_le : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) ≤ 1 := by
    refine Finset.prod_le_one (fun j _ => Real.rpow_nonneg (hpos j).le _) ?_
    intro j _
    exact Real.rpow_le_one (hpos j).le (hle1 j) (by dsimp [β]; linarith)
  have hcombine : hi ^ β * hi ^ (-3 : ℝ) = hi ^ (β - 3) := by
    rw [← Real.rpow_add hhipos]
    have hexp : β + (-3 : ℝ) = β - 3 := by ring
    rw [hexp]
  have hpower : hi ^ (2 : ℝ) * hi ^ (β - 3) = hi ^ (β - 1) := by
    rw [← Real.rpow_add hhipos]
    have hexp : (2 : ℝ) + (β - 3) = β - 1 := by ring
    rw [hexp]
  have hpow_nonneg : 0 ≤ hi ^ (β - 3) := Real.rpow_nonneg hhipos.le _
  have hinner : hmin ^ (2 : ℝ) * hi ^ (β - 3) ≤ 1 := by
    have hmin_sq : hmin ^ (2 : ℝ) ≤ hi ^ (2 : ℝ) :=
      Real.rpow_le_rpow hmin0 (hmin_le i) (by norm_num)
    have hle1' : hmin ^ (2 : ℝ) * hi ^ (β - 3) ≤
        hi ^ (2 : ℝ) * hi ^ (β - 3) :=
      mul_le_mul_of_nonneg_right hmin_sq hpow_nonneg
    have hbase : hi ^ (β - 1) ≤ 1 :=
      Real.rpow_le_one hhipos.le (hle1 i) hβ0.le
    calc
      hmin ^ (2 : ℝ) * hi ^ (β - 3) ≤ hi ^ (2 : ℝ) * hi ^ (β - 3) := hle1'
      _ = hi ^ (β - 1) := hpower
      _ ≤ 1 := hbase
  have hrew : hmin ^ (2 : ℝ) * (∏ j : Fin n, (h j) ^ β) * hi ^ (-3 : ℝ) =
      (hmin ^ (2 : ℝ) * hi ^ (β - 3)) *
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β := by
    rw [hsplit]
    calc
      hmin ^ (2 : ℝ) * (hi ^ β *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) * hi ^ (-3 : ℝ)
          = hmin ^ (2 : ℝ) * ((hi ^ β * hi ^ (-3 : ℝ)) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) := by ring
      _ = hmin ^ (2 : ℝ) * (hi ^ (β - 3) *
              ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) := by
            rw [hcombine]
      _ = _ := by ring
  rw [hrew]
  exact (mul_le_mul hinner hrest_le hrest_nonneg (by norm_num)).trans (by norm_num)

lemma rpow_prod_sq_inv_two_le {n : ℕ} {η hmin : ℝ} (h : Fin n → ℝ)
    (hpos : ∀ i, 0 < h i) (hle1 : ∀ i, h i ≤ 1)
    (hmin_nonneg : 0 ≤ hmin) (hmin_le : ∀ i, hmin ≤ h i)
    (hηhalf : (1 / 2 : ℝ) < η) (i : Fin n) :
    hmin ^ (2 : ℝ) * (∏ j : Fin n, (h j) ^ (2 * η : ℝ)) *
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹) *
        (h i) ^ (-2 : ℝ) ≤ 1 := by
  classical
  let β : ℝ := 2 * η
  let hi := h i
  have hhipos : 0 < hi := hpos i
  have hmin0 : 0 ≤ hmin := hmin_nonneg
  have hβ0 : 0 < β - 1 := by dsimp [β]; linarith
  have hsplit : (∏ j : Fin n, (h j) ^ β) =
      hi ^ β * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hrest_eq : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        (h j) ^ (β - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    calc
      (h j) ^ β * (h j)⁻¹ = (h j) ^ β * (h j) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = (h j) ^ (β + (-1 : ℝ)) := (Real.rpow_add (hpos j) β (-1 : ℝ)).symm
      _ = (h j) ^ (β - 1) := by congr 1
  have hrest_nonneg : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (h j) ^ (β - 1) :=
    Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hpos j).le _)
  have hrest_le : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (h j) ^ (β - 1)) ≤ 1 := by
    refine Finset.prod_le_one (fun j _ => Real.rpow_nonneg (hpos j).le _) ?_
    intro j _
    exact Real.rpow_le_one (hpos j).le (hle1 j) hβ0.le
  have hcombine : hi ^ β * hi ^ (-2 : ℝ) = hi ^ (β - 2) := by
    rw [← Real.rpow_add hhipos]
    have hexp : β + (-2 : ℝ) = β - 2 := by ring
    rw [hexp]
  have hpower : hi ^ (2 : ℝ) * hi ^ (β - 2) = hi ^ β := by
    rw [← Real.rpow_add hhipos]
    have hexp : (2 : ℝ) + (β - 2) = β := by ring
    rw [hexp]
  have hpow_nonneg : 0 ≤ hi ^ (β - 2) := Real.rpow_nonneg hhipos.le _
  have hinner : hmin ^ (2 : ℝ) * hi ^ (β - 2) ≤ 1 := by
    have hmin_sq : hmin ^ (2 : ℝ) ≤ hi ^ (2 : ℝ) :=
      Real.rpow_le_rpow hmin0 (hmin_le i) (by norm_num)
    have hle1' : hmin ^ (2 : ℝ) * hi ^ (β - 2) ≤
        hi ^ (2 : ℝ) * hi ^ (β - 2) :=
      mul_le_mul_of_nonneg_right hmin_sq hpow_nonneg
    have hbase : hi ^ β ≤ 1 :=
      Real.rpow_le_one hhipos.le (hle1 i) (by dsimp [β]; linarith)
    calc
      hmin ^ (2 : ℝ) * hi ^ (β - 2) ≤ hi ^ (2 : ℝ) * hi ^ (β - 2) := hle1'
      _ = hi ^ β := hpower
      _ ≤ 1 := hbase
  have hrew : hmin ^ (2 : ℝ) * (∏ j : Fin n, (h j) ^ β) *
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹) *
        hi ^ (-2 : ℝ) =
      (hmin ^ (2 : ℝ) * hi ^ (β - 2)) *
        ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹)) := by
    rw [hsplit]
    calc
      hmin ^ (2 : ℝ) * (hi ^ β *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹) * hi ^ (-2 : ℝ)
          = hmin ^ (2 : ℝ) * ((hi ^ β * hi ^ (-2 : ℝ)) *
              ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
                (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹))) := by ring
      _ = hmin ^ (2 : ℝ) * (hi ^ (β - 2) *
              ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
                (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹))) := by
            rw [hcombine]
      _ = _ := by ring
  rw [hrew, hrest_eq]
  exact (mul_le_mul hinner hrest_le hrest_nonneg (by norm_num)).trans (by norm_num)


lemma prod_rpow_sq_eq {n : ℕ} (h : Fin n → ℝ) (hpos : ∀ i, 0 < h i) (η : ℝ) :
    (∏ j : Fin n, (h j) ^ η) ^ 2 = ∏ j : Fin n, (h j) ^ (2 * η : ℝ) := by
  classical
  rw [sq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  calc
    (h j) ^ η * (h j) ^ η = (h j) ^ (η + η) := (Real.rpow_add (hpos j) η η).symm
    _ = (h j) ^ (2 * η : ℝ) := by congr 1; ring

lemma zeroEnvelope_sq_eq_coordH {d J : ℕ} (s : ℝ)
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length) :
    (zeroEnvelope s σ hr) ^ 2 =
      ((2 : ℝ) ^ d) ^ 2 * (zeroMinH σ hr) ^ 2 *
        ∏ i : Fin ((activeList σ).length - 1 + 1),
          (Scan.coordH (zeroLev σ hr) i) ^ (2 * zeroEta d s : ℝ) := by
  rw [zeroEnvelope_eq_coordH]
  have hpos : ∀ i : Fin ((activeList σ).length - 1 + 1),
      0 < Scan.coordH (zeroLev σ hr) i := fun i => Scan.coordH_pos _ i
  rw [mul_pow, mul_pow, prod_rpow_sq_eq _ hpos]

lemma pow_two_pow_mul (d : ℕ) : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by
  rw [sq, ← pow_add]
  congr 1
  omega

lemma writeTerm_le {n : ℕ} {η hmin : ℝ} (h : Fin n → ℝ)
    (hpos : ∀ i, 0 < h i) (hle1 : ∀ i, h i ≤ 1)
    (hmin_nonneg : 0 ≤ hmin) (hmin_le : ∀ i, hmin ≤ h i)
    (hηhalf : (1 / 2 : ℝ) < η) (i : Fin n) :
    hmin ^ 2 * (∏ j : Fin n, (h j) ^ (2 * η : ℝ)) *
        (∏ j : Fin n, (h j)⁻¹) * (h i) ^ (-2 : ℝ) ≤ 1 := by
  classical
  let β : ℝ := 2 * η
  let hi := h i
  have hhipos : 0 < hi := hpos i
  have hβ1 : (1 : ℝ) < β := by dsimp [β]; linarith
  have hsplitP : (∏ j : Fin n, (h j) ^ β) =
      hi ^ β * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hsplitI : (∏ j : Fin n, (h j)⁻¹) =
      hi⁻¹ * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹ :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hrestPowInv :
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
        (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹) =
      ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ (β - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    calc
      (h j) ^ β * (h j)⁻¹ = (h j) ^ β * (h j) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = (h j) ^ (β + (-1 : ℝ)) := (Real.rpow_add (hpos j) β (-1 : ℝ)).symm
      _ = (h j) ^ (β - 1) := by congr 1
  have hrest_nonneg : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (h j) ^ (β - 1) :=
    Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hpos j).le _)
  have hrest_le : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (h j) ^ (β - 1)) ≤ 1 := by
    refine Finset.prod_le_one (fun j _ => Real.rpow_nonneg (hpos j).le _) ?_
    intro j _
    exact Real.rpow_le_one (hpos j).le (hle1 j) (by linarith)
  have hcombine : hi ^ β * hi⁻¹ * hi ^ (-2 : ℝ) = hi ^ (β - 3) := by
    calc
      hi ^ β * hi⁻¹ * hi ^ (-2 : ℝ)
          = hi ^ β * hi ^ (-1 : ℝ) * hi ^ (-2 : ℝ) := by rw [Real.rpow_neg_one]
      _ = hi ^ (β + (-1 : ℝ)) * hi ^ (-2 : ℝ) := by rw [← Real.rpow_add hhipos]
      _ = hi ^ (β + (-1 : ℝ) + (-2 : ℝ)) := by rw [← Real.rpow_add hhipos]
      _ = hi ^ (β - 3) := by congr 1; ring
  have hinner : hmin ^ 2 * hi ^ (β - 3) ≤ 1 := by
    have hpow_nonneg : 0 ≤ hi ^ (β - 3) := Real.rpow_nonneg hhipos.le _
    have hmin_sq : hmin ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hmin_nonneg (hmin_le i) 2
    have hle1' : hmin ^ 2 * hi ^ (β - 3) ≤ hi ^ 2 * hi ^ (β - 3) :=
      mul_le_mul_of_nonneg_right hmin_sq hpow_nonneg
    have hpoweq : hi ^ (2 : ℝ) * hi ^ (β - 3) = hi ^ (β - 1) := by
      rw [← Real.rpow_add hhipos]
      have hexp : (2 : ℝ) + (β - 3) = β - 1 := by ring
      rw [hexp]
    have hnat : hi ^ 2 = hi ^ (2 : ℝ) := (Real.rpow_ofNat hi 2).symm
    have hbase : hi ^ (β - 1) ≤ 1 :=
      Real.rpow_le_one hhipos.le (hle1 i) (by linarith)
    calc
      hmin ^ 2 * hi ^ (β - 3) ≤ hi ^ 2 * hi ^ (β - 3) := hle1'
      _ = hi ^ (2 : ℝ) * hi ^ (β - 3) := by rw [hnat]
      _ = hi ^ (β - 1) := hpoweq
      _ ≤ 1 := hbase
  have hrew :
      hmin ^ 2 * (∏ j : Fin n, (h j) ^ (2 * η : ℝ)) *
        (∏ j : Fin n, (h j)⁻¹) * hi ^ (-2 : ℝ) =
      (hmin ^ 2 * hi ^ (β - 3)) *
        ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
          (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹)) := by
    change hmin ^ 2 * (∏ j : Fin n, (h j) ^ β) *
        (∏ j : Fin n, (h j)⁻¹) * hi ^ (-2 : ℝ) = _
    rw [hsplitP, hsplitI]
    calc
      hmin ^ 2 * (hi ^ β * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
          (hi⁻¹ * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹) *
          hi ^ (-2 : ℝ)
          = (hmin ^ 2 * (hi ^ β * hi⁻¹ * hi ^ (-2 : ℝ))) *
              ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
                (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹)) := by ring
      _ = (hmin ^ 2 * hi ^ (β - 3)) *
              ((∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j) ^ β) *
                (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (h j)⁻¹)) := by rw [hcombine]
  rw [hrew, hrestPowInv]
  exact (mul_le_mul hinner hrest_le hrest_nonneg (by norm_num)).trans (by norm_num)


lemma invCoordH_sq_eq_rpow {n : ℕ} (lev : Fin n → ℕ) (i : Fin n) :
    1 / (coordH lev i) ^ 2 = (coordH lev i) ^ (-2 : ℝ) := by
  have hpos := coordH_pos lev i
  calc
    1 / (coordH lev i) ^ 2 = ((coordH lev i) ^ (2 : ℝ))⁻¹ := by
      rw [Real.rpow_ofNat]
      field_simp
    _ = (coordH lev i) ^ (-(2 : ℝ)) := (Real.rpow_neg hpos.le 2).symm
    _ = (coordH lev i) ^ (-2 : ℝ) := by norm_num

lemma zeroEnvelope_sq_eq_pow {d J : ℕ} (s : ℝ)
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length) :
    (zeroEnvelope s σ hr) ^ 2 =
      (2 : ℝ) ^ (2 * d) * (zeroMinH σ hr) ^ 2 *
        ∏ i : Fin ((activeList σ).length - 1 + 1),
          (Scan.coordH (zeroLev σ hr) i) ^ (2 * zeroEta d s : ℝ) := by
  rw [zeroEnvelope_sq_eq_coordH, pow_two_pow_mul]

lemma writeTerm_zero_le {d J : ℕ} {s : ℝ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (i : Fin ((activeList σ).length - 1 + 1)) :
    zeroMinH σ hr ^ 2 *
        (∏ j : Fin ((activeList σ).length - 1 + 1),
          (Scan.coordH (zeroLev σ hr) j) ^ (2 * zeroEta d s : ℝ)) *
        (∏ j : Fin ((activeList σ).length - 1 + 1),
          (Scan.coordH (zeroLev σ hr) j)⁻¹) *
        (Scan.coordH (zeroLev σ hr) i) ^ (-2 : ℝ) ≤ 1 := by
  let h := fun j : Fin ((activeList σ).length - 1 + 1) => Scan.coordH (zeroLev σ hr) j
  have hpos : ∀ j, 0 < h j := fun j => Scan.coordH_pos _ _
  have hle1 : ∀ j, h j ≤ 1 := fun j => Scan.coordH_le_one _ _
  have hmin0 : 0 ≤ zeroMinH σ hr := zeroMinH_nonneg σ hr
  have hminle : ∀ j, zeroMinH σ hr ≤ h j := fun j => zeroMinH_le_coordH σ hr j
  have hηhalf : (1 / 2 : ℝ) < zeroEta d s := zeroEta_gt_half hd hs
  exact writeTerm_le h hpos hle1 hmin0 hminle hηhalf i

lemma writeBudget_zero_le {d J : ℕ} {s : ℝ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    writeBudget (zeroLev σ hr) (zeroEnvelope s σ hr) ≤
      (2 : ℝ) ^ (2 * d) * (4 * (activeList σ).length) := by
  classical
  let r := (activeList σ).length
  let lev := zeroLev σ hr
  let P := ∏ i : Fin (r - 1 + 1), (coordH lev i) ^ (2 * zeroEta d s : ℝ)
  let Q := ∏ i : Fin (r - 1 + 1), (coordH lev i)⁻¹
  let K0 : ℝ := zeroMinH σ hr ^ 2 * P
  let K : ℝ := K0 * Q
  have hA2 : (zeroEnvelope s σ hr) ^ 2 = (2 : ℝ) ^ (2 * d) * K0 := by
    dsimp [K0, P, lev]
    rw [zeroEnvelope_sq_eq_pow]
    ring
  have hterm : ∀ i : Fin (r - 1 + 1), K * (coordH lev i) ^ (-2 : ℝ) ≤ 1 := by
    intro i
    dsimp [K, K0, P, Q, lev]
    exact writeTerm_zero_le σ hr hd hs i
  have hK0 : 0 ≤ K := by
    dsimp [K, K0, P, Q]
    have hp0 : 0 ≤ ∏ i : Fin (r - 1 + 1), (coordH lev i) ^ (2 * zeroEta d s : ℝ) :=
      Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (coordH_pos _ _).le _)
    have hq0 : 0 ≤ ∏ i : Fin (r - 1 + 1), (coordH lev i)⁻¹ :=
      Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (coordH_pos _ _).le)
    have hmin0 : 0 ≤ zeroMinH σ hr := zeroMinH_nonneg σ hr
    positivity
  have hsum_bound : K * (4 * (coordH lev 0) ^ (-2 : ℝ) +
      ∑ q : Fin (r - 1), (coordH lev q.succ) ^ (-2 : ℝ)) ≤ 4 * (r : ℝ) := by
    rw [mul_add, Finset.mul_sum]
    have h0le : K * (coordH lev 0) ^ (-2 : ℝ) ≤ 1 := hterm 0
    have hqle : ∀ q : Fin (r - 1), K * (coordH lev q.succ) ^ (-2 : ℝ) ≤ 1 :=
      fun q => hterm q.succ
    have hsumle : (∑ q : Fin (r - 1), K * (coordH lev q.succ) ^ (-2 : ℝ)) ≤ (r - 1 : ℕ) := by
      calc
        (∑ q : Fin (r - 1), K * (coordH lev q.succ) ^ (-2 : ℝ))
            ≤ ∑ _q : Fin (r - 1), (1 : ℝ) := Finset.sum_le_sum (fun q _ => hqle q)
        _ = ((r - 1 : ℕ) : ℝ) := by simp
    have hr' : 1 ≤ r := hr
    have hrm : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
      have hcast : (((r - 1) + 1 : ℕ) : ℝ) = (r : ℝ) := by congr 1; omega
      rw [← hcast]
      norm_num
    nlinarith
  have hrewrite : writeBudget (zeroLev σ hr) (zeroEnvelope s σ hr) =
      (2 : ℝ) ^ (2 * d) * (K * (4 * (coordH lev 0) ^ (-2 : ℝ) +
        ∑ q : Fin (r - 1), (coordH lev q.succ) ^ (-2 : ℝ))) := by
    unfold writeBudget
    have hprod : (∏ i : Fin ((activeList σ).length - 1 + 1),
        invCoordH (zeroLev σ hr) i) = Q := by
      dsimp [Q, invCoordH, lev]
    have hsum : (4 / (coordH (zeroLev σ hr) 0) ^ 2 +
        ∑ q : Fin ((activeList σ).length - 1),
          1 / (coordH (zeroLev σ hr) q.succ) ^ 2) =
        4 * (coordH (zeroLev σ hr) 0) ^ (-2 : ℝ) +
          ∑ q : Fin ((activeList σ).length - 1),
            (coordH (zeroLev σ hr) q.succ) ^ (-2 : ℝ) := by
      have h0 : 4 / (coordH (zeroLev σ hr) 0) ^ 2 =
          4 * (coordH (zeroLev σ hr) 0) ^ (-2 : ℝ) := by
        have h := invCoordH_sq_eq_rpow (zeroLev σ hr) 0
        calc
          4 / (coordH (zeroLev σ hr) 0) ^ 2
              = 4 * (1 / (coordH (zeroLev σ hr) 0) ^ 2) := by ring
          _ = 4 * (coordH (zeroLev σ hr) 0) ^ (-2 : ℝ) := by rw [h]
      have hq : (∑ q : Fin ((activeList σ).length - 1),
          1 / (coordH (zeroLev σ hr) q.succ) ^ 2) =
          ∑ q : Fin ((activeList σ).length - 1),
            (coordH (zeroLev σ hr) q.succ) ^ (-2 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro q _
        exact invCoordH_sq_eq_rpow (zeroLev σ hr) q.succ
      rw [h0, hq]
    change (zeroEnvelope s σ hr) ^ 2 *
      ((∏ i : Fin (r - 1 + 1), invCoordH (zeroLev σ hr) i) *
        (4 / (coordH (zeroLev σ hr) 0) ^ 2 +
          ∑ q : Fin (r - 1), 1 / (coordH (zeroLev σ hr) q.succ) ^ 2)) = _
    rw [hA2]
    change (2 : ℝ) ^ (2 * d) * K0 *
      ((∏ i : Fin (r - 1 + 1), invCoordH (zeroLev σ hr) i) *
        (4 / (coordH lev 0) ^ 2 +
          ∑ q : Fin (r - 1), 1 / (coordH lev q.succ) ^ 2)) = _
    rw [hsum]
    have hprod' : (∏ i : Fin (r - 1 + 1), invCoordH (zeroLev σ hr) i) = Q := hprod
    rw [hprod']
    dsimp [K, K0]
    ring
  rw [hrewrite]
  have hpow0 : 0 ≤ (2 : ℝ) ^ (2 * d) := by positivity
  calc
    (2 : ℝ) ^ (2 * d) * (K * (4 * (coordH lev 0) ^ (-2 : ℝ) +
        ∑ q : Fin (r - 1), (coordH lev q.succ) ^ (-2 : ℝ)))
        ≤ (2 : ℝ) ^ (2 * d) * (4 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_bound hpow0
    _ = (2 : ℝ) ^ (2 * d) * (4 * (activeList σ).length) := rfl


lemma resetTerm_zero_le {d J : ℕ} {s : ℝ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (q : Fin ((activeList σ).length - 1)) :
    (zeroEnvelope s σ hr) ^ 2 *
        (∏ i : Fin ((activeList σ).length - 1),
          (Scan.coordH (zeroLev σ hr) i.succ)⁻¹) *
        (Scan.coordH (zeroLev σ hr) q.succ) ^ (-2 : ℝ) ≤
      (2 : ℝ) ^ (2 * d) := by
  classical
  let r := (activeList σ).length
  let lev := zeroLev σ hr
  let h := fun i : Fin (r - 1 + 1) => coordH lev i
  have hpos : ∀ i, 0 < h i := fun i => coordH_pos _ _
  have hle1 : ∀ i, h i ≤ 1 := fun i => coordH_le_one _ _
  have hmin0 : 0 ≤ zeroMinH σ hr := zeroMinH_nonneg σ hr
  have hminle : ∀ i, zeroMinH σ hr ≤ h i := fun i => zeroMinH_le_coordH σ hr i
  have hA2 : (zeroEnvelope s σ hr) ^ 2 =
      (2 : ℝ) ^ (2 * d) * (zeroMinH σ hr ^ 2 *
        ∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ)) := by
    dsimp [h, lev]
    rw [zeroEnvelope_sq_eq_pow]
    ring
  have hprod_all : (∏ i : Fin (r - 1 + 1), (h i)⁻¹) =
      (h 0)⁻¹ * ∏ i : Fin (r - 1), (h i.succ)⁻¹ := by
    simpa using (Fin.prod_univ_succ (fun i : Fin (r - 1 + 1) => (h i)⁻¹))
  have htail_nonneg : 0 ≤ ∏ i : Fin (r - 1), (h i.succ)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (hpos i.succ).le)
  have h0inv : 1 ≤ (h 0)⁻¹ := by
    have h0pos : 0 < h 0 := hpos 0
    have h0le : h 0 ≤ 1 := hle1 0
    exact (one_le_inv₀ h0pos).mpr h0le
  have htail_le_all : (∏ i : Fin (r - 1), (h i.succ)⁻¹) ≤
      ∏ i : Fin (r - 1 + 1), (h i)⁻¹ := by
    rw [hprod_all]
    calc
      (∏ i : Fin (r - 1), (h i.succ)⁻¹)
          = 1 * ∏ i : Fin (r - 1), (h i.succ)⁻¹ := by ring
      _ ≤ (h 0)⁻¹ * ∏ i : Fin (r - 1), (h i.succ)⁻¹ := by
            exact mul_le_mul_of_nonneg_right h0inv htail_nonneg
  have hwt : zeroMinH σ hr ^ 2 *
      (∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ)) *
      (∏ i : Fin (r - 1 + 1), (h i)⁻¹) *
      (h q.succ) ^ (-2 : ℝ) ≤ 1 := by
    dsimp [h, lev]
    exact writeTerm_zero_le σ hr hd hs q.succ
  have hsmall : zeroMinH σ hr ^ 2 *
      (∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ)) *
      (∏ i : Fin (r - 1), (h i.succ)⁻¹) *
      (h q.succ) ^ (-2 : ℝ) ≤ 1 := by
    have hpow0 : 0 ≤ ∏ i : Fin (r - 1 + 1),
        (h i) ^ (2 * zeroEta d s : ℝ) :=
      Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hpos i).le _)
    have hterm_nonneg : 0 ≤ (h q.succ) ^ (-2 : ℝ) :=
      Real.rpow_nonneg (hpos q.succ).le _
    have hcommon_nonneg : 0 ≤ zeroMinH σ hr ^ 2 *
        (∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ)) :=
      mul_nonneg (sq_nonneg _) hpow0
    have hmul : (zeroMinH σ hr ^ 2 *
        (∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ))) *
          (∏ i : Fin (r - 1), (h i.succ)⁻¹) ≤
        (zeroMinH σ hr ^ 2 *
          (∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ))) *
          (∏ i : Fin (r - 1 + 1), (h i)⁻¹) :=
      mul_le_mul_of_nonneg_left htail_le_all hcommon_nonneg
    have hmul' := mul_le_mul_of_nonneg_right hmul hterm_nonneg
    have hwt' : (zeroMinH σ hr ^ 2 *
          (∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ))) *
          (∏ i : Fin (r - 1 + 1), (h i)⁻¹) *
          (h q.succ) ^ (-2 : ℝ) ≤ 1 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hwt
    have hsmall' : (zeroMinH σ hr ^ 2 *
          (∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ))) *
          (∏ i : Fin (r - 1), (h i.succ)⁻¹) *
          (h q.succ) ^ (-2 : ℝ) ≤ 1 := by
      exact hmul'.trans hwt'
    simpa [mul_assoc, mul_comm, mul_left_comm] using hsmall'
  have hrew : (zeroEnvelope s σ hr) ^ 2 *
        (∏ i : Fin (r - 1), (coordH lev i.succ)⁻¹) *
        (coordH lev q.succ) ^ (-2 : ℝ) =
      (2 : ℝ) ^ (2 * d) *
        (zeroMinH σ hr ^ 2 *
          (∏ i : Fin (r - 1 + 1), (h i) ^ (2 * zeroEta d s : ℝ)) *
          (∏ i : Fin (r - 1), (h i.succ)⁻¹) *
          (h q.succ) ^ (-2 : ℝ)) := by
    dsimp [h]
    rw [hA2]
    ring
  rw [hrew]
  have hpow0 : 0 ≤ (2 : ℝ) ^ (2 * d) := by positivity
  simpa using mul_le_mul_of_nonneg_left hsmall hpow0

end Scan

lemma resetBudget_zero_le {d J : ℕ} {s : ℝ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    Scan.resetBudget (zeroLev σ hr) (zeroEnvelope s σ hr) ≤
      (2 : ℝ) ^ (2 * d) * ((activeList σ).length - 1 : ℕ) := by
  classical
  let r := (activeList σ).length
  let lev := zeroLev σ hr
  let A := zeroEnvelope s σ hr
  have hEq : Scan.resetBudget lev A =
      ∑ q : Fin (r - 1),
        A ^ 2 * (∏ i : Fin (r - 1), (Scan.coordH lev i.succ)⁻¹) *
          (Scan.coordH lev q.succ) ^ (-2 : ℝ) := by
    unfold Scan.resetBudget
    dsimp [A, lev]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro q _
    simp only [Scan.invCoordH, Scan.invCoordH_sq_eq_rpow]
    ring
  rw [hEq]
  calc
    (∑ q : Fin (r - 1),
        A ^ 2 * (∏ i : Fin (r - 1), (Scan.coordH lev i.succ)⁻¹) *
          (Scan.coordH lev q.succ) ^ (-2 : ℝ))
        ≤ ∑ _q : Fin (r - 1), (2 : ℝ) ^ (2 * d) := by
          refine Finset.sum_le_sum ?_
          intro q _
          exact Scan.resetTerm_zero_le σ hr hd hs q
    _ = (2 : ℝ) ^ (2 * d) * ((r - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp
          ring
    _ = (2 : ℝ) ^ (2 * d) * ((activeList σ).length - 1 : ℕ) := rfl

lemma zeroEnvelope_mul_geomB_inv_le {d J : ℕ} {s : ℝ}
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (q : Fin ((activeList σ).length - 1)) :
    zeroEnvelope s σ hr * (Scan.geomB (zeroLev σ hr) q)⁻¹ ≤
      (2 : ℝ) ^ (d + 1) := by
  classical
  let r := (activeList σ).length
  let n := r - 1 + 1
  let lev := zeroLev σ hr
  let h : Fin n → ℝ := fun i => Scan.coordH lev i
  have hpos : ∀ i, 0 < h i := fun i => Scan.coordH_pos lev i
  have hle1 : ∀ i, h i ≤ 1 := fun i => Scan.coordH_le_one lev i
  have hmin_nonneg : 0 ≤ zeroMinH σ hr := zeroMinH_nonneg σ hr
  have hmin_le : ∀ i, zeroMinH σ hr ≤ h i := fun i => zeroMinH_le_coordH σ hr i
  have hη0 : 0 < zeroEta d s := zeroEta_pos (by omega) hs
  have hηhalf : (1 / 2 : ℝ) < zeroEta d s := zeroEta_gt_half hd hs
  have hterm := Scan.rpow_prod_mul_inv_three_half_le (n := n) (η := zeroEta d s)
    (hmin := zeroMinH σ hr) h hpos hle1 hmin_nonneg hmin_le hη0 hηhalf
    (q.succ : Fin n)
  have hAeq : zeroEnvelope s σ hr =
      (2 : ℝ) ^ d * zeroMinH σ hr * (∏ i : Fin n, (h i) ^ zeroEta d s) := by
    simpa [n, h, lev, mul_assoc] using zeroEnvelope_eq_coordH (d := d) (J := J) s σ hr
  have hgeom : (Scan.geomB lev q)⁻¹ = 2 * (h q.succ) ^ (-3 / 2 : ℝ) := by
    simpa [h, lev] using Scan.geomB_inv_eq lev q
  rw [hAeq, hgeom]
  have hrew :
      (2 : ℝ) ^ d * zeroMinH σ hr * (∏ i : Fin n, (h i) ^ zeroEta d s) *
          (2 * (h q.succ) ^ (-3 / 2 : ℝ)) =
        (2 : ℝ) ^ (d + 1) *
          (zeroMinH σ hr * (∏ i : Fin n, (h i) ^ zeroEta d s) *
            (h q.succ) ^ (-3 / 2 : ℝ)) := by
    rw [pow_succ]
    ring
  rw [hrew]
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := pow_nonneg (by norm_num) _
  simpa using mul_le_mul_of_nonneg_left hterm hpow0

lemma zeroEnvelope_mul_crossNormScale_le {d J : ℕ} {s : ℝ}
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    zeroEnvelope s σ hr *
        Scan.crossNormScale (zeroLev σ hr) (zeroEnvelope s σ hr) ≤
      max ((2 : ℝ) ^ d)
        (max 1 (((activeList σ).length - 1 : ℕ) * (2 : ℝ) ^ (d + 1))) := by
  classical
  let A := zeroEnvelope s σ hr
  let lev := zeroLev σ hr
  have hApos : 0 < A := zeroEnvelope_pos σ hr
  have hsum : A * (∑ q : Fin ((activeList σ).length - 1), (Scan.geomB lev q)⁻¹) ≤
      (((activeList σ).length - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := by
    rw [Finset.mul_sum]
    calc
      (∑ q : Fin ((activeList σ).length - 1),
          A * (Scan.geomB lev q)⁻¹)
          ≤ ∑ _q : Fin ((activeList σ).length - 1), (2 : ℝ) ^ (d + 1) := by
            exact Finset.sum_le_sum (fun q _ => zeroEnvelope_mul_geomB_inv_le σ hr hd hs q)
      _ = (((activeList σ).length - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
  have hmax : A * Scan.crossNormScale lev A =
      max 1 (A * ∑ q : Fin ((activeList σ).length - 1), (Scan.geomB lev q)⁻¹) := by
    unfold Scan.crossNormScale
    rw [mul_max_of_nonneg _ _ hApos.le]
    have hinv : A * A⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hApos)
    rw [hinv]
  rw [hmax]
  apply max_le
  · apply le_trans ?_ (le_max_left _ _)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    exact hpow
  · exact hsum.trans ((le_max_right (1 : ℝ) _).trans (le_max_right _ _))

end LipschitzNN
