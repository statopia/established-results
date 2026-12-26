import MixedDifferenceBound

open Set
open scoped BigOperators

namespace LipschitzApproximation

noncomputable def meshPowerProduct {d : ℕ} (h : Fin d → ℝ) (ζ : ℝ) : ℝ :=
  ∏ j, (h j)^(1/2+ζ : ℝ)

noncomputable def detailEnvelope {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (ζ : ℝ) : ℝ :=
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  Finset.univ.inf' Finset.univ_nonempty (fun j => (2:ℝ)^d * h j * meshPowerProduct h ζ)

theorem detailEnvelope_positive {d : ℕ} (hd : 0 < d) {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) (ζ : ℝ) :
    0 < detailEnvelope hd h ζ := by
  unfold detailEnvelope
  rw [Finset.lt_inf'_iff]
  intro j _
  exact mul_pos (mul_pos (by positivity) (hh j))
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hh i) _)

theorem detailEnvelope_le_each {d : ℕ} (hd : 0 < d) (h : Fin d → ℝ) (ζ : ℝ) (j : Fin d) :
    detailEnvelope hd h ζ ≤ (2:ℝ)^d * h j * meshPowerProduct h ζ :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem holder_mixedDetail_envelope {d : ℕ} (hd : 0 < d) {s ζ : ℝ} {f : Point d → ℝ}
    (hs : 0 < s) (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 1/2)
    (hmargin : (d : ℝ)*(1/2+ζ)+1 < s) (hf : HolderOnCube s 1 f)
    {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) {x : Point d}
    (hx : x ∈ differenceRectangle h (List.ofFn (fun i : Fin d => i))) :
    |mixedDifference h f (List.ofFn (fun i : Fin d => i)) x| ≤ detailEnvelope hd h ζ := by
  unfold detailEnvelope
  apply Finset.le_inf'
  intro j _
  let β (i : Fin d) := (1/2+ζ) + if i = j then 1 else 0
  have hβ (i : Fin d) : β i ∈ Icc (0 : ℝ) 2 := by
    unfold β
    split <;> constructor <;> linarith
  have hsum : ∑ i, β i < s := by
    simp only [β, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith [hmargin]
  have hprod : ∏ i, (h i)^(β i) = h j * meshPowerProduct h ζ := by
    have he₁ (i : Fin d) : h i ^ β i =
        (h i)^(1/2+ζ : ℝ) * (h i)^(if i = j then (1:ℝ) else 0) :=
      Real.rpow_add (hh i) _ _
    simp_rw [he₁]
    rw [Finset.prod_mul_distrib]
    have he (i : Fin d) :
        (h i)^(if i = j then (1:ℝ) else 0) = if i = j then h i else 1 := by
      split <;> simp
    rw [Finset.prod_congr rfl (fun i _ => he i), Finset.prod_ite_eq']
    simpa only [Finset.mem_univ, if_true, meshPowerProduct] using
      mul_comm (meshPowerProduct h ζ) (h j)
  have he := mixedDifference_holder hs zero_le_one hf hh hβ hsum hx
  rw [mul_one, hprod] at he
  simpa only [mul_assoc] using he

theorem detailEnvelope_energy {d : ℕ} (hd : 0 < d) {K : Fin d → ℕ} (hK : ∀ i, 0 < K i)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (j : Fin d) :
    let h (i : Fin d) := 1/(K i : ℝ)
    let B := detailEnvelope hd h ζ
    (∏ i, (K i : ℝ)) * (B / h j)^2 ≤ ((2:ℝ)^d)^2 := by
  dsimp only
  let h (i : Fin d) := 1/(K i : ℝ)
  let B := detailEnvelope hd h ζ
  let P := meshPowerProduct h ζ
  have hK' (i : Fin d) : (0:ℝ) < K i := by exact_mod_cast hK i
  have hh (i : Fin d) : 0 < h i := one_div_pos.mpr (hK' i)
  have hh' (i : Fin d) : h i ≤ 1 := by
    apply div_le_one_of_le₀ _ (hK' i).le
    exact_mod_cast hK i
  have hB : 0 < B := detailEnvelope_positive hd hh ζ
  have he : B / h j ≤ (2:ℝ)^d * P := by
    apply (div_le_iff₀ (hh j)).mpr
    exact (detailEnvelope_le_each hd h ζ j).trans_eq (by ring)
  have hP : (∏ i, (K i : ℝ)) * P^2 ≤ 1 := by
    unfold P meshPowerProduct
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    calc
      _ ≤ ∏ _ : Fin d, (1:ℝ) := by
        apply Finset.prod_le_prod
        · exact fun i _ => mul_nonneg (hK' i).le (sq_nonneg _)
        · intro i _
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hh i).le]
          have hi : (h i)^((1/2+ζ)*(2:ℝ)) ≤ h i := by
            have hb := Real.rpow_le_rpow_of_exponent_ge' (hh i).le (hh' i)
              (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ (1/2+ζ)*2 by linarith)
            simpa only [Real.rpow_one] using hb
          exact (mul_le_mul_of_nonneg_left hi (hK' i).le).trans_eq
            (mul_one_div_cancel (hK' i).ne')
      _ = _ := Finset.prod_const_one
  change (∏ i, (K i : ℝ)) * (B / h j)^2 ≤ _
  calc
    _ ≤ (∏ i, (K i : ℝ)) * ((2:ℝ)^d * P)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hB.le (hh _).le) he _)
        (Finset.prod_nonneg fun i _ => (hK' i).le)
    _ = ((2:ℝ)^d)^2 * ((∏ i, (K i : ℝ)) * P^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hP

theorem detailEnvelope_geometry {d : ℕ} (hd : 0 < d) {h : Fin d → ℝ} (hh : ∀ i, 0 < h i)
    (hh' : ∀ i, h i ≤ 1) {ζ : ℝ} (hζ : 0 ≤ ζ) (j : Fin d) :
    detailEnvelope hd h ζ * (2 / (Real.sqrt (h j) * h j)) ≤ 2 * (2:ℝ)^d := by
  have hP : meshPowerProduct h ζ ≤ Real.sqrt (h j) := by
    rw [Real.sqrt_eq_rpow]
    apply le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge' (hh j).le (hh' j)
      (by norm_num : (0:ℝ) ≤ 1/2) (show (1/2:ℝ) ≤ 1/2+ζ by linarith))
    calc
      _ ≤ ∏ i, (if i = j then (h j)^(1/2+ζ : ℝ) else 1) := by
        apply Finset.prod_le_prod
        · exact fun i _ => Real.rpow_nonneg (hh i).le _
        · intro i _
          by_cases hi : i = j
          · simp [hi]
          · exact (Real.rpow_le_one (hh i).le (hh' i) (by linarith : (0:ℝ) ≤ 1/2+ζ)).trans_eq
              (if_neg hi).symm
      _ = _ := by simp [Finset.prod_ite_eq']
  have hs : 0 < Real.sqrt (h j) := Real.sqrt_pos_of_pos (hh j)
  have hR : 0 ≤ 2 / (Real.sqrt (h j) * h j) := div_nonneg (by norm_num) (mul_nonneg hs.le (hh j).le)
  calc
    _ ≤ ((2:ℝ)^d * h j * meshPowerProduct h ζ) * (2 / (Real.sqrt (h j) * h j)) :=
      mul_le_mul_of_nonneg_right (detailEnvelope_le_each hd h ζ j) hR
    _ ≤ ((2:ℝ)^d * h j * Real.sqrt (h j)) * (2 / (Real.sqrt (h j) * h j)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (mul_nonneg (by positivity) (hh j).le)) hR
    _ = _ := by field_simp [hs.ne', (hh j).ne']

noncomputable def crossDetailScale {d : ℕ} (h : Fin d → ℝ) (κ : ℝ) : ℝ :=
  ∏ i, (h i)^κ

theorem crossDetailScale_pos {d : ℕ} {h : Fin d → ℝ} (hh : ∀ i, 0 < h i) (κ : ℝ) :
    0 < crossDetailScale h κ :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hh i) _

theorem detailEnvelope_div_scale {d : ℕ} (hd : 0 < d) {h : Fin d → ℝ} (hh : ∀ i, 0 < h i)
    (ζ κ : ℝ) :
    detailEnvelope hd h ζ / crossDetailScale h κ ≤ detailEnvelope hd h (ζ-κ) := by
  have hpos := crossDetailScale_pos hh κ
  unfold detailEnvelope
  apply Finset.le_inf'
  intro j _
  apply (div_le_iff₀ hpos).mpr
  have hprod : meshPowerProduct h ζ = meshPowerProduct h (ζ-κ) * crossDetailScale h κ := by
    unfold meshPowerProduct crossDetailScale
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_add (hh i), show (1/2:ℝ)+(ζ-κ)+κ = 1/2+ζ by ring]
  rw [mul_assoc, mul_assoc, ← hprod, ← mul_assoc]
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem detailEnvelope_le_dimensionConstant {d : ℕ} (hd : 0 < d) {h : Fin d → ℝ}
    (hh : ∀ i, 0 ≤ h i) (hh' : ∀ i, h i ≤ 1) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    detailEnvelope hd h ζ ≤ (2:ℝ)^d := by
  let j : Fin d := ⟨0, hd⟩
  have hP : meshPowerProduct h ζ ≤ 1 := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod
      (fun i (_ : i ∈ Finset.univ) => Real.rpow_nonneg (hh i) (1/2+ζ))
      (fun i _ => Real.rpow_le_one (hh i) (hh' i) (by linarith : 0 ≤ (1/2:ℝ)+ζ))
  calc
    _ ≤ (2:ℝ)^d * h j * meshPowerProduct h ζ := detailEnvelope_le_each hd h ζ j
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by positivity) (hh j)) hP |>.trans
      (mul_le_of_le_one_right (by positivity) (hh' j))

end LipschitzApproximation
