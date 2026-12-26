import WeightedCrossDetail
import LowOrderBounds

open scoped BigOperators

namespace LipschitzApproximation

theorem lowOrderCoefficient_envelope {n q p r K₁ : ℕ} (K : Fin n → ℕ) (K' : Fin p → ℕ)
    (hK₁ : 0 < K₁) (hK' : ∀ j, 0 < K' j)
    (hcount : K₁ * (∏ i, K i) = K₁^q * ∏ j, K' j)
    {κ ζ F a : ℝ} (hκζ : κ ≤ ζ) (hF : 0 ≤ F)
    (ha : let h : ℝ := 1/K₁
      h^((r:ℝ)-1-(q:ℝ)/2) * |a| ≤
        F * ∏ j, (1/(K' j : ℝ))^(1/2+ζ)) :
    let h : ℝ := 1/K₁
    let c := ∏ j, (1/(K' j : ℝ))^κ
    |(h^r/(2:ℝ)^q)*a/c| ≤ weightedEnvelope K₁ K F := by
  let h : ℝ := 1/K₁
  let H (j : Fin p) : ℝ := 1/(K' j : ℝ)
  let c := ∏ j, (H j)^κ
  have hh : 0 < h := one_div_pos.mpr (by exact_mod_cast hK₁)
  have hH (j : Fin p) : 0 < H j := one_div_pos.mpr (by exact_mod_cast hK' j)
  have hH₁ (j : Fin p) : H j ≤ 1 :=
    (div_le_one (by exact_mod_cast hK' j)).mpr (by exact_mod_cast (show 1 ≤ K' j from hK' j))
  have hc : 0 < c := Finset.prod_pos (fun j _ => Real.rpow_pos_of_pos (hH j) _)
  have hP : 0 < (K₁ : ℝ)^q * ∏ j, (K' j : ℝ) :=
    mul_pos (pow_pos (by exact_mod_cast hK₁) _) (Finset.prod_pos fun j _ => by exact_mod_cast hK' j)
  have hcount' : (K₁ : ℝ) * (∏ i, (K i : ℝ)) = (K₁ : ℝ)^q * ∏ j, (K' j : ℝ) := by
    exact_mod_cast hcount
  have hα : |a| * h^r = h^((r:ℝ)-1-(q:ℝ)/2) * |a| * (h*h^((q:ℝ)/2)) := by
    rw [← Real.rpow_natCast, mul_comm (|a|), mul_right_comm, ← mul_assoc (h ^ _) h,
      show h ^ ((r:ℝ)-1-(q:ℝ)/2) * h = h^((r:ℝ)-(q:ℝ)/2) by
        nth_rw 2 [← Real.rpow_one h]
        rw [← Real.rpow_add hh]
        congr 1
        ring,
      ← Real.rpow_add hh]
    ring_nf
  have hdivide :
      (∏ j, (H j)^(1/2+ζ)) / c = ∏ j, (H j)^(1/2+(ζ-κ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Real.rpow_sub (hH j)]
    congr 1
    ring
  have hgeom :
      ∏ j, (H j)^(1/2+(ζ-κ)) ≤ ∏ j, Real.sqrt (H j) := by
    apply Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (hH j).le _)
    intro j _
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge (hH j) (hH₁ j) (by linarith)
  have hE : weightedEnvelope K₁ K F = F * (h*h^((q:ℝ)/2)) * ∏ j, Real.sqrt (H j) := by
    unfold weightedEnvelope
    rw [hcount', Real.sqrt_mul (by positivity), div_eq_mul_inv, mul_inv, Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _)]
    simp_rw [H, one_div, Real.sqrt_inv, Finset.prod_inv_distrib]
    rw [show h^((q:ℝ)/2) = (Real.sqrt ((K₁:ℝ)^q))⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (K₁:ℝ) q, ← Real.rpow_mul (by positivity)]
      dsimp only [h]
      rw [one_div, Real.inv_rpow (by positivity)]
      congr 2
      ring]
    ring
  change |(h^r/(2:ℝ)^q)*a/c| ≤ _
  rw [abs_div, abs_of_pos hc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^r/(2:ℝ)^q), hE]
  have hpow : (1:ℝ) ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  calc
    _ ≤ h^r*|a|/c := by
      apply div_le_div_of_nonneg_right _ hc.le
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hpow) (abs_nonneg _)
    _ ≤ (F * (∏ j, (H j)^(1/2+ζ))) * (h*h^((q:ℝ)/2)) / c := by
      rw [mul_comm (h^r), hα]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) hc.le
    _ = F * (h*h^((q:ℝ)/2)) * ((∏ j, (H j)^(1/2+ζ)) / c) := by ring
    _ ≤ _ := by rw [hdivide]; exact mul_le_mul_of_nonneg_left hgeom (by positivity)

end LipschitzApproximation
