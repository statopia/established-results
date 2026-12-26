import CrossDetailArray

open scoped BigOperators NNReal

namespace LipschitzApproximation

theorem scannerRow_length {K : ℕ} (δ : ℝ) (c : Fin K → ℝ≥0) :
    (scannerRow δ c).length = K := by simp [scannerRow]

private theorem scannerEnergy_mono {n : ℕ} (h : Vec n) (hh : ∀ i, 0 < h i)
    {a B : ℝ} (ha : 0 ≤ a) (hab : a ≤ B) :
    scannerEnergy h a ≤ scannerEnergy h B := by
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (div_nonneg ha (hh j).le)
    (div_le_div_of_nonneg_right hab (hh j).le) _

theorem rowEnergy_bound {n K : ℕ} {δ B : ℝ} (hδ : 0 < δ) {h : Vec n} (hh : ∀ i, 0 < h i)
    (c : Fin K → ℝ≥0) (hc : ∀ i, (c i : ℝ) * (δ/2) ≤ B) :
    rowEnergy h B (scannerRow δ c) ≤
      (K : ℝ) * (2*B/δ)^2 + ((K : ℝ)+1) * scannerEnergy h B := by
  have hterm (i : Fin K) :
      (c i : ℝ)^2 + scannerEnergy h ((c i : ℝ) * (δ/2)) ≤
        (2*B/δ)^2 + scannerEnergy h B := by
    refine add_le_add ?_ (scannerEnergy_mono h hh (by positivity) (hc i))
    apply pow_le_pow_left₀ (c i).coe_nonneg
    apply (le_div_iff₀ hδ).mpr
    linarith [hc i]
  simp only [rowEnergy, scannerRow, List.map_ofFn, Function.comp_apply, List.sum_ofFn,
    TentStep.energy, gridTentStep]
  refine (add_le_add_right (Finset.sum_le_sum (fun i _ => hterm i)) _).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem crossDetail_scan_energy {n K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁)
    (hK : ∀ i, 0 < K i) {δ B M : ℝ} (hδ : 0 < δ)
    (c : (Fin n → ℕ) → Fin K₁ → ℝ≥0) (hc : ∀ a i, (c a i : ℝ) * (δ/2) ≤ B)
    (hfirst : (K₁ : ℝ) * (∏ i, (K i : ℝ)) * (B/δ)^2 ≤ M)
    (hcoords : ∀ j, (K₁ : ℝ) * (∏ i, (K i : ℝ)) * (B/(1/(K j : ℝ)))^2 ≤ M) :
    ((outerRows K).map (fun a => rowEnergy (fun i => 1/(K i : ℝ)) B (scannerRow δ (c a)))).sum / 2 ≤
      ((n : ℝ)+2)*M := by
  let h (i : Fin n) : ℝ := 1/(K i : ℝ)
  have hh (i : Fin n) : 0 < h i := one_div_pos.mpr (by exact_mod_cast hK i)
  let Q := ∏ i, (K i : ℝ)
  let S := scannerEnergy h B
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hQ : 0 ≤ Q := Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)
  have h1 : (1:ℝ) ≤ K₁ := by exact_mod_cast hK₁
  have hsum : (K₁ : ℝ) * Q * S ≤ (n : ℝ) * M := by
    dsimp only [S, scannerEnergy]
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i _ => hcoords i)).trans_eq (by simp [nsmul_eq_mul])
  have hlen : ((outerRows K).length : ℝ) = Q := by
    rw [outerRows_length, Nat.cast_prod]
  have hlist : ((outerRows K).map (fun a => rowEnergy h B (scannerRow δ (c a)))).sum ≤
      Q * ((K₁ : ℝ) * (2*B/δ)^2 + ((K₁ : ℝ)+1)*S) := by
    have he : ∀ a ∈ outerRows K, rowEnergy h B (scannerRow δ (c a)) ≤
        (K₁ : ℝ)*(2*B/δ)^2 + ((K₁ : ℝ)+1)*S := fun a _ => rowEnergy_bound hδ hh (c a) (hc a)
    have hu := List.sum_le_card_nsmul (l := (outerRows K).map
      (fun a => rowEnergy h B (scannerRow δ (c a)))) (n := (K₁ : ℝ)*(2*B/δ)^2 + ((K₁ : ℝ)+1)*S)
      (fun v hv => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv; exact he a ha)
    simpa only [List.length_map, nsmul_eq_mul, hlen, mul_add] using hu
  have hS' : Q * S ≤ (K₁ : ℝ) * Q * S := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hQ hS) h1
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine hlist.trans ?_
  linear_combination 4*hfirst + 2*hsum + hS'

theorem crossDetail_scan_depth {n K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁)
    (hK : ∀ i, 0 < K i) :
    ((outerRows K).map (fun _ => 2 * (K₁+1))).sum + ∑ i, 2*K i ≤
      (4+2*n) * (K₁ * ∏ i, K i) := by
  classical
  have hsum : (∑ i, 2*K i) ≤ (2*n) * ∏ i, K i := by
    calc
      _ ≤ ∑ _ : Fin n, 2 * ∏ i, K i := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_left 2
          (Finset.single_le_prod' (fun j _ => hK j) (Finset.mem_univ i))
      _ = _ := by simp; ring
  change ((outerRows K).map (Function.const _ (2*(K₁+1)))).sum + ∑ i, 2*K i ≤ _
  rw [List.map_const, List.sum_const_nat, outerRows_length]
  calc
    _ ≤ (∏ i, K i) * (4*K₁) + (2*n) * (K₁ * ∏ i, K i) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (by omega : 2*(K₁+1) ≤ 4*K₁))
      (hsum.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hK₁)))
    _ = _ := by ring

end LipschitzApproximation
