import NodalScan

open scoped BigOperators

namespace LipschitzApproximation

def endpointSign (p : ℕ) (ε : Fin 2) : ℝ :=
  (-1 : ℝ)^(p * ε.val)

noncomputable def localPairFactor (p : ℕ) (η : Fin 2) (t : ℝ) : ℝ :=
  (t^(p-1) + (-1 : ℝ)^(p+η.val) * (1-t)^(p-1))/2

theorem endpoint_pairing {p : ℕ} (hp : 0 < p) (ν : Fin 2) (t : ℝ) :
    (![1-t, t] : Vec 2) ν * (t - (ν.val : ℝ))^p =
      t * (1-t) * ∑ η : Fin 2, endpointSign η.val ν * localPairFactor p η t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  fin_cases ν
  · change (![1-t,t] : Vec 2) (0 : Fin 2) * (t-((0 : Fin 2).val : ℝ))^(n+1) = _
    simp only [Fin.sum_univ_two, endpointSign, localPairFactor, Fin.val_zero, Fin.val_one,
      Nat.mul_zero, pow_zero, one_mul, Nat.add_zero, Nat.succ_sub_one, sub_zero,
      Matrix.cons_val_zero, Nat.cast_zero]
    rw [pow_succ (-1 : ℝ) (n+1), pow_succ t]
    ring
  · change (![1-t,t] : Vec 2) (1 : Fin 2) * (t-((1 : Fin 2).val : ℝ))^(n+1) = _
    simp only [Fin.sum_univ_two, endpointSign, localPairFactor, Fin.val_zero, Fin.val_one,
      Nat.mul_one, pow_zero, pow_one, one_mul, Nat.add_zero, Nat.succ_sub_one,
      Matrix.cons_val_one, Nat.cast_one]
    rw [show t-1 = -(1-t) by ring, neg_pow, pow_succ (1-t),
      pow_succ (-1 : ℝ) (n+1), pow_succ (-1 : ℝ) n]
    rw [Matrix.cons_val_zero]
    ring

theorem localPairFactor_one_zero (t : ℝ) : localPairFactor 1 0 t = 0 := by
  norm_num [localPairFactor]

noncomputable def parityPairFactor (p : ℕ) (η : Fin 2) (v₀ v₁ : ℝ) : ℝ :=
  (v₁^(p-1) + (-1 : ℝ)^(p+η.val) * v₀^(p-1))/2

theorem localPairFactor_parity (p : ℕ) (η : Fin 2) (t : ℝ) (k : ℕ) :
    localPairFactor p η t = (-1 : ℝ)^((p+η.val)*k) *
      parityPairFactor p η (if k % 2 = 0 then 1-t else t) (if k % 2 = 0 then t else 1-t) := by
  have hk : k = 2*(k/2) + k % 2 := (Nat.div_add_mod k 2).symm
  have hp : (-1 : ℝ)^((p+η.val)*k) = (-1 : ℝ)^((p+η.val)*(k%2)) := by
    conv_lhs => rw [hk]
    rw [Nat.mul_add, pow_add, show (p+η.val)*(2*(k/2)) = 2*((p+η.val)*(k/2)) by ring, pow_mul]
    norm_num
  have h₂ : ((-1 : ℝ)^(p+η.val))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [hp]
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h | h
  · simp [h, localPairFactor, parityPairFactor]
  · simp only [h, one_ne_zero, if_false, Nat.mul_one, localPairFactor, parityPairFactor]
    linear_combination -(t^(p-1)/2) * h₂

theorem tensor_endpoint_pairing {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    (t : Vec d) (a : (Fin d → Fin 2) → ℝ) :
    (∑ ν : Fin d → Fin 2, a ν *
      ∏ i, (![1-t i, t i] : Vec 2) (ν i) * (t i - ((ν i).val : ℝ))^(p i)) =
    (∏ i, t i * (1-t i)) *
      ∑ η : Fin d → Fin 2, (∏ i, localPairFactor (p i) (η i) (t i)) *
        ∑ ν : Fin d → Fin 2, a ν * ∏ i, endpointSign (η i).val (ν i) := by
  simp_rw [endpoint_pairing (hp _), Finset.prod_mul_distrib]
  simp_rw [Fintype.prod_sum (κ := fun _ : Fin d => Fin 2)]
  simp_rw [Finset.prod_mul_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Fin 2)))]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.sum_congr rfl
  intro ν _
  ring

end LipschitzApproximation
