import NodalCell
import LowOrderAlgebra
import RefinementBands

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

noncomputable def axisTaylor (K p : ℕ) (x : ℝ) : AxisFunctional :=
  finiteAxis (fun j : Fin (K+1) => hat ((K:ℝ)*x-j.val) * (x-(j.val:ℝ)/K)^p)
    (fun j => (j.val:ℝ)/K)

theorem taylorTerm_tensor {d K : ℕ} (α : MultiIndex d) (f : Point d → ℝ) (x : Point d) :
    taylorTerm K α f x =
      tensorApply d (fun i => axisTaylor K (α i) (x i))
        (fun y => partialWithin α f (toLp 2 y) / (multiFactorial α : ℝ)) := by
  simp only [axisTaylor, tensorApply_finiteAxis, taylorTerm, gridWeight, monomial, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hP : gridPoint j = toLp 2 (fun i => ((j i).val:ℝ)/K) := rfl
  rw [hP]
  let g := toLp 2 (fun i : Fin d => ((j i).val:ℝ)/K)
  let P := ∏ i : Fin d, hat ((K:ℝ)*x i-(j i).val)
  let Q := ∏ i : Fin d, (x i-((j i).val:ℝ)/K)^(α i)
  change partialWithin α f g / multiFactorial α * P * Q =
    (P*Q) * (partialWithin α f g / multiFactorial α)
  ring

theorem axisTaylor_zero (K : ℕ) (x : ℝ) : axisTaylor K 0 x = axisInterpolation K x := by
  ext f
  change (∑ j : Fin (K+1), (hat ((K:ℝ)*x-j.val) * (x-(j.val:ℝ)/K)^0) * f ((j.val:ℝ)/K)) =
    ∑ j : Fin (K+1), f ((j.val:ℝ)/K) * hat ((K:ℝ)*x-j.val)
  simp only [pow_zero, mul_one, mul_comm]

theorem axisTaylor_local {K : ℕ} (hK : 0 < K) (p : ℕ) (k : Fin K) {x : ℝ}
    (hx : x ∈ Icc ((k.val:ℝ)*(1/K)) (((k.val:ℝ)+1)*(1/K))) :
    let h : ℝ := 1/K
    let t := (K:ℝ)*x-k.val
    axisTaylor K p x =
      finiteAxis (fun ν : Fin 2 => h^p * (zeroLevelWeight t ν * (t-(ν.val:ℝ))^p))
        (fun ν => ((k.val:ℝ)+ν.val)*h) := by
  let h : ℝ := 1/K
  let t := (K:ℝ)*x-k.val
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hu : (K:ℝ)*x ∈ Icc (k.val:ℝ) ((k.val:ℝ)+1) := by
    simp only [← div_eq_mul_one_div] at hx
    exact ⟨by rw [mul_comm]; exact (div_le_iff₀ hK').mp hx.1,
      by rw [mul_comm]; exact (le_div_iff₀ hK').mp hx.2⟩
  let a : Fin (K+1) := k.castSucc
  let b : Fin (K+1) := k.succ
  have hab : a ≠ b := fun h => by have he := congrArg Fin.val h; simp [a,b] at he
  have hval₀ : x - (k.val:ℝ)/K = h*(t-(0:ℝ)) := by
    dsimp only [h,t]
    field_simp <;> ring
  have hval₁ : x - ((k.val:ℝ)+1)/K = h*(t-1) := by
    dsimp only [h,t]
    field_simp <;> ring
  ext f
  change (∑ j : Fin (K+1), (hat ((K:ℝ)*x-j.val) * (x-(j.val:ℝ)/K)^p) * f ((j.val:ℝ)/K)) = _
  simp_rw [nodalHat_on_cell hu]
  let L (j : Fin (K+1)) := (if j.val = k.val then 1-t else if j.val = k.val+1 then t else 0) *
    (x-(j.val:ℝ)/K)^p * f ((j.val:ℝ)/K)
  change (∑ j, L j) = _
  have hz (j : Fin (K+1)) (hj₀ : j ≠ a) (hj₁ : j ≠ b) : L j = 0 := by
    have he₀ : j.val ≠ k.val := fun h => hj₀ (Fin.ext h)
    have he₁ : j.val ≠ k.val+1 := fun h => hj₁ (Fin.ext h)
    simp [L, he₀, he₁]
  have hsum : (∑ j, L j) = L a + L b := by
    classical
    rw [← Finset.sum_subset (s₁ := {a,b}) (Finset.subset_univ _)]
    · simp [hab]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hz j hj.1 hj.2
  rw [hsum]
  change L a + L b = ∑ ν : Fin 2, (h^p * (zeroLevelWeight t ν * (t-(ν.val:ℝ))^p)) *
    f (((k.val:ℝ)+ν.val)*h)
  rw [Fin.sum_univ_two]
  simp only [L,a,b,Fin.val_castSucc,Fin.val_succ,if_true,Nat.succ_ne_self,if_false,Nat.cast_add,
    Nat.cast_one,Fin.val_zero,Fin.val_one,Nat.cast_zero,zeroLevelWeight,Matrix.cons_val_zero,
    Matrix.cons_val_one,add_zero,hval₀,hval₁,mul_pow,sub_zero]
  rw [show (k.val:ℝ)/K = (k.val:ℝ)*h by simp [h, div_eq_mul_inv],
    show ((k.val:ℝ)+1)/K = ((k.val:ℝ)+1)*h by simp [h, div_eq_mul_inv]]
  dsimp [h]
  ring

theorem nodalMax_on_cell {K : ℕ} (hK : 0 < K) (k : Fin K) {x : ℝ}
    (hx : x ∈ Icc ((k.val:ℝ)*(1/K)) (((k.val:ℝ)+1)*(1/K))) :
    let t := (K:ℝ)*x-k.val
    nodalMax K x = max t (1-t) := by
  unfold nodalMax
  rw [nodalCellValue_on_cell hK false k hx, nodalCellValue_on_cell hK true k hx]
  rcases (show k.val % 2 = 0 ∨ k.val % 2 = 1 by omega) with h | h
  · simpa [h, mul_comm] using max_comm (1 - ((K:ℝ)*x-k.val)) ((K:ℝ)*x-k.val)
  · simp [h,mul_comm]


theorem cellHat_mul_nodalMax {K : ℕ} (hK : 0 < K) (k : Fin K) {x : ℝ}
    (hx : x ∈ Icc ((k.val:ℝ)*(1/K)) (((k.val:ℝ)+1)*(1/K))) :
    let t := (K:ℝ)*x-k.val
    cellHat (1/K) k.val x * nodalMax K x = 2*t*(1-t) := by
  let t := (K:ℝ)*x-k.val
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hu : (K:ℝ)*x ∈ Icc (k.val:ℝ) ((k.val:ℝ)+1) := by
    simp only [← div_eq_mul_one_div] at hx
    exact ⟨by rw [mul_comm]; exact (div_le_iff₀ hK').mp hx.1,
      by rw [mul_comm]; exact (le_div_iff₀ hK').mp hx.2⟩
  have ht : t ∈ Icc 0 1 := ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add.mpr (by linarith [hu.2])⟩
  change cellHat (1/K) k.val x * nodalMax K x = 2*t*(1-t)
  rw [cellHat_eq_hat hK, nodalMax_on_cell hK k hx]
  change hat (2*(K:ℝ)*x - ((2*k.val+1 : ℕ):ℝ)) * max t (1-t) = _
  rw [show 2*(K:ℝ)*x - ((2*k.val+1 : ℕ):ℝ) = 2*t-1 by dsimp [t]; push_cast; ring]
  have ha : |2*t-1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hat_of_abs_le_one ha]
  rcases le_total t (1-t) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring

noncomputable def nodalPair (K p : ℕ) (η : Fin 2) (x : ℝ) : ℝ :=
  nodalMax K x * parityPairFactor p η (nodalCellValue K false x) (nodalCellValue K true x)

theorem nodalPair_one_even (K : ℕ) (x : ℝ) : nodalPair K 1 0 x = 0 := by
  norm_num [nodalPair, parityPairFactor]

theorem nodalPair_expand (K p : ℕ) (η : Fin 2) (x : ℝ) :
    nodalPair K p η x = 1/2 * ∑ γ : Fin 2,
      (if γ = 0 then (-1:ℝ)^(p+η.val) else 1) *
        (nodalMax K x * (nodalCellValue K (γ ≠ 0) x)^(p-1)) := by
  simp only [Fin.sum_univ_two, nodalPair, parityPairFactor]
  norm_num
  ring

theorem axisTaylor_pair_weight {K p : ℕ} (hK : 0 < K) (hp : 0 < p)
    (k : Fin K) {x : ℝ}
    (hx : x ∈ Icc ((k.val:ℝ)*(1/K)) (((k.val:ℝ)+1)*(1/K))) (ν : Fin 2) :
    let h : ℝ := 1/K
    let t := (K:ℝ)*x-k.val
    h^p * (zeroLevelWeight t ν * (t-(ν.val:ℝ))^p) =
      (h^p/2) * cellHat h k.val x *
        ∑ η : Fin 2, ((-1 : ℝ)^((p+η.val)*k.val)*endpointSign η.val ν) *
          nodalPair K p η x := by
  let h : ℝ := 1/K
  let t := (K:ℝ)*x-k.val
  change h^p * (zeroLevelWeight t ν * (t-(ν.val:ℝ))^p) = _
  have hparity (η : Fin 2) : localPairFactor p η t =
      (-1 : ℝ)^((p+η.val)*k.val) *
        parityPairFactor p η (nodalCellValue K false x) (nodalCellValue K true x) := by
    rw [localPairFactor_parity p η t k.val, nodalCellValue_on_cell hK false k hx,
      nodalCellValue_on_cell hK true k hx]
    rcases (show k.val % 2 = 0 ∨ k.val % 2 = 1 by omega) with hk | hk <;>
      simp [hk, t, mul_comm]
  rw [zeroLevelWeight, endpoint_pairing hp]
  simp_rw [hparity, nodalPair]
  have hpair : cellHat h k.val x * nodalMax K x = 2*t*(1-t) := cellHat_mul_nodalMax hK k hx
  conv_rhs =>
    enter [2, 2, η]
    rw [show ((-1:ℝ)^((p+η.val)*k.val) * endpointSign η.val ν) *
        (nodalMax K x * parityPairFactor p η (nodalCellValue K false x) (nodalCellValue K true x)) =
        nodalMax K x * (endpointSign η.val ν * ((-1:ℝ)^((p+η.val)*k.val) *
          parityPairFactor p η (nodalCellValue K false x) (nodalCellValue K true x))) by ring]
  rw [← Finset.mul_sum]
  let S := ∑ η : Fin 2, endpointSign η.val ν * ((-1:ℝ)^((p+η.val)*k.val) *
    parityPairFactor p η (nodalCellValue K false x) (nodalCellValue K true x))
  change h^p*(t*(1-t)*S) = h^p/2*cellHat h k.val x*(nodalMax K x*S)
  linear_combination -(h^p/2*S)*hpair


def activePairSign (p k : ℕ) (η ν : Fin 2) : ℝ :=
  (-1 : ℝ)^((p+η.val)*k)*endpointSign η.val ν

theorem abs_activePairSign (p k : ℕ) (η ν : Fin 2) : |activePairSign p k η ν| = 1 := by
  simp [activePairSign, endpointSign, abs_mul, abs_pow]

noncomputable def activeCellWeight (K p : ℕ) (x : ℝ) (j : Fin K × Fin 2 × Fin 2) : ℝ :=
  (1/(K:ℝ))^p/2 * cellHat (1/K) j.1.val x *
    (activePairSign p j.1.val j.2.1 j.2.2 * nodalPair K p j.2.1 x)

noncomputable def activeCellSite {K : ℕ} (j : Fin K × Fin 2 × Fin 2) : ℝ :=
  ((j.1.val:ℝ)+j.2.2.val)*(1/K)

theorem axisTaylor_cells {K p : ℕ} (hK : 0 < K) (hp : 0 < p) {x : ℝ} (hx : x ∈ Icc 0 1) :
    axisTaylor K p x = finiteAxis (activeCellWeight K p x) activeCellSite := by
  obtain ⟨k, hk⟩ := uniformCell_exists hK hx
  rw [axisTaylor_local hK p k hk]
  ext f
  let h : ℝ := 1/K
  let t := (K:ℝ)*x-k.val
  change (∑ ν : Fin 2, (h^p*(zeroLevelWeight t ν*(t-(ν.val:ℝ))^p)) *
      f (((k.val:ℝ)+ν.val)*h)) =
    ∑ j : Fin K × Fin 2 × Fin 2, activeCellWeight K p x j * f (activeCellSite j)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ν _
    rw [axisTaylor_pair_weight hK hp k hk ν, Finset.mul_sum, Finset.sum_mul]
    rfl
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro l _
    have hn : j.val ≠ k.val := fun h => hj (Fin.ext h)
    have hz := cellHat_off_cell (by positivity : (0:ℝ) ≤ 1/K) hn hk
    simp only [activeCellWeight, hz, mul_zero, zero_mul]
  · simp

theorem tensorApply_low_active {d q m K : ℕ} {p : Fin q → ℕ}
    (hK : 0 < K) (hp : ∀ i, 0 < p i)
    (e : Fin q ⊕ Fin m ≃ Fin d) (x : Vec d)
    (hx : ∀ j, x j ∈ Icc 0 1)
    (B : Fin m → AxisFunctional) :
    partitionAxes e (fun i => axisTaylor K (p i) (x (e (Sum.inl i)))) B =
      partitionAxes e (fun i => finiteAxis (activeCellWeight K (p i) (x (e (Sum.inl i))))
        activeCellSite) B := by
  unfold partitionAxes
  funext i
  cases h : e.symm i with
  | inl j => exact axisTaylor_cells hK (hp j) (hx _)
  | inr j => rfl

end LipschitzApproximation
