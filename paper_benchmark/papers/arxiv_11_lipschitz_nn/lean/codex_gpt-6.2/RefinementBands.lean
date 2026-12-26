import EndpointDetail
import Rates

open scoped BigOperators

namespace LipschitzApproximation

def bandGrid {J : ℕ} (j : Fin (J+1)) : ℕ := if j = 0 then 1 else 2^(j.val-1)

theorem bandGrid_pos {J : ℕ} (j : Fin (J+1)) : 0 < bandGrid j := by
  unfold bandGrid
  split <;> positivity

theorem bandGrid_sum (J : ℕ) : ∑ j : Fin (J+1), bandGrid j = 2^J := by
  have hsum (J : ℕ) : 1 + (∑ j ∈ Finset.range J, (2:ℕ)^j) = 2^J := by
    induction J with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; omega
  rw [Fin.sum_univ_succ, ← hsum]
  have he (j : Fin J) : bandGrid j.succ = 2^j.val := by simp [bandGrid]
  rw [show bandGrid (0 : Fin (J+1)) = 1 by simp [bandGrid]]
  have hbound : (∑ j : Fin J, bandGrid j.succ) = _ :=
    (Finset.sum_congr rfl (fun j _ => he j)).trans (Fin.sum_univ_eq_sum_range (fun j => (2:ℕ)^j) J)
  rw [hbound]

noncomputable def bandScale {J : ℕ} (κ : ℝ) (j : Fin (J+1)) : ℝ :=
  (1/(bandGrid j : ℝ))^κ

theorem bandScale_sum_bound {κ : ℝ} (hκ : 0 < κ) (J : ℕ) :
    ∑ j : Fin (J+1), bandScale κ j ≤ 1 + (1-(2:ℝ)^(-κ))⁻¹ := by
  let a := (2:ℝ)^(-κ)
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have halt : a < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hκ)
  have he (j : Fin J) : bandScale κ j.succ = a^j.val := by
    simp only [bandScale, bandGrid, Fin.succ_ne_zero, if_false, Fin.val_succ, Nat.add_sub_cancel,
      Nat.cast_pow, Nat.cast_ofNat]
    have hp : (0:ℝ) ≤ 2 := by norm_num
    calc
      _ = (2:ℝ)^((j.val:ℝ)*(-κ)) := by
        rw [one_div, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast (2:ℝ) j.val, ← Real.rpow_mul hp]
      _ = a^j.val := by
        rw [mul_comm, Real.rpow_mul hp, Real.rpow_natCast]
  rw [Fin.sum_univ_succ]
  rw [show bandScale κ (0 : Fin (J+1)) = 1 by simp [bandScale, bandGrid]]
  apply add_le_add_right
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j => a^j) J]
  have hs := summable_geometric_of_lt_one ha halt
  exact (hs.sum_le_tsum _ (fun j _ => pow_nonneg ha j)).trans_eq
    (tsum_geometric_of_lt_one ha halt)

structure RefinementSplit {d J : ℕ} (σ : Fin d → Fin (J+1)) where
  r : ℕ
  n : ℕ
  axes : Fin r ⊕ Fin n ≃ Fin d
  active : ∀ i, σ (axes (Sum.inl i)) ≠ 0
  inactive : ∀ i, σ (axes (Sum.inr i)) = 0

noncomputable def refinementSplit {d J : ℕ} (σ : Fin d → Fin (J+1)) : RefinementSplit σ := by
  let S := {i : Fin d // σ i ≠ 0}
  let T := {i : Fin d // ¬ σ i ≠ 0}
  let P := ((Fintype.equivFin S).symm.sumCongr (Fintype.equivFin T).symm).trans
    (Equiv.sumCompl (fun i => σ i ≠ 0))
  refine ⟨Fintype.card S, Fintype.card T, P, ?_, ?_⟩
  · intro i
    exact ((Fintype.equivFin S).symm i).2
  · intro i
    exact not_not.mp (((Fintype.equivFin T).symm i).2)

theorem RefinementSplit.r_le {d J : ℕ} {σ : Fin d → Fin (J+1)} (S : RefinementSplit σ) :
    S.r ≤ d := Fintype.card_le_of_injective (fun i => S.axes (Sum.inl i))
      (S.axes.injective.comp Sum.inl_injective) |> fun h => by simpa using h

theorem RefinementSplit.n_le {d J : ℕ} {σ : Fin d → Fin (J+1)} (S : RefinementSplit σ) :
    S.n ≤ d := Fintype.card_le_of_injective (fun i => S.axes (Sum.inr i))
      (S.axes.injective.comp Sum.inr_injective) |> fun h => by simpa using h

theorem axisBand_eq_detail {J : ℕ} {j : Fin (J+1)} (hj : j ≠ 0) (x : ℝ) :
    axisBand J x j = axisDetail (bandGrid j) x := by
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ i => simp [axisBand, bandGrid]

theorem refinementBand_as_endpoints {d J : ℕ} (f : Point d → ℝ) (σ : Fin d → Fin (J+1))
    (S : RefinementSplit σ) {x : Point d} (hx : x ∈ cube d) :
    tensorApply d (fun i => axisBand J (x i) (σ i)) (f ∘ WithLp.toLp 2) =
      ∑ ν : Fin S.n → Fin 2, endpointDetailFunction S.axes ν
        (fun i => bandGrid (σ (S.axes (Sum.inl i)))) f x := by
  rw [← tensorApply_mixed_endpoint_frozen S.axes _ (fun i => bandGrid_pos _) f hx]
  congr 1
  funext i
  obtain ⟨j, rfl⟩ := S.axes.surjective i
  cases j with
  | inl j =>
    simp only [partitionAxes, Equiv.symm_apply_apply, Sum.elim_inl]
    exact axisBand_eq_detail (S.active j) _
  | inr j =>
    simp [partitionAxes, S.inactive j, axisBand]

theorem RefinementSplit.grid_product {d J : ℕ} {σ : Fin d → Fin (J+1)} (S : RefinementSplit σ) :
    (∏ i, bandGrid (σ (S.axes (Sum.inl i)))) = ∏ i, bandGrid (σ i) := by
  conv_rhs => rw [← Equiv.prod_comp S.axes (fun i => bandGrid (σ i))]
  rw [Fintype.prod_sum_type]
  simp [S.inactive, bandGrid]

theorem RefinementSplit.scale_product {d J : ℕ} {σ : Fin d → Fin (J+1)} (S : RefinementSplit σ)
    (κ : ℝ) :
    crossDetailScale (fun i => 1/(bandGrid (σ (S.axes (Sum.inl i))) : ℝ)) κ =
      ∏ i, bandScale κ (σ i) := by
  conv_rhs => rw [← Equiv.prod_comp S.axes (fun i => bandScale κ (σ i))]
  rw [Fintype.prod_sum_type]
  simp [crossDetailScale, bandScale, S.inactive, bandGrid]

end LipschitzApproximation
