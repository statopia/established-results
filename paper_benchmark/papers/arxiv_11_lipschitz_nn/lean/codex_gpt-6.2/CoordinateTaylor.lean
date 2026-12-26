import TaylorRemainder

open scoped BigOperators
open WithLp Set

namespace LipschitzApproximation

noncomputable def coordinateAxis {d : ℕ} (i : Fin d) : Point d := EuclideanSpace.single i 1

theorem sum_coordinateAxis {d : ℕ} (x : Point d) :
    (∑ i, x i • coordinateAxis i) = x := by
  ext j
  change PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin d => ℝ) 2 j
    (∑ i, x i • coordinateAxis i) = x j
  rw [map_sum]
  simp [PiLp.projₗ, coordinateAxis, EuclideanSpace.single_apply, mul_ite]

theorem multilinear_coordinate_expansion {d n : ℕ}
    (F : Point d [×n]→L[ℝ] ℝ) (v : Fin n → Point d) :
    F v = ∑ i : Fin n → Fin d, (∏ j, v j (i j)) * F (fun j => coordinateAxis (i j)) := by
  have hv : v = fun j => ∑ i, v j i • coordinateAxis i :=
    funext fun j => (sum_coordinateAxis (v j)).symm
  calc
    F v = F (fun j => ∑ i, v j i • coordinateAxis i) := congrArg F hv
    _ = ∑ i : Fin n → Fin d, F (fun j => v j (i j) • coordinateAxis (i j)) :=
      F.map_sum _
    _ = _ := by simp only [F.map_smul_univ, smul_eq_mul]

theorem multilinear_coordinate_norm_bound {d n : ℕ}
    (F : Point d [×n]→L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin n → Fin d, |F (fun j => coordinateAxis (i j))| ≤ C) :
    ‖F‖ ≤ (d : ℝ)^n * C := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [multilinear_coordinate_expansion F v, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin n → Fin d, |(∏ j, v j (i j)) * F (fun j => coordinateAxis (i j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n → Fin d, (∏ j, ‖v j‖) * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        (fun j _ => coord_abs_le_norm (v j) (i j))) (h i) (abs_nonneg _) (by positivity)
    _ = _ := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

theorem coordinate_holder_implies_directional_bound {d u : ℕ} {f : Point d → ℝ}
    {θ B : ℝ} (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (h : ∀ a ∈ cube d, ∀ b ∈ cube d, ∀ i : Fin u → Fin d,
      |iteratedFDerivWithin ℝ u f (cube d) a (fun j => coordinateAxis (i j)) -
        iteratedFDerivWithin ℝ u f (cube d) b (fun j => coordinateAxis (i j))| ≤ B * ‖a-b‖^θ)
    {a x : Point d} (ha : a ∈ cube d) (hx : x ∈ cube d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |iteratedFDerivWithin ℝ u f (cube d) (segmentAffine a x t) (fun _ => x-a) -
      iteratedFDerivWithin ℝ u f (cube d) a (fun _ => x-a)| ≤
      (d : ℝ)^u * B * ‖x-a‖^(u+θ : ℝ) := by
  let P := iteratedFDerivWithin ℝ u f (cube d) (segmentAffine a x t) -
    iteratedFDerivWithin ℝ u f (cube d) a
  have he : segmentAffine a x t - a = t • (x-a) := by simp
  have hP : ‖P‖ ≤ (d : ℝ)^u * (B * ‖segmentAffine a x t-a‖^θ) :=
    multilinear_coordinate_norm_bound P (by positivity)
      (fun i => h _ (segmentAffine_mapsTo ha hx ht) a ha i)
  have hd : ‖segmentAffine a x t-a‖ ≤ ‖x-a‖ := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hb : ‖P‖ ≤ (d : ℝ)^u * (B * ‖x-a‖^θ) :=
    hP.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hd hθ) hB) (by positivity))
  calc
    _ = ‖P (fun _ => x-a)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ((d : ℝ)^u * (B * ‖x-a‖^θ)) * ‖x-a‖^u := by
      simpa using P.le_of_opNorm_le hb (fun _ => x-a)
    _ ≤ _ := by
      by_cases hz : x = a
      · subst x
        have heq : 0 ≤ (d : ℝ)^u * B * ‖a-a‖^(u+θ : ℝ) := by positivity
        by_cases hu : u = 0
        · subst u
          simp
        · simpa [zero_pow hu] using heq
      · rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hz)), Real.rpow_natCast]
        ring_nf
        exact le_rfl

end LipschitzApproximation
