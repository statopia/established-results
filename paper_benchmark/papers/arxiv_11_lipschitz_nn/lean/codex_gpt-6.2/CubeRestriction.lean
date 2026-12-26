import TensorDetail

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

private noncomputable def coordinateExtension {n d : ℕ} (e : Fin n ↪ Fin d) :
    Point n →L[ℝ] Point d :=
  matrixCLM (fun j i => if e i = j then 1 else 0)

private theorem coordinateExtension_image {n d : ℕ} (e : Fin n ↪ Fin d) (x : Point n) (i : Fin n) :
    coordinateExtension e x (e i) = x i := by
  change (∑ j, (if e j = e i then (1:ℝ) else 0) * x j) = x i
  simp [ite_mul, e.injective.eq_iff]

private theorem coordinateExtension_off_image {n d : ℕ} (e : Fin n ↪ Fin d) (x : Point n)
    (j : Fin d) (hj : ¬ ∃ i, e i = j) :
    coordinateExtension e x j = 0 := by
  change (∑ i, (if e i = j then (1:ℝ) else 0) * x i) = 0
  apply Finset.sum_eq_zero
  intro i _
  simp [show e i ≠ j from fun he => hj ⟨i, he⟩]

private theorem coordinateExtension_norm {n d : ℕ} (e : Fin n ↪ Fin d) (x : Point n) :
    ‖coordinateExtension e x‖ = ‖x‖ := by
  have hs : ‖coordinateExtension e x‖^2 = ‖x‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image e.injective.injOn]
      simp [coordinateExtension_image]
    · intro j _ hj
      rw [coordinateExtension_off_image e x j (by simpa using hj)]
      simp
  exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hs.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hs.symm.le)

private theorem coordinateExtension_axis {n d : ℕ} (e : Fin n ↪ Fin d) (i : Fin n) :
    coordinateExtension e (coordinateAxis i) = coordinateAxis (e i) := by
  ext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    rw [coordinateExtension_image]
    simp [coordinateAxis, EuclideanSpace.single_apply, e.injective.eq_iff]
  · rw [coordinateExtension_off_image e _ j h]
    simp [coordinateAxis, EuclideanSpace.single_apply, show j ≠ e i from fun he => h ⟨i, he.symm⟩]

noncomputable def frozenCoordinates {n d : ℕ} (e : Fin n ↪ Fin d) (a : Point d) :
    Point n →ᴬ[ℝ] Point d :=
  (coordinateExtension e).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Point n) (toLp 2 fun j => if ∃ i, e i = j then 0 else a j)

theorem frozenCoordinates_image {n d : ℕ} (e : Fin n ↪ Fin d) (a : Point d)
    (x : Point n) (i : Fin n) :
    frozenCoordinates e a x (e i) = x i := by
  change coordinateExtension e x (e i) + (if ∃ j, e j = e i then (0:ℝ) else a (e i)) = _
  simp [coordinateExtension_image]

theorem frozenCoordinates_off_image {n d : ℕ} (e : Fin n ↪ Fin d) (a : Point d)
    (x : Point n) (j : Fin d) (hj : ¬ ∃ i, e i = j) :
    frozenCoordinates e a x j = a j := by
  change coordinateExtension e x j + (if ∃ i, e i = j then (0:ℝ) else a j) = _
  simp [coordinateExtension_off_image e x j hj, hj]

theorem frozenCoordinates_mapsTo {n d : ℕ} (e : Fin n ↪ Fin d) {a : Point d} (ha : a ∈ cube d) :
    MapsTo (frozenCoordinates e a) (cube n) (cube d) := by
  intro x hx j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [frozenCoordinates_image]
    exact hx i
  · rw [frozenCoordinates_off_image e a x j hj]
    exact ha j

theorem frozenCoordinates_norm_sub {n d : ℕ} (e : Fin n ↪ Fin d) (a : Point d)
    (x y : Point n) :
    ‖frozenCoordinates e a x - frozenCoordinates e a y‖ = ‖x-y‖ := by
  have he : frozenCoordinates e a x - frozenCoordinates e a y = coordinateExtension e (x-y) := by
    let b : Point d := toLp 2 fun j => if ∃ i, e i = j then 0 else a j
    change coordinateExtension e x + b - (coordinateExtension e y + b) = _
    rw [map_sub]
    abel
  rw [he, coordinateExtension_norm]

theorem HolderOnCube.freeze {n d : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s B f) (e : Fin n ↪ Fin d) {a : Point d} (ha : a ∈ cube d) :
    HolderOnCube s B (f ∘ frozenCoordinates e a) := by
  let l := frozenCoordinates e a
  let hm := frozenCoordinates_mapsTo e ha
  have ht := ((hf.1.ftaylorSeriesWithin (uniqueDiffOn_cube d)).comp_continuousAffineMap l).mono hm
  have hl (i : Fin n) : l.contLinear (coordinateAxis i) = coordinateAxis (e i) := by
    simpa [l, frozenCoordinates] using coordinateExtension_axis e i
  have he (α : MultiIndex n) (hα : order α ≤ degree s) (x : Point n) (hx : x ∈ cube n) :
      partialWithin α (f ∘ l) x =
        partialWithin (slotCounts (e ∘ coordinateOfSlot α)) f (l x) := by
    unfold partialWithin at ⊢
    rw [← ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hα) (uniqueDiffOn_cube n) hx]
    change iteratedFDerivWithin ℝ (order α) f (cube d) (l x)
      (fun j => l.contLinear (coordinateAxis (coordinateOfSlot α j))) = _
    simp_rw [hl]
    exact coordinate_iteratedFDeriv_is_partial (hf.1.of_le (by exact_mod_cast hα))
      (hm hx) (order_slotCounts _) _ rfl
  refine ⟨ht.contDiffOn, ?_, ?_⟩
  · intro α hα x hx
    rw [he α hα x hx]
    exact hf.2.1 _ (by simpa only [order_slotCounts] using hα) _ (hm hx)
  · intro α hα x hx y hy
    rw [he α hα.le x hx, he α hα.le y hy]
    have hH := hf.2.2 (slotCounts (e ∘ coordinateOfSlot α))
      (by simpa only [order_slotCounts] using hα) _ (hm hx) _ (hm hy)
    rw [frozenCoordinates_norm_sub e a x y] at hH
    exact hH

end LipschitzApproximation
