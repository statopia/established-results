import TaylorSymmetry
import CoordinateTaylor

open scoped BigOperators

namespace LipschitzApproximation

def slotCounts {d n : ℕ} (v : Fin n → Fin d) : MultiIndex d :=
  fun j => (Finset.univ.filter fun i => v i = j).card

@[simp] theorem order_slotCounts {d n : ℕ} (v : Fin n → Fin d) :
    order (slotCounts v) = n := by
  simpa [order, slotCounts] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin d)) v)

private theorem count_ofFn_eq_slotCounts {d n : ℕ} (v : Fin n → Fin d) (j : Fin d) :
    (List.ofFn v).count j = slotCounts v j := by
  induction n with
  | zero => simp [slotCounts]
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => v i.succ)]
    simp only [slotCounts]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    by_cases h : v 0 = j <;> simp [h, add_comm]

private theorem ofFn_coordinateOfSlot {d : ℕ} (α : MultiIndex d) :
    List.ofFn (coordinateOfSlot α) = orderedCoordinates α := by
  apply List.ext_getElem
  · simp [length_orderedCoordinates]
  · intro n hn hm
    simp [coordinateOfSlot]

private theorem count_orderedCoordinates {d : ℕ} (α : MultiIndex d) (j : Fin d) :
    (orderedCoordinates α).count j = α j := by
  have h (l : List (Fin d)) :
      (l.flatMap fun i => List.replicate (α i) i).count j =
        (l.map fun i => if i = j then α i else 0).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.count_append, ih]
      by_cases e : i = j
      · subst i
        simp
      · simp [e, List.count_replicate]
  rw [orderedCoordinates, h, List.map_ofFn, List.sum_ofFn]
  simp

@[simp] theorem slotCounts_coordinateOfSlot {d : ℕ} (α : MultiIndex d) :
    slotCounts (coordinateOfSlot α) = α := by
  funext j
  rw [← count_ofFn_eq_slotCounts, ofFn_coordinateOfSlot, count_orderedCoordinates]

private theorem same_slotCounts_sort {d n : ℕ} {v w : Fin n → Fin d}
    (h : slotCounts v = slotCounts w) : v ∘ Tuple.sort v = w ∘ Tuple.sort w := by
  have hp : List.Perm (List.ofFn v) (List.ofFn w) :=
    List.perm_iff_count.mpr fun j => by rw [count_ofFn_eq_slotCounts, count_ofFn_eq_slotCounts, h]
  apply List.ofFn_injective
  exact (((Tuple.sort v).ofFn_comp_perm v).trans
      (hp.trans ((Tuple.sort w).ofFn_comp_perm w).symm)).eq_of_pairwise'
        (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
        (Tuple.monotone_sort w).sortedLE_ofFn.pairwise

theorem iteratedFDerivWithin_cube_eq_of_slotCounts {d n : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ) f (cube d)) {x : Point d} (hx : x ∈ cube d)
    {v w : Fin n → Fin d} (h : slotCounts v = slotCounts w) :
    iteratedFDerivWithin ℝ n f (cube d) x (coordinateAxis ∘ v) =
      iteratedFDerivWithin ℝ n f (cube d) x (coordinateAxis ∘ w) := by
  rw [← iteratedFDerivWithin_cube_permute n hf x hx (Tuple.sort v) (coordinateAxis ∘ v),
    ← iteratedFDerivWithin_cube_permute n hf x hx (Tuple.sort w) (coordinateAxis ∘ w)]
  exact congrArg (fun p => iteratedFDerivWithin ℝ n f (cube d) x (coordinateAxis ∘ p))
    (same_slotCounts_sort h)

theorem coordinate_iteratedFDeriv_is_partial {d n : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ) f (cube d)) {x : Point d} (hx : x ∈ cube d)
    {α : MultiIndex d} (hα : order α = n) (v : Fin n → Fin d) (hv : slotCounts v = α) :
    iteratedFDerivWithin ℝ n f (cube d) x (coordinateAxis ∘ v) = partialWithin α f x := by
  subst n
  exact iteratedFDerivWithin_cube_eq_of_slotCounts hf hx (by rw [hv, slotCounts_coordinateOfSlot])

theorem HolderOnCube.coordinate_holder {d : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s B f) {x y : Point d} (hx : x ∈ cube d) (hy : y ∈ cube d)
    (v : Fin (degree s) → Fin d) :
    |iteratedFDerivWithin ℝ (degree s) f (cube d) x (coordinateAxis ∘ v) -
      iteratedFDerivWithin ℝ (degree s) f (cube d) y (coordinateAxis ∘ v)|
        ≤ B * ‖x - y‖ ^ (s - degree s : ℝ) := by
  rw [coordinate_iteratedFDeriv_is_partial hf.1 hx (order_slotCounts v) v rfl,
    coordinate_iteratedFDeriv_is_partial hf.1 hy (order_slotCounts v) v rfl]
  exact hf.2.2 _ (order_slotCounts v) x hx y hy

def stepIndex {d : ℕ} (α : MultiIndex d) (i : Fin d) : MultiIndex d :=
  fun j => α j + if i = j then 1 else 0

@[simp] theorem order_stepIndex {d : ℕ} (α : MultiIndex d) (i : Fin d) :
    order (stepIndex α i) = order α + 1 := by
  simp [stepIndex, order, Finset.sum_add_distrib, Finset.sum_ite_eq]

theorem slotCounts_cons {d n : ℕ} (i : Fin d) (v : Fin n → Fin d) :
    slotCounts (Fin.cons i v) = stepIndex (slotCounts v) i := by
  funext j
  unfold stepIndex
  rw [← count_ofFn_eq_slotCounts, ← count_ofFn_eq_slotCounts, List.ofFn_succ, List.count_cons]
  by_cases h : i = j <;> simp [h]

theorem prod_slotCounts {d n : ℕ} {R : Type*} [CommMonoid R]
    (v : Fin n → Fin d) (x : Fin d → R) :
    ∏ i, x (v i) = ∏ j, x j ^ slotCounts v j := by
  simpa only [Finset.prod_const, slotCounts] using
    (Finset.prod_fiberwise' Finset.univ v x).symm

private noncomputable def polynomialIndex {d : ℕ} (α : MultiIndex d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

@[simp] private theorem polynomialIndex_apply {d : ℕ} (α : MultiIndex d) (j : Fin d) :
    polynomialIndex α j = α j :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply α) j

private theorem polynomialIndex_injective {d : ℕ} :
    Function.Injective (polynomialIndex (d := d)) :=
  Finsupp.equivFunOnFinite.symm.injective

private theorem product_variables {d : ℕ} (α : MultiIndex d) :
    ∏ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℕ) ^ α j =
      MvPolynomial.monomial (polynomialIndex α) 1 := by
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
  intro j _ hj
  simp [show α j = 0 by simpa using hj]

theorem card_slotCounts_fiber {d n : ℕ} (α : MultiIndex d) (hα : order α = n) :
    (Finset.univ.filter fun v : Fin n → Fin d => slotCounts v = α).card =
      Nat.multinomial Finset.univ α := by
  classical
  let x (j : Fin d) : MvPolynomial (Fin d) ℕ := MvPolynomial.X j
  have he :
      (∑ j, x j) ^ n = ∑ v : Fin n → Fin d, ∏ i, x (v i) := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin d) (fun _ => x)]
    simp
  have hleft :
      MvPolynomial.coeff (polynomialIndex α) ((∑ j, x j) ^ n) =
        Nat.multinomial Finset.univ α := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    have hcast (m : ℕ) : (m : MvPolynomial (Fin d) ℕ) = MvPolynomial.C m :=
      (map_natCast MvPolynomial.C m).symm
    simp only [x, product_variables, hcast, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, polynomialIndex_injective.eq_iff, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_piAntidiag, show ∑ j, α j = n from hα]
  have hright :
      MvPolynomial.coeff (polynomialIndex α) (∑ v : Fin n → Fin d, ∏ i, x (v i)) =
        (Finset.univ.filter fun v : Fin n → Fin d => slotCounts v = α).card := by
    rw [MvPolynomial.coeff_sum]
    simp only [prod_slotCounts, x, product_variables, MvPolynomial.coeff_monomial,
      polynomialIndex_injective.eq_iff]
    rw [Finset.sum_boole]
    rfl
  rw [← hright, ← he, hleft]

theorem diagonalTerm_eq_sum_partials {d n : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ) f (cube d)) {a : Point d} (ha : a ∈ cube d) (z : Point d) :
    iteratedFDerivWithin ℝ n f (cube d) a (fun _ => z) / (n.factorial : ℝ) =
      ∑ α ∈ (indices d n).filter (fun α => order α = n),
        partialWithin α f a / multiFactorial α * monomial α z := by
  classical
  let G (v : Fin n → Fin d) :=
    (∏ i, z (v i)) * iteratedFDerivWithin ℝ n f (cube d) a (coordinateAxis ∘ v) /
      (n.factorial : ℝ)
  let A := (indices d n).filter (fun α => order α = n)
  have hA (v : Fin n → Fin d) : slotCounts v ∈ A := by
    simp [A]
  rw [multilinear_coordinate_expansion, Finset.sum_div]
  change ∑ v, G v = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := slotCounts) (fun v _ => hA v) G]
  apply Finset.sum_congr rfl
  intro α hα
  have hn : order α = n := (Finset.mem_filter.mp hα).2
  have hv (v : Fin n → Fin d) (hm : v ∈ Finset.univ.filter (fun w => slotCounts w = α)) :
      G v = monomial α z * partialWithin α f a / (n.factorial : ℝ) := by
    have he := (Finset.mem_filter.mp hm).2
    dsimp only [G]
    rw [prod_slotCounts, he, coordinate_iteratedFDeriv_is_partial hf ha hn v he]
    rfl
  rw [Finset.sum_congr rfl hv, Finset.sum_const, card_slotCounts_fiber α hn, nsmul_eq_mul]
  have hfac : (multiFactorial α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) =
      n.factorial := by
    exact_mod_cast (show multiFactorial α * Nat.multinomial Finset.univ α = n.factorial by
      rw [← hn]
      exact Nat.multinomial_spec Finset.univ α)
  have hpos : 0 < multiFactorial α :=
    Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  have hne : (multiFactorial α : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp [hne, show (n.factorial : ℝ) ≠ 0 by positivity]
  linear_combination (monomial α z * partialWithin α f a) * hfac

theorem diagonalTaylor_eq_localTaylor {d K u : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) (hK : 0 < K) (τ : Node d K) (x : Point d) :
    diagonalTaylor u f (gridPoint τ) x = localTaylor u f τ x := by
  unfold diagonalTaylor localTaylor
  rw [← Finset.sum_fiberwise_of_maps_to (g := order)
    (fun α hα => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_indices.mp hα))) _]
  apply Finset.sum_congr rfl
  intro n hn
  have hnu : n ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  rw [diagonalTerm_eq_sum_partials (hf.of_le (by exact_mod_cast hnu)) (gridPoint_mem_cube hK τ)]
  congr 1
  ext α
  simp only [Finset.mem_filter, mem_indices]
  omega

theorem holder_taylorGrid_error {d K : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hs : 0 < s) (hu : 0 < degree s) (hB : 0 ≤ B) (hK : 0 < K) (hf : HolderOnCube s B f)
    {x : Point d} (hx : x ∈ cube d) :
    |f x - taylorGrid K (degree s) f x| ≤
      ((d : ℝ) ^ (degree s) * (Real.sqrt d) ^ s) * B * (K : ℝ) ^ (-s) := by
  apply weightedTaylor_error hK hx
  intro τ hτ
  let a := gridPoint τ
  have ha : a ∈ cube d := gridPoint_mem_cube hK τ
  rw [← diagonalTaylor_eq_localTaylor hf.1 hK τ x]
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      |iteratedFDerivWithin ℝ (degree s) f (cube d) (segmentAffine a x t) (fun _ => x-a) -
        iteratedFDerivWithin ℝ (degree s) f (cube d) a (fun _ => x-a)| ≤
      (d : ℝ) ^ (degree s) * B * ‖x-a‖^s := by
    have he : (degree s : ℝ) + (s - (degree s : ℝ)) = s := by ring
    simpa only [he] using coordinate_holder_implies_directional_bound (degree_fraction hs).1.le hB
      (fun p hp q hq v => hf.coordinate_holder hp hq v) ha hx ht
  have hdiag : |f x - diagonalTaylor (degree s) f a x| ≤
      (d : ℝ) ^ (degree s) * B * ‖x-a‖^s := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
    have hc := hf.1
    rw [hn] at hc hd ⊢
    exact diagonalTaylor_error hc ha hx hd
  refine hdiag.trans ?_
  calc
    _ ≤ (d : ℝ) ^ (degree s) * B * (Real.sqrt d / K) ^ s :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (gridWeight_distance_euclidean hK hτ) hs.le) (by positivity)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
      ring

end LipschitzApproximation
