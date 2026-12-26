import LowOrderShape

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

structure GroupedTaylorAxes (d q p m : ℕ) where
  inactiveCount : ℕ
  outer : Fin (q+1) ⊕ Fin inactiveCount ≃ Fin d
  inner : Fin p ⊕ Fin m ≃ Fin inactiveCount

def GroupedTaylorAxes.active {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) (i : Fin (q+1)) : Fin d :=
  E.outer (Sum.inl i)

def GroupedTaylorAxes.detail {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) : Fin p ↪ Fin d :=
  ⟨fun j => E.outer (Sum.inr (E.inner (Sum.inl j))),
    E.outer.injective.comp (Sum.inr_injective.comp (E.inner.injective.comp Sum.inl_injective))⟩

def GroupedTaylorAxes.endpoint {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) (j : Fin m) : Fin d :=
  E.outer (Sum.inr (E.inner (Sum.inr j)))

noncomputable def GroupedTaylorAxes.corner {d q p m K : ℕ} (E : GroupedTaylorAxes d q p m)
    (k : Fin (q+1) → Fin K) (ν : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) : Point d :=
  toLp 2 (mergeCoordinates E.outer (fun i => (((k i).val:ℝ)+(ν i).val)*(1/K))
    (mergeCoordinates E.inner 0 (fun i => (ε i).val)))

theorem GroupedTaylorAxes.corner_mem {d q p m K : ℕ} (E : GroupedTaylorAxes d q p m)
    (hK : 0 < K) (k : Fin (q+1) → Fin K) (ν : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) :
    E.corner k ν ε ∈ cube d := by
  intro i
  obtain ⟨j,rfl⟩ := E.outer.surjective i
  cases j with
  | inl j =>
    change mergeCoordinates E.outer _ _ (E.outer (Sum.inl j)) ∈ _
    rw [mergeCoordinates_inl]
    have hj : (k j).val+(ν j).val ≤ K := by have := (ν j).isLt; have := (k j).isLt; omega
    refine ⟨by positivity, ?_⟩
    rw [← div_eq_mul_one_div]
    exact (div_le_one (by exact_mod_cast hK)).mpr (by exact_mod_cast hj)
  | inr j =>
    obtain ⟨j,rfl⟩ := E.inner.surjective j
    change mergeCoordinates E.outer _ _ (E.outer (Sum.inr (E.inner j))) ∈ _
    rw [mergeCoordinates_inr]
    cases j with
    | inl j => rw [mergeCoordinates_inl]; simp
    | inr j =>
      rw [mergeCoordinates_inr]
      exact ⟨by positivity, by exact_mod_cast (show (ε j).val ≤ 1 from Nat.le_of_lt_succ (ε j).isLt)⟩

noncomputable def detailCoefficient {d q p m K : ℕ} (E : GroupedTaylorAxes d q p m)
    (α : MultiIndex d) (f : Point d → ℝ) (k : Fin (q+1) → Fin K)
    (η : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) (G : Fin p → ℕ)
    (b : ∀ j, Fin (G j)) : ℝ :=
  mixedDifference (fun j => 1/(G j : ℝ))
    (inactiveCoefficient E.detail (fun ν => E.corner k ν ε)
      (fun ν => ∏ i, activePairSign (α (E.active i)) (k i).val (η i) (ν i)) α f)
    (List.ofFn fun i : Fin p => i)
    (toLp 2 (fun j => (((b j).val:ℝ)+1/2)*(1/(G j : ℝ))))

theorem midpointGrid_mem_rectangle {p : ℕ} {G : Fin p → ℕ} (hG : ∀ i, 0 < G i)
    (b : ∀ j, Fin (G j)) :
    (toLp 2 (fun j => (((b j).val:ℝ)+1/2)*(1/(G j : ℝ)))) ∈
      differenceRectangle (fun j => 1/(G j : ℝ)) (List.ofFn fun i : Fin p => i) := by
  have hpos (j : Fin p) : (0:ℝ) < 1/G j := by positivity [hG j]
  have hbound (j : Fin p) :
      (1/(G j:ℝ))/2 ≤ (((b j).val:ℝ)+1/2)*(1/(G j : ℝ)) ∧
      (((b j).val:ℝ)+1/2)*(1/(G j : ℝ)) + (1/(G j:ℝ))/2 ≤ 1 := by
    have hc : ((b j).val:ℝ)+1 ≤ G j := by exact_mod_cast (b j).isLt
    have he : (G j : ℝ)*(1/(G j : ℝ)) = 1 := by
      field_simp [show (G j:ℝ) ≠ 0 by exact_mod_cast (hG j).ne']
    have h0 : (0:ℝ) ≤ (b j).val := by positivity
    constructor
    · nlinarith [mul_nonneg h0 (hpos j).le]
    · nlinarith [mul_le_mul_of_nonneg_right hc (hpos j).le]
  exact ⟨fun j => ⟨by linarith [(hbound j).1,(hpos j).le], by linarith [(hbound j).2,(hpos j).le]⟩,
    fun j _ => hbound j⟩

theorem detailCoefficient_weighted_ge_two {d q p m K : ℕ}
    (E : GroupedTaylorAxes d q p m) (hK : 0 < K)
    {s : ℝ} {f : Point d → ℝ} (hf : HolderOnCube s 1 f)
    (α : MultiIndex d) (hα : order α ≤ degree s) (hαs : (order α:ℝ) < s)
    (hr : 2 ≤ order α) (hq : q+1 ≤ order α)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1/4)
    (hmargin : 1 + ((q+1:ℕ):ℝ)/2 + (p:ℝ)*(1/2+ζ) < s)
    (k : Fin (q+1) → Fin K) (η : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2)
    (G : Fin p → ℕ) (hG : ∀ i, 0 < G i) (hGK : ∀ i, G i ≤ K) (b : ∀ j, Fin (G j)) :
    (1/(K:ℝ))^((order α:ℝ)-1-((q+1:ℕ):ℝ)/2) *
      |detailCoefficient E α f k η ε G b| ≤ (2:ℝ)^((q+1)+p) * ∏ j, (1/(G j:ℝ))^(1/2+ζ) := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  exact lowOrder_weighted_coefficient E.detail (fun ν => E.corner_mem hK k ν ε)
    (sgn := fun ν => ∏ i, activePairSign (α (E.active i)) (k i).val (η i) (ν i))
    (fun ν => by simp [Finset.abs_prod, abs_activePairSign]) hα hf hr hq hαs
    (one_div_pos.mpr hK') ((div_le_one hK').mpr (by exact_mod_cast hK))
    hζ hζ₁ hmargin (fun j => one_div_le_one_div_of_le
      (by exact_mod_cast hG j) (by exact_mod_cast hGK j)) (midpointGrid_mem_rectangle hG b)


private theorem mixedDifference_sub {d : ℕ} (h : Fin d → ℝ) (f g : Point d → ℝ)
    (L : List (Fin d)) (z : Point d) :
    mixedDifference h (fun x => f x-g x) L z = mixedDifference h f L z-mixedDifference h g L z := by
  induction L generalizing z with
  | nil => rfl
  | cons i L ih =>
    simp only [mixedDifference, ih]
    ring

private theorem first_corner_shift {d p m K : ℕ} (E : GroupedTaylorAxes d 0 p m)
    (k : Fin 1 → Fin K) (ε : Fin m → Fin 2) :
    E.corner k 1 ε = shiftCoordinate (E.corner k 0 ε) (E.active 0) (1/K) := by
  ext i
  rw [shiftCoordinate_at]
  obtain ⟨j,rfl⟩ := E.outer.surjective i
  cases j with
  | inl j =>
    fin_cases j
    change mergeCoordinates E.outer _ _ (E.outer (Sum.inl 0)) =
      mergeCoordinates E.outer _ _ (E.outer (Sum.inl 0)) +
        (if E.outer (Sum.inl 0) = E.active 0 then _ else _)
    rw [mergeCoordinates_inl, mergeCoordinates_inl, if_pos (show E.outer (Sum.inl 0) = E.active 0 from rfl)]
    simp only [Pi.one_apply, Pi.zero_apply, Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero,
      add_zero, add_mul, one_mul]
  | inr j =>
    have hne : E.outer (Sum.inr j) ≠ E.active 0 :=
      fun h => Sum.inr_ne_inl (E.outer.injective h)
    change mergeCoordinates E.outer _ _ (E.outer (Sum.inr j)) =
      mergeCoordinates E.outer _ _ (E.outer (Sum.inr j)) +
        (if E.outer (Sum.inr j) = E.active 0 then _ else _)
    rw [mergeCoordinates_inr, mergeCoordinates_inr, if_neg hne, add_zero]

private theorem GroupedTaylorAxes.detail_ne_active {d q p m : ℕ}
    (E : GroupedTaylorAxes d q p m) (i : Fin p) (j : Fin (q+1)) : E.detail i ≠ E.active j :=
  fun h => Sum.inr_ne_inl (E.outer.injective h)

private theorem frozenCoordinates_shift_anchor {d p : ℕ} (e : Fin p ↪ Fin d) {i : Fin d}
    (hi : ∀ j, e j ≠ i) (x : Point d) (z : Point p) (t : ℝ) :
    frozenCoordinates e (shiftCoordinate x i t) z = shiftCoordinate (frozenCoordinates e x z) i t := by
  ext j
  rw [shiftCoordinate_at]
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := hj
    rw [frozenCoordinates_image, frozenCoordinates_image, if_neg (hi k), add_zero]
  · rw [frozenCoordinates_off_image e _ _ _ hj, frozenCoordinates_off_image e _ _ _ hj,
      shiftCoordinate_at]

private theorem first_coefficient_eval {d p m K : ℕ} (E : GroupedTaylorAxes d 0 p m)
    (α : MultiIndex d) (hα : order α = 1) (ha : α (E.active 0) = 1)
    (f : Point d → ℝ) (k : Fin 1 → Fin K) (ε : Fin m → Fin 2) (z : Point p) :
    inactiveCoefficient E.detail (fun ν => E.corner k ν ε)
      (fun ν => ∏ i, activePairSign (α (E.active i)) (k i).val ((1 : Fin 1 → Fin 2) i) (ν i)) α f z =
      partialWithin α f (frozenCoordinates E.detail (E.corner k 0 ε) z) -
      partialWithin α f (shiftCoordinate (frozenCoordinates E.detail (E.corner k 0 ε) z)
        (E.active 0) (1/K)) := by
  have hfac : multiFactorial α = 1 := by
    apply Finset.prod_eq_one
    intro j _
    have hj : α j ≤ 1 := hα ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j)
    interval_cases h : α j <;> rfl
  let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique _ _
  let F (ν : Fin 1 → Fin 2) :=
    ((∏ i, activePairSign (α (E.active i)) (k i).val ((1 : Fin 1 → Fin 2) i) (ν i)) /
      (multiFactorial α : ℝ)) * partialWithin α f (frozenCoordinates E.detail (E.corner k ν ε) z)
  let U (j : Fin 2) := F (fun _ => j)
  have he : (∑ ν, F ν) = ∑ j, U j := by
    apply Fintype.sum_equiv e
    intro ν
    change F ν = F (fun _ => ν 0)
    congr
    funext i
    fin_cases i
    rfl
  change (∑ ν, F ν) = _
  have hsign (ν : Fin 1 → Fin 2) : (∏ i : Fin 1, activePairSign (α (E.active i)) (k i).val
      ((1 : Fin 1 → Fin 2) i) (ν i)) = endpointSign 1 (ν 0) := by
    rw [Fin.prod_univ_one, ha]
    change (-1:ℝ)^((1+1)*(k 0).val)*endpointSign 1 (ν 0) = _
    rw [pow_mul]
    norm_num
  have heval (j : Fin 2) : U j = endpointSign 1 j *
      partialWithin α f (frozenCoordinates E.detail (E.corner k (fun _ => j) ε) z) := by
    unfold U F
    rw [hsign, hfac, Nat.cast_one, div_one]
  rw [he, Fin.sum_univ_two, heval, heval]
  norm_num [endpointSign]
  change partialWithin α f (frozenCoordinates E.detail (E.corner k 0 ε) z) -
    partialWithin α f (frozenCoordinates E.detail (E.corner k 1 ε) z) = _
  rw [first_corner_shift, frozenCoordinates_shift_anchor E.detail (fun j => E.detail_ne_active j 0)]
  simp only [one_div]

theorem detailCoefficient_weighted_first {d p m K : ℕ}
    (E : GroupedTaylorAxes d 0 p m) (hK : 0 < K)
    {s : ℝ} {f : Point d → ℝ} (hf : HolderOnCube s 1 f) (hs : 3/2 < s)
    (α : MultiIndex d) (hα : order α = 1) (ha : α (E.active 0) = 1)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1/4)
    (hmargin : 1+1/2+(p:ℝ)*(1/2+ζ) < s)
    (k : Fin 1 → Fin K) (ε : Fin m → Fin 2)
    (G : Fin p → ℕ) (hG : ∀ i, 0 < G i) (hGK : ∀ i, G i ≤ K) (b : ∀ j, Fin (G j)) :
    (1/(K:ℝ))^(-(1/2:ℝ)) * |detailCoefficient E α f k 1 ε G b| ≤
      (2:ℝ)^p * ∏ j, (1/(G j:ℝ))^(1/2+ζ) := by
  classical
  let h : ℝ := 1/K
  let H₀ (j : Fin p) := 1/(G j : ℝ)
  let H := Function.extend E.detail H₀ (fun _ => (1:ℝ))
  have hH (j : Fin p) : H (E.detail j) = H₀ j :=
    E.detail.injective.extend_apply _ _ _
  let a := E.corner k 0 ε
  let z := toLp 2 (fun j => (((b j).val:ℝ)+1/2)*(1/(G j:ℝ)))
  let y := frozenCoordinates E.detail a z
  have hh₀ : (0:ℝ) < K := by exact_mod_cast hK
  have hh : 0 < h := one_div_pos.mpr hh₀
  have hh₁ : h ≤ 1 := (div_le_one hh₀).mpr (by exact_mod_cast hK)
  have hz := midpointGrid_mem_rectangle hG b
  have hy : y ∈ differenceRectangle H (List.ofFn fun j => E.detail j) := by
    refine ⟨frozenCoordinates_mapsTo E.detail (E.corner_mem hK k 0 ε) hz.1, ?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    rw [hH, frozenCoordinates_image]
    exact hz.2 i (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hcell : y (E.active 0)+h ≤ 1 := by
    rw [frozenCoordinates_off_image]
    · change mergeCoordinates E.outer _ _ (E.outer (Sum.inl 0)) + h ≤ 1
      rw [mergeCoordinates_inl]
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, add_zero]
      have hc : ((k 0).val:ℝ)+1 ≤ K := by exact_mod_cast (k 0).isLt
      rw [show ((k 0).val:ℝ)*(1/K)+h = (((k 0).val:ℝ)+1)/K by unfold h; ring]
      exact (div_le_one hh₀).mpr hc
    · intro hn
      obtain ⟨i,hi⟩ := hn
      exact E.detail_ne_active i 0 hi
  have he : detailCoefficient E α f k 1 ε G b =
      mixedDifference H (partialWithin α f) (List.ofFn fun j => E.detail j) y -
      mixedDifference H (partialWithin α f) (List.ofFn fun j => E.detail j)
        (shiftCoordinate y (E.active 0) h) := by
    unfold detailCoefficient
    have hfe : (inactiveCoefficient E.detail (fun ν => E.corner k ν ε)
        (fun ν => ∏ i, activePairSign (α (E.active i)) (k i).val ((1 : Fin 1 → Fin 2) i) (ν i)) α f) =
        (fun z => partialWithin α f (frozenCoordinates E.detail (E.corner k 0 ε) z) -
          partialWithin α f (shiftCoordinate (frozenCoordinates E.detail (E.corner k 0 ε) z)
            (E.active 0) (1/K))) :=
      funext (first_coefficient_eval E α hα ha f k ε)
    rw [hfe, mixedDifference_sub]
    have hHe : H ∘ E.detail = H₀ := funext hH
    simp_rw [← frozenCoordinates_shift_anchor E.detail (fun j => E.detail_ne_active j 0),
      ← first_corner_shift E k ε]
    change mixedDifference H₀ (partialWithin α f ∘ frozenCoordinates E.detail a)
        (List.ofFn fun j => j) z -
      mixedDifference H₀ (partialWithin α f ∘ frozenCoordinates E.detail (E.corner k 1 ε))
        (List.ofFn fun j => j) z = _
    rw [← hHe, mixedDifference_freeze, mixedDifference_freeze, List.map_ofFn]
    rw [first_corner_shift, frozenCoordinates_shift_anchor E.detail (fun j => E.detail_ne_active j 0)]
    rfl
  rw [he]
  by_cases hp : p = 0
  · subst p
    simp only [List.ofFn_zero, mixedDifference, pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have hI := partial_shift_increment (by linarith : 0 < s) zero_le_one hf (α := α)
      (p := 1/2) (by norm_num) (by norm_num) (by rw [hα, Nat.cast_one]; linarith)
      hy.1 (E.active 0) (a := 0) (b := h) (by simpa using (hy.1 (E.active 0)).1)
      hcell hh.le
    rw [sub_zero, shiftCoordinate_zero, one_mul, abs_sub_comm] at hI
    refine (mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hh.le _)).trans ?_
    rw [← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero]
  · have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
    have hpζ := mul_nonneg (zero_le_one.trans hp₁) hζ
    have hds : 2 < s := by linarith
    have hm : (p:ℝ)*(1/2+ζ)-1/2 < s-2 := by linarith
    have hHK (j : Fin p) : h ≤ H (E.detail j) := by
      rw [hH]
      exact one_div_le_one_div_of_le (by exact_mod_cast hG j) (by exact_mod_cast hGK j)
    simpa only [hH] using lowOrder_weighted_first hf hds E.detail (E.active 0)
      (fun j => E.detail_ne_active j 0) α hα hy hh hh₁ hHK hcell hζ hζ₁ hm

end LipschitzApproximation
