import InactiveCoefficient

open Set
open scoped BigOperators

namespace LipschitzApproximation

private theorem rpow_transfer {p : ℕ} {h a b : ℝ} {H : Fin p → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hH : ∀ j, h ≤ H j) (hb : 0 ≤ b) (ha : (p:ℝ)*b ≤ a) :
    h^a ≤ ∏ j, (H j)^b := by
  refine (Real.rpow_le_rpow_of_exponent_ge hh hh₁ ha).trans ?_
  rw [mul_comm, Real.rpow_mul hh.le, Real.rpow_natCast]
  rw [show (h^b)^p = ∏ _ : Fin p, h^b by simp]
  exact Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg hh.le _) (fun j _ =>
    Real.rpow_le_rpow hh.le (hH j) hb)

theorem lowOrder_weighted_coefficient {d p q : ℕ} {s : ℝ}
    (e : Fin p ↪ Fin d) {a : (Fin q → Fin 2) → Point d}
    (ha : ∀ ν, a ν ∈ cube d) {sgn : (Fin q → Fin 2) → ℝ} (hsgn : ∀ ν, |sgn ν| ≤ 1)
    {α : MultiIndex d} (hα : order α ≤ degree s) {f : Point d → ℝ}
    (hf : HolderOnCube s 1 f) (hr : 2 ≤ order α) (hq : q ≤ order α)
    (hs : (order α : ℝ) < s) {h ζ : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hζ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1/4)
    (hmargin : 1 + (q:ℝ)/2 + (p:ℝ)*(1/2+ζ) < s)
    {H : Fin p → ℝ} (hH : ∀ j, h ≤ H j)
    {z : Point p} (hz : z ∈ differenceRectangle H (List.ofFn fun i : Fin p => i)) :
    h^((order α : ℝ)-1-(q:ℝ)/2) *
      |mixedDifference H (inactiveCoefficient e a sgn α f) (List.ofFn fun i : Fin p => i) z| ≤
      (2:ℝ)^(q+p) * ∏ j, (H j)^(1/2+ζ) := by
  let γ := (order α : ℝ)-1-(q:ℝ)/2
  let b := (1/2:ℝ)+ζ
  let β := if p = 0 then 0 else max 0 (b-γ/p)
  have hγ : 0 ≤ γ := by
    have hq' : (q:ℝ) ≤ order α := by exact_mod_cast hq
    have hr' : (2:ℝ) ≤ order α := by exact_mod_cast hr
    dsimp only [γ]
    linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hbounds : 0 ≤ β ∧ β ≤ b ∧ (p:ℝ)*(b-β) ≤ γ ∧ (p:ℝ)*β < s-order α := by
    by_cases hp : p = 0
    · simp [β, hp, hb, hγ, sub_pos.mpr hs]
    · have hp' : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have hβdef : β = max 0 (b-γ/p) := if_neg hp
      rw [hβdef]
      have hβ₁ : max 0 (b-γ/p) ≤ b := max_le hb (sub_le_self _ (div_nonneg hγ hp'.le))
      have hβ₂ : b-γ/p ≤ max 0 (b-γ/p) := le_max_right _ _
      have hβ₃ : (p:ℝ)*(b-max 0 (b-γ/p)) ≤ γ := by
        have he : b-max 0 (b-γ/p) ≤ γ/p := by linarith
        have he' := mul_le_mul_of_nonneg_left he hp'.le
        rwa [mul_div_cancel₀ _ hp'.ne'] at he'
      have hβ₄ : (p:ℝ)*max 0 (b-γ/p) < s-order α := by
        rcases max_cases (0:ℝ) (b-γ/p) with ⟨he, _⟩ | ⟨he, _⟩
        · rw [he, mul_zero]
          linarith
        · rw [he, mul_sub, mul_div_cancel₀ _ hp'.ne']
          dsimp only [b, γ]
          linarith
      exact ⟨le_max_left _ _, hβ₁, hβ₃, hβ₄⟩
  obtain ⟨hβ, hβb, hshift, hβs⟩ := hbounds
  have hH' (i : Fin p) : 0 < H i := hh.trans_le (hH i)
  have hdif := inactiveCoefficient_mixed_bound e ha hsgn hα hf (sub_pos.mpr hs) hH'
    (β := fun _ => β) (fun _ => ⟨hβ, hβb.trans (by dsimp [b]; linarith)⟩)
    (by simpa [nsmul_eq_mul] using hβs) hz
  change h^γ * _ ≤ (2:ℝ)^(q+p) * ∏ j, (H j)^b
  calc
    _ ≤ h^γ * ((2:ℝ)^(q+p) * ∏ j, (H j)^β) :=
      mul_le_mul_of_nonneg_left hdif (Real.rpow_nonneg hh.le _)
    _ ≤ (∏ j, (H j)^(b-β)) * ((2:ℝ)^(q+p) * ∏ j, (H j)^β) :=
      mul_le_mul_of_nonneg_right (rpow_transfer hh hh₁ hH (sub_nonneg.mpr hβb) hshift)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hH' j).le _))
    _ = _ := by
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [← Real.rpow_add (hH' j), sub_add_cancel]


private theorem frozenCoordinates_shift {d p : ℕ} (e : Fin p ↪ Fin d)
    (x : Point d) (z : Point p) (i : Fin p) (t : ℝ) :
    frozenCoordinates e x (shiftCoordinate z i t) =
      shiftCoordinate (frozenCoordinates e x z) (e i) t := by
  ext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := hj
    rw [frozenCoordinates_image, shiftCoordinate_at, shiftCoordinate_at, frozenCoordinates_image]
    simp only [e.injective.eq_iff]
  · rw [frozenCoordinates_off_image e _ _ _ hj, shiftCoordinate_at,
      frozenCoordinates_off_image e _ _ _ hj, if_neg (fun h => hj ⟨i,h.symm⟩), add_zero]

theorem mixedDifference_freeze {d p : ℕ} (e : Fin p ↪ Fin d)
    (H : Fin d → ℝ) (f : Point d → ℝ) (x : Point d) (L : List (Fin p)) (z : Point p) :
    mixedDifference (H ∘ e) (f ∘ frozenCoordinates e x) L z =
      mixedDifference H f (L.map e) (frozenCoordinates e x z) := by
  induction L generalizing z with
  | nil => rfl
  | cons i L ih =>
    simp only [mixedDifference, List.map_cons, ih, frozenCoordinates_shift, Function.comp_apply]

private theorem frozenCoordinates_restrict {d p : ℕ} (e : Fin p ↪ Fin d) (x : Point d) :
    frozenCoordinates e x (WithLp.toLp 2 (x.ofLp ∘ e)) = x := by
  ext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := hj
    rw [frozenCoordinates_image]
    rfl
  · exact frozenCoordinates_off_image e _ _ _ hj

theorem lowOrder_first_increment {d p : ℕ} {s : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s 1 f) (hs : 2 < s)
    (e : Fin p ↪ Fin d) (i : Fin d) (hi : ∀ j, e j ≠ i)
    {H : Fin d → ℝ} (hH : ∀ j : Fin p, 0 < H (e j))
    (α : MultiIndex d) (hα : order α = 1)
    {x : Point d} (hx : x ∈ differenceRectangle H (List.ofFn fun j => e j))
    {h β : ℝ} (hh : 0 < h) (hcell : x i+h ≤ 1)
    (hβ : 0 ≤ β) (hβ₂ : β ≤ 2) (hβs : (p:ℝ)*β < s-2) :
    |mixedDifference H (partialWithin α f) (List.ofFn fun j => e j) x -
      mixedDifference H (partialWithin α f) (List.ofFn fun j => e j) (shiftCoordinate x i h)| ≤
      h * ((2:ℝ)^p * ∏ j, (H (e j))^β) := by
  let L := List.ofFn fun j => e j
  let g := mixedDifference H (partialWithin α f) L ∘ shiftCoordinate x i
  have hdeg : order α < degree s := by
    have he := (degree_fraction (by linarith : 0 < s)).2
    rw [hα]
    by_contra! hdeg
    have hl : (degree s : ℝ) ≤ 1 := by exact_mod_cast hdeg
    linarith
  have hmap : MapsTo (shiftCoordinate x i) (Icc (0:ℝ) h) (differenceRectangle H L) := by
    intro t ht
    have hx₀ : 0 ≤ x i+0 := by simpa only [add_zero] using (hx.1 i).1
    refine ⟨shiftCoordinate_mapsTo hx.1 i hx₀ hcell ht, ?_⟩
    intro j hj
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
    rw [shiftCoordinate_at, if_neg (hi k), add_zero]
    exact hx.2 (e k) hj
  have hLn : L.Nodup := List.nodup_ofFn.mpr e.injective
  have hLpos (j : Fin d) (hj : j ∈ L) : 0 ≤ H j := by
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
    exact (hH k).le
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) h) :=
    mixedDifference_hasDerivWithinAt hf.1 hdeg i L x hLn hLpos hmap t ht
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) h) :
      ‖mixedDifference H (partialWithin (stepIndex α i) f) L (shiftCoordinate x i t)‖ ≤
        (2:ℝ)^p * ∏ j, (H (e j))^β := by
    let y := shiftCoordinate x i t
    let w := WithLp.toLp 2 (y.ofLp ∘ e)
    have hy := hmap ht
    have hw : w ∈ differenceRectangle (H ∘ e) (List.ofFn fun j : Fin p => j) :=
      ⟨fun j => hy.1 (e j), fun j _ => hy.2 (e j) (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩
    have horder : order (stepIndex α i) = 2 := by rw [order_stepIndex, hα]
    have hhold := ((hf.partial (stepIndex α i) (by rw [order_stepIndex]; exact Nat.succ_le_of_lt hdeg)).freeze e hy.1)
    rw [horder, Nat.cast_ofNat] at hhold
    have hm := mixedDifference_holder (sub_pos.mpr hs) zero_le_one hhold
      (β := fun _ => β) hH (fun _ => ⟨hβ,hβ₂⟩) (by simpa [nsmul_eq_mul] using hβs) hw
    change |mixedDifference (H ∘ e) (partialWithin (stepIndex α i) f ∘ frozenCoordinates e y)
      (List.ofFn fun j : Fin p => j) w| ≤ _ at hm
    rw [mixedDifference_freeze e H, List.map_ofFn, frozenCoordinates_restrict, mul_one] at hm
    simpa only [Real.norm_eq_abs, L] using hm
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hD
    (fun t ht => hbound t ⟨ht.1,ht.2.le⟩) h (show h ∈ Icc (0:ℝ) h from ⟨hh.le,le_rfl⟩)
  rw [Real.norm_eq_abs, sub_zero] at hm
  rw [mul_comm, abs_sub_comm]
  simpa only [Function.comp_apply, shiftCoordinate_zero] using hm


theorem lowOrder_weighted_first {d p : ℕ} {s : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s 1 f) (hs : 2 < s)
    (e : Fin p ↪ Fin d) (i : Fin d) (hi : ∀ j, e j ≠ i)
    {H : Fin d → ℝ} (α : MultiIndex d) (hα : order α = 1)
    {x : Point d} (hx : x ∈ differenceRectangle H (List.ofFn fun j => e j))
    {h ζ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hH : ∀ j : Fin p, h ≤ H (e j))
    (hcell : x i+h ≤ 1) (hζ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1/4)
    (hmargin : (p:ℝ)*(1/2+ζ) - 1/2 < s-2) :
    h^(-(1/2:ℝ)) * |mixedDifference H (partialWithin α f) (List.ofFn fun j => e j) x -
      mixedDifference H (partialWithin α f) (List.ofFn fun j => e j) (shiftCoordinate x i h)| ≤
      (2:ℝ)^p * ∏ j, (H (e j))^(1/2+ζ) := by
  let b := (1/2:ℝ)+ζ
  let β := if p = 0 then b else b - 1/(2*(p:ℝ))
  have hβ : 0 ≤ β ∧ β ≤ b ∧ (p:ℝ)*(b-β) ≤ 1/2 ∧ (p:ℝ)*β < s-2 := by
    by_cases hp : p = 0
    · simp [β, hp, b, sub_pos.mpr hs]
      positivity
    · have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have hp₀ : (0:ℝ) < p := zero_lt_one.trans_le hp₁
      have he : 1/(2*(p:ℝ)) ≤ 1/2 := by
        apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
        linarith
      have hM : (p:ℝ)*(1/(2*(p:ℝ))) = 1/2 := by field_simp
      simp only [β, if_neg hp]
      refine ⟨by dsimp [b]; linarith, sub_le_self _ (by positivity), ?_, ?_⟩
      · rw [show b-(b-1/(2*(p:ℝ))) = 1/(2*(p:ℝ)) by ring, hM]
      · rw [mul_sub, hM]
        exact hmargin
  obtain ⟨hβ₀, hβb, hβg, hβs⟩ := hβ
  have hH' (j : Fin p) : 0 < H (e j) := hh.trans_le (hH j)
  have hm := lowOrder_first_increment hf hs e i hi hH' α hα hx hh hcell hβ₀
    (hβb.trans (by dsimp [b]; linarith)) hβs
  calc
    _ ≤ h^(-(1/2:ℝ)) * (h * ((2:ℝ)^p * ∏ j, (H (e j))^β)) :=
      mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hh.le _)
    _ = h^(1/2:ℝ) * ((2:ℝ)^p * ∏ j, (H (e j))^β) := by
      have he := Real.rpow_add hh (-(1/2:ℝ)) 1
      norm_num [Real.rpow_one] at he
      rw [← mul_assoc, ← he]
    _ ≤ (∏ j, (H (e j))^(b-β)) * ((2:ℝ)^p * ∏ j, (H (e j))^β) :=
      mul_le_mul_of_nonneg_right (rpow_transfer hh hh₁ hH (sub_nonneg.mpr hβb) hβg)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hH' j).le _))
    _ = _ := by
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [← Real.rpow_add (hH' j), sub_add_cancel]

end LipschitzApproximation
