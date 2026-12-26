import CoordinateDifference

open Set

namespace LipschitzApproximation

def differenceRectangle {d : ℕ} (h : Fin d → ℝ) (L : List (Fin d)) : Set (Point d) :=
  {x ∈ cube d | ∀ i ∈ L, h i / 2 ≤ x i ∧ x i + h i / 2 ≤ 1}

theorem differenceRectangle_shift {d : ℕ} {h : Fin d → ℝ} {i : Fin d}
    {L : List (Fin d)} (hi : i ∉ L) {x : Point d} (hx : x ∈ differenceRectangle h (i :: L))
    {t : ℝ} (ht : t ∈ Icc (-(h i / 2)) (h i / 2)) :
    shiftCoordinate x i t ∈ differenceRectangle h L := by
  obtain ⟨hL, hR⟩ := hx.2 i List.mem_cons_self
  refine ⟨shiftCoordinate_mapsTo hx.1 i (by linarith) hR ht, ?_⟩
  intro j hj
  have hji : j ≠ i := by
    intro he
    subst j
    exact hi hj
  rw [shiftCoordinate_at, if_neg hji, add_zero]
  exact hx.2 j (List.mem_cons_of_mem _ hj)

private theorem shiftCoordinate_commute {d : ℕ} (x : Point d) (i j : Fin d) (a b : ℝ) :
    shiftCoordinate (shiftCoordinate x i a) j b = shiftCoordinate (shiftCoordinate x j b) i a := by
  simp only [shiftCoordinate]
  abel

noncomputable def mixedDifference {d : ℕ} (h : Fin d → ℝ)
    (f : Point d → ℝ) : List (Fin d) → Point d → ℝ
  | [], x => f x
  | i :: L, x =>
    mixedDifference h f L x - (mixedDifference h f L (shiftCoordinate x i (-(h i/2))) +
      mixedDifference h f L (shiftCoordinate x i (h i/2))) / 2

theorem mixedDifference_perm {d : ℕ} (h : Fin d → ℝ) (f : Point d → ℝ)
    {L₁ L₂ : List (Fin d)} (hL : L₁.Perm L₂) (x : Point d) :
    mixedDifference h f L₁ x = mixedDifference h f L₂ x := by
  induction hL generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [mixedDifference, ih]
  | swap i j L =>
    simp only [mixedDifference]
    rw [shiftCoordinate_commute x i j _ _, shiftCoordinate_commute x i j _ _,
      shiftCoordinate_commute x i j _ _, shiftCoordinate_commute x i j _ _]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

noncomputable def differenceWeight : Fin 3 → ℝ := ![-(1/2), 1, -(1/2)]

def differenceSign : Fin 3 → ℝ := ![-1, 0, 1]

theorem mixedDifference_eq_sum {d n : ℕ} (h : Fin d → ℝ) (f : Point d → ℝ)
    (coords : Fin n → Fin d) (x : Point d) :
    mixedDifference h f (List.ofFn coords) x =
      ∑ ν : Fin n → Fin 3, (∏ i, differenceWeight (ν i)) *
        f (x + ∑ i, (differenceSign (ν i) * (h (coords i)/2)) • coordinateAxis (coords i)) := by
  induction n generalizing x with
  | zero => simp [mixedDifference, List.ofFn_zero]
  | succ n ih =>
    let Q (ν : Fin (n+1) → Fin 3) :=
      (∏ i, differenceWeight (ν i)) *
        f (x + ∑ i, (differenceSign (ν i) * (h (coords i)/2)) • coordinateAxis (coords i))
    have hQ :
        (∑ ν, Q ν) = ∑ a : Fin 3, ∑ b : Fin n → Fin 3, Q (Fin.cons a b) := by
      rw [← Fintype.sum_prod_type (fun p : Fin 3 × (Fin n → Fin 3) => Q (Fin.cons p.1 p.2))]
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n+1) => Fin 3) _ Q
        (fun _ => rfl)).symm
    have hterm (a : Fin 3) (b : Fin n → Fin 3) :
        Q (Fin.cons a b) = differenceWeight a *
          ((∏ i, differenceWeight (b i)) *
            f (shiftCoordinate x (coords 0) (differenceSign a * (h (coords 0)/2)) +
              ∑ i, (differenceSign (b i) * (h (coords i.succ)/2)) •
                coordinateAxis (coords i.succ))) := by
      dsimp only [Q]
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
      rw [shiftCoordinate, add_left_comm x, add_assoc]
    change _ = ∑ ν, Q ν
    rw [hQ]
    simp_rw [hterm, ← Finset.mul_sum, ← ih]
    rw [List.ofFn_succ, mixedDifference, Fin.sum_univ_three]
    simp [differenceWeight, differenceSign]
    ring

theorem mixedDifference_hasDerivWithinAt {d u : ℕ} {h : Fin d → ℝ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) {α : MultiIndex d} (hα : order α < u)
    (i : Fin d) {S : Set ℝ} :
    ∀ (L : List (Fin d)) (x : Point d), L.Nodup → (∀ j ∈ L, 0 ≤ h j) →
    MapsTo (shiftCoordinate x i) S (differenceRectangle h L) →
    ∀ t ∈ S, HasDerivWithinAt (mixedDifference h (partialWithin α f) L ∘ shiftCoordinate x i)
      (mixedDifference h (partialWithin (stepIndex α i) f) L (shiftCoordinate x i t)) S t := by
  intro L
  induction L with
  | nil =>
    intro x _ _ hS t ht
    exact partialWithin_hasDerivWithinAt_shift hf hα x i (fun t ht => (hS ht).1) ht
  | cons j L ih =>
    intro x hn hh hS t ht
    obtain ⟨hj, hL⟩ := List.nodup_cons.mp hn
    have hhk : ∀ k ∈ L, 0 ≤ h k := fun k hk => hh k (List.mem_cons_of_mem _ hk)
    have hjh : 0 ≤ h j / 2 := by have := hh j List.mem_cons_self; positivity
    have hshift (a : ℝ) (ha : a ∈ Icc (-(h j/2)) (h j/2)) :
        MapsTo (shiftCoordinate (shiftCoordinate x j a) i) S (differenceRectangle h L) := by
      intro b hb
      rw [shiftCoordinate_commute]
      exact differenceRectangle_shift hj (hS hb) ha
    have hm := ih x hL hhk (fun t ht => ⟨(hS ht).1, fun k hk => (hS ht).2 k (List.mem_cons_of_mem _ hk)⟩) t ht
    have hleft := ih _ hL hhk (hshift _ ⟨le_rfl, by linarith⟩) t ht
    have hright := ih _ hL hhk (hshift _ ⟨by linarith, le_rfl⟩) t ht
    convert hm.sub ((hleft.add hright).div_const 2) using 1
    · funext a
      simp only [Function.comp_apply, mixedDifference]
      rw [shiftCoordinate_commute x i j a (-(h j / 2)), shiftCoordinate_commute x i j a (h j / 2)]
      rfl
    · simp only [mixedDifference]
      rw [shiftCoordinate_commute x i j t (-(h j / 2)), shiftCoordinate_commute x i j t (h j / 2)]

private theorem mixedDifference_continuousOn_shift {d u : ℕ} {h : Fin d → ℝ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) {α : MultiIndex d} (hα : order α ≤ u)
    (i : Fin d) {S : Set ℝ} :
    ∀ (L : List (Fin d)) (x : Point d), L.Nodup → (∀ j ∈ L, 0 ≤ h j) →
    MapsTo (shiftCoordinate x i) S (differenceRectangle h L) →
      ContinuousOn (mixedDifference h (partialWithin α f) L ∘ shiftCoordinate x i) S := by
  intro L
  induction L with
  | nil =>
    intro x _ _ hS
    have hc : Continuous (shiftCoordinate x i) := by unfold shiftCoordinate; fun_prop
    exact (partialWithin_continuousOn hf hα).comp hc.continuousOn (fun _ ht => (hS ht).1)
  | cons j L ih =>
    intro x hn hh hS
    obtain ⟨hj, hL⟩ := List.nodup_cons.mp hn
    have hhk : ∀ k ∈ L, 0 ≤ h k := fun k hk => hh k (List.mem_cons_of_mem _ hk)
    have hjh : 0 ≤ h j / 2 := by have := hh j List.mem_cons_self; positivity
    have hshift (a : ℝ) (ha : a ∈ Icc (-(h j/2)) (h j/2)) :
        MapsTo (shiftCoordinate (shiftCoordinate x j a) i) S (differenceRectangle h L) := by
      intro b hb
      rw [shiftCoordinate_commute]
      exact differenceRectangle_shift hj (hS hb) ha
    have hm := ih x hL hhk (fun t ht => ⟨(hS ht).1, fun k hk => (hS ht).2 k (List.mem_cons_of_mem _ hk)⟩)
    have hleft := ih _ hL hhk (hshift _ ⟨le_rfl, by linarith⟩)
    have hright := ih _ hL hhk (hshift _ ⟨by linarith, le_rfl⟩)
    refine (hm.sub ((hleft.add hright).div_const 2)).congr ?_
    intro a _
    simp only [Function.comp_apply, mixedDifference]
    rw [shiftCoordinate_commute x i j a (-(h j / 2)), shiftCoordinate_commute x i j a (h j / 2)]

theorem mixedDifference_zero_two_bound {d : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hf : HolderOnCube s B f) {h γ : Fin d → ℝ}
    (hh : ∀ j, 0 ≤ h j) {U : List (Fin d)} {q : ℝ}
    (hU : (U = [] ∧ q = 0) ∨ ∃ j, U = [j] ∧ q = γ j ∧ 0 < γ j ∧ γ j ≤ 2) :
    ∀ (L : List (Fin d)) (α : MultiIndex d) (x : Point d),
      (L ++ U).Nodup → x ∈ differenceRectangle h (L ++ U) →
      (∀ i ∈ L, γ i = 0 ∨ γ i = 2) → (order α : ℝ) + (L.map γ).sum + q < s →
      |mixedDifference h (partialWithin α f) (L ++ U) x| ≤
        (2 : ℝ)^L.length * B * ((L ++ U).map (fun i => (h i)^(γ i))).prod := by
  intro L
  induction L with
  | nil =>
    intro α x _ hx _ hα
    simp only [List.nil_append, List.length_nil, pow_zero, one_mul, List.map_nil, List.sum_nil,
      add_zero] at *
    rcases hU with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl, hj₁, hj₂⟩
    · simp only [List.map_nil, List.prod_nil, mul_one] at *
      apply hf.2.1 α _ x hx.1
      by_contra! hn
      have ho : (degree s : ℝ) + 1 ≤ order α := by exact_mod_cast hn
      linarith [(degree_fraction hs).2]
    · have he := hx.2 j List.mem_cons_self
      simpa only [mixedDifference, shiftCoordinate_zero, midpointDefect, Function.comp_apply,
        zero_sub, zero_add, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        using norm_partial_midpointDefect hs hB hf hj₁ hj₂ hα hx.1 j (hh j) he.1 he.2
  | cons i L ih =>
    intro α x hn hx hg hα
    have htail : ∀ j ∈ L, γ j = 0 ∨ γ j = 2 := fun j hj => hg j (List.mem_cons_of_mem _ hj)
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hn
    have hx' := hx.2 i List.mem_cons_self
    have hhalf : 0 ≤ h i / 2 := div_nonneg (hh i) (by norm_num)
    let C := 2 ^ L.length * B * ((L ++ U).map fun i => (h i)^(γ i)).prod
    have hC : 0 ≤ C := by
      apply mul_nonneg (mul_nonneg (by positivity) hB)
      exact List.prod_nonneg (fun b hb => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
        exact Real.rpow_nonneg (hh j) _)
    have hmaps : MapsTo (shiftCoordinate x i) (Icc (-(h i/2)) (h i/2))
        (differenceRectangle h (L ++ U)) := fun _ ht => differenceRectangle_shift hi hx ht
    rcases hg i List.mem_cons_self with h0 | h2
    · have hα' : (order α : ℝ) + (L.map γ).sum + q < s := by
        simpa [h0] using hα
      have hm := ih α x hL ⟨hx.1, fun j hj => hx.2 j (List.mem_cons_of_mem _ hj)⟩ htail hα'
      have hl := ih α _ hL (hmaps ⟨le_rfl, by linarith⟩) htail hα'
      have hr := ih α _ hL (hmaps ⟨by linarith, le_rfl⟩) htail hα'
      rw [List.cons_append, mixedDifference, List.length_cons, List.map_cons, List.prod_cons,
        h0, Real.rpow_zero, one_mul, pow_succ]
      let g := mixedDifference h (partialWithin α f) (L ++ U)
      have hab : |(g (shiftCoordinate x i (-(h i/2))) + g (shiftCoordinate x i (h i/2)))/2| ≤ C := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
        exact (abs_add_le _ _).trans (by linarith)
      calc
        _ ≤ |g x| + |(g (shiftCoordinate x i (-(h i/2))) + g (shiftCoordinate x i (h i/2)))/2| :=
          abs_sub _ _
        _ ≤ C + C := add_le_add hm hab
        _ = _ := by unfold C; ring
    · let S := Icc (-(h i/2)) (h i/2)
      let α₁ := stepIndex α i
      let α₂ := stepIndex α₁ i
      have hα₂ : (order α₂ : ℝ) + (L.map γ).sum + q < s := by
        simp only [List.map_cons, List.sum_cons, h2] at hα
        simp only [α₂, α₁, order_stepIndex, Nat.cast_add, Nat.cast_one]
        linarith
      have hsum : 0 ≤ (L.map γ).sum := by
        apply List.sum_nonneg
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
        rcases htail j hj with h | h <;> norm_num [h]
      have hq : 0 ≤ q := by
        rcases hU with ⟨_, rfl⟩ | ⟨_, _, rfl, hj, _⟩
        · exact le_rfl
        · exact hj.le
      have hdeg : order α₂ ≤ degree s := by
        by_contra! hn
        have he : (degree s : ℝ) + 1 ≤ order α₂ := by exact_mod_cast hn
        linarith [(degree_fraction hs).2]
      have ha₁ : order α₁ < degree s := by simpa [α₂] using hdeg
      have ha₀ : order α < degree s := by
        simp only [α₂, α₁, order_stepIndex] at hdeg
        omega
      let g (β : MultiIndex d) := mixedDifference h (partialWithin β f) (L ++ U) ∘ shiftCoordinate x i
      have hD (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt (g α) (g α₁ t) S t :=
        mixedDifference_hasDerivWithinAt hf.1 ha₀ i _ _ hL (fun j _ => hh j) hmaps t ht
      have hD₁ (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt (g α₁) (g α₂ t) S t :=
        mixedDifference_hasDerivWithinAt hf.1 ha₁ i _ _ hL (fun j _ => hh j) hmaps t ht
      have hc : ContinuousOn (g α₁) S :=
        fun t ht => (hD₁ t ht).continuousWithinAt
      have hbound (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
          |g α₁ b - g α₁ a| ≤ C * (b - a) := by
        have hsub : Icc a b ⊆ S := Icc_subset_Icc ha.1 hb.2
        have hm := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun t ht => (hD₁ t (hsub ht)).mono hsub)
          (fun t (ht : t ∈ Ico a b) => by
            rw [Real.norm_eq_abs]
            exact ih α₂ _ hL (hmaps (hsub ⟨ht.1, ht.2.le⟩)) htail hα₂)
          b (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
        simpa only [Real.norm_eq_abs] using hm
      have hH (a : ℝ) (ha : a ∈ S) (b : ℝ) (hb : b ∈ S) :
          |g α₁ a - g α₁ b| ≤ C * |a-b|^(1:ℝ) := by
        rw [Real.rpow_one]
        rcases le_total a b with hab | hba
        · rw [abs_sub_comm (g α₁ a), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
          exact hbound a b ha hb hab
        · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
          exact hbound b a hb ha hba
      have hm := midpointDefect_holder (x := 0) (hh i) (by simp) (by simp) hC zero_le_one hD hc hH
      simp only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, midpointDefect,
        zero_sub, zero_add, g, Function.comp_apply, shiftCoordinate_zero] at hm
      rw [List.cons_append, mixedDifference, List.length_cons, List.map_cons, List.prod_cons,
        h2, Real.rpow_two, pow_succ]
      refine hm.trans ?_
      have hnn : 0 ≤ C * (h i)^2 := mul_nonneg hC (sq_nonneg _)
      calc
        _ ≤ 2 * (C * (h i)^2) := by linarith
        _ = _ := by unfold C; ring

end LipschitzApproximation
