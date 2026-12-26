import TaylorMultiIndex
import CenteredDifference

open Set

namespace LipschitzApproximation

noncomputable def evaluateDirections {d n : ℕ} (v : Fin n → Point d) :
    (Point d [×n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F => F v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖v i‖) (fun F => by simpa [mul_comm] using F.le_opNorm v)

theorem partialWithin_continuousOn {d : ℕ} {f : Point d → ℝ} {u : ℕ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) {α : MultiIndex d} (hα : order α ≤ u) :
    ContinuousOn (partialWithin α f) (cube d) := by
  let E := evaluateDirections (coordinateAxis ∘ coordinateOfSlot α)
  exact E.continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hα) (uniqueDiffOn_cube d))

noncomputable def shiftCoordinate {d : ℕ} (x : Point d) (i : Fin d) (t : ℝ) : Point d :=
  t • coordinateAxis i + x

theorem shiftCoordinate_at {d : ℕ} (x : Point d) (i : Fin d) (t : ℝ) (j : Fin d) :
    shiftCoordinate x i t j = x j + if j = i then t else 0 := by
  simp [shiftCoordinate, coordinateAxis, EuclideanSpace.single_apply, mul_ite, add_comm]

@[simp] theorem shiftCoordinate_zero {d : ℕ} (x : Point d) (i : Fin d) :
    shiftCoordinate x i 0 = x := by simp [shiftCoordinate]

theorem shiftCoordinate_sub {d : ℕ} (x : Point d) (i : Fin d) (t₁ t₂ : ℝ) :
    shiftCoordinate x i t₁ - shiftCoordinate x i t₂ = (t₁-t₂) • coordinateAxis i := by
  simp only [shiftCoordinate, sub_smul]
  abel

@[simp] theorem norm_coordinateAxis {d : ℕ} (i : Fin d) : ‖coordinateAxis i‖ = 1 := by
  simp [coordinateAxis]

theorem norm_shiftCoordinate_sub {d : ℕ} (x : Point d) (i : Fin d) (t₁ t₂ : ℝ) :
    ‖shiftCoordinate x i t₁ - shiftCoordinate x i t₂‖ = |t₁ - t₂| := by
  simp [shiftCoordinate_sub, norm_smul, Real.norm_eq_abs]

theorem shiftCoordinate_mapsTo {d : ℕ} {x : Point d} (hx : x ∈ cube d) (i : Fin d)
    {a b : ℝ} (ha : 0 ≤ x i + a) (hb : x i + b ≤ 1) :
    MapsTo (shiftCoordinate x i) (Icc a b) (cube d) := by
  intro t ht j
  rw [shiftCoordinate_at]
  by_cases hj : j = i
  · subst j
    simp only [ite_true, mem_Icc]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simpa only [if_neg hj, add_zero] using hx j

theorem partialWithin_hasDerivWithinAt_shift {d n : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ) f (cube d)) {α : MultiIndex d} (hα : order α < n)
    (x : Point d) (i : Fin d) {S : Set ℝ} (hS : MapsTo (shiftCoordinate x i) S (cube d))
    {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (partialWithin α f ∘ shiftCoordinate x i)
      (partialWithin (stepIndex α i) f (shiftCoordinate x i t)) S t := by
  let v := coordinateAxis ∘ coordinateOfSlot α
  let D := iteratedFDerivWithin ℝ (order α) f (cube d)
  let E := evaluateDirections v
  have hshift : HasDerivWithinAt (shiftCoordinate x i) (coordinateAxis i) S t := by
    change HasDerivWithinAt (fun q => q • coordinateAxis i + x) (coordinateAxis i) S t
    simpa only [one_smul] using
      ((((hasDerivAt_id t).smul_const (coordinateAxis i)).add_const x).hasDerivWithinAt (s := S))
  have hD : DifferentiableOn ℝ D (cube d) :=
    hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hα) (uniqueDiffOn_cube d)
  have hder := ((hD _ (hS ht)).hasFDerivWithinAt).comp_hasDerivWithinAt t hshift hS
  have hscalar := E.hasFDerivAt.comp_hasDerivWithinAt t hder
  change HasDerivWithinAt (partialWithin α f ∘ shiftCoordinate x i)
    ((fderivWithin ℝ D (cube d) (shiftCoordinate x i t)) (coordinateAxis i) v) S t at hscalar
  have hcons :
      coordinateAxis ∘ Fin.cons i (coordinateOfSlot α) = Fin.cons (coordinateAxis i) v := by
    funext j
    refine Fin.cases rfl (fun _ => rfl) j
  have he := coordinate_iteratedFDeriv_is_partial
    (hf.of_le (show ((order α + 1 : ℕ) : WithTop ℕ∞) ≤ n by exact_mod_cast hα))
    (hS ht) (order_stepIndex α i) (Fin.cons i (coordinateOfSlot α))
    (by rw [slotCounts_cons, slotCounts_coordinateOfSlot])
  rw [hcons, iteratedFDerivWithin_succ_apply_left] at he
  exact he ▸ hscalar

theorem partial_shift_increment {d : ℕ} {f : Point d → ℝ} {s B p : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hf : HolderOnCube s B f) {α : MultiIndex d}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hαp : (order α : ℝ) + p < s)
    {x : Point d} (hx : x ∈ cube d) (i : Fin d) {a b : ℝ}
    (ha : 0 ≤ x i + a) (hb : x i + b ≤ 1) (hab : a ≤ b) :
    |partialWithin α f (shiftCoordinate x i b) - partialWithin α f (shiftCoordinate x i a)| ≤
      B * (b - a)^p := by
  have hθ := degree_fraction hs
  have hα : order α ≤ degree s := by
    by_contra! h
    have hl : (degree s : ℝ) + 1 ≤ order α := by exact_mod_cast h
    linarith [hθ.2]
  have hmaps := shiftCoordinate_mapsTo hx i ha hb
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have hd₁ : b - a ≤ 1 := by linarith
  rcases hα.eq_or_lt with he | hl
  · have he' : (order α : ℝ) = degree s := by exact_mod_cast he
    have hp' : p ≤ s - degree s := by linarith
    have hH := hf.2.2 α he _ (hmaps ⟨hab, le_rfl⟩) _ (hmaps ⟨le_rfl, hab⟩)
    rw [norm_shiftCoordinate_sub, abs_of_nonneg hd] at hH
    exact hH.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' hd hd₁ hp.le hp') hB)
  · let g := partialWithin α f ∘ shiftCoordinate x i
    have hD (t : ℝ) (ht : t ∈ Icc a b) :=
      partialWithin_hasDerivWithinAt_shift hf.1 hl x i hmaps ht
    have hnorm (t : ℝ) (ht : t ∈ Icc a b) :
        ‖partialWithin (stepIndex α i) f (shiftCoordinate x i t)‖ ≤ B := by
      rw [Real.norm_eq_abs]
      exact hf.2.1 (stepIndex α i) (by simpa using Nat.succ_le_of_lt hl) _ (hmaps ht)
    have hM := norm_image_sub_le_of_norm_deriv_le_segment' hD
      (fun t ht => hnorm t ⟨ht.1, ht.2.le⟩) b
      (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
    rw [Real.norm_eq_abs] at hM
    exact hM.trans (mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hd hd₁ hp.le hp₁) hB)

theorem norm_partial_midpointDefect {d : ℕ} {f : Point d → ℝ} {s B q : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hf : HolderOnCube s B f) {α : MultiIndex d}
    (hq : 0 < q) (hq₂ : q ≤ 2) (hαq : (order α : ℝ) + q < s)
    {x : Point d} (hx : x ∈ cube d) (i : Fin d) {h : ℝ} (hh : 0 ≤ h)
    (hL : h/2 ≤ x i) (hR : x i + h/2 ≤ 1) :
    |midpointDefect (partialWithin α f ∘ shiftCoordinate x i) 0 h| ≤ B * h^q := by
  by_cases hq₁ : q ≤ 1
  · have hL' := partial_shift_increment hs hB hf hq hq₁ hαq hx i
      (a := -h/2) (b := 0) (by linarith) (by linarith) (by linarith)
    have hR' := partial_shift_increment hs hB hf hq hq₁ hαq hx i
      (a := 0) (b := h/2) (by linarith) (by linarith) (by linarith)
    simp only [zero_sub, neg_div, neg_neg, sub_zero] at hL' hR'
    let g := partialWithin α f ∘ shiftCoordinate x i
    change |g 0 - g (-(h/2))| ≤ B * (h/2)^q at hL'
    change |g (h/2) - g 0| ≤ B * (h/2)^q at hR'
    rw [midpointDefect, zero_sub, zero_add, show g 0 - (g (-(h/2)) + g (h/2))/2 =
      ((g 0 - g (-(h/2))) - (g (h/2)-g 0))/2 by ring, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hd := abs_sub (g 0 - g (-(h/2))) (g (h/2) - g 0)
    have hpow : (h/2)^q ≤ h^q :=
      Real.rpow_le_rpow (by positivity) (by linarith) hq.le
    have hm := mul_le_mul_of_nonneg_left hpow hB
    linarith
  · have hp : 0 < q-1 := sub_pos.mpr (lt_of_not_ge hq₁)
    have hp₁ : q-1 ≤ 1 := by linarith
    have he : (order (stepIndex α i) : ℝ) + (q-1) < s := by
      rw [order_stepIndex, Nat.cast_add, Nat.cast_one]
      linarith
    have hstep : order (stepIndex α i) ≤ degree s := by
      by_contra! hn
      have hc : (degree s : ℝ) + 1 ≤ order (stepIndex α i) := by exact_mod_cast hn
      linarith [(degree_fraction hs).2]
    let S := Icc (-(h/2)) (h/2)
    let g := partialWithin (stepIndex α i) f ∘ shiftCoordinate x i
    have hsmap : MapsTo (shiftCoordinate x i) S (cube d) := shiftCoordinate_mapsTo hx i (by linarith) hR
    have hD (t : ℝ) (ht : t ∈ S) :
        HasDerivWithinAt (partialWithin α f ∘ shiftCoordinate x i) (g t) S t :=
      partialWithin_hasDerivWithinAt_shift hf.1 (by simpa using hstep) x i hsmap ht
    have hc : ContinuousOn g S :=
      (partialWithin_continuousOn hf.1 hstep).comp (by
        have hd : Continuous (shiftCoordinate x i) := by unfold shiftCoordinate; fun_prop
        exact hd.continuousOn) hsmap
    have hH (a : ℝ) (ha : a ∈ S) (b : ℝ) (hb : b ∈ S) :
        |g a - g b| ≤ B * |a-b|^(q-1) := by
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
        exact partial_shift_increment hs hB hf hp hp₁ he hx i (by linarith [ha.1])
          (by linarith [hb.2]) hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
        exact partial_shift_increment hs hB hf hp hp₁ he hx i (by linarith [hb.1])
          (by linarith [ha.2]) hba
    have hbound := midpointDefect_holder (x := 0) hh (by simp) (by simp) hB hp.le hD hc hH
    rw [show (1 : ℝ) + (q-1) = q by ring] at hbound
    have hnonneg : 0 ≤ B * h^q := by positivity
    exact hbound.trans (by linarith)

end LipschitzApproximation
