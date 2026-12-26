import CoordinateDifference

open Set

namespace LipschitzApproximation

private theorem contDiffOn_iteratedFDerivWithin_cube {d : ℕ} {f : Point d → ℝ} (m k : ℕ)
    (hf : ContDiffOn ℝ ((m+k : ℕ) : WithTop ℕ∞) f (cube d)) :
    ContDiffOn ℝ (k : ℕ) (iteratedFDerivWithin ℝ m f (cube d)) (cube d) := by
  induction m generalizing k with
  | zero =>
    rw [iteratedFDerivWithin_zero_eq_comp]
    simpa only [Nat.zero_add] using hf.continuousLinearMap_comp
      (continuousMultilinearCurryFin0 ℝ (Point d) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ m ih =>
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    have he : ContDiffOn ℝ ((m+(k+1) : ℕ) : WithTop ℕ∞) f (cube d) := by
      convert hf using 2
      omega
    let C := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m+1) => Point d) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact ((ih (k+1) he).fderivWithin (uniqueDiffOn_cube d) (m := (k : ℕ))
      (by exact_mod_cast (show k+1 ≤ k+1 from le_rfl))).continuousLinearMap_comp C

theorem contDiffOn_partialWithin {d u m : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) {α : MultiIndex d} (ha : order α + m ≤ u) :
    ContDiffOn ℝ (m : ℕ) (partialWithin α f) (cube d) := by
  let E := evaluateDirections (coordinateAxis ∘ coordinateOfSlot α)
  exact (contDiffOn_iteratedFDerivWithin_cube (order α) m
    (hf.of_le (by exact_mod_cast ha))).continuousLinearMap_comp E

theorem fderivWithin_partialWithin_axis {d u : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) {α : MultiIndex d} (ha : order α < u)
    {x : Point d} (hx : x ∈ cube d) (i : Fin d) :
    fderivWithin ℝ (partialWithin α f) (cube d) x (coordinateAxis i) =
      partialWithin (stepIndex α i) f x := by
  let v := coordinateAxis ∘ coordinateOfSlot α
  let D := iteratedFDerivWithin ℝ (order α) f (cube d)
  let E := evaluateDirections v
  have hd : DifferentiableWithinAt ℝ D (cube d) x :=
    hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast ha) (uniqueDiffOn_cube d) x hx
  have he := (E.hasFDerivAt.comp_hasFDerivWithinAt x hd.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_cube d x hx)
  change fderivWithin ℝ (partialWithin α f) (cube d) x = E.comp (fderivWithin ℝ D (cube d) x) at he
  rw [he]
  have hcons :
      coordinateAxis ∘ Fin.cons i (coordinateOfSlot α) = Fin.cons (coordinateAxis i) v := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have hh := coordinate_iteratedFDeriv_is_partial
    (hf.of_le (show ((order α + 1 : ℕ) : WithTop ℕ∞) ≤ u by exact_mod_cast ha)) hx
    (order_stepIndex α i) (Fin.cons i (coordinateOfSlot α))
    (by rw [slotCounts_cons, slotCounts_coordinateOfSlot])
  rw [hcons, iteratedFDerivWithin_succ_apply_left] at hh
  exact hh

theorem iterated_partialWithin_coordinate {d u : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) (n : ℕ) :
    ∀ (α : MultiIndex d), order α + n ≤ u → ∀ x ∈ cube d, ∀ v : Fin n → Fin d,
      iteratedFDerivWithin ℝ n (partialWithin α f) (cube d) x (coordinateAxis ∘ v) =
        partialWithin (α + slotCounts v) f x := by
  induction n with
  | zero =>
    intro α _ x _ v
    have hs : slotCounts v = 0 := eq_zero_of_order_zero (order_slotCounts v)
    rw [hs, add_zero, iteratedFDerivWithin_zero_apply]
  | succ n ih =>
    intro α hα x hx v
    let g := partialWithin α f
    let D := iteratedFDerivWithin ℝ n g (cube d)
    let E := evaluateDirections (coordinateAxis ∘ Fin.tail v)
    have htail : order α + n ≤ u := by omega
    have ho : EqOn (E ∘ D) (partialWithin (α + slotCounts (Fin.tail v)) f) (cube d) :=
      fun y hy => ih α htail y hy (Fin.tail v)
    have hd : DifferentiableWithinAt ℝ D (cube d) x :=
      (contDiffOn_partialWithin hf hα).differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast Nat.lt_succ_self n) (uniqueDiffOn_cube d) x hx
    have hder := (E.hasFDerivAt.comp_hasFDerivWithinAt x hd.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_cube d x hx)
    rw [fderivWithin_congr' ho hx] at hder
    have hOrder : order (α + slotCounts (Fin.tail v)) < u := by
      have hh : order (α + slotCounts (Fin.tail v)) = order α + n := by
        calc
          _ = order α + order (slotCounts (Fin.tail v)) := by
            simp [order, Pi.add_apply, Finset.sum_add_distrib]
          _ = _ := congrArg (order α + ·) (order_slotCounts (Fin.tail v))
      omega
    have hstep :
        stepIndex (α + slotCounts (Fin.tail v)) (v 0) = α + slotCounts v := by
      rw [← Fin.cons_self_tail v, slotCounts_cons]
      funext i
      simp [stepIndex, Pi.add_apply, Nat.add_assoc]
    rw [iteratedFDerivWithin_succ_apply_left]
    change (E.comp (fderivWithin ℝ D (cube d) x)) (coordinateAxis (v 0)) = _
    rw [← hder, fderivWithin_partialWithin_axis hf hOrder hx, hstep]

theorem multiIndex_order_add {d : ℕ} (α β : MultiIndex d) :
    order (α + β) = order α + order β := by simp [order, Pi.add_apply, Finset.sum_add_distrib]

theorem partialWithin_partialWithin {d u : ℕ} {f : Point d → ℝ}
    (hf : ContDiffOn ℝ (u : ℕ) f (cube d)) {α β : MultiIndex d} (hαβ : order α + order β ≤ u)
    {x : Point d} (hx : x ∈ cube d) :
    partialWithin β (partialWithin α f) x = partialWithin (α+β) f x := by
  have h := iterated_partialWithin_coordinate hf (order β) α hαβ x hx (coordinateOfSlot β)
  simpa only [slotCounts_coordinateOfSlot] using h

theorem degree_sub_order (s : ℝ) (r : ℕ) : degree (s-r) = degree s - r := by
  unfold degree
  rw [Nat.ceil_sub_natCast]
  omega

theorem HolderOnCube.partial {d : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s B f) (α : MultiIndex d) (hα : order α ≤ degree s) :
    HolderOnCube (s-order α) B (partialWithin α f) := by
  have hd := degree_sub_order s (order α)
  have hsum : order α + degree (s-order α) = degree s := by rw [hd]; omega
  have hle (m : ℕ) (hm : m ≤ degree (s-order α)) : order α + m ≤ degree s := by omega
  refine ⟨contDiffOn_partialWithin hf.1 hsum.le, ?_, ?_⟩
  · intro β hβ x hx
    rw [partialWithin_partialWithin hf.1 (hle _ hβ) hx]
    exact hf.2.1 _ (by rw [multiIndex_order_add]; exact hle _ hβ) _ hx
  · intro β hβ x hx y hy
    have hβ' : order (α+β) = degree s := by rw [multiIndex_order_add, hβ, hsum]
    rw [partialWithin_partialWithin hf.1 (hle _ hβ.le) hx,
      partialWithin_partialWithin hf.1 (hle _ hβ.le) hy]
    have he : (s - order α - degree (s-order α) : ℝ) = s - degree s := by
      have hsc : (order α : ℝ) + (degree (s-order α) : ℝ) = degree s := by exact_mod_cast hsum
      linarith
    rw [he]
    exact hf.2.2 _ hβ' _ hx _ hy

end LipschitzApproximation
