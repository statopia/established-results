import LowOrderCellIdentity

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

def groupedAxes {d J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    {σ : Fin S.m → Fin (J+1)} (R : RefinementSplit σ) :
    GroupedTaylorAxes d S.q R.r R.n := ⟨S.m,S.axis,R.axes⟩

theorem groupedAxes_corner_frozen {d q p m K : ℕ} (E : GroupedTaylorAxes d q p m)
    (k : Fin (q+1) → Fin K) (ν : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) (y : Point p) :
    frozenCoordinates E.detail (E.corner k ν ε) y =
      toLp 2 (mergeCoordinates E.outer (fun i => (((k i).val:ℝ)+(ν i).val)*(1/K))
        (mergeCoordinates E.inner y.ofLp (fun i => (ε i).val))) := by
  ext i
  obtain ⟨j,rfl⟩ := E.outer.surjective i
  cases j with
  | inl j =>
    rw [frozenCoordinates_off_image]
    · change mergeCoordinates E.outer _ _ (E.outer (Sum.inl j)) =
        mergeCoordinates E.outer _ _ (E.outer (Sum.inl j))
      rw [mergeCoordinates_inl, mergeCoordinates_inl]
    · rintro ⟨i,hi⟩
      exact Sum.inr_ne_inl (E.outer.injective hi)
  | inr j =>
    obtain ⟨j,rfl⟩ := E.inner.surjective j
    cases j with
    | inl j =>
      rw [show E.outer (Sum.inr (E.inner (Sum.inl j))) = E.detail j from rfl,
        frozenCoordinates_image]
      change y j = mergeCoordinates E.outer _ _ (E.outer (Sum.inr (E.inner (Sum.inl j))))
      rw [mergeCoordinates_inr, mergeCoordinates_inl]
    | inr j =>
      rw [frozenCoordinates_off_image]
      · change mergeCoordinates E.outer _ _ (E.outer (Sum.inr (E.inner (Sum.inr j)))) =
          mergeCoordinates E.outer _ _ (E.outer (Sum.inr (E.inner (Sum.inr j))))
        rw [mergeCoordinates_inr, mergeCoordinates_inr, mergeCoordinates_inr, mergeCoordinates_inr]
      · rintro ⟨i,hi⟩
        exact Sum.inl_ne_inr (E.inner.injective (Sum.inr_injective (E.outer.injective hi)))

theorem lowOrder_refinementBand {d K J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    (f : Point d → ℝ) (k : Fin (S.q+1) → Fin K) (η : Fin (S.q+1) → Fin 2)
    (σ : Fin S.m → Fin (J+1)) (R : RefinementSplit σ) {x : Point d} (hx : x ∈ cube d) :
    let E := groupedAxes S R
    let G (j : Fin R.r) := bandGrid (σ (R.axes (Sum.inl j)))
    tensorApply S.m (fun j => axisBand J (x (S.axis (Sum.inr j))) (σ j)) (pairedInactiveFunction S f k η) =
      ∑ ε : Fin R.n → Fin 2, (∏ j, zeroLevelWeight (x (E.endpoint j)) (ε j)) *
        ∑ b : ∀ j, Fin (G j), (∏ j, cellHat (1/(G j:ℝ)) (b j).val (x (E.detail j))) *
          detailCoefficient E α f k η ε G b := by
  let E := groupedAxes S R
  let G (j : Fin R.r) := bandGrid (σ (R.axes (Sum.inl j)))
  let v : Point S.m := toLp 2 (fun j => x (S.axis (Sum.inr j)))
  let g : Point S.m → ℝ := fun y => pairedInactiveFunction S f k η y.ofLp
  have hv : v ∈ cube S.m := fun j => hx _
  change tensorApply S.m (fun j => axisBand J (v j) (σ j)) (g ∘ toLp 2) = _
  rw [refinementBand_as_endpoints g σ R hv]
  apply Finset.sum_congr rfl
  intro ε _
  let b : Point R.r := toLp 2 (fun j => v (R.axes (Sum.inl j)))
  let F : Point R.r → ℝ := g ∘ frozenCoordinates (activeEmbedding R.axes) (endpointPoint R.axes ε)
  have hb : b ∈ cube R.r := fun j => hv _
  have hF : F =
      inactiveCoefficient E.detail (fun ν => E.corner k ν ε)
        (fun ν => ∏ i, activePairSign (α (E.active i)) (k i).val (η i) (ν i)) α f := by
    funext y
    simp only [F,Function.comp_apply,frozenCoordinates_endpoint,g,pairedInactiveFunction,pairedCoefficient,
      inactiveCoefficient,groupedAxes_corner_frozen]
    apply Finset.sum_congr rfl
    intro ν _
    change _ * (partialWithin α f _ / (multiFactorial α:ℝ)) = _ / (multiFactorial α:ℝ) * _
    simp only [E, groupedAxes, GroupedTaylorAxes.active]
    ring
  unfold endpointDetailFunction
  change (∏ j, zeroLevelWeight (v (R.axes (Sum.inr j))) (ε j)) *
      tensorApply R.r (fun j => axisDetail (G j) (b j)) (F ∘ toLp 2) = _
  rw [tensorDetail_sum_mixed G (fun j => bandGrid_pos _) F hb, hF]
  rfl

end LipschitzApproximation
