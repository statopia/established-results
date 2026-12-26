import LowOrderCoefficient

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

theorem axisInterpolation_finiteAxis (K : ℕ) (x : ℝ) :
    axisInterpolation K x = finiteAxis
      (fun j : Fin (K+1) => hat ((K:ℝ)*x-j.val)) (fun j => (j.val:ℝ)/K) := by
  ext f
  simp only [axisInterpolation, finiteAxis, LinearMap.coe_mk, AddHom.coe_mk, linearBlend]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

noncomputable def pairedInactiveFunction {d K : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    (f : Point d → ℝ) (k : Fin (S.q+1) → Fin K) (η : Fin (S.q+1) → Fin 2) (z : Vec S.m) : ℝ :=
  pairedCoefficient (fun i => α (S.axis (Sum.inl i))) k η
    (fun v => partialWithin α f (toLp 2 (mergeCoordinates S.axis v z)) / multiFactorial α)

theorem lowOrder_term_active_expansion {d K : ℕ} (hK : 0 < K) {α : MultiIndex d}
    (S : TaylorSupport α) (f : Point d → ℝ) {x : Point d} (hx : x ∈ cube d) :
    taylorTerm K α f x =
      ((1/(K:ℝ))^(order α)/(2:ℝ)^(S.q+1)) *
      ∑ η : Fin (S.q+1) → Fin 2, (∏ i, nodalPair K (α (S.axis (Sum.inl i))) (η i)
        (x (S.axis (Sum.inl i)))) *
      ∑ k : Fin (S.q+1) → Fin K, (∏ i, cellHat (1/K) (k i).val (x (S.axis (Sum.inl i)))) *
        tensorApply S.m (fun j => axisInterpolation K (x (S.axis (Sum.inr j))))
          (pairedInactiveFunction S f k η) := by
  let A (i : Fin (S.q+1)) := axisTaylor K (α (S.axis (Sum.inl i))) (x (S.axis (Sum.inl i)))
  let B (j : Fin S.m) := axisInterpolation K (x (S.axis (Sum.inr j)))
  let g (v : Vec d) := partialWithin α f (toLp 2 v) / (multiFactorial α : ℝ)
  have hAxes : (fun i => axisTaylor K (α i) (x i)) = partitionAxes S.axis A B := by
    funext i
    obtain ⟨j,rfl⟩ := S.axis.surjective i
    cases j with
    | inl j => simp [partitionAxes,A]
    | inr j => simp [partitionAxes,B,S.inactive,axisTaylor_zero]
  rw [taylorTerm_tensor, hAxes]
  let I : Fin (S.q+1) ⊕ Fin S.m → Type :=
    Sum.elim (fun _ => Fin K × Fin 2 × Fin 2) (fun _ => Fin (K+1))
  letI (j : Fin (S.q+1) ⊕ Fin S.m) : Fintype (I j) := by
    cases j <;> dsimp [I] <;> infer_instance
  let w : ∀ j, I j → ℝ := fun j => Sum.casesOn j
    (fun i => activeCellWeight K (α (S.axis (Sum.inl i))) (x (S.axis (Sum.inl i))))
    (fun i j => hat ((K:ℝ)*x (S.axis (Sum.inr i))-j.val))
  let t : ∀ j, I j → ℝ := fun j => Sum.casesOn j
    (fun _ => activeCellSite) (fun _ j => (j.val:ℝ)/K)
  have hw : partitionAxes S.axis A B = fun i => finiteAxis (w (S.axis.symm i)) (t (S.axis.symm i)) := by
    funext i
    obtain ⟨j,rfl⟩ := S.axis.surjective i
    change Sum.elim A B (S.axis.symm (S.axis j)) =
      (fun l => finiteAxis (w l) (t l)) (S.axis.symm (S.axis j))
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl j => exact axisTaylor_cells hK (S.active j) (hx _)
    | inr j => exact axisInterpolation_finiteAxis _ _
  change tensorApply d (partitionAxes S.axis A B) g = _
  rw [hw, tensorApply_partition_finiteFamily S.axis I w t]
  have hweights (v : Fin S.m → Fin (K+1)) :
      (∏ j, w (Sum.inr j) (v j)) =
        ∏ j, hat ((K:ℝ)*x (S.axis (Sum.inr j))-(v j).val) := rfl
  simp_rw [hweights]
  have hsum := fun v : Fin S.m → Fin (K+1) => lowOrder_active_group
    (fun i => α (S.axis (Sum.inl i))) hK S.active
    (fun i => x (S.axis (Sum.inl i))) (fun i => hx _)
    (fun v₁ => g (mergeCoordinates S.axis v₁ (fun j => (v j).val/(K:ℝ))))
  have hsum' (v : Fin S.m → Fin (K+1)) :
      tensorApply (S.q+1) (fun i => finiteAxis (w (Sum.inl i)) (t (Sum.inl i)))
        (fun v₁ => g (mergeCoordinates S.axis v₁ (fun j => t (Sum.inr j) (v j)))) =
      ((1/(K:ℝ))^(order α)/(2:ℝ)^(S.q+1)) *
      ∑ η : Fin (S.q+1) → Fin 2, (∏ i, nodalPair K (α (S.axis (Sum.inl i))) (η i)
        (x (S.axis (Sum.inl i)))) *
      ∑ k : Fin (S.q+1) → Fin K, (∏ i, cellHat (1/K) (k i).val (x (S.axis (Sum.inl i)))) *
        pairedInactiveFunction S f k η (fun j => (v j).val/(K:ℝ)) := by
    have hEq : (fun i => finiteAxis (w (Sum.inl i)) (t (Sum.inl i))) = A := by
      funext i
      exact (axisTaylor_cells hK (S.active i) (hx _)).symm
    rw [hEq, S.order_active]
    exact hsum v
  simp_rw [hsum', tensorApply_interpolation, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem lowOrder_term_refinement {d J : ℕ} {α : MultiIndex d}
    (S : TaylorSupport α) (f : Point d → ℝ) {x : Point d} (hx : x ∈ cube d) :
    taylorTerm (2^J) α f x =
      ((1/((2:ℝ)^J))^(order α)/(2:ℝ)^(S.q+1)) *
      ∑ η : Fin (S.q+1) → Fin 2, (∏ i, nodalPair (2^J) (α (S.axis (Sum.inl i))) (η i)
        (x (S.axis (Sum.inl i)))) *
      ∑ k : Fin (S.q+1) → Fin (2^J), (∏ i, cellHat (1/((2:ℝ)^J)) (k i).val (x (S.axis (Sum.inl i)))) *
        ∑ σ : Fin S.m → Fin (J+1),
          tensorApply S.m (fun j => axisBand J (x (S.axis (Sum.inr j))) (σ j))
            (pairedInactiveFunction S f k η) := by
  rw [lowOrder_term_active_expansion (by positivity : 0 < (2:ℕ)^J) S f hx]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [← tensorApply_sum, axisBand_sum]

end LipschitzApproximation
