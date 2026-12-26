import LowOrderTensor
import LowOrderEnvelope

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

private def tripleFunctionEquiv (ι₁ ι₂ ι₃ : Type*) {q : ℕ} :
    (Fin q → ι₁ × ι₂ × ι₃) ≃ (Fin q → ι₁) × (Fin q → ι₂) × (Fin q → ι₃) where
  toFun a := (fun i => (a i).1, fun i => (a i).2.1, fun i => (a i).2.2)
  invFun a i := (a.1 i, a.2.1 i, a.2.2 i)
  left_inv a := by funext i; exact Prod.mk.eta
  right_inv a := by obtain ⟨_,_,_⟩ := a; rfl

noncomputable def pairedCoefficient {q K : ℕ} (α : Fin q → ℕ)
    (k : Fin q → Fin K) (η : Fin q → Fin 2) (g : Vec q → ℝ) : ℝ :=
  ∑ ν : Fin q → Fin 2, (∏ i, activePairSign (α i) (k i).val (η i) (ν i)) *
    g (fun i => (((k i).val:ℝ)+(ν i).val)*(1/K))

theorem lowOrder_active_group {q K : ℕ} (α : Fin q → ℕ) (hK : 0 < K)
    (hα : ∀ i, 0 < α i) (x : Vec q) (hx : ∀ i, x i ∈ Icc 0 1) (g : Vec q → ℝ) :
    tensorApply q (fun i => axisTaylor K (α i) (x i)) g =
      ((1/(K:ℝ))^(∑ i, α i)/(2:ℝ)^q) *
        ∑ η : Fin q → Fin 2, (∏ i, nodalPair K (α i) (η i) (x i)) *
          ∑ k : Fin q → Fin K, (∏ i, cellHat (1/K) (k i).val (x i)) *
            pairedCoefficient α k η g := by
  simp_rw [axisTaylor_cells hK (hα _) (hx _)]
  rw [tensorApply_finiteAxis]
  let A (w : Fin q → Fin K × Fin 2 × Fin 2) :=
    (∏ i, activeCellWeight K (α i) (x i) (w i)) * g (fun i => activeCellSite (w i))
  change (∑ w, A w) = _
  let e := tripleFunctionEquiv (Fin K) (Fin 2) (Fin 2) (q := q)
  have he : (∑ w, A w) = ∑ k : Fin q → Fin K, ∑ η : Fin q → Fin 2, ∑ ν : Fin q → Fin 2,
      A (fun i => (k i,η i,ν i)) := by
    calc
      (∑ w, A w) = ∑ v, A (e.symm v) := Fintype.sum_equiv e _ _ (fun w => by simp)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rfl
  rw [he, Finset.sum_comm]
  simp only [pairedCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro ν _
  simp only [A, activeCellWeight, activeCellSite, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    ← Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem pairedCoefficient_holder {d q m K : ℕ} {s : ℝ} (hK : 0 < K)
    (e : Fin q ⊕ Fin m ≃ Fin d) {f : Point d → ℝ} (hf : HolderOnCube s 1 f)
    (α : MultiIndex d) (hα : order α ≤ degree s)
    (η : Fin q → Fin 2) (k : Fin q → Fin K) :
    HolderOnCube (s-order α) ((2:ℝ)^q)
      (fun z => pairedCoefficient (fun i => α (e (Sum.inl i))) k η
        (fun v => partialWithin α f (toLp 2 (mergeCoordinates e v z.ofLp)) / multiFactorial α)) := by
  let v (ν : Fin q → Fin 2) : Vec q := fun i => (((k i).val:ℝ)+(ν i).val)*(1/K)
  let a (ν : Fin q → Fin 2) : Point d := toLp 2 (mergeCoordinates e (v ν) 0)
  let E : Fin m ↪ Fin d := ⟨fun j => e (Sum.inr j), e.injective.comp Sum.inr_injective⟩
  have ha (ν : Fin q → Fin 2) : a ν ∈ cube d := by
    intro j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl j =>
      change mergeCoordinates e (v ν) 0 (e (Sum.inl j)) ∈ _
      rw [mergeCoordinates_inl]
      have hKv : ((k j).val:ℝ)+(ν j).val ≤ K := by
        exact_mod_cast (show (k j).val+(ν j).val ≤ K by have := (ν j).isLt; have := (k j).isLt; omega)
      exact ⟨by dsimp [v]; positivity, by
        dsimp only [v]
        rw [← div_eq_mul_one_div]
        exact (div_le_one (by exact_mod_cast hK)).mpr hKv⟩
    | inr j =>
      change mergeCoordinates e (v ν) 0 (e (Sum.inr j)) ∈ _
      simp
  let sign (ν : Fin q → Fin 2) :=
    ∏ i, activePairSign (α (e (Sum.inl i))) (k i).val (η i) (ν i)
  have hsign (ν : Fin q → Fin 2) : |sign ν| ≤ 1 := by
    simp [sign, Finset.abs_prod, abs_activePairSign]
  have he (ν : Fin q → Fin 2) (z : Point m) :
      frozenCoordinates E (a ν) z = toLp 2 (mergeCoordinates e (v ν) z.ofLp) := by
    ext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl j =>
      rw [frozenCoordinates_off_image]
      · change mergeCoordinates e (v ν) 0 (e (Sum.inl j)) =
          mergeCoordinates e (v ν) z.ofLp (e (Sum.inl j))
        rw [mergeCoordinates_inl, mergeCoordinates_inl]
      · rintro ⟨i, hi⟩
        exact Sum.inr_ne_inl (e.injective hi)
    | inr j =>
      rw [show e (Sum.inr j) = E j from rfl, frozenCoordinates_image]
      exact (mergeCoordinates_inr e (v ν) z.ofLp j).symm
  convert inactiveCoefficient_holder E ha hsign hα hf using 1
  funext z
  simp only [pairedCoefficient, inactiveCoefficient, sign, he]
  apply Finset.sum_congr rfl
  intro ν _
  ring

end LipschitzApproximation
