import LowOrderRefinement
import SignedSum
import ZerothOrder

open Set WithLp
open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

abbrev LowTermIndex {d : ℕ} {α : MultiIndex d} (S : TaylorSupport α) (J : ℕ) :=
  (Fin (S.q+1) → Fin 2) × (RefinementTerm S.m J × (Fin (S.q+1) → Fin 2))

noncomputable def lowTermAxes {d J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    (v : LowTermIndex S J) :=
  groupedAxes S (refinementSplit v.2.1.1)

noncomputable def lowTermGrids {d J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    (v : LowTermIndex S J) : Fin (refinementSplit v.2.1.1).r → ℕ :=
  fun j => bandGrid (v.2.1.1 ((refinementSplit v.2.1.1).axes (Sum.inl j)))

def lowTermAllowed {d : ℕ} {α : MultiIndex d} (S : TaylorSupport α) (η : Fin (S.q+1) → Fin 2) :=
  ∀ i, α (S.axis (Sum.inl i)) = 1 → η i = 1

noncomputable def geometricSign {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) (α : MultiIndex d)
    (η γ : Fin (q+1) → Fin 2) : ℝ :=
  (∏ i, if γ i = 0 then (-1:ℝ)^(α (E.active i)+(η i).val) else 1)/(2:ℝ)^(q+1)

theorem geometricSign_abs_le_one {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) (α : MultiIndex d)
    (η γ : Fin (q+1) → Fin 2) : |geometricSign E α η γ| ≤ 1 := by
  have hval (i : Fin (q+1)) : |if γ i = 0 then (-1:ℝ)^(α (E.active i)+(η i).val) else 1| = 1 := by
    split <;> simp [abs_pow]
  unfold geometricSign
  rw [abs_div, Finset.abs_prod]
  simp only [hval, Finset.prod_const_one, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (div_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem groupedFactors_sum {d q p m K : ℕ} (E : GroupedTaylorAxes d q p m) (α : MultiIndex d)
    (η : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) (x : Vec d) :
    (∏ i, nodalPair K (α (E.active i)) (η i) (x (E.active i))) *
      (∏ j, zeroLevelWeight (x (E.endpoint j)) (ε j)) =
    ∑ γ : Fin (q+1) → Fin 2, geometricSign E α η γ * ∏ i, (E.factorFamily α γ ε i).value K x := by
  simp_rw [nodalPair_expand, Finset.prod_mul_distrib, Fintype.prod_sum (κ := fun _ : Fin (q+1) => Fin 2)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro γ _
  rw [E.factorFamily_prod, geometricSign, Finset.prod_mul_distrib, one_div_pow]
  ring

noncomputable def lowTermScale {d J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    (v : LowTermIndex S J) (κ : ℝ) : ℝ := by
  classical
  exact if lowTermAllowed S v.1 then
    (crossDetailScale (fun j => 1/(lowTermGrids S v j:ℝ)) κ) *
      geometricSign (lowTermAxes S v) α v.1 v.2.2
  else 0

noncomputable def lowTermFunction {d J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    (v : LowTermIndex S J) (f : Point d → ℝ) (κ : ℝ) (x : Point d) : ℝ :=
  let E := lowTermAxes S v
  let K : ℕ := 2^J
  let G := lowTermGrids S v
  selectedCellDetail E.first E.other (combinedGrids K G)
    (groupedCellArray (K := K) E α f v.1 v.2.1.2 G κ) x.ofLp *
    ∏ i, (E.factorFamily α v.2.2 v.2.1.2 i).value K x.ofLp

theorem lowTermScale_bound {d J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    (v : LowTermIndex S J) (κ : ℝ) :
    |lowTermScale S v κ| ≤ ∏ j, bandScale κ (v.2.1.1 j) := by
  classical
  unfold lowTermScale
  by_cases h : lowTermAllowed S v.1
  · rw [if_pos h, abs_mul, abs_of_nonneg (crossDetailScale_pos
      (fun j => one_div_pos.mpr (by exact_mod_cast bandGrid_pos (v.2.1.1 _))) κ).le]
    simp only [lowTermGrids]
    rw [(refinementSplit v.2.1.1).scale_product κ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
      (geometricSign_abs_le_one _ _ _ _)
  · rw [if_neg h, abs_zero]
    exact Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _


theorem lowTerm_sum_exact {d J : ℕ} {α : MultiIndex d} (S : TaylorSupport α)
    (f : Point d → ℝ) (κ : ℝ) {x : Point d} (hx : x ∈ cube d) :
    taylorTerm (2^J) α f x =
      ∑ v : LowTermIndex S J, lowTermScale S v κ * lowTermFunction S v f κ x := by
  classical
  let K : ℕ := 2^J
  have hK : 0 < K := by dsimp [K]; positivity
  have hK' : (K:ℝ) = (2:ℝ)^J := by simp [K]
  rw [lowOrder_term_refinement S f hx, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  by_cases hη : lowTermAllowed S η
  · let P := ∏ i, nodalPair K (α (S.axis (Sum.inl i))) (η i) (x (S.axis (Sum.inl i)))
    let h : ℝ := 1/K
    let C := h^(order α)/(2:ℝ)^(S.q+1)
    let T (k : Fin (S.q+1) → Fin K) :=
      ∏ i, cellHat h (k i).val (x (S.axis (Sum.inl i)))
    let paired (k : Fin (S.q+1) → Fin K) (σ : Fin S.m → Fin (J+1)) :=
      tensorApply S.m (fun j => axisBand J (x (S.axis (Sum.inr j))) (σ j))
        (pairedInactiveFunction S f k η)
    let E (v : RefinementTerm S.m J) := groupedAxes S (refinementSplit v.1)
    let G (v : RefinementTerm S.m J) (j : Fin (refinementSplit v.1).r) :=
      bandGrid (v.1 ((refinementSplit v.1).axes (Sum.inl j)))
    let c (v : RefinementTerm S.m J) := crossDetailScale (fun j => 1/(G v j:ℝ)) κ
    let D (v : RefinementTerm S.m J) :=
      selectedCellDetail (E v).first (E v).other (combinedGrids K (G v))
        (groupedCellArray (K := K) (E v) α f η v.2 (G v) κ) x.ofLp
    let B (v : RefinementTerm S.m J) := ∏ j, zeroLevelWeight (x ((E v).endpoint j)) (v.2 j)
    let M (v : RefinementTerm S.m J) (k : Fin (S.q+1) → Fin K) :=
      ∑ b : ∀ j, Fin (G v j), (∏ j, cellHat (1/(G v j:ℝ)) (b j).val (x ((E v).detail j))) *
        detailCoefficient (E v) α f k η v.2 (G v) b
    have hBand (k : Fin (S.q+1) → Fin K) (σ : Fin S.m → Fin (J+1)) :
        paired k σ = ∑ ε : Fin (refinementSplit σ).n → Fin 2, B ⟨σ,ε⟩*M ⟨σ,ε⟩ k :=
      lowOrder_refinementBand S f k η σ (refinementSplit σ) hx
    have hD (v : RefinementTerm S.m J) : c v * D v = C*∑ k, T k * M v k :=
      groupedCellArray_sum (E v) α f η v.2 (G v) κ hK (fun j => bandGrid_pos _) hx
    have hγ (v : RefinementTerm S.m J) :
        ∑ γ : Fin (S.q+1) → Fin 2,
          lowTermScale S (η,v,γ) κ * lowTermFunction S (η,v,γ) f κ x =
        c v * D v * (P * B v) := by
      rw [show P*B v = _ from groupedFactors_sum (K := K) (E v) α η v.2 x.ofLp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro γ _
      rw [lowTermScale, if_pos hη]
      let Z := ∏ i, ((E v).factorFamily α γ v.2 i).value K x.ofLp
      change (c v * geometricSign (E v) α η γ)*(D v*Z) =
        (c v*D v)*(geometricSign (E v) α η γ*Z)
      ring
    simp only [← hK']
    change C * (P * ∑ k, T k * ∑ σ, paired k σ) =
      ∑ v : RefinementTerm S.m J × (Fin (S.q+1) → Fin 2),
        lowTermScale S (η,v.1,v.2) κ * lowTermFunction S (η,v.1,v.2) f κ x
    rw [Fintype.sum_prod_type]
    simp_rw [hγ, hD, hBand]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ε _
    apply Finset.sum_congr rfl
    intro k _
    ring
  · unfold lowTermAllowed at hη
    push_neg at hη
    obtain ⟨i,hi,hne⟩ := hη
    have hzero : η i = 0 := by
      have hlt := (η i).isLt
      apply Fin.ext
      by_contra! hn
      exact hne (Fin.ext (by omega))
    have hP : (∏ j, nodalPair (2^J) (α (S.axis (Sum.inl j))) (η j) (x (S.axis (Sum.inl j)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,hzero,nodalPair_one_even])
    have hη' : ¬lowTermAllowed S η := fun h => hne (h i hi)
    simp [hP, lowTermScale, hη']

end LipschitzApproximation
