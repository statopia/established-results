import LowOrderExpansion

open Set WithLp
open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

def GroupedTaylorAxes.first {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) : Fin d :=
  E.active 0

def GroupedTaylorAxes.other {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) (i : Fin (q+p)) : Fin d :=
  Sum.elim (fun j : Fin q => E.active j.succ) E.detail (refinementOuter.symm i)

noncomputable def groupedCellArray {d q p m K : ℕ}
    (E : GroupedTaylorAxes d q p m) (α : MultiIndex d) (f : Point d → ℝ)
    (η : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) (G : Fin p → ℕ) (κ : ℝ)
    (a : Fin (q+p) → ℕ) (j : Fin K) : ℝ :=
  if ha : ∀ i, a i < combinedGrids K G i then
    let k : Fin (q+1) → Fin K := Fin.cons j (fun i =>
      ⟨a (refinementOuter (Sum.inl i)), by simpa using ha (refinementOuter (Sum.inl i))⟩)
    let b : ∀ i, Fin (G i) := fun i =>
      ⟨a (refinementOuter (q := q) (Sum.inr i)), by simpa using ha (refinementOuter (q := q) (Sum.inr i))⟩
    ((1/(K:ℝ))^(order α)/(2:ℝ)^(q+1)) * detailCoefficient E α f k η ε G b /
      crossDetailScale (fun i => 1/(G i:ℝ)) κ
  else 0

theorem groupedCellArray_envelope {d q p m K : ℕ}
    (E : GroupedTaylorAxes d q p m) (α : MultiIndex d) (f : Point d → ℝ)
    (η : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) (G : Fin p → ℕ) (hK : 0 < K)
    (hG : ∀ i, 0 < G i) (hGK : ∀ i, G i ≤ K)
    {κ ζ F : ℝ} (hκζ : κ ≤ ζ) (hF : 0 < F)
    (hcoeff : ∀ (k : Fin (q+1) → Fin K) (b : ∀ i, Fin (G i)),
      (1/(K:ℝ))^((order α:ℝ)-1-((q+1:ℕ):ℝ)/2) *
        |detailCoefficient E α f k η ε G b| ≤ F * ∏ i, (1/(G i:ℝ))^(1/2+ζ)) :
    ∀ a j, |groupedCellArray (K := K) E α f η ε G κ a j| ≤
      weightedEnvelope K (combinedGrids (q := q) K G) F := by
  intro a j
  unfold groupedCellArray
  split
  · exact lowOrderCoefficient_envelope (combinedGrids (q := q) K G) G hK hG
      (combinedGrids_count G) hκζ hF.le (hcoeff _ _)
  · rw [abs_zero]
    exact (weightedEnvelope_bounds hK (combinedGrids_pos hK hG) (combinedGrids_le hGK) hF).1.le

private abbrev FactorIndex {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) (α : MultiIndex d) :=
  Fin (q+1) ⊕ (Σ i : Fin (q+1), Fin (α (E.active i)-1)) ⊕ Fin m

noncomputable def GroupedTaylorAxes.factorFamily {d q p m : ℕ}
    (E : GroupedTaylorAxes d q p m) (α : MultiIndex d) (γ : Fin (q+1) → Fin 2)
    (ε : Fin m → Fin 2) : FactorIndex E α → LowOrderSignal d :=
  fun j => match j with
    | .inl i => .nodalMax (E.active i)
    | .inr (.inl i) => .nodalParity (E.active i.1) (i.1 |> γ |> fun b => b ≠ 0)
    | .inr (.inr i) => .endpoint (E.endpoint i) (ε i)

theorem GroupedTaylorAxes.factorFamily_prod {d q p m K : ℕ}
    (E : GroupedTaylorAxes d q p m) (α : MultiIndex d) (γ : Fin (q+1) → Fin 2)
    (ε : Fin m → Fin 2) (x : Vec d) :
    (∏ i, (E.factorFamily α γ ε i).value K x) =
      (∏ i, nodalMax K (x (E.active i)) *
        (nodalCellValue K (γ i ≠ 0) (x (E.active i)))^(α (E.active i)-1)) *
        ∏ j, zeroLevelWeight (x (E.endpoint j)) (ε j) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [GroupedTaylorAxes.factorFamily, LowOrderSignal.value, Finset.prod_mul_distrib]
  have he (i : Fin (q+1)) :
      (∏ _ : Fin (α (E.active i)-1), nodalCellValue K (γ i ≠ 0) (x (E.active i))) =
        (nodalCellValue K (γ i ≠ 0) (x (E.active i)))^(α (E.active i)-1) := by simp
  have hprod :
      (∏ i : Fin (q+1), ∏ _ : Fin (α (E.active i)-1),
        nodalCellValue K (γ i ≠ 0) (x (E.active i))) =
        ∏ i, (nodalCellValue K (γ i ≠ 0) (x (E.active i)))^(α (E.active i)-1) :=
    Finset.prod_congr rfl (fun i _ => he i)
  rw [hprod]
  ring

theorem groupedBranch_ssnn {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) (α : MultiIndex d)
    {F : ℝ} (hF : 0 < F) :
    ∃ (C W : ℕ) (G₀ : ℝ), 0 ≤ G₀ ∧
      ∀ {K : ℕ} (hK : 0 < K) (G : Fin p → ℕ) (hG : ∀ j, 0 < G j) (hGK : ∀ j, G j ≤ K)
        (η : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) (γ : Fin (q+1) → Fin 2)
        (f : Point d → ℝ) {κ ζ : ℝ} (hκζ : κ ≤ ζ)
        (hcoeff : ∀ (k : Fin (q+1) → Fin K) (b : ∀ j, Fin (G j)),
          (1/(K:ℝ))^((order α:ℝ)-1-((q+1:ℕ):ℝ)/2) *
            |detailCoefficient E α f k η ε G b| ≤ F * ∏ i, (1/(G i:ℝ))^(1/2+ζ)) (M : ℕ),
      ∃ N : Network d 1, 0 < N.depth ∧
        N.depth ≤ C*(K^(q+1)*(∏ j, G j)+(M+1)) ∧
        N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G₀ ∧
        ∀ x ∈ cube d,
          |N.scalar x.ofLp -
            selectedCellDetail E.first E.other (combinedGrids K G)
              (groupedCellArray (K := K) E α f η ε G κ) x.ofLp *
              ∏ i, (E.factorFamily α γ ε i).value K x.ofLp| ≤ G₀*mesh (M+1)^2 ∧
          |N.scalar x.ofLp| ≤ G₀ := by
  classical
  let T := FactorIndex E α
  let e := (Fintype.equivFin T).symm
  obtain ⟨C,W,G₀,hG₀,hbase⟩ := lowOrderRealization (d := d) (n := q+p) (p := Fintype.card T) hF
  refine ⟨C,W,G₀,hG₀,?_⟩
  intro K hK G hG hGK η ε γ f κ ζ hκζ hcoeff M
  let KK := combinedGrids (q := q) K G
  obtain ⟨N,hNd,hNC,hNw,hNg,hNe⟩ := hbase KK hK
    (combinedGrids_pos hK hG) (combinedGrids_le hGK) E.first E.other
    ((E.factorFamily α γ ε) ∘ e) (groupedCellArray (K := K) E α f η ε G κ)
    (groupedCellArray_envelope E α f η ε G hK hG hGK hκζ hF hcoeff) M
  refine ⟨N,hNd,?_,hNw,hNg,?_⟩
  · simpa only [KK, combinedGrids_count] using hNC
  · intro x hx
    have he := hNe x.ofLp (fun j => hx j)
    have hp := Equiv.prod_comp e (fun i => (E.factorFamily α γ ε i).value K x.ofLp)
    simpa only [KK, Function.comp_apply, hp] using he


theorem GroupedTaylorAxes.dimension_bound {d q p m : ℕ} (E : GroupedTaylorAxes d q p m) :
    q+1+p ≤ d := by
  have h₁ : q+1+E.inactiveCount = d := by simpa using Fintype.card_congr E.outer
  have h₂ : p+m = E.inactiveCount := by simpa using Fintype.card_congr E.inner
  omega

theorem detailCoefficient_weighted {d q p m K : ℕ} (E : GroupedTaylorAxes d q p m)
    (hK : 0 < K) {s : ℝ} {f : Point d → ℝ} (hf : HolderOnCube s 1 f)
    (α : MultiIndex d) (hα : order α ≤ degree s)
    (hact : ∀ i, 0 < α (E.active i)) (hr : q+1 ≤ order α)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1/4)
    (hmargin : 1+(d:ℝ)*(1/2+ζ) < s)
    (η : Fin (q+1) → Fin 2) (hη : ∀ i, α (E.active i) = 1 → η i = 1)
    (ε : Fin m → Fin 2) (G : Fin p → ℕ) (hG : ∀ i, 0 < G i) (hGK : ∀ i, G i ≤ K)
    (k : Fin (q+1) → Fin K) (b : ∀ j, Fin (G j)) :
    (1/(K:ℝ))^((order α:ℝ)-1-((q+1:ℕ):ℝ)/2) *
      |detailCoefficient E α f k η ε G b| ≤ (2:ℝ)^d * ∏ j, (1/(G j:ℝ))^(1/2+ζ) := by
  have hd := E.dimension_bound
  have hd' : ((q+1:ℕ):ℝ)+(p:ℝ) ≤ d := by exact_mod_cast hd
  have hmargin' : 1 + ((q+1:ℕ):ℝ)/2 + (p:ℝ)*(1/2+ζ) < s := by
    have hm := mul_le_mul_of_nonneg_right hd' (show 0 ≤ (1/2:ℝ)+ζ by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (q+1)) hζ]
  have hs₁ : 3/2 < s := by
    have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith [mul_nonneg (Nat.cast_nonneg d) hζ]
  have hs₀ : 0 < s := by linarith
  have har : (order α:ℝ) < s := by
    have hc : (order α:ℝ) ≤ degree s := by exact_mod_cast hα
    linarith [(degree_fraction hs₀).1]
  have hP : 0 ≤ ∏ j, (1/(G j:ℝ))^(1/2+ζ) :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _
  by_cases hr₂ : 2 ≤ order α
  · exact (detailCoefficient_weighted_ge_two E hK hf α hα har hr₂ hr hζ hζ₁ hmargin' k η ε G hG hGK b).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) hP)
  · have hα₁ : order α = 1 := by omega
    have hq : q = 0 := by omega
    subst q
    have he : α (E.active 0) = 1 := by
      have hle : α (E.active 0) ≤ order α :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ _)
      have hp := hact 0
      omega
    have hη₁ : η = 1 := by funext j; fin_cases j; exact hη 0 he
    subst η
    have hh := detailCoefficient_weighted_first E hK hf hs₁ α hα₁ he hζ hζ₁
      (by norm_num at hmargin'; linarith) k ε G hG hGK b
    have hpow : (2:ℝ)^p ≤ (2:ℝ)^d := pow_le_pow_right₀ (by norm_num) (by omega)
    have hx : (order α:ℝ)-1-(((0+1:ℕ):ℝ)/2) = -(1/2:ℝ) := by norm_num [hα₁]
    rw [hx]
    exact hh.trans (mul_le_mul_of_nonneg_right hpow hP)

end LipschitzApproximation
