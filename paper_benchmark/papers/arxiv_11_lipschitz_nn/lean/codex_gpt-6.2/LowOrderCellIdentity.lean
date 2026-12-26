import LowOrderBranch

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

theorem groupedCellArray_sum {d q p m K : ℕ}
    (E : GroupedTaylorAxes d q p m) (α : MultiIndex d) (f : Point d → ℝ)
    (η : Fin (q+1) → Fin 2) (ε : Fin m → Fin 2) (G : Fin p → ℕ) (κ : ℝ)
    (hK : 0 < K) (hG : ∀ i, 0 < G i) {x : Point d} (hx : x ∈ cube d) :
    crossDetailScale (fun i => 1/(G i:ℝ)) κ *
      selectedCellDetail E.first E.other (combinedGrids K G)
        (groupedCellArray (K := K) E α f η ε G κ) x.ofLp =
    ((1/(K:ℝ))^(order α)/(2:ℝ)^(q+1)) *
      ∑ k : Fin (q+1) → Fin K, (∏ i, cellHat (1/K) (k i).val (x (E.active i))) *
        ∑ b : ∀ j, Fin (G j), (∏ i, cellHat (1/(G i:ℝ)) (b i).val (x (E.detail i))) *
          detailCoefficient E α f k η ε G b := by
  classical
  let KK := combinedGrids (q := q) K G
  let c := crossDetailScale (fun i => 1/(G i:ℝ)) κ
  let h : ℝ := 1/K
  let H (i : Fin p) : ℝ := 1/(G i:ℝ)
  have hh : 0 < h := one_div_pos.mpr (by exact_mod_cast hK)
  have hH (i : Fin p) : 0 < H i := one_div_pos.mpr (by exact_mod_cast hG i)
  have hc : 0 < c := crossDetailScale_pos hH _
  choose k hk using fun i : Fin (q+1) => uniformCell_exists hK (hx (E.active i))
  choose b hb using fun i : Fin p => uniformCell_exists (hG i) (hx (E.detail i))
  let v (j : Fin (q+p)) : ℕ :=
    Sum.elim (fun i : Fin q => (k i.succ).val) (fun i : Fin p => (b i).val) (refinementOuter.symm j)
  have hv (j : Fin (q+p)) : v j < KK j := by
    obtain ⟨i,rfl⟩ := refinementOuter.surjective j
    cases i with
    | inl i => simpa [v,KK] using (k i.succ).isLt
    | inr i => simpa [v,KK] using (b i).isLt
  let a (j : Fin (q+p)) : Fin (KK j) := ⟨v j,hv j⟩
  have ha : inOuterCell (fun i => 1/(KK i:ℝ)) v (fun i => x (E.other i)) := by
    intro j
    obtain ⟨i,rfl⟩ := refinementOuter.surjective j
    cases i with
    | inl i => simpa [v,KK,GroupedTaylorAxes.other] using hk i.succ
    | inr i => simpa [v,KK,GroupedTaylorAxes.other] using hb i
  let inner (u : Fin (q+1) → Fin K) :=
    ∑ b' : ∀ j, Fin (G j), (∏ i, cellHat (H i) (b' i).val (x (E.detail i))) *
      detailCoefficient E α f u η ε G b'
  have hkR :
      (∑ u : Fin (q+1) → Fin K, (∏ i, cellHat h (u i).val (x (E.active i))) * inner u) =
        (∏ i, cellHat h (k i).val (x (E.active i))) * inner k := by
    apply Finset.sum_eq_single k
    · intro k' _ hk'
      obtain ⟨i,hi⟩ : ∃ i, (k' i).val ≠ (k i).val := by
        by_contra! hn
        exact hk' (funext fun i => Fin.ext (hn i))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (cellHat_off_cell hh.le hi (hk i)), zero_mul]
    · simp
  have hbR : inner k =
      (∏ i, cellHat (H i) (b i).val (x (E.detail i))) * detailCoefficient E α f k η ε G b := by
    apply Finset.sum_eq_single b
    · intro b' _ hb'
      obtain ⟨i,hi⟩ : ∃ i, (b' i).val ≠ (b i).val := by
        by_contra! hn
        exact hb' (funext fun i => Fin.ext (hn i))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (cellHat_off_cell (hH i).le hi (hb i)), zero_mul]
    · simp
  change c * arrayCellDetail KK (groupedCellArray (K := K) E α f η ε G κ) (x E.first) (fun i => x (E.other i)) =
    (h^(order α)/(2:ℝ)^(q+1)) *
      ∑ u : Fin (q+1) → Fin K, (∏ i, cellHat h (u i).val (x (E.active i))) * inner u
  rw [arrayCellDetail_on_cell KK _ a _ _ ha, Finset.sum_eq_single (k 0)]
  · rw [hkR, hbR]
    have hA : groupedCellArray (K := K) E α f η ε G κ v (k 0) =
        (h^(order α)/(2:ℝ)^(q+1))*detailCoefficient E α f k η ε G b/c := by
      rw [groupedCellArray, dif_pos hv]
      have hk' : Fin.cons (k 0) (fun i : Fin q =>
          (⟨v (refinementOuter (Sum.inl i)), by simpa [KK] using hv (refinementOuter (Sum.inl i))⟩ : Fin K)) = k := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        apply Fin.ext
        simp [v]
      have hb' : (fun i : Fin p =>
          (⟨v (refinementOuter (q := q) (Sum.inr i)), by
            simpa [KK] using hv (refinementOuter (q := q) (Sum.inr i))⟩ : Fin (G i))) = b := by
        funext i
        apply Fin.ext
        simp [v]
      rw [hk',hb']
    change c * (groupedCellArray (K := K) E α f η ε G κ v (k 0) * cellHat h (k 0).val (x E.first) *
      ∏ i, cellHat (1/(KK i:ℝ)) (v i) (x (E.other i))) = _
    have hprod : (∏ i, cellHat (1/(KK i:ℝ)) (v i) (x (E.other i))) =
        (∏ i : Fin q, cellHat h (k i.succ).val (x (E.active i.succ))) *
          ∏ i, cellHat (H i) (b i).val (x (E.detail i)) := by
      rw [← Equiv.prod_comp (refinementOuter (q := q) (p := p))
        (fun i => cellHat (1/(KK i:ℝ)) (v i) (x (E.other i))), Fintype.prod_sum_type]
      simp [KK, v, GroupedTaylorAxes.other, h,H]
    rw [hA,hprod,Fin.prod_univ_succ]
    dsimp only [GroupedTaylorAxes.first,h,H]
    field_simp [hc.ne'] <;> ring
  · intro j _ hj
    have hne : j.val ≠ (k 0).val := fun h => hj (Fin.ext h)
    change _ * cellHat h j.val (x (E.active 0)) = 0
    rw [cellHat_off_cell hh.le hne (hk 0), mul_zero]
  · simp

end LipschitzApproximation
