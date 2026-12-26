import LowOrderGrouping
import LowOrderRealization

open Set WithLp
open scoped BigOperators Matrix

namespace LipschitzApproximation

structure TaylorSupport {d : ℕ} (α : MultiIndex d) where
  q : ℕ
  m : ℕ
  axis : Fin (q+1) ⊕ Fin m ≃ Fin d
  active : ∀ i, 0 < α (axis (Sum.inl i))
  inactive : ∀ j, α (axis (Sum.inr j)) = 0

noncomputable def taylorSupport {d : ℕ} {α : MultiIndex d} (hα : 0 < order α) :
    TaylorSupport α := by
  let A := {i : Fin d // 0 < α i}
  let Z := {i : Fin d // ¬ 0 < α i}
  have hA : Nonempty A := by
    by_contra! h
    have hf (i : Fin d) : α i = 0 := by
      by_contra! hi
      exact h.false ⟨i,Nat.pos_of_ne_zero hi⟩
    simp [order,hf] at hα
  let q := Fintype.card A - 1
  have hq : Fintype.card A = q+1 := by
    have hAp := Fintype.card_pos_iff.mpr hA
    dsimp only [q]
    omega
  let E : Fin (q+1) ≃ A := (finCongr hq.symm).trans (Fintype.equivFin A).symm
  let E' : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  let e := (E.sumCongr E').trans (Equiv.sumCompl (fun i => 0 < α i))
  exact ⟨q, Fintype.card Z, e, fun i => (E i).2, fun j => Nat.eq_zero_of_not_pos (E' j).2⟩

theorem TaylorSupport.order_active {d : ℕ} {α : MultiIndex d} (S : TaylorSupport α) :
    order α = ∑ i, α (S.axis (Sum.inl i)) := by
  unfold order
  rw [← Equiv.sum_comp S.axis α, Fintype.sum_sum_type]
  simp [S.inactive]

theorem TaylorSupport.active_le_order {d : ℕ} {α : MultiIndex d} (S : TaylorSupport α) :
    S.q+1 ≤ order α := by
  rw [S.order_active]
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (S.q+1))))
    (f := fun _ => 1) (g := fun i => α (S.axis (Sum.inl i))) (fun i _ => S.active i)

theorem TaylorSupport.count {d : ℕ} {α : MultiIndex d} (S : TaylorSupport α) :
    S.q+1+S.m = d := by simpa using Fintype.card_congr S.axis

def refinementOuter {q p : ℕ} : Fin q ⊕ Fin p ≃ Fin (q+p) := finSumFinEquiv

def combinedGrids {q p : ℕ} (K : ℕ) (G : Fin p → ℕ) (i : Fin (q+p)) : ℕ :=
  Sum.elim (fun _ : Fin q => K) G (refinementOuter.symm i)

@[simp] theorem combinedGrids_active {q p K : ℕ} (G : Fin p → ℕ) (i : Fin q) :
    combinedGrids K G (refinementOuter (Sum.inl i)) = K := by simp [combinedGrids]

@[simp] theorem combinedGrids_detail {q p K : ℕ} (G : Fin p → ℕ) (i : Fin p) :
    combinedGrids (q := q) K G (refinementOuter (Sum.inr i)) = G i := by simp [combinedGrids]

theorem combinedGrids_pos {q p K : ℕ} (hK : 0 < K) {G : Fin p → ℕ} (hG : ∀ i, 0 < G i) :
    ∀ i : Fin (q+p), 0 < combinedGrids K G i := by
  intro i
  obtain ⟨j,rfl⟩ := refinementOuter.surjective i
  cases j <;> simp [hK,hG]

theorem combinedGrids_le {q p K : ℕ} {G : Fin p → ℕ} (hG : ∀ i, G i ≤ K) :
    ∀ i : Fin (q+p), combinedGrids K G i ≤ K := by
  intro i
  obtain ⟨j,rfl⟩ := refinementOuter.surjective i
  cases j <;> simp [hG]

theorem combinedGrids_count {q p K : ℕ} (G : Fin p → ℕ) :
    K * (∏ i : Fin (q+p), combinedGrids K G i) = K^(q+1) * ∏ j, G j := by
  have h : (∏ i : Fin (q+p), combinedGrids K G i) = K^q * ∏ j, G j := by
    rw [← Equiv.prod_comp (refinementOuter (q := q) (p := p)) (combinedGrids K G)]
    simp [Fintype.prod_sum_type]
  rw [h,pow_succ]
  ring

theorem bandGrid_le_grid {J : ℕ} (j : Fin (J+1)) : bandGrid j ≤ 2^J := by
  classical
  rw [← bandGrid_sum J]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

end LipschitzApproximation
