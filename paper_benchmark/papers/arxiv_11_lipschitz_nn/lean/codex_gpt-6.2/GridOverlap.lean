import LocalPatch

open scoped BigOperators

namespace LipschitzApproximation

noncomputable def activeNodes {d K : ℕ} (x : Point d) : Finset (Node d K) :=
  Finset.univ.filter fun τ => 0 < gridWeight τ x

private noncomputable def active1 (K : ℕ) (t : ℝ) : Finset (Fin (K+1)) :=
  Finset.univ.filter (fun j => 0 < hat (t - j.val))

private theorem active1_card_le {K : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (active1 K t).card ≤ 2 := by
  let k := ⌊t⌋₊
  have hlo : (k : ℝ) ≤ t := Nat.floor_le ht
  have hhi : t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : (active1 K t).image Fin.val ⊆ ({k, k+1} : Finset ℕ) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hpos : 0 < hat (t - (j.val : ℝ)) := (Finset.mem_filter.mp hj).2
    obtain ⟨hsub₁, hsub₂⟩ := abs_lt.mp ((hat_pos_iff _).mp hpos)
    have hL : k ≤ j.val := by
      by_contra! h
      have h' : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith
    have hR : j.val ≤ k+1 := by
      by_contra! h
      have h' : (k : ℝ) + 2 ≤ j.val := by exact_mod_cast h
      linarith
    exact Finset.mem_insert.mpr (by
      rcases (show j.val = k ∨ j.val = k+1 by omega) with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mpr h))
  have hcard := Finset.card_le_card hs
  rwa [Finset.card_image_of_injective _ Fin.val_injective,
    Finset.card_pair (by omega)] at hcard

theorem gridWeight_pos_iff {d K : ℕ} (τ : Node d K) (x : Point d) :
    0 < gridWeight τ x ↔ ∀ i, 0 < hat (normalizedCoordinate τ x i) := by
  constructor
  · intro h i
    have hn := hat_nonneg (normalizedCoordinate τ x i)
    refine lt_of_le_of_ne hn ?_
    intro he
    have hz : gridWeight τ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) he.symm
    exact (lt_irrefl 0 (hz ▸ h)).elim
  · intro h
    exact Finset.prod_pos fun i _ => h i

theorem activeNodes_card_le {d K : ℕ} {x : Point d} (hx : x ∈ cube d) :
    (activeNodes (K := K) x).card ≤ 2^d := by
  classical
  have he : activeNodes (K := K) x =
      Fintype.piFinset (fun i : Fin d => active1 K ((K : ℝ) * x i)) := by
    ext τ
    simp only [activeNodes, Finset.mem_filter, Finset.mem_univ, true_and, gridWeight_pos_iff,
      Fintype.mem_piFinset, active1, normalizedCoordinate]
  rw [he, Fintype.card_piFinset]
  calc
    _ ≤ ∏ _ : Fin d, (2 : ℕ) := Finset.prod_le_prod' fun i _ =>
      active1_card_le (mul_nonneg (Nat.cast_nonneg _) (hx i).1)
    _ = _ := by simp

end LipschitzApproximation
