import MixedDifference

open Set
open scoped BigOperators

namespace LipschitzApproximation

private def exponentPolytope (d : ℕ) (ρ : ℝ) : Set (Fin d → ℝ) :=
  Icc 0 (fun _ => 2) ∩ {γ | ∑ i, γ i ≤ ρ}

private theorem exponentPolytope_convex (d : ℕ) (ρ : ℝ) :
    Convex ℝ (exponentPolytope d ρ) := by
  refine (convex_Icc _ _).inter ?_
  intro x hx y hy a b ha hb hab
  change (∑ i, (a * x i + b * y i)) ≤ ρ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ a * ρ + b * ρ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = ρ := by rw [← add_mul, hab, one_mul]

private theorem exponentPolytope_compact (d : ℕ) (ρ : ℝ) :
    IsCompact (exponentPolytope d ρ) := by
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

private theorem extreme_single_fractional {d : ℕ} {ρ : ℝ} {γ : Fin d → ℝ}
    (hγ : γ ∈ (exponentPolytope d ρ).extremePoints ℝ)
    (i j : Fin d) (hi : γ i ≠ 0 ∧ γ i ≠ 2) (hj : γ j ≠ 0 ∧ γ j ≠ 2) :
    i = j := by
  by_contra! hij
  obtain ⟨hm, he⟩ := mem_extremePoints_iff_left.mp hγ
  have hpos (k : Fin d) : 0 ≤ γ k := hm.1.1 k
  have htop (k : Fin d) : γ k ≤ 2 := hm.1.2 k
  let e := min (min (γ i) (2 - γ i)) (min (γ j) (2 - γ j))
  have hep : 0 < e := by
    rcases hi with ⟨hi₀, hi₂⟩
    rcases hj with ⟨hj₀, hj₂⟩
    dsimp only [e]
    refine lt_min (lt_min (lt_of_le_of_ne (hpos i) hi₀.symm) ?_)
      (lt_min (lt_of_le_of_ne (hpos j) hj₀.symm) ?_)
    · exact sub_pos.mpr (lt_of_le_of_ne (htop i) hi₂)
    · exact sub_pos.mpr (lt_of_le_of_ne (htop j) hj₂)
  have hei₀ : e ≤ γ i := (min_le_left _ _).trans (min_le_left _ _)
  have hei₂ : e ≤ 2 - γ i := (min_le_left _ _).trans (min_le_right _ _)
  have hej₀ : e ≤ γ j := (min_le_right _ _).trans (min_le_left _ _)
  have hej₂ : e ≤ 2 - γ j := (min_le_right _ _).trans (min_le_right _ _)
  let δ (k : Fin d) := (if k = i then e else 0) - (if k = j then e else 0)
  have hsum : ∑ k, δ k = 0 := by simp [δ, Finset.sum_sub_distrib]
  have hδ (k : Fin d) : 0 ≤ γ k + δ k ∧ γ k + δ k ≤ 2 ∧
       0 ≤ γ k - δ k ∧ γ k - δ k ≤ 2 := by
    by_cases hk : k = i
    · subst k
      simp only [δ, if_true, if_neg hij, sub_zero]
      exact ⟨by linarith [hpos i], by linarith, by linarith, by linarith [htop i]⟩
    by_cases hk' : k = j
    · subst k
      simp only [δ, if_neg hk, if_true, zero_sub]
      exact ⟨by linarith, by linarith [htop j], by linarith [hpos j], by linarith⟩
    · simp [δ, hk, hk', hpos k, htop k]
  have hplus : γ + δ ∈ exponentPolytope d ρ := by
    refine ⟨⟨fun k => (hδ k).1, fun k => (hδ k).2.1⟩, ?_⟩
    change (∑ k, (γ k + δ k)) ≤ ρ
    rw [Finset.sum_add_distrib, hsum, add_zero]
    exact hm.2
  have hminus : γ - δ ∈ exponentPolytope d ρ := by
    refine ⟨⟨fun k => (hδ k).2.2.1, fun k => (hδ k).2.2.2⟩, ?_⟩
    change (∑ k, (γ k - δ k)) ≤ ρ
    rw [Finset.sum_sub_distrib, hsum, sub_zero]
    exact hm.2
  have hγ' : γ ∈ openSegment ℝ (γ + δ) (γ - δ) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k
    change (1/2 : ℝ) * (γ k + δ k) + (1/2 : ℝ) * (γ k - δ k) = γ k
    ring
  have hc := congrFun (he _ hplus _ hminus hγ') i
  simp [δ, hij] at hc
  linarith

private theorem mixedDifference_extreme {d : ℕ} {s B ρ : ℝ} {f : Point d → ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hf : HolderOnCube s B f) (hρ : ρ < s)
    {h γ : Fin d → ℝ} (hh : ∀ i, 0 < h i)
    (hγ : γ ∈ (exponentPolytope d ρ).extremePoints ℝ)
    {x : Point d} (hx : x ∈ differenceRectangle h (List.ofFn (fun i : Fin d => i))) :
    |mixedDifference h f (List.ofFn (fun i : Fin d => i)) x| ≤
      2^d * B * ∏ i, (h i)^(γ i) := by
  classical
  let G := List.ofFn (fun i : Fin d => i)
  have hN : G.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hG (i : Fin d) : i ∈ G := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hbudget : (G.map γ).sum < s := by
    have hm : ∑ i, γ i ≤ ρ := (extremePoints_subset hγ).2
    simpa only [G, List.map_ofFn, List.sum_ofFn] using hm.trans_lt hρ
  have aux (L U : List (Fin d)) (q : ℝ) (hp : (L ++ U).Perm G)
      (hU : (U = [] ∧ q = 0) ∨ ∃ j, U = [j] ∧ q = γ j ∧ 0 < γ j ∧ γ j ≤ 2)
      (hL : ∀ i ∈ L, γ i = 0 ∨ γ i = 2) (hq : (U.map γ).sum = q) :
      |mixedDifference h f G x| ≤ 2^d * B * ∏ i, (h i)^(γ i) := by
    have hrect : x ∈ differenceRectangle h (L ++ U) :=
      ⟨hx.1, fun i hi => hx.2 i (hp.mem_iff.mp hi)⟩
    have he : (order (0 : MultiIndex d) : ℝ) + (L.map γ).sum + q < s := by
      rw [← hq, order_zero, Nat.cast_zero, zero_add, ← List.sum_append, ← List.map_append,
        (hp.map γ).sum_eq]
      exact hbudget
    have hm := mixedDifference_zero_two_bound hs hB hf (fun i => (hh i).le)
      hU L 0 x (hp.nodup_iff.mpr hN) hrect hL he
    have hprod := (hp.map (fun i => (h i)^(γ i))).prod_eq
    have hlen : L.length ≤ d := by
      have he := hp.length_eq
      simp [G] at he
      omega
    have hzero : partialWithin 0 f = f := funext (partialWithin_zero f)
    simp only [hzero, mixedDifference_perm h f hp x, hprod, G, List.map_ofFn,
      List.prod_ofFn, Function.comp_apply] at hm
    refine hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlen) hB)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hh i).le _))
  by_cases hfrac : ∃ i, γ i ≠ 0 ∧ γ i ≠ 2
  · obtain ⟨i, hi₀, hi₂⟩ := hfrac
    have hm := extremePoints_subset hγ
    have hi : 0 < γ i := lt_of_le_of_ne (hm.1.1 i) hi₀.symm
    have he : (G.erase i ++ [i]).Perm G :=
      (List.perm_append_comm.trans (List.perm_cons_erase (hG i)).symm)
    refine aux (G.erase i) [i] (γ i) he (Or.inr ⟨i, rfl, rfl, hi, hm.1.2 i⟩) ?_ (by simp)
    intro j hj
    by_contra! hnon
    have hji : j = i := extreme_single_fractional hγ j i hnon ⟨hi₀, hi₂⟩
    subst j
    exact (List.Nodup.not_mem_erase hN) hj
  · push_neg at hfrac
    exact aux G [] 0 (by simp) (Or.inl ⟨rfl, rfl⟩) (fun i _ => by tauto) rfl

theorem mixedDifference_holder {d : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hf : HolderOnCube s B f)
    {h β : Fin d → ℝ} (hh : ∀ i, 0 < h i)
    (hβ : ∀ i, β i ∈ Icc (0 : ℝ) 2) (hsum : ∑ i, β i < s)
    {x : Point d} (hx : x ∈ differenceRectangle h (List.ofFn (fun i : Fin d => i))) :
    |mixedDifference h f (List.ofFn (fun i : Fin d => i)) x| ≤
      2^d * B * ∏ i, (h i)^(β i) := by
  let ρ := (s + ∑ i, β i) / 2
  let D := |mixedDifference h f (List.ofFn (fun i : Fin d => i)) x|
  let C := (2 : ℝ)^d * B
  by_cases hD : D = 0
  · change D ≤ _
    rw [hD]
    exact mul_nonneg (mul_nonneg (by positivity) hB)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hh i).le _)
  have hDp : 0 < D := lt_of_le_of_ne (abs_nonneg _) (fun he => hD he.symm)
  have hB' : 0 < B := by
    apply lt_of_le_of_ne hB
    intro he
    have hf' : HolderOnCube s 0 f := he ▸ hf
    have hF : ∀ y ∈ cube d, f y = 0 := fun _ hy => hf'.eq_zero_on_cube hy
    have hz (L : List (Fin d)) (y : Point d)
        (hL : L.Nodup) (hy : y ∈ differenceRectangle h L) :
        mixedDifference h f L y = 0 := by
      induction L generalizing y with
      | nil => exact hF y hy.1
      | cons i L ih =>
        obtain ⟨hi, hT⟩ := List.nodup_cons.mp hL
        have hp := (hh i).le
        simp only [mixedDifference, ih y hT ⟨hy.1, fun j hj => hy.2 j (List.mem_cons_of_mem _ hj)⟩,
          ih _ hT (differenceRectangle_shift hi hy ⟨le_rfl, by linarith⟩),
          ih _ hT (differenceRectangle_shift hi hy ⟨by linarith, le_rfl⟩), add_zero, zero_div, sub_zero]
    exact hD (abs_eq_zero.mpr (hz _ _ (List.nodup_ofFn.mpr Function.injective_id) hx))
  have hC : 0 < C := mul_pos (by positivity) hB'
  let ℓ (γ : Fin d → ℝ) := ∑ i, γ i * Real.log (h i)
  have hprod (γ : Fin d → ℝ) : (∏ i, (h i)^(γ i)) = Real.exp (ℓ γ) := by
    simp only [ℓ, Real.exp_sum, Real.rpow_def_of_pos (hh _), mul_comm]
  have equiv (γ : Fin d → ℝ) : D ≤ C * ∏ i, (h i)^(γ i) ↔ Real.log (D/C) ≤ ℓ γ := by
    rw [hprod, ← div_le_iff₀' hC, Real.log_le_iff_le_exp (div_pos hDp hC)]
  let T : Set (Fin d → ℝ) := {γ | Real.log (D/C) ≤ ℓ γ}
  have hT : Convex ℝ T := by
    intro a ha b hb c e hc he hce
    change Real.log (D/C) ≤ (∑ i, (c * a i + e * b i) * Real.log (h i))
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have h₁ : Real.log (D/C) ≤ ℓ a := ha
    have h₂ : Real.log (D/C) ≤ ℓ b := hb
    calc
      _ = c * Real.log (D/C) + e * Real.log (D/C) := by rw [← add_mul, hce, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ hc) (mul_le_mul_of_nonneg_left h₂ he)
  have hTc : IsClosed T := isClosed_le continuous_const (by unfold ℓ; fun_prop)
  have hsub : (exponentPolytope d ρ).extremePoints ℝ ⊆ T := by
    intro γ hγ
    exact (equiv γ).mp (mixedDifference_extreme hs hB hf (by dsimp [ρ]; linarith) hh hγ hx)
  have hβ' : β ∈ exponentPolytope d ρ := ⟨⟨fun i => (hβ i).1, fun i => (hβ i).2⟩,
    show ∑ i, β i ≤ ρ by dsimp [ρ]; linarith⟩
  rw [← closure_convexHull_extremePoints (exponentPolytope_compact d ρ) (exponentPolytope_convex d ρ)]
    at hβ'
  exact (equiv β).mpr (closure_minimal (convexHull_min hsub hT) hTc hβ')

end LipschitzApproximation
