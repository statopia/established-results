import TaylorGrid

open scoped BigOperators

namespace LipschitzApproximation

@[simp] theorem hat_neg (t : ℝ) : hat (-t) = hat t := by simp [hat]

theorem hat_zero_of_abs_ge_one {t : ℝ} (h : 1 ≤ |t|) : hat t = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem hat_of_abs_le_one {t : ℝ} (h : |t| ≤ 1) : hat t = 1 - |t| :=
  max_eq_left (sub_nonneg.mpr h)

private theorem hat_two_scale_nonneg {t : ℝ} (ht : 0 ≤ t) :
    hat t = hat (2*t) + (hat (2*t-1) + hat (2*t+1))/2 := by
  have hp : hat (2*t+1) = 0 := hat_zero_of_abs_ge_one
    ((show 1 ≤ 2*t+1 by linarith).trans (le_abs_self _))
  rw [hp, add_zero]
  rcases le_total t (1/2) with h | h
  · have h₀ : hat t = 1-t := by
      rw [hat_of_abs_le_one (by rw [abs_of_nonneg ht]; linarith), abs_of_nonneg ht]
    have h₁ : hat (2*t) = 1-2*t := by
      have ha : 0 ≤ 2*t := by positivity
      rw [hat_of_abs_le_one (by rw [abs_of_nonneg ha]; linarith), abs_of_nonneg ha]
    have h₂ : hat (2*t-1) = 2*t := by
      have ha : 2*t-1 ≤ 0 := by linarith
      rw [hat_of_abs_le_one (by rw [abs_of_nonpos ha]; linarith), abs_of_nonpos ha]
      ring
    rw [h₀, h₁, h₂]
    ring
  · have h₁ : hat (2*t) = 0 := hat_zero_of_abs_ge_one
      ((show 1 ≤ 2*t by linarith).trans (le_abs_self _))
    rw [h₁, zero_add]
    rcases le_total t 1 with ht1 | ht1
    · have ha : 0 ≤ 2*t-1 := by linarith
      rw [hat_of_abs_le_one (by rw [abs_of_nonneg ht]; exact ht1),
        hat_of_abs_le_one (by rw [abs_of_nonneg ha]; linarith),
        abs_of_nonneg ht, abs_of_nonneg ha]
      ring
    · rw [hat_zero_of_abs_ge_one (ht1.trans (le_abs_self _)),
        hat_zero_of_abs_ge_one ((show 1 ≤ 2*t-1 by linarith).trans (le_abs_self _))]
      norm_num

theorem hat_two_scale (t : ℝ) :
    hat t = hat (2*t) + (hat (2*t-1) + hat (2*t+1))/2 := by
  rcases le_total 0 t with ht | ht
  · exact hat_two_scale_nonneg ht
  · have h := hat_two_scale_nonneg (neg_nonneg.mpr ht)
    rwa [hat_neg, show 2 * -t = -(2*t) by ring,
      show -(2*t) - 1 = -(2*t+1) by ring,
      show -(2*t) + 1 = -(2*t-1) by ring, hat_neg, hat_neg, hat_neg,
      add_comm (hat (2*t+1))] at h

theorem hat_at_integer {i j : ℕ} :
    hat ((i : ℝ) - (j : ℝ)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · simp [h, hat]
  · rw [if_neg h]
    apply hat_zero_of_abs_ge_one
    rcases lt_or_gt_of_ne h with hij | hij
    · have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact (show (1 : ℝ) ≤ -((i : ℝ) - j) by linarith).trans (neg_le_abs _)
    · have hj : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
      exact (show (1 : ℝ) ≤ (i : ℝ) - j by linarith).trans (le_abs_self _)

theorem gridWeight_at_gridPoint {d K : ℕ} (hK : 0 < K) (τ v : Node d K) :
    gridWeight τ (gridPoint v) = if v = τ then 1 else 0 := by
  classical
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have he (i : Fin d) : (K : ℝ) * gridPoint v i = (v i).val := by
    change (K : ℝ) * ((v i).val / (K : ℝ)) = _
    field_simp
  simp only [gridWeight, he, hat_at_integer]
  by_cases h : v = τ
  · simp [h]
  · rw [if_neg h]
    have hn : ∃ i, (v i).val ≠ (τ i).val := by
      by_contra! h'
      exact h (funext (fun i => Fin.ext (h' i)))
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem zerothTaylor_interpolates_nodes {d K : ℕ} (hK : 0 < K)
    (f : Point d → ℝ) (v : Node d K) :
    taylorDegree K 0 f (gridPoint v) = f (gridPoint v) := by
  classical
  rw [taylorDegree_zero]
  simp [gridWeight_at_gridPoint hK, ite_mul]

private def evenNode {K : ℕ} (i : Fin (K+1)) : Fin (2*K+1) :=
  ⟨2*i.val, by omega⟩

private def oddNode {K : ℕ} (i : Fin K) : Fin (2*K+1) :=
  ⟨2*i.val+1, by omega⟩

private noncomputable def refinedNodes (K : ℕ) : Fin (K+1) ⊕ Fin K ≃ Fin (2*K+1) :=
  Equiv.ofBijective (Sum.elim evenNode oddNode) (by
    constructor
    · rintro (i|i) (j|j) h
      all_goals have hv := congrArg Fin.val h
      · exact congrArg Sum.inl (Fin.ext (by change 2*i.val = 2*j.val at hv; omega))
      · change 2*i.val = 2*j.val+1 at hv
        omega
      · change 2*i.val+1 = 2*j.val at hv
        omega
      · exact congrArg Sum.inr (Fin.ext (by change 2*i.val+1 = 2*j.val+1 at hv; omega))
    · intro j
      by_cases h : j.val % 2 = 0
      · refine ⟨Sum.inl ⟨j.val / 2, by omega⟩, Fin.ext ?_⟩
        change 2*(j.val/2) = j.val
        omega
      · refine ⟨Sum.inr ⟨j.val / 2, by omega⟩, Fin.ext ?_⟩
        change 2*(j.val/2)+1 = j.val
        omega)

noncomputable def linearBlend (K : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (K+1), f ((j.val : ℝ)/K) * hat ((K : ℝ)*x - j.val)

theorem linearBlend_refinement {K : ℕ} (hK : 0 < K) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    linearBlend (2*K) f x - linearBlend K f x =
      ∑ i : Fin K,
        (f (((2*i.val+1 : ℕ) : ℝ) / (2*(K : ℝ))) -
          (f ((i.val : ℝ)/K) + f ((i.val+1 : ℕ) / (K : ℝ)))/2) *
          hat (2*(K : ℝ)*x - (2*i.val+1 : ℕ)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  let t := (K : ℝ)*x
  have ht : 0 ≤ t := mul_nonneg hK'.le hx.1
  have htK : t ≤ K := by simpa [t] using mul_le_mul_of_nonneg_left hx.2 hK'.le
  let c (j : Fin (K+1)) := f ((j.val : ℝ)/K)
  let p (i : Fin K) := f (((2*i.val+1 : ℕ) : ℝ)/(2*(K : ℝ)))
  let w (i : Fin K) := hat (2*t - (2*(i.val : ℝ)+1))
  have heven : linearBlend (2*K) f x =
      (∑ j : Fin (K+1), c j * hat (2*(t - j.val))) + ∑ i : Fin K, p i * w i := by
    unfold linearBlend
    rw [← Equiv.sum_comp (refinedNodes K), Fintype.sum_sum_type]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro j _
      have hdiv : ((2*j.val : ℕ) : ℝ) / ((2*K : ℕ) : ℝ) = (j.val : ℝ)/K := by
        push_cast
        field_simp
      change f (((2*j.val : ℕ) : ℝ)/((2*K : ℕ) : ℝ)) *
        hat (((2*K : ℕ) : ℝ)*x - ((2*j.val : ℕ) : ℝ)) = _
      rw [hdiv]
      simp only [Nat.cast_mul, Nat.cast_ofNat, c, t]
      congr 2
      ring
    · apply Finset.sum_congr rfl
      intro j _
      change f (((2*j.val+1 : ℕ) : ℝ)/((2*K : ℕ) : ℝ)) *
        hat (((2*K : ℕ) : ℝ)*x - ((2*j.val+1 : ℕ) : ℝ)) = _
      simp [p, w, t, mul_assoc]
  have hplus : (∑ j : Fin (K+1), c j * hat (2*(t-j.val)-1)) =
      ∑ i : Fin K, c i.castSucc * w i := by
    rw [Fin.sum_univ_castSucc]
    have hlast : hat (2*(t-(Fin.last K).val)-1) = 0 := by
      apply hat_zero_of_abs_ge_one
      exact (show (1:ℝ) ≤ -(2*(t-(Fin.last K).val)-1) by
        change (1:ℝ) ≤ -(2*(t-K)-1)
        linarith).trans (neg_le_abs _)
    rw [hlast, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    unfold w
    congr 2
    change 2*(t-(i.val : ℝ))-1 = 2*t - (2*(i.val : ℝ)+1)
    ring
  have hminus : (∑ j : Fin (K+1), c j * hat (2*(t-j.val)+1)) =
      ∑ i : Fin K, c i.succ * w i := by
    rw [Fin.sum_univ_succ]
    have hzero : hat (2*(t-(0 : Fin (K+1)).val)+1) = 0 := by
      apply hat_zero_of_abs_ge_one
      exact (show (1:ℝ) ≤ 2*(t-(0 : Fin (K+1)).val)+1 by
        simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
        linarith).trans (le_abs_self _)
    rw [hzero, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    unfold w
    congr 2
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hcoarse : linearBlend K f x =
      (∑ j : Fin (K+1), c j * hat (2*(t - j.val))) +
        ((∑ i : Fin K, c i.castSucc * w i) + ∑ i : Fin K, c i.succ * w i) / 2 := by
    change (∑ j : Fin (K+1), c j * hat (t-j.val)) = _
    have hs :
        (∑ j : Fin (K+1), c j * hat (t-j.val)) =
          ∑ j : Fin (K+1), c j * (hat (2*(t-j.val)) +
            (hat (2*(t-j.val)-1) + hat (2*(t-j.val)+1))/2) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z => c j * z) (hat_two_scale _)
    rw [hs]
    simp only [mul_add, ← mul_div_assoc, Finset.sum_add_distrib]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hplus, hminus]
  rw [heven, hcoarse]
  have hw : (∑ i : Fin K, (p i - (c i.castSucc + c i.succ)/2)*w i) =
      ∑ i : Fin K, (f (((2*i.val+1 : ℕ) : ℝ) / (2*(K : ℝ))) -
          (f ((i.val : ℝ)/K) + f ((i.val+1 : ℕ) / (K : ℝ)))/2) *
          hat (2*(K : ℝ)*x - (2*i.val+1 : ℕ)) := by
    simp [p, c, w, t, mul_assoc]
  rw [← hw]
  have hsum :
      (∑ i : Fin K, ((c i.castSucc + c i.succ)/2)*w i) =
        ((∑ i : Fin K, c i.castSucc * w i) + ∑ i : Fin K, c i.succ * w i)/2 := by
    simp only [div_mul_eq_mul_div, add_mul]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp only [sub_mul, Finset.sum_sub_distrib, hsum]
  ring

theorem firstOrder_linearCorrection {K k : ℕ} (hk : k < K) (g : ℝ → ℝ)
    {x : ℝ} (hxL : (k : ℝ) / K ≤ x) (hxR : x ≤ ((k : ℝ)+1) / K) :
    (∑ j : Fin (K+1), g ((j.val : ℝ)/K) * hat ((K : ℝ)*x-j.val) *
        (x-(j.val : ℝ)/K)) =
      (g ((k : ℝ)/K)-g (((k : ℝ)+1)/K)) *
        (((K : ℝ)*x-k) * (1 - ((K : ℝ)*x-k))) / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hL : (k : ℝ) ≤ (K : ℝ)*x := by
    have h := (div_le_iff₀ hK').mp hxL
    linarith
  have hR : (K : ℝ)*x ≤ (k : ℝ)+1 := by
    have h := (le_div_iff₀ hK').mp hxR
    linarith
  let a : Fin (K+1) := ⟨k, by omega⟩
  let b : Fin (K+1) := ⟨k+1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change k = k+1 at hv
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset (Fin (K+1))))]
  · rw [Finset.sum_pair hab]
    change g ((k : ℝ)/K) * hat ((K : ℝ)*x-k) * (x-(k : ℝ)/K) +
      g (((k+1 : ℕ) : ℝ)/K) * hat ((K : ℝ)*x-((k+1 : ℕ) : ℝ)) * (x-((k+1 : ℕ) : ℝ)/K) = _
    rw [Nat.cast_add, Nat.cast_one]
    have hp : 0 ≤ (K : ℝ)*x-k := by linarith
    have hn : (K : ℝ)*x-((k : ℝ)+1) ≤ 0 := by linarith
    rw [hat_of_abs_le_one (by rw [abs_of_nonneg hp]; linarith),
      hat_of_abs_le_one (by rw [abs_of_nonpos hn]; linarith), abs_of_nonneg hp, abs_of_nonpos hn]
    field_simp
    ring
  · intro j _ hj
    have hja : j.val ≠ k := by
      intro h
      exact hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hjb : j.val ≠ k+1 := by
      intro h
      exact hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
    have hz : hat ((K : ℝ)*x-j.val) = 0 := by
      apply hat_zero_of_abs_ge_one
      rcases (show j.val + 1 ≤ k ∨ k+2 ≤ j.val by omega) with h | h
      · have hc : (j.val : ℝ)+1 ≤ k := by exact_mod_cast h
        exact (show 1 ≤ (K : ℝ)*x-j.val by linarith).trans (le_abs_self _)
      · have hc : (k : ℝ)+2 ≤ j.val := by exact_mod_cast h
        exact (show 1 ≤ -((K : ℝ)*x-j.val) by linarith).trans (neg_le_abs _)
    rw [hz, mul_zero, zero_mul]

end LipschitzApproximation
