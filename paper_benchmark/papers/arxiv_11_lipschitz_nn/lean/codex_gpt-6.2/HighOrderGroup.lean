import HighOrderRates

open scoped BigOperators NNReal

namespace LipschitzApproximation

noncomputable def highIndices (d u : ℕ) : Finset (MultiIndex d) :=
  (indices d u).filter fun α => d+1 ≤ order α

theorem taylorTerm_le_one {d K : ℕ} (hK : 0 < K) {s : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s 1 f) {α : MultiIndex d} (hα : order α ≤ degree s)
    {x : Point d} (hx : x ∈ cube d) : |taylorTerm K α f x| ≤ 1 := by
  have ha (τ : Node d K) :
      |partialWithin α f (gridPoint τ) / (multiFactorial α : ℝ)| ≤ 1 := by
    have hm : 0 < multiFactorial α := Finset.prod_pos fun i _ => Nat.factorial_pos (α i)
    have hm' : (1 : ℝ) ≤ multiFactorial α := by exact_mod_cast hm
    rw [abs_div, show |(multiFactorial α : ℝ)| = (multiFactorial α : ℝ) from
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact (div_le_one₀ (by positivity)).mpr
      ((hf.2.1 α hα _ (gridPoint_mem_cube hK τ)).trans hm')
  have hz (τ : Node d K) : |monomial α (x-gridPoint τ)| ≤ 1 := by
    rw [monomial, Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Fin d, (1 : ℝ) := by
        apply Finset.prod_le_prod
        · exact fun _ _ => abs_nonneg _
        · intro i _
          rw [abs_pow]
          apply pow_le_one₀ (abs_nonneg _)
          have hτ := gridPoint_mem_cube hK τ i
          change |x i-gridPoint τ i| ≤ 1
          exact abs_le.mpr ⟨by linarith [hτ.2, (hx i).1], by linarith [hτ.1, (hx i).2]⟩
      _ = _ := Finset.prod_const_one
  rw [taylorTerm]
  calc
    _ ≤ ∑ τ : Node d K, |partialWithin α f (gridPoint τ) / (multiFactorial α : ℝ) *
        gridWeight τ x * monomial α (x-gridPoint τ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ τ : Node d K, gridWeight τ x := by
      apply Finset.sum_le_sum
      intro τ _
      rw [abs_mul, abs_mul, abs_of_nonneg (gridWeight_nonneg τ x)]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (gridWeight_nonneg τ x)) (hz τ)).trans
        (mul_le_of_le_one_left (gridWeight_nonneg _ _) (ha τ))
    _ = 1 := gridWeight_sum_eq_one hK hx

theorem highTaylorGroup_grid_rate {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∃ W C : ℕ, ∃ G : ℝ, ∀ {f : Point d → ℝ}, HolderOnCube s 1 f →
      ∀ J : ℕ, ∃ N : Network d 1, N.depth ≤ C * (2^J)^d * (J+1) ∧
        N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧ ∀ x ∈ cube d,
        |(∑ α ∈ highIndices d (degree s), taylorTerm (2^J) α f x) - N.scalar x.ofLp| ≤
          ((highIndices d (degree s)).card : ℝ) * ((2 : ℝ)^J)^(-s) := by
  classical
  obtain ⟨W, C, G, hbase⟩ := highTaylorTerm_grid_rate (d := d) hs
  let inds := highIndices d (degree s)
  refine ⟨1+d+W, inds.card*(C+1), Real.exp (inds.card * G), ?_⟩
  intro f hf J
  let K := 2^J
  let e := ((2 : ℝ)^J)^(-s)
  have he : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num))
    (neg_nonpos.mpr hs)
  have hp (α : MultiIndex d) :
      ∃ N : Network d 1, α ∈ inds →
        0 < N.depth ∧ N.depth ≤ C*K^d*(J+1) ∧ N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧
        ∀ x ∈ cube d, |taylorTerm K α f x - N.scalar x.ofLp| ≤ e := by
    by_cases h : α ∈ inds
    · have hh := Finset.mem_filter.mp h
      obtain ⟨N, hN⟩ := hbase hf hh.2 (mem_indices.mp hh.1) J
      exact ⟨N, fun _ => hN⟩
    · exact ⟨Network.constant d 0, fun h' => (h h').elim⟩
  choose A hA using hp
  let Ns := inds.toList.map A
  have hNs (N : Network d 1) (hN : N ∈ Ns) : ∃ α ∈ inds, N = A α := by
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hN
    exact ⟨α, Finset.mem_toList.mp hα, rfl⟩
  have hb (N : Network d 1) (hN : N ∈ Ns) : 0 < N.depth ∧ N.width ≤ W ∧ 0 ≤ (2 : ℝ) := by
    obtain ⟨α, hα, rfl⟩ := hNs N hN
    exact ⟨(hA α hα).1, (hA α hα).2.2.1, by norm_num⟩
  have hm (N : Network d 1) (hN : N ∈ Ns) (x : Vec d) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
      |N.scalar x| ≤ 2 := by
    obtain ⟨α, hα, rfl⟩ := hNs N hN
    let y : Point d := WithLp.toLp 2 x
    have hy : y ∈ cube d := hx
    have hα' := (Finset.mem_filter.mp hα).1
    have ht := taylorTerm_le_one (by positivity : 0 < K) hf (mem_indices.mp hα') hy
    have hdiff := ((hA α hα).2.2.2.2 y hy).trans he
    change |taylorTerm K α f y - (A α).scalar x| ≤ 1 at hdiff
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1, (abs_le.mp hdiff).2],
      by linarith [(abs_le.mp ht).2, (abs_le.mp hdiff).1]⟩
  obtain ⟨N, hNd, hNw, hNs', hNe⟩ := serialSum Ns (fun _ => 2) hb hm
  refine ⟨N, ?_, hNw, ?_, ?_⟩
  · rw [hNd]
    simp only [Ns, List.map_map, Function.comp_def, Finset.sum_map_toList]
    have hkj : 1 ≤ K^d*(J+1) := Nat.mul_pos
      (pow_pos (by dsimp [K]; positivity) _) (Nat.succ_pos _)
    calc
      _ ≤ ∑ _ ∈ inds, (C+1)*(K^d*(J+1)) := by
        apply Finset.sum_le_sum
        intro α hα
        rw [Nat.add_mul, one_mul, ← mul_assoc]
        exact Nat.add_le_add (hA α hα).2.1 hkj
      _ = inds.card*(C+1)*K^d*(J+1) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        ring
  · apply hNs'.trans
    apply Real.exp_le_exp.mpr
    simp only [Ns, List.map_map, Function.comp_def, Finset.sum_map_toList]
    exact (Finset.sum_le_sum fun α hα => (hA α hα).2.2.2.1).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul])
  · intro x hx
    have h := hNe x.ofLp (fun i => hx i)
    simp only [Ns, List.map_map, Function.comp_def, Finset.sum_map_toList] at h
    rw [h, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ α ∈ inds, |taylorTerm K α f x - (A α).scalar x.ofLp| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ inds, e := Finset.sum_le_sum fun α hα => (hA α hα).2.2.2.2 _ hx
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, e, inds]

end LipschitzApproximation
