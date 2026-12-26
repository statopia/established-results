import IntermediateActive

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Active grid-cell tensor reduction -/

noncomputable def activeNode (K : ℕ) (k : Fin K) (ν : Bool) : Fin (K + 1) :=
  ⟨k.val + (if ν then 1 else 0), by
    have hk := k.isLt
    cases ν <;> simp <;> omega⟩

lemma activeNode_val (K : ℕ) (k : Fin K) (ν : Bool) :
    (activeNode K k ν).val = k.val + (if ν then 1 else 0) := rfl

noncomputable def activeNodeVec {q K : ℕ} (k : Fin q → Fin K) (ν : Fin q → Bool) :
    GridNode q K :=
  fun i => activeNode K (k i) (ν i)

lemma activeNodeVec_injective {q K : ℕ} (k : Fin q → Fin K) :
    Function.Injective (activeNodeVec (K := K) k) := by
  intro ν μ h
  funext i
  have hi := congrFun h i
  have hval : (activeNode K (k i) (ν i)).val =
      (activeNode K (k i) (μ i)).val := congrArg Fin.val hi
  simp only [activeNode_val] at hval
  cases hν : ν i <;> cases hμ : μ i <;> simp_all

lemma active_node_cases {K : ℕ} (k : Fin K) (τ : Fin (K + 1)) :
    τ.val = k.val ∨ τ.val = k.val + 1 ∨
      (τ.val ≠ k.val ∧ τ.val ≠ k.val + 1) := by
  by_cases h0 : τ.val = k.val
  · exact Or.inl h0
  · by_cases h1 : τ.val = k.val + 1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h0, h1⟩)

lemma tent_eq_zero_of_step (k : Fin K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {m : ℕ} (hmk : m ≠ k.val) (hmk1 : m ≠ k.val + 1) :
    tent ((k.val : ℝ) + t - (m : ℝ)) = 0 := by
  unfold tent
  have hfar : 1 ≤ |(k.val : ℝ) + t - (m : ℝ)| := by
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · have hmle : m + 1 ≤ k.val := Nat.succ_le_of_lt hlt
      have hcast : (m : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hmle
      have hge : 0 ≤ (k.val : ℝ) + t - (m : ℝ) := by linarith
      rw [abs_of_nonneg hge]
      linarith
    · have hk1le : k.val + 1 ≤ m := by omega
      have hm2 : k.val + 2 ≤ m := by omega
      have hcast : (k.val : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm2
      have hnonpos : (k.val : ℝ) + t - (m : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos]
      linarith
  have hmax : max (1 - |(k.val : ℝ) + t - (m : ℝ)|) 0 = 0 := by
    rw [max_eq_right]
    linarith
  exact hmax

lemma tent_cell_endpoint {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ν : Bool) :
    tent (t - (if ν then (1 : ℝ) else 0)) = endpointRho ν t := by
  cases ν
  · simp [endpointRho, tent_eq_one_sub ht0 ht1]
  · simp [endpointRho, tent_sub_one_eq ht0 ht1]

lemma Psi_sum_active_cell_nodes {q K : ℕ} (k : Fin q → Fin K)
    (x : Fin q → ℝ)
    (ht0 : ∀ i, 0 ≤ (K : ℝ) * x i - (k i : ℝ))
    (ht1 : ∀ i, (K : ℝ) * x i - (k i : ℝ) ≤ 1)
    (F : GridNode q K → ℝ) :
    (∑ τ : GridNode q K, (∏ i, tent ((K : ℝ) * x i - (τ i : ℝ))) * F τ) =
      ∑ ν : Fin q → Bool,
        (∏ i, endpointRho (ν i) ((K : ℝ) * x i - (k i : ℝ))) *
          F (activeNodeVec k ν) := by
  classical
  let term : GridNode q K → ℝ := fun τ =>
    (∏ i, tent ((K : ℝ) * x i - (τ i : ℝ))) * F τ
  let s : Finset (GridNode q K) :=
    Finset.univ.image (activeNodeVec (K := K) k)
  have hnotmem_zero : ∀ τ, τ ∉ s → term τ = 0 := by
    intro τ hτ
    have hex : ∃ i, (τ i).val ≠ (k i).val ∧ (τ i).val ≠ (k i).val + 1 := by
      by_contra hno
      push_neg at hno
      let ν : Fin q → Bool := fun i => decide ((τ i).val = (k i).val + 1)
      have hν : activeNodeVec k ν = τ := by
        funext i
        apply Fin.ext
        simp only [activeNodeVec, activeNode_val, ν]
        have hcase := hno i
        by_cases h0 : (τ i).val = (k i).val
        · have hne1 : (τ i).val ≠ (k i).val + 1 := by omega
          simp [h0, hne1]
        · have h1 : (τ i).val = (k i).val + 1 := by omega
          simp [h0, h1]
      refine hτ ?_
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨ν, hν⟩
    rcases hex with ⟨i, h0, h1⟩
    have hti : tent ((K : ℝ) * x i - (τ i : ℝ)) = 0 := by
      have ht := tent_eq_zero_of_step (k i) (ht0 i) (ht1 i) h0 h1
      have heq : (K : ℝ) * x i - (τ i : ℝ) =
          (k i : ℝ) + ((K : ℝ) * x i - (k i : ℝ)) - (τ i : ℝ) := by ring
      rw [heq]
      exact ht
    have hprod : (∏ j, tent ((K : ℝ) * x j - (τ j : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hti
    simp [term, hprod]
  have hsub : (∑ τ : GridNode q K, term τ) = ∑ τ ∈ s, term τ := by
    symm
    exact Finset.sum_subset (by intro τ _; simp) (by
      intro τ _ hτ; exact hnotmem_zero τ hτ)
  have himage : (∑ τ ∈ s, term τ) =
      ∑ ν : Fin q → Bool, term (activeNodeVec k ν) := by
    unfold s
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact activeNodeVec_injective k hab
  rw [show (∑ τ : GridNode q K, term τ) = ∑ τ ∈ s, term τ from hsub, himage]
  refine Finset.sum_congr rfl ?_
  intro ν _
  dsimp only [term]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _
  have hcoord : (K : ℝ) * x i - (activeNodeVec k ν i : ℝ) =
      ((K : ℝ) * x i - (k i : ℝ)) - (if ν i then (1 : ℝ) else 0) := by
    simp [activeNodeVec, activeNode]
    ring
  rw [hcoord]
  exact tent_cell_endpoint (ht0 i) (ht1 i) (ν i)

noncomputable def tensorCoordSign (a k : ℕ) (η ν : Bool) : ℝ :=
  (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k) *
    (-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0))

lemma active_bool_tensor_reduction {q K : ℕ} (hK : 0 < K)
    (k : Fin q → Fin K) (x : Fin q → ℝ)
    (hxcell : ∀ i, ((k i : ℕ) : ℝ) / (K : ℝ) ≤ x i ∧
      x i ≤ (((k i : ℕ) : ℝ) + 1) / (K : ℝ))
    (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i)
    (g : (Fin q → Bool) → ℝ) :
    let t : Fin q → ℝ := fun i => (K : ℝ) * x i - (k i : ℝ)
    (∑ ν : Fin q → Bool,
        (∏ i : Fin q,
            endpointRho (ν i) (t i) *
              (t i - (if ν i then (1 : ℝ) else 0)) ^ a i) * g ν) =
      (K : ℝ) ^ q *
        ∑ η : Fin q → Bool,
          (∏ i : Fin q,
              activeCellFactor K (k i) (x i) * interpR K (x i) *
                interpBracket (a i) (if η i then (1 : ℕ) else 0)
                  (interpHat K false (x i)) (interpHat K true (x i))) *
          (∑ ν : Fin q → Bool,
            (∏ i : Fin q,
              tensorCoordSign (a i) (k i).val (η i) (ν i)) * g ν) := by
  classical
  let V : Fin q → ℝ := fun i => activeCellFactor K (k i) (x i)
  let R : Fin q → ℝ := fun i => interpR K (x i)
  let B : Fin q → Bool → ℝ := fun i η =>
    interpBracket (a i) (if η then (1 : ℕ) else 0)
      (interpHat K false (x i)) (interpHat K true (x i))
  let t : Fin q → ℝ := fun i => (K : ℝ) * x i - (k i : ℝ)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have ht0 : ∀ i, 0 ≤ t i := by
    intro i
    dsimp only [t]
    have hki := (hxcell i).1
    have hmul : ((k i : ℕ) : ℝ) ≤ (K : ℝ) * x i := by
      simpa [mul_comm] using (div_le_iff₀ hKpos).1 hki
    linarith
  have ht1 : ∀ i, t i ≤ 1 := by
    intro i
    dsimp only [t]
    have hki := (hxcell i).2
    have hmul : (K : ℝ) * x i ≤ ((k i : ℕ) : ℝ) + 1 := by
      simpa [mul_comm] using (le_div_iff₀ hKpos).1 hki
    linarith
  have hcoord : ∀ (i : Fin q) (νi : Bool),
      endpointRho νi (t i) * (t i - (if νi then (1 : ℝ) else 0)) ^ a i =
        (K : ℝ) * (V i * ∑ ηi : Bool,
          tensorCoordSign (a i) (k i).val ηi νi * (R i * B i ηi)) := by
    intro i νi
    have hred := active_coord_reduction (K := K) (k := k i) (t := t i) (x := x i)
      hK (by dsimp only [t]; ring) (ht0 i) (ht1 i) (a i) (ha i) νi
    have hsum : V i * ∑ ηi : Bool,
        tensorCoordSign (a i) (k i).val ηi νi * (R i * B i ηi) =
        (K : ℝ)⁻¹ * endpointRho νi (t i) *
          (t i - (if νi then (1 : ℝ) else 0)) ^ a i := by
      simpa [V, R, B, tensorCoordSign, mul_assoc] using hred
    calc
      endpointRho νi (t i) * (t i - (if νi then (1 : ℝ) else 0)) ^ a i
          = (K : ℝ) * ((K : ℝ)⁻¹ * endpointRho νi (t i) *
              (t i - (if νi then (1 : ℝ) else 0)) ^ a i) := by
            field_simp [hKpos.ne']
      _ = (K : ℝ) * (V i * ∑ ηi : Bool,
            tensorCoordSign (a i) (k i).val ηi νi * (R i * B i ηi)) := by
            rw [hsum]
  let S : Fin q → Bool → Bool → ℝ := fun i ηi νi =>
    tensorCoordSign (a i) (k i).val ηi νi * (R i * B i ηi)
  have hper : ∀ ν : Fin q → Bool,
      (∏ i : Fin q,
          endpointRho (ν i) (t i) *
            (t i - (if ν i then (1 : ℝ) else 0)) ^ a i) =
        (K : ℝ) ^ q * (∏ i : Fin q, V i) *
          ∑ η : Fin q → Bool,
            (∏ i : Fin q, R i * B i (η i)) *
              (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i)) := by
    intro ν
    calc
      (∏ i : Fin q,
          endpointRho (ν i) (t i) *
            (t i - (if ν i then (1 : ℝ) else 0)) ^ a i)
          = ∏ i : Fin q,
              ((K : ℝ) * (V i * ∑ ηi : Bool, S i ηi (ν i))) := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [hcoord i (ν i)]
      _ = (K : ℝ) ^ q * ∏ i : Fin q, (V i * ∑ ηi : Bool, S i ηi (ν i)) := by
            rw [Finset.prod_mul_distrib]
            simp [Finset.prod_const]
      _ = (K : ℝ) ^ q * (∏ i : Fin q, V i) *
            ∏ i : Fin q, (∑ ηi : Bool, S i ηi (ν i)) := by
            rw [Finset.prod_mul_distrib]
            rw [mul_assoc]
      _ = (K : ℝ) ^ q * (∏ i : Fin q, V i) *
            ∑ η : Fin q → Bool, ∏ i : Fin q, S i (η i) (ν i) := by
            rw [Fintype.prod_sum]
      _ = (K : ℝ) ^ q * (∏ i : Fin q, V i) *
            ∑ η : Fin q → Bool,
              (∏ i : Fin q, R i * B i (η i)) *
                (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i)) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro η _
            dsimp only [S]
            rw [Finset.prod_mul_distrib]
            exact mul_comm _ _
  calc
    (∑ ν : Fin q → Bool,
        (∏ i : Fin q,
            endpointRho (ν i) (t i) *
              (t i - (if ν i then (1 : ℝ) else 0)) ^ a i) * g ν)
        = ∑ ν : Fin q → Bool,
            ((K : ℝ) ^ q * (∏ i : Fin q, V i) *
              ∑ η : Fin q → Bool,
                (∏ i : Fin q, R i * B i (η i)) *
                  (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i))) * g ν := by
          refine Finset.sum_congr rfl ?_
          intro ν _
          rw [hper ν]
    _ = (K : ℝ) ^ q * (∏ i : Fin q, V i) *
          ∑ η : Fin q → Bool,
            (∏ i : Fin q, R i * B i (η i)) *
              (∑ ν : Fin q → Bool,
                (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i)) * g ν) := by
          let C : ℝ := (K : ℝ) ^ q * (∏ i : Fin q, V i)
          calc
            (∑ ν : Fin q → Bool,
                (C * ∑ η : Fin q → Bool,
                  (∏ i : Fin q, R i * B i (η i)) *
                    (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i))) * g ν)
                = C * ∑ ν : Fin q → Bool,
                    (∑ η : Fin q → Bool,
                      (∏ i : Fin q, R i * B i (η i)) *
                        (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i))) * g ν := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro ν _
                  rw [mul_assoc]
            _ = C * ∑ ν : Fin q → Bool, ∑ η : Fin q → Bool,
                  ((∏ i : Fin q, R i * B i (η i)) *
                    (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i))) * g ν := by
                  congr 1
                  refine Finset.sum_congr rfl ?_
                  intro ν _
                  rw [Finset.sum_mul]
            _ = C * ∑ η : Fin q → Bool, ∑ ν : Fin q → Bool,
                  ((∏ i : Fin q, R i * B i (η i)) *
                    (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i))) * g ν := by
                  congr 1
                  exact Finset.sum_comm
            _ = C * ∑ η : Fin q → Bool,
                  (∏ i : Fin q, R i * B i (η i)) *
                    ∑ ν : Fin q → Bool,
                      (∏ i : Fin q, tensorCoordSign (a i) (k i).val (η i) (ν i)) * g ν := by
                  congr 1
                  refine Finset.sum_congr rfl ?_
                  intro η _
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro ν _
                  rw [mul_assoc]
    _ = _ := by
          have hprod : ∀ η : Fin q → Bool,
              (∏ i : Fin q, V i * R i * B i (η i)) =
                (∏ i : Fin q, V i) * ∏ i : Fin q, R i * B i (η i) := by
            intro η
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [mul_assoc]
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro η _
          rw [hprod η]
          rw [mul_assoc]

/-! ## Linearity of the tensor interpolation operator -/

noncomputable def zeroInterpLin (d K : ℕ) : (E d → ℝ) →ₗ[ℝ] (E d → ℝ) where
  toFun f := zeroInterp d K f
  map_add' f g := by
    funext x
    simp [zeroInterp, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    simp [zeroInterp, Finset.mul_sum, mul_assoc]

lemma zeroInterp_sum {d K : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → E d → ℝ) :
    zeroInterp d K (∑ i, F i) = ∑ i, zeroInterp d K (F i) := by
  funext x
  unfold zeroInterp
  simp_rw [Finset.sum_apply]
  calc
    (∑ τ : GridNode d K, (∑ c, F c (gridPoint d K τ)) * Psi d K τ x)
        = ∑ τ : GridNode d K, ∑ c, F c (gridPoint d K τ) * Psi d K τ x := by
          refine Finset.sum_congr rfl ?_
          intro τ _
          exact Finset.sum_mul _ _ _
    _ = ∑ c, ∑ τ : GridNode d K, F c (gridPoint d K τ) * Psi d K τ x :=
          Finset.sum_comm

lemma zeroInterp_smul {d K : ℕ} (c : ℝ) (f : E d → ℝ) :
    zeroInterp d K (c • f) = c • zeroInterp d K f := by
  funext x
  unfold zeroInterp
  simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma zeroInterp_fun_smul {d K : ℕ} (c : ℝ) (f : E d → ℝ) :
    zeroInterp d K (fun x => c * f x) = fun x => c * zeroInterp d K f x := by
  simpa [Pi.smul_apply, smul_eq_mul] using zeroInterp_smul (d := d) (K := K) c f

lemma zeroInterp_fun_sum {d K : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → E d → ℝ) :
    zeroInterp d K (fun x => ∑ i, F i x) = fun x => ∑ i, zeroInterp d K (F i) x := by
  have h : (∑ i, F i) = fun x => ∑ i, F i x := by
    funext x
    simp [Finset.sum_apply]
  rw [← h, zeroInterp_sum]
  funext x
  simp [Finset.sum_apply]

lemma alphaSlicePoint_activeNodeVec {d K : ℕ} (α : MultiIndex d)
    (k : Fin (alphaQ α) → Fin K) (ν : Fin (alphaQ α) → Bool)
    (z : E (alphaM α)) :
    alphaSlicePoint α (activeNodeVec (K := K) k ν) z =
      alphaCoeffPoint α K k ν z := by
  classical
  ext i
  unfold alphaSlicePoint alphaCoeffPoint
  rw [sliceEmbed_ofLp, sliceEmbed_ofLp]
  by_cases hi : i ∈ alphaInactiveFinset α
  · simp [hi]
  · have hact : i ∈ alphaActiveFinset α :=
      mem_alphaActiveFinset_of_not_mem_inactive α hi
    let j : Fin (alphaQ α) := (alphaActiveEquiv α).symm ⟨i, hact⟩
    have hnode : (activeNodeVec (K := K) k ν) j =
        activeNode K (k j) (ν j) := rfl
    simp [hi, hact, alphaActiveFixed, alphaActivePoint, j, hnode, activeNode]

lemma alphaSliceDeriv_activeNodeVec {d K : ℕ} (α : MultiIndex d)
    (f : E d → ℝ) (k : Fin (alphaQ α) → Fin K)
    (ν : Fin (alphaQ α) → Bool) (z : E (alphaM α)) :
    alphaSliceDeriv α f (activeNodeVec (K := K) k ν) z =
      gridDeriv α f (alphaCoeffPoint α K k ν z) / (multiFactorial α : ℝ) := by
  unfold alphaSliceDeriv
  rw [alphaSlicePoint_activeNodeVec]

lemma prod_tensorCoordSign {q : ℕ} (a k : Fin q → ℕ)
    (η ν : Fin q → Bool) :
    (∏ i : Fin q, tensorCoordSign (a i) (k i) (η i) (ν i)) =
      (-1 : ℝ) ^ (∑ i : Fin q,
          (a i + (if η i then (1 : ℕ) else 0)) * k i) *
        (-1 : ℝ) ^ (∑ i : Fin q,
          (if η i then (1 : ℕ) else 0) * (if ν i then (1 : ℕ) else 0)) := by
  unfold tensorCoordSign
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_pow_eq_pow_sum]
  · rw [Finset.prod_pow_eq_pow_sum]

lemma zeroInterp_aEta_eq {d K : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (η : Fin (alphaQ α) → Bool) (k : Fin (alphaQ α) → Fin K) (z : E (alphaM α)) :
    zeroInterp (alphaM α) K (aEta α f K η k) z =
      ∑ ν : Fin (alphaQ α) → Bool,
        (∏ i : Fin (alphaQ α),
            tensorCoordSign (alphaActiveOrder α i) (k i).val (η i) (ν i)) *
          zeroInterp (alphaM α) K
            (fun y => gridDeriv α f (alphaCoeffPoint α K k ν y) /
              (multiFactorial α : ℝ)) z := by
  classical
  let m := alphaM α
  let c : ℝ := (-1 : ℝ) ^ (∑ i : Fin (alphaQ α),
    (alphaActiveOrder α i + (if η i then (1 : ℕ) else 0)) * (k i).val)
  let d : (Fin (alphaQ α) → Bool) → ℝ := fun ν =>
    (-1 : ℝ) ^ (∑ i : Fin (alphaQ α),
      (if η i then (1 : ℕ) else 0) * (if ν i then (1 : ℕ) else 0))
  let h : (Fin (alphaQ α) → Bool) → E m → ℝ := fun ν y =>
    gridDeriv α f (alphaCoeffPoint α K k ν y) / (multiFactorial α : ℝ)
  have haeta : aEta α f K η k = fun y => c * ∑ ν, d ν * h ν y := by
    funext y
    simp only [aEta, c, d, h, m]
  have hsum : zeroInterp m K (fun y => ∑ ν, d ν * h ν y) z =
      ∑ ν, d ν * zeroInterp m K (h ν) z := by
    let F : (Fin (alphaQ α) → Bool) → E m → ℝ := fun ν y => d ν * h ν y
    have hfs := congrFun (zeroInterp_fun_sum (d := m) (K := K) F) z
    calc
      zeroInterp m K (fun y => ∑ ν, d ν * h ν y) z
          = zeroInterp m K (fun y => ∑ ν, F ν y) z := rfl
      _ = ∑ ν, zeroInterp m K (F ν) z := hfs
      _ = ∑ ν, d ν * zeroInterp m K (h ν) z := by
            refine Finset.sum_congr rfl ?_
            intro ν _
            simpa [F] using congrFun (zeroInterp_fun_smul (d := m) (K := K) (d ν) (h ν)) z
  have hsmul : zeroInterp m K (fun y => c * (∑ ν, d ν * h ν y)) z =
      c * zeroInterp m K (fun y => ∑ ν, d ν * h ν y) z := by
    simpa using congrFun (zeroInterp_fun_smul (d := m) (K := K) c
      (fun y => ∑ ν, d ν * h ν y)) z
  rw [haeta, hsmul, hsum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [prod_tensorCoordSign]
  simp only [c, d]
  ring

lemma alphaQ_le_multiOrder {d : ℕ} (α : MultiIndex d) :
    alphaQ α ≤ multiOrder α := by
  classical
  rw [multiOrder_eq_sum_activeOrder α]
  calc
    alphaQ α = ∑ _i : Fin (alphaQ α), (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin (alphaQ α), alphaActiveOrder α i := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact alphaActiveEquiv_is_active α i

lemma inv_pow_mul_pow_eq_inv_pow_sub {K q r : ℕ} (hK : 0 < K) (hqr : q ≤ r) :
    ((K : ℝ)⁻¹) ^ r * (K : ℝ) ^ q = ((K : ℝ)⁻¹) ^ (r - q) := by
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [inv_pow_sub₀ hKne hqr, inv_pow]

noncomputable def activeCellVec {d K : ℕ} (α : MultiIndex d) (hK : 0 < K)
    {x : E d} (hx : x ∈ cube d) : Fin (alphaQ α) → Fin K :=
  fun i => Scan.cellOf K hK (alphaActiveVec α x i)
    (hx (alphaActiveEquiv α i).1).1 (hx (alphaActiveEquiv α i).1).2

lemma activeCellVec_spec {d K : ℕ} (α : MultiIndex d) (hK : 0 < K)
    {x : E d} (hx : x ∈ cube d) (i : Fin (alphaQ α)) :
    ((activeCellVec α hK hx i : ℕ) : ℝ) / (K : ℝ) ≤ alphaActiveVec α x i ∧
      alphaActiveVec α x i ≤ (((activeCellVec α hK hx i : ℕ) : ℝ) + 1) / (K : ℝ) := by
  exact Scan.cellOf_spec K hK (alphaActiveVec α x i)
    (hx (alphaActiveEquiv α i).1).1 (hx (alphaActiveEquiv α i).1).2

lemma activeCellVec_eq_cellOf {d K : ℕ} (α : MultiIndex d) (hK : 0 < K)
    {x : E d} (hx : x ∈ cube d) (i : Fin (alphaQ α)) :
    activeCellVec α hK hx i = Scan.cellOf K hK (alphaActiveVec α x i)
      (hx (alphaActiveEquiv α i).1).1 (hx (alphaActiveEquiv α i).1).2 := rfl

lemma activeProduct_eq_zero_of_ne_cell {d K : ℕ} (α : MultiIndex d) (hK : 0 < K)
    {x : E d} (hx : x ∈ cube d) {k : Fin (alphaQ α) → Fin K}
    (hne : k ≠ activeCellVec α hK hx) :
    activeProduct α K k (alphaActiveVec α x) = 0 := by
  classical
  have hex : ∃ i, k i ≠ activeCellVec α hK hx i := by
    by_contra hno
    push_neg at hno
    exact hne (funext hno)
  rcases hex with ⟨i, hi⟩
  have hxcell := activeCellVec_spec α hK hx i
  have hzero : activeCellFactor K (k i) (alphaActiveVec α x i) = 0 :=
    activeCellFactor_eq_zero_of_ne hK
      (hx (alphaActiveEquiv α i).1).1 (hx (alphaActiveEquiv α i).1).2 hi hxcell
  unfold activeProduct
  exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

lemma sum_activeProduct_eq {d K : ℕ} (α : MultiIndex d) (hK : 0 < K)
    {x : E d} (hx : x ∈ cube d) (F : (Fin (alphaQ α) → Fin K) → ℝ) :
    (∑ k : Fin (alphaQ α) → Fin K,
        activeProduct α K k (alphaActiveVec α x) * F k) =
      activeProduct α K (activeCellVec α hK hx) (alphaActiveVec α x) *
        F (activeCellVec α hK hx) := by
  classical
  refine Finset.sum_eq_single (activeCellVec α hK hx) ?_ ?_
  · intro k _ hk
    rw [activeProduct_eq_zero_of_ne_cell α hK hx hk, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma monoPow_activeNodeVec {d K : ℕ} (hK : 0 < K) (α : MultiIndex d)
    (k : Fin (alphaQ α) → Fin K) (x : Fin (alphaQ α) → ℝ) (ν : Fin (alphaQ α) → Bool)
    :
    monoPow (alphaActiveMultiIndex α)
        (fun i => x i - (alphaActiveGridPoint α (activeNodeVec k ν)).ofLp i) =
      ((K : ℝ)⁻¹) ^ (multiOrder α) *
        ∏ i, (((K : ℝ) * x i - (k i : ℝ)) -
          (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i := by
  classical
  unfold monoPow
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcoord : ∀ i : Fin (alphaQ α),
      x i - (alphaActiveGridPoint α (activeNodeVec k ν)).ofLp i =
        ((K : ℝ)⁻¹) * (((K : ℝ) * x i - (k i : ℝ)) -
          (if ν i then (1 : ℝ) else 0)) := by
    intro i
    unfold alphaActiveGridPoint
    simp [activeNodeVec, activeNode]
    field_simp [ne_of_gt hKpos]
    ring
  calc
    (∏ i : Fin (alphaQ α), (x i -
        (alphaActiveGridPoint α (activeNodeVec k ν)).ofLp i) ^
          alphaActiveMultiIndex α i)
        = ∏ i : Fin (alphaQ α),
            (((K : ℝ)⁻¹) * (((K : ℝ) * x i - (k i : ℝ)) -
              (if ν i then (1 : ℝ) else 0))) ^ alphaActiveOrder α i := by
          refine Finset.prod_congr rfl ?_
          intro i _
          rw [hcoord i]
          rfl
    _ = ∏ i : Fin (alphaQ α),
          ((K : ℝ)⁻¹) ^ alphaActiveOrder α i *
            (((K : ℝ) * x i - (k i : ℝ)) -
              (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i := by
          refine Finset.prod_congr rfl ?_
          intro i _
          rw [mul_pow]
    _ = (∏ i : Fin (alphaQ α), ((K : ℝ)⁻¹) ^ alphaActiveOrder α i) *
          ∏ i : Fin (alphaQ α),
            (((K : ℝ) * x i - (k i : ℝ)) -
              (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i := by
          rw [Finset.prod_mul_distrib]
    _ = ((K : ℝ)⁻¹) ^ (∑ i : Fin (alphaQ α), alphaActiveOrder α i) *
          ∏ i : Fin (alphaQ α),
            (((K : ℝ) * x i - (k i : ℝ)) -
              (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ = ((K : ℝ)⁻¹) ^ (multiOrder α) *
          ∏ i : Fin (alphaQ α),
            (((K : ℝ) * x i - (k i : ℝ)) -
              (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i := by
          rw [← multiOrder_eq_sum_activeOrder α]

lemma prod_cell_theta_eq {d K : ℕ} (α : MultiIndex d)
    (k : Fin (alphaQ α) → Fin K) (η : Fin (alphaQ α) → Bool)
    (xA : Fin (alphaQ α) → ℝ) :
    (∏ i : Fin (alphaQ α),
        activeCellFactor K (k i) (xA i) * interpR K (xA i) *
          interpBracket (alphaActiveOrder α i)
            (if η i then (1 : ℕ) else 0)
            (interpHat K false (xA i)) (interpHat K true (xA i))) =
      interpTheta K α η xA * activeProduct α K k xA := by
  classical
  calc
    (∏ i : Fin (alphaQ α),
        activeCellFactor K (k i) (xA i) * interpR K (xA i) *
          interpBracket (alphaActiveOrder α i)
            (if η i then (1 : ℕ) else 0)
            (interpHat K false (xA i)) (interpHat K true (xA i)))
        = ∏ i : Fin (alphaQ α),
            (activeCellFactor K (k i) (xA i) *
              (interpR K (xA i) *
                interpBracket (alphaActiveOrder α i)
                  (if η i then (1 : ℕ) else 0)
                  (interpHat K false (xA i)) (interpHat K true (xA i)))) := by
          refine Finset.prod_congr rfl ?_
          intro i _
          rw [mul_assoc]
    _ = (∏ i : Fin (alphaQ α), activeCellFactor K (k i) (xA i)) *
          ∏ i : Fin (alphaQ α),
            interpR K (xA i) *
              interpBracket (alphaActiveOrder α i)
                (if η i then (1 : ℕ) else 0)
                (interpHat K false (xA i)) (interpHat K true (xA i)) := by
          rw [Finset.prod_mul_distrib]
    _ = (∏ i : Fin (alphaQ α),
            interpR K (xA i) *
              interpBracket (alphaActiveOrder α i)
                (if η i then (1 : ℕ) else 0)
                (interpHat K false (xA i)) (interpHat K true (xA i))) *
          ∏ i : Fin (alphaQ α), activeCellFactor K (k i) (xA i) := by
          rw [mul_comm]
    _ = interpTheta K α η xA * activeProduct α K k xA := rfl

lemma taylorAlpha_active_reduction {d K u : ℕ} (α : MultiIndex d) {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) (hm : multiOrder α ≤ u)
    {hK : 0 < K} {x : E d} (hx : x ∈ cube d) :
    taylorAlpha (K := K) α f x =
      ((K : ℝ)⁻¹) ^ (multiOrder α - alphaQ α) *
        ∑ η : Fin (alphaQ α) → Bool,
          interpTheta K α η (alphaActiveVec α x) *
            ∑ k : Fin (alphaQ α) → Fin K,
              activeProduct α K k (alphaActiveVec α x) *
                zeroInterp (alphaM α) K (aEta α f K η k)
                  (alphaInactiveVec α x) := by
  fail "stage0"

end LipschitzNN
