import IntermediateActive

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators
open scoped Classical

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

lemma activeK_eq_two_pow_sigmaLevel {d J : ℕ}
    (σ : Fin d → Option (Fin J)) (i : Fin d) :
    activeK σ i = 2 ^ sigmaLevel (σ i) := by
  cases h : σ i <;> simp [activeK, sigmaLevel, h]

lemma activeH_eq_inv_two_pow_sigmaLevel {d J : ℕ}
    (σ : Fin d → Option (Fin J)) (i : Fin d) :
    activeH σ i = ((2 : ℝ) ^ sigmaLevel (σ i))⁻¹ := by
  cases h : σ i <;> simp [activeH, sigmaLevel, h]

noncomputable def detailCellOfX {d J : ℕ}
    (σ : Fin d → Option (Fin J)) {x : E d} (hx : x ∈ cube d) :
    DetailCell σ :=
  fun q => Fin.cast (by
    rw [detailLev_succ]
    exact activeK_eq_two_pow_sigmaLevel σ q) (activeCell σ x q hx)

lemma detailCellOfX_apply_val {d J : ℕ}
    (σ : Fin d → Option (Fin J)) {x : E d} (hx : x ∈ cube d) (q : Fin d) :
    (detailCellOfX σ hx q : ℕ) = (activeCell σ x q hx : ℕ) := rfl

lemma detailPoint_detailCellOfX_active {d J : ℕ}
    (σ : Fin d → Option (Fin J)) {x : E d} (hx : x ∈ cube d)
    {q : Fin d} (hq : q ∈ activeList σ) :
    (detailPoint σ (detailCellOfX σ hx)).ofLp q =
      (activeMidPoint (activeList σ) σ x hx).ofLp q := by
  classical
  have hsome : (σ q).isSome = true := (List.mem_filter.mp hq).2
  have hmid := activeMidPoint_apply_mem σ x hx hq
  rw [detailPoint_apply, hmid]
  cases hσ : σ q with
  | none => simp [hσ] at hsome
  | some l =>
      have hval : (detailCellOfX σ hx q : ℕ) = (activeCell σ x q hx : ℕ) := rfl
      simp only [hσ, sigmaLevel, hval, activeMidCoord, activeK, hσ]
      have hcast : ((2 ^ l.val : ℕ) : ℝ) = (2 : ℝ) ^ l.val := by norm_num
      have hinv : ((2 : ℝ)⁻¹) ^ l.val = ((2 : ℝ) ^ l.val)⁻¹ := by
        rw [inv_pow]
      rw [div_eq_mul_inv, hcast, hinv]
      rw [div_eq_mul_inv]

lemma detailProduct_eq_zero_of_ne_detailCellOfX {d J : ℕ}
    (σ : Fin d → Option (Fin J)) {x : E d} (hx : x ∈ cube d)
    {b : DetailCell σ} (hb : b ≠ detailCellOfX σ hx) :
    detailProduct σ b x = 0 := by
  classical
  have hex : ∃ q : {q : Fin d // q ∈ activeList σ},
      b q.1 ≠ detailCellOfX σ hx q.1 := by
    by_contra hno
    push_neg at hno
    apply hb
    funext q
    by_cases hq : q ∈ activeList σ
    · exact hno ⟨q, hq⟩
    · have hq' : q ∈ inactiveList σ :=
        mem_inactiveList_of_not_mem_active σ hq
      have hσ : σ q = none := inactiveList_property σ hq'
      have hsz : 2 ^ detailLev σ q.succ = 1 := by
        rw [detailLev_succ, hσ]
        rfl
      have hsub : Subsingleton (Fin (2 ^ detailLev σ q.succ)) := by
        rw [hsz]
        infer_instance
      exact Subsingleton.elim _ _
  rcases hex with ⟨q, hqne⟩
  have hneval : (b q.1).val ≠ (activeCell σ x q.1 hx).val := by
    intro hval
    apply hqne
    ext
    simpa [detailCellOfX] using hval
  have htent : Scan.tentV (activeH σ q.1) (b q.1).val (x.ofLp q.1) = 0 :=
    tentV_eq_zero_of_mem_cell_ne (activeH_pos σ q.1)
      (activeCell_spec_mul σ x q.1 hx) hneval
  unfold detailProduct
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  simp [detailCellFactor, htent]

lemma detailProduct_detailCellOfX {d J : ℕ}
    (σ : Fin d → Option (Fin J)) {x : E d} (hx : x ∈ cube d) :
    detailProduct σ (detailCellOfX σ hx) x =
      ∏ q : {q : Fin d // q ∈ activeList σ},
        (2 / activeH σ q.1) * activeTent σ x q.1 hx := by
  classical
  unfold detailProduct
  refine Finset.prod_congr rfl ?_
  intro q _
  unfold detailCellFactor activeTent
  have hval : (detailCellOfX σ hx q.1 : ℕ) = (activeCell σ x q.1 hx : ℕ) := rfl
  rw [hval]

lemma zeroCoeff_detailPoint_detailCellOfX_eq {d J : ℕ}
    (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (g : E d → ℝ) {x : E d} (hx : x ∈ cube d) :
    zeroCoeff σ ε g (detailPoint σ (detailCellOfX σ hx))
        (detailPoint_mem_cube σ (detailCellOfX σ hx)) =
      zeroCoeff σ ε g x hx := by
  classical
  let b0 := detailCellOfX σ hx
  let y := detailPoint σ b0
  let hy : y ∈ cube d := detailPoint_mem_cube σ b0
  rw [deltaList_active_eq_mixed σ g y hy ε,
    deltaList_active_eq_mixed σ g x hx ε]
  congr 1
  ext j
  let e := activeEquiv σ
  have hjmem : (e j).1 ∈ activeList σ := by
    simpa [e] using activeEquiv_mem σ j
  have hcoord : y.ofLp (e j).1 = activeMidCoord σ x (e j).1 hx := by
    calc
      y.ofLp (e j).1
          = (activeMidPoint (activeList σ) σ x hx).ofLp (e j).1 := by
            dsimp only [y]
            exact detailPoint_detailCellOfX_active σ hx hjmem
      _ = activeMidCoord σ x (e j).1 hx :=
            activeMidPoint_apply_mem σ x hx hjmem
  have hcell : activeCell σ y (e j).1 hy = activeCell σ x (e j).1 hx :=
    activeCell_of_mid σ x (e j).1 hx y hy hcoord
  simp only [sliceProj, WithLp.ofLp_toLp]
  rw [activeMidPoint_apply_mem σ y hy hjmem,
    activeMidPoint_apply_mem σ x hx hjmem]
  unfold activeMidCoord
  rw [hcell]

lemma sum_detailCell_eq_detail {d J : ℕ}
    (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool))
    (g : E d → ℝ) {x : E d} (hx : x ∈ cube d) :
    (∑ b : DetailCell σ,
        zeroCoeff σ ε g (detailPoint σ b) (detailPoint_mem_cube σ b) *
          detailProduct σ b x) =
      zeroCoeff σ ε g x hx *
        ∏ q : {q : Fin d // q ∈ activeList σ},
          (2 / activeH σ q.1) * activeTent σ x q.1 hx := by
  classical
  let b0 := detailCellOfX σ hx
  let f : DetailCell σ → ℝ := fun b =>
    zeroCoeff σ ε g (detailPoint σ b) (detailPoint_mem_cube σ b) *
      detailProduct σ b x
  have hsum : (∑ b, f b) = f b0 := by
    refine Finset.sum_eq_single (s := (Finset.univ : Finset (DetailCell σ))) b0 ?_ ?_
    · intro b _ hb
      dsimp only [f]
      rw [detailProduct_eq_zero_of_ne_detailCellOfX σ hx hb, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  calc
    (∑ b : DetailCell σ,
        zeroCoeff σ ε g (detailPoint σ b) (detailPoint_mem_cube σ b) *
          detailProduct σ b x) = f b0 := hsum
    _ = zeroCoeff σ ε g x hx *
          ∏ q : {q : Fin d // q ∈ activeList σ},
            (2 / activeH σ q.1) * activeTent σ x q.1 hx := by
          dsimp only [f, b0]
          rw [detailProduct_detailCellOfX σ hx,
            zeroCoeff_detailPoint_detailCellOfX_eq σ ε g hx]

lemma inactiveProduct_eq_boundaryProduct {d J : ℕ}
    (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (x : E d) :
    inactiveProduct σ ε x = boundaryProduct σ ε x := by
  rfl

lemma zeroInterp_two_pow_eq_detail {d J : ℕ} (g : E d → ℝ)
    {x : E d} (hx : x ∈ cube d) :
    zeroInterp d (2 ^ J) g x =
      ∑ σ : Fin d → Option (Fin J),
        ∑ ε : ({i : Fin d // i ∈ inactiveList σ} → Bool),
          inactiveProduct σ ε x *
            ∑ b : DetailCell σ,
              zeroCoeff σ ε g (detailPoint σ b) (detailPoint_mem_cube σ b) *
                detailProduct σ b x := by
  classical
  let F : (Fin d → Option (Fin J)) → ℝ := fun σ =>
    optOpList (List.finRange d) σ g x
  have hnone : zeroInterp d 1 g x = F (fun _ => none) := by
    dsimp only [F]
    rw [← congrFun (opIList_finRange_eq_zeroInterp (K := 1) (f := g)) x]
    exact congrFun (optOpList_none_eq_opIList_one (d := d) (J := J) g).symm x
  have hsum : (∑ σ : Fin d → Option (Fin J), F σ) =
      F (fun _ => none) + ∑ j : Fin J,
        ∑ σ : LambdaAt d J j, F σ.1 :=
    sum_option_by_max_level (d := d) (J := J) (M := ℝ) F
  calc
    zeroInterp d (2 ^ J) g x
        = zeroInterp d 1 g x +
            ∑ j : Fin J, ∑ σ : LambdaAt d J j,
              optOpList (List.finRange d) σ.1 g x := by
          simpa only [Pi.add_apply, Finset.sum_apply] using
            congrFun (zeroInterp_multiscale (d := d) (J := J) g) x
    _ = ∑ σ : Fin d → Option (Fin J),
          optOpList (List.finRange d) σ g x := by
          rw [hnone]
          exact hsum.symm
    _ = ∑ σ : Fin d → Option (Fin J),
          ∑ ε : ({i : Fin d // i ∈ inactiveList σ} → Bool),
            inactiveProduct σ ε x *
              ∑ b : DetailCell σ,
                zeroCoeff σ ε g (detailPoint σ b) (detailPoint_mem_cube σ b) *
                  detailProduct σ b x := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          rw [optOpList_inactive_tensor_expand σ g hx]
          refine Finset.sum_congr rfl ?_
          intro ε _
          have hdetail := sum_detailCell_eq_detail σ ε g hx
          have hprod : (∏ q : {q : Fin d // q ∈ activeList σ},
                (2 / activeH σ q.1) * activeTent σ x q.1 hx) =
              (∏ q : {q : Fin d // q ∈ activeList σ},
                (2 / activeH σ q.1)) *
                ∏ q : {q : Fin d // q ∈ activeList σ},
                  activeTent σ x q.1 hx := by
            rw [Finset.prod_mul_distrib]
          calc
            ((∏ q : {q : Fin d // q ∈ activeList σ},
                (2 / activeH σ q.1)) *
              deltaList (fun i => activeH σ i) (activeList σ)
                (boundaryTerm σ ε g) (activeMidPoint (activeList σ) σ x hx) *
              ∏ q : {q : Fin d // q ∈ activeList σ},
                activeTent σ x q.1 hx) * boundaryProduct σ ε x
                = ((∏ q : {q : Fin d // q ∈ activeList σ},
                    (2 / activeH σ q.1)) *
                  zeroCoeff σ ε g x hx *
                  ∏ q : {q : Fin d // q ∈ activeList σ},
                    activeTent σ x q.1 hx) * boundaryProduct σ ε x := rfl
            _ = inactiveProduct σ ε x *
                  (zeroCoeff σ ε g x hx *
                    ∏ q : {q : Fin d // q ∈ activeList σ},
                      (2 / activeH σ q.1) * activeTent σ x q.1 hx) := by
                  rw [inactiveProduct_eq_boundaryProduct]
                  rw [hprod]
                  ring
            _ = inactiveProduct σ ε x *
                  ∑ b : DetailCell σ,
                    zeroCoeff σ ε g (detailPoint σ b)
                        (detailPoint_mem_cube σ b) *
                      detailProduct σ b x := by
                  rw [hdetail]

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
  classical
  let xA := alphaActiveVec α x
  let xZ := alphaInactiveVec α x
  let k0 := activeCellVec α hK hx
  let t : Fin (alphaQ α) → ℝ := fun i => (K : ℝ) * xA i - (k0 i : ℝ)
  have ht0 : ∀ i, 0 ≤ t i := by
    intro i
    dsimp only [t, k0]
    have hspec := activeCellVec_spec α hK hx i
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hmul : ((activeCellVec α hK hx i : ℕ) : ℝ) ≤ (K : ℝ) * xA i := by
      simpa [mul_comm] using (div_le_iff₀ hKpos).1 hspec.1
    linarith
  have ht1 : ∀ i, t i ≤ 1 := by
    intro i
    dsimp only [t, k0]
    have hspec := activeCellVec_spec α hK hx i
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hmul : (K : ℝ) * xA i ≤
        ((activeCellVec α hK hx i : ℕ) : ℝ) + 1 := by
      simpa [mul_comm] using (le_div_iff₀ hKpos).1 hspec.2
    linarith
  have hPsi : ∀ τA : GridNode (alphaQ α) K,
      Psi (alphaQ α) K τA (alphaActiveE α x) =
        ∏ i : Fin (alphaQ α), tent ((K : ℝ) * xA i - (τA i : ℝ)) := by
    intro τA
    simp [Psi, alphaActiveE, xA]
  rw [taylorAlpha_factor α hf hm (hK := hK) x]
  simp_rw [hPsi]
  have hreshape :
      (∑ τ : GridNode (alphaQ α) K,
          ((∏ i : Fin (alphaQ α),
              tent ((K : ℝ) * xA i - (τ i : ℝ))) *
            monoPow (alphaActiveMultiIndex α)
              (fun i => xA i - (alphaActiveGridPoint α τ).ofLp i)) *
          zeroInterp (alphaM α) K (alphaSliceDeriv α f τ) xZ) =
        ∑ τ : GridNode (alphaQ α) K,
          (∏ i : Fin (alphaQ α),
              tent ((K : ℝ) * xA i - (τ i : ℝ))) *
            (monoPow (alphaActiveMultiIndex α)
                (fun i => xA i - (alphaActiveGridPoint α τ).ofLp i) *
              zeroInterp (alphaM α) K (alphaSliceDeriv α f τ) xZ) := by
    refine Finset.sum_congr rfl ?_
    intro τ _
    rw [mul_assoc]
  rw [hreshape]
  rw [Psi_sum_active_cell_nodes (K := K) (k := k0) (x := xA) ht0 ht1
    (F := fun τA =>
      monoPow (alphaActiveMultiIndex α)
          (fun i => xA i - (alphaActiveGridPoint α τA).ofLp i) *
        zeroInterp (alphaM α) K (alphaSliceDeriv α f τA) xZ)]
  let g : (Fin (alphaQ α) → Bool) → ℝ := fun ν =>
    zeroInterp (alphaM α) K
      (fun z => gridDeriv α f (alphaCoeffPoint α K k0 ν z) /
        (multiFactorial α : ℝ)) xZ
  have hsliceFun : ∀ ν : Fin (alphaQ α) → Bool,
      alphaSliceDeriv α f (activeNodeVec k0 ν) =
        (fun z => gridDeriv α f (alphaCoeffPoint α K k0 ν z) /
          (multiFactorial α : ℝ)) := by
    intro ν
    funext z
    exact alphaSliceDeriv_activeNodeVec α f k0 ν z
  have hstep :
      (∑ ν : Fin (alphaQ α) → Bool,
          (∏ i : Fin (alphaQ α), endpointRho (ν i) (t i)) *
            (monoPow (alphaActiveMultiIndex α)
                (fun i => xA i -
                  (alphaActiveGridPoint α (activeNodeVec k0 ν)).ofLp i) *
              zeroInterp (alphaM α) K
                (alphaSliceDeriv α f (activeNodeVec k0 ν)) xZ)) =
        ∑ ν : Fin (alphaQ α) → Bool,
          (∏ i : Fin (alphaQ α), endpointRho (ν i) (t i)) *
            ((((K : ℝ)⁻¹) ^ (multiOrder α) *
              ∏ i : Fin (alphaQ α),
                (t i - (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i) *
              g ν) := by
    refine Finset.sum_congr rfl ?_
    intro ν _
    rw [hsliceFun ν]
    rw [monoPow_activeNodeVec hK α k0 xA ν]
  have hregroup :
      (∑ ν : Fin (alphaQ α) → Bool,
          (∏ i : Fin (alphaQ α), endpointRho (ν i) (t i)) *
            ((((K : ℝ)⁻¹) ^ (multiOrder α) *
              ∏ i : Fin (alphaQ α),
                (t i - (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i) *
              g ν)) =
        ((K : ℝ)⁻¹) ^ (multiOrder α) *
          ∑ ν : Fin (alphaQ α) → Bool,
            (∏ i : Fin (alphaQ α),
                endpointRho (ν i) (t i) *
                  (t i - (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i) * g ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ν _
    dsimp only [g]
    calc
      (∏ i : Fin (alphaQ α), endpointRho (ν i) (t i)) *
          ((((K : ℝ)⁻¹) ^ (multiOrder α) *
            ∏ i : Fin (alphaQ α),
              (t i - (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i) *
            zeroInterp (alphaM α) K
              (fun z => gridDeriv α f (alphaCoeffPoint α K k0 ν z) /
                (multiFactorial α : ℝ)) xZ) =
          ((K : ℝ)⁻¹) ^ (multiOrder α) *
            (((∏ i : Fin (alphaQ α), endpointRho (ν i) (t i)) *
              ∏ i : Fin (alphaQ α),
                (t i - (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i) *
              zeroInterp (alphaM α) K
                (fun z => gridDeriv α f (alphaCoeffPoint α K k0 ν z) /
                  (multiFactorial α : ℝ)) xZ) := by ring
      _ = ((K : ℝ)⁻¹) ^ (multiOrder α) *
            ((∏ i : Fin (alphaQ α),
                endpointRho (ν i) (t i) *
                  (t i - (if ν i then (1 : ℝ) else 0)) ^ alphaActiveOrder α i) *
              zeroInterp (alphaM α) K
                (fun z => gridDeriv α f (alphaCoeffPoint α K k0 ν z) /
                  (multiFactorial α : ℝ)) xZ) := by
            rw [← Finset.prod_mul_distrib]
  rw [hstep, hregroup]
  have hbool := active_bool_tensor_reduction (q := alphaQ α) hK k0 xA
    (by intro i; exact activeCellVec_spec α hK hx i)
    (alphaActiveOrder α) (alphaActiveEquiv_is_active α) g
  rw [hbool]
  have hprod : ∀ η : Fin (alphaQ α) → Bool,
      (∏ i : Fin (alphaQ α),
          activeCellFactor K (k0 i) (xA i) * interpR K (xA i) *
            interpBracket (alphaActiveOrder α i)
              (if η i then (1 : ℕ) else 0)
              (interpHat K false (xA i)) (interpHat K true (xA i))) =
        interpTheta K α η xA * activeProduct α K k0 xA := by
    intro η
    exact prod_cell_theta_eq α k0 η xA
  simp_rw [hprod]
  have hinner : ∀ η : Fin (alphaQ α) → Bool,
      (∑ ν : Fin (alphaQ α) → Bool,
          (∏ i : Fin (alphaQ α),
              tensorCoordSign (alphaActiveOrder α i) (k0 i).val (η i) (ν i)) * g ν) =
        zeroInterp (alphaM α) K (aEta α f K η k0) xZ := by
    intro η
    exact (zeroInterp_aEta_eq α f η k0 xZ).symm
  simp_rw [hinner]
  have hsumk : ∀ η : Fin (alphaQ α) → Bool,
      (interpTheta K α η xA * activeProduct α K k0 xA) *
          zeroInterp (alphaM α) K (aEta α f K η k0) xZ =
        interpTheta K α η xA *
          ∑ k : Fin (alphaQ α) → Fin K,
            activeProduct α K k xA *
              zeroInterp (alphaM α) K (aEta α f K η k) xZ := by
    intro η
    rw [mul_assoc]
    congr 1
    exact (sum_activeProduct_eq α hK hx
      (fun k => zeroInterp (alphaM α) K (aEta α f K η k) xZ)).symm
  simp_rw [hsumk]
  rw [← mul_assoc]
  rw [inv_pow_mul_pow_eq_inv_pow_sub hK (alphaQ_le_multiOrder α)]

lemma alphaInactiveVec_mem_cube {d : ℕ} (α : MultiIndex d) {x : E d}
    (hx : x ∈ cube d) : alphaInactiveVec α x ∈ cube (alphaM α) := by
  intro i
  simpa [alphaInactiveVec] using hx (alphaInactiveEquiv α i).1

lemma interpTheta_eq_zero_of_not_alphaEtaValid {d K : ℕ} (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) (xA : Fin (alphaQ α) → ℝ)
    (hη : ¬ alphaEtaValid α η) :
    interpTheta K α η xA = 0 := by
  classical
  unfold alphaEtaValid at hη
  push_neg at hη
  rcases hη with ⟨i, hai, hηi⟩
  have hif : η i = false := by cases h : η i <;> simp_all
  unfold interpTheta
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [interpBracket, hai, hif]

lemma taylorAlpha_multiscale {d J u : ℕ} (α : MultiIndex d) {f : E d → ℝ}
    (hf : ContDiffOn ℝ u f (cube d)) (hm : multiOrder α ≤ u)
    {x : E d} (hx : x ∈ cube d) :
    taylorAlpha (K := 2 ^ J) α f x =
      (((2 ^ J : ℕ) : ℝ)⁻¹) ^ (multiOrder α - alphaQ α) *
        ∑ η : Fin (alphaQ α) → Bool,
          if alphaEtaValid α η then
            ∑ σ : Fin (alphaM α) → Option (Fin J),
              ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
                ULambda α f (2 ^ J) η σ ε x
          else 0 := by
  classical
  let xA := alphaActiveVec α x
  let xZ := alphaInactiveVec α x
  have hxZ : xZ ∈ cube (alphaM α) := alphaInactiveVec_mem_cube α hx
  have hK : 0 < 2 ^ J := by positivity
  rw [taylorAlpha_active_reduction (K := 2 ^ J) α hf hm (hK := hK) hx]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro η _
  by_cases hη : alphaEtaValid α η
  · rw [if_pos hη]
    let A : ℝ := interpTheta (2 ^ J) α η xA
    change A * (∑ k : Fin (alphaQ α) → Fin (2 ^ J),
          activeProduct α (2 ^ J) k xA *
            zeroInterp (alphaM α) (2 ^ J) (aEta α f (2 ^ J) η k) xZ) =
      ∑ σ : Fin (alphaM α) → Option (Fin J),
        ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
          ULambda α f (2 ^ J) η σ ε x
    have hdet : ∀ k : Fin (alphaQ α) → Fin (2 ^ J),
        zeroInterp (alphaM α) (2 ^ J) (aEta α f (2 ^ J) η k) xZ =
          ∑ σ : Fin (alphaM α) → Option (Fin J),
            ∑ ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool),
              inactiveProduct σ ε xZ *
                ∑ b : DetailCell σ,
                  detailCoeff α f (2 ^ J) η σ ε k b *
                    detailProduct σ b xZ := by
      intro k
      exact zeroInterp_two_pow_eq_detail (aEta α f (2 ^ J) η k) hxZ
    simp_rw [hdet]
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro ε _
    have hterm : ∀ k b,
        A * (activeProduct α (2 ^ J) k xA *
          (inactiveProduct σ ε xZ *
            (detailCoeff α f (2 ^ J) η σ ε k b * detailProduct σ b xZ))) =
        (A * inactiveProduct σ ε xZ) *
          (detailCoeff α f (2 ^ J) η σ ε k b *
            activeProduct α (2 ^ J) k xA * detailProduct σ b xZ) := by
      intro k b
      ring
    simp_rw [hterm]
    unfold ULambda
    simp only [Finset.mul_sum]
    rfl
  · rw [if_neg hη]
    have hzero := interpTheta_eq_zero_of_not_alphaEtaValid (K := 2 ^ J) α η xA hη
    change interpTheta (2 ^ J) α η xA *
        (∑ k : Fin (alphaQ α) → Fin (2 ^ J),
          activeProduct α (2 ^ J) k xA *
            zeroInterp (alphaM α) (2 ^ J) (aEta α f (2 ^ J) η k) xZ) = 0
    rw [hzero, zero_mul]

end LipschitzNN
