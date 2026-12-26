import IntermediateTensor
import ScratchCheck

set_option maxHeartbeats 4000000
open Set BigOperators
open MeasureTheory
open scoped BigOperators

namespace LipschitzNN

noncomputable def alphaFirst {d : ℕ} (α : MultiIndex d) (h : 1 ≤ multiOrder α) :
    Fin (alphaQ α) :=
  ⟨0, alphaQ_pos α h⟩

lemma fin_one_fun_bool_sum (F : Bool → ℝ) :
    (∑ ν : Fin 1 → Bool, F (ν 0)) = F false + F true := by
  classical
  have h := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun ν : Fin 1 → Bool => F (ν 0)) F (fun ν => rfl)
  rw [h, Fintype.sum_bool, add_comm]

lemma multiOrder_eq_one_exists_unique {d : ℕ} (α : MultiIndex d)
    (hα : multiOrder α = 1) :
    ∃ i : Fin d, α i = 1 ∧ ∀ j : Fin d, j ≠ i → α j = 0 := by
  classical
  have hsum : (∑ i : Fin d, α i) = 1 := hα
  have hne : (∑ i : Fin d, α i) ≠ 0 := by omega
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hpos : 0 < α i := Nat.pos_of_ne_zero hi
  have hle : α i ≤ multiOrder α := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  have hi1 : α i = 1 := le_antisymm (by omega) hpos
  refine ⟨i, hi1, ?_⟩
  have hadd : (∑ j ∈ Finset.univ.erase i, α j) + α i = ∑ j, α j := by
    simpa using Finset.sum_erase_add Finset.univ (fun j => α j) (Finset.mem_univ i)
  have herase : (∑ j ∈ Finset.univ.erase i, α j) = 0 := by
    rw [hi1, hsum] at hadd
    omega
  intro j hj
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (α k))).mp herase j hmem

lemma alphaQ_eq_one_of_multiOrder_eq_one {d : ℕ} (α : MultiIndex d)
    (hα : multiOrder α = 1) : alphaQ α = 1 := by
  have hqpos : 0 < alphaQ α := alphaQ_pos α (by omega)
  have hsum : (∑ j : Fin (alphaQ α), alphaActiveOrder α j) = 1 := by
    rw [← multiOrder_eq_sum_activeOrder α]
    exact hα
  have hcard : alphaQ α ≤ ∑ j : Fin (alphaQ α), alphaActiveOrder α j := by
    calc
      alphaQ α = ∑ _j : Fin (alphaQ α), (1 : ℕ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ j : Fin (alphaQ α), alphaActiveOrder α j := by
        refine Finset.sum_le_sum ?_
        intro j _
        exact alphaActiveEquiv_is_active α j
  omega

lemma alphaActiveOrder_eq_one_of_multiOrder_eq_one {d : ℕ} (α : MultiIndex d)
    (hα : multiOrder α = 1) (j : Fin (alphaQ α)) : alphaActiveOrder α j = 1 := by
  have hq : alphaQ α = 1 := alphaQ_eq_one_of_multiOrder_eq_one α hα
  have hsum : (∑ k : Fin (alphaQ α), alphaActiveOrder α k) = 1 := by
    rw [← multiOrder_eq_sum_activeOrder α]
    exact hα
  have huniq : ∀ k : Fin (alphaQ α), k = j := by
    intro k
    apply Fin.ext
    have hklt : k.val < alphaQ α := k.isLt
    have hjlt : j.val < alphaQ α := j.isLt
    omega
  rw [Finset.sum_eq_single j] at hsum
  · exact hsum
  · intro k _ hkj
    exact False.elim (hkj (huniq k))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

lemma alphaRepeatIndex_eq_zero {d : ℕ} (α : MultiIndex d) (hα : multiOrder α = 1)
    (j : Fin (multiOrder α)) : alphaRepeatIndex α j = alphaFirst α (by omega) := by
  apply Fin.ext
  have hq : alphaQ α = 1 := alphaQ_eq_one_of_multiOrder_eq_one α hα
  have hjlt : j.val < alphaQ α := by omega
  have hlt := (alphaRepeatIndex α j).isLt
  change (alphaRepeatIndex α j).val = 0
  omega

lemma multiFactorial_eq_one_of_multiOrder_eq_one {d : ℕ} (α : MultiIndex d)
    (hα : multiOrder α = 1) : (multiFactorial α : ℝ) = 1 := by
  classical
  obtain ⟨i, hi, hall⟩ := multiOrder_eq_one_exists_unique α hα
  have hnat : multiFactorial α = 1 := by
    unfold multiFactorial
    rw [Finset.prod_eq_single i]
    · simp [hi]
    · intro j _ hj
      simp [hall j hj]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  exact_mod_cast hnat

lemma fin_unique_bool_sum {q : ℕ} (hq : q = 1) (F : Bool → ℝ) :
    (∑ ν : Fin q → Bool, F (ν ⟨0, by omega⟩)) = F false + F true := by
  classical
  let z0 : Fin q := ⟨0, by omega⟩
  letI : Unique (Fin q) := {
    default := z0
    uniq := fun j => Fin.ext (by
      have := j.isLt
      change j.val = 0
      omega) }
  let e : (Fin q → Bool) ≃ Bool := Equiv.funUnique (Fin q) Bool
  have h := Fintype.sum_equiv e (fun ν : Fin q → Bool => F (ν z0)) F
    (fun ν => rfl)
  rw [h, Fintype.sum_bool, add_comm]

lemma alphaCoeffPoint_false_true_eq_ray {d : ℕ} (α : MultiIndex d)
    (hα : multiOrder α = 1) {K : ℕ} (hK : 0 < K)
    (k : Fin (alphaQ α) → Fin K) (z : E (alphaM α)) :
    alphaCoeffPoint α K k (fun _ => true) z =
      alphaCoeffPoint α K k (fun _ => false) z +
        (((K : ℝ)⁻¹) • coord d (alphaActiveEquiv α (alphaFirst α (by omega))).1) := by
  classical
  let z0 : Fin (alphaQ α) := alphaFirst α (by omega)
  ext j
  rw [PiLp.add_apply, PiLp.smul_apply, coord_apply]
  simp only [WithLp.ofLp_toLp, smul_eq_mul]
  unfold alphaCoeffPoint
  rw [sliceEmbed_ofLp, sliceEmbed_ofLp]
  by_cases hj : j ∈ alphaInactiveFinset α
  · have hnotact : j ∉ alphaActiveFinset α := by
      intro hja
      have h0 := (mem_alphaInactiveFinset_iff α j).mp hj
      have hpos := (mem_alphaActiveFinset_iff α j).mp hja
      omega
    have hne : j ≠ (alphaActiveEquiv α z0).1 := by
      intro hjeq
      apply hnotact
      have hmem : (alphaActiveEquiv α z0).1 ∈ alphaActiveFinset α :=
        (alphaActiveEquiv α z0).2
      simpa [hjeq] using hmem
    rw [dif_pos hj, dif_pos hj, if_neg hne]
    ring
  · have hact : j ∈ alphaActiveFinset α :=
      mem_alphaActiveFinset_of_not_mem_inactive α hj
    rw [dif_neg hj, dif_neg hj]
    unfold alphaActivePoint
    rw [dif_pos hact, dif_pos hact]
    let e := (alphaActiveEquiv α).symm ⟨j, hact⟩
    have he0 : e = z0 := by
      apply Fin.ext
      have hq : alphaQ α = 1 := alphaQ_eq_one_of_multiOrder_eq_one α hα
      have := e.isLt
      change e.val = 0
      omega
    by_cases hjeq : j = (alphaActiveEquiv α z0).1
    · rw [if_pos hjeq]
      simp only [if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
        add_zero, mul_one]
      simp only [Bool.false_eq_true, reduceIte]
      field_simp [ne_of_gt (by exact_mod_cast hK : (0 : ℝ) < (K : ℝ))]
      ring
    · exfalso
      apply hjeq
      have hsub := congrArg (fun q : Fin (alphaQ α) => (alphaActiveEquiv α q).1) he0
      simpa [e] using hsub

lemma aEta_r1_eq_diff {d : ℕ} (α : MultiIndex d) (hα : multiOrder α = 1)
    {f : E d → ℝ} {K : ℕ} (hK : 0 < K) (η : Fin (alphaQ α) → Bool)
    (hη : alphaEtaValid α η) (k : Fin (alphaQ α) → Fin K) (z : E (alphaM α)) :
    aEta α f K η k z =
      gridDeriv α f (alphaCoeffPoint α K k (fun _ => false) z) /
          (multiFactorial α : ℝ) -
        gridDeriv α f (alphaCoeffPoint α K k (fun _ => true) z) /
          (multiFactorial α : ℝ) := by
  classical
  let z0 : Fin (alphaQ α) := alphaFirst α (by omega)
  have hq : alphaQ α = 1 := alphaQ_eq_one_of_multiOrder_eq_one α hα
  have hord : alphaActiveOrder α z0 = 1 :=
    alphaActiveOrder_eq_one_of_multiOrder_eq_one α hα z0
  have hη0 : η z0 = true := hη z0 hord
  have huniq : ∀ i : Fin (alphaQ α), i = z0 := by
    intro i
    apply Fin.ext
    have hi := i.isLt
    have hz := z0.isLt
    change i.val = 0
    omega
  have hsignExp :
      (∑ i : Fin (alphaQ α),
        (alphaActiveOrder α i + (if η i then 1 else 0)) * (k i).val) =
        2 * (k z0).val := by
    rw [Finset.sum_eq_single z0]
    · simp [hord, hη0, two_mul]
    · intro i _ hiz
      exact False.elim (hiz (huniq i))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ z0))
  have hsign : (-1 : ℝ) ^
      (∑ i : Fin (alphaQ α),
        (alphaActiveOrder α i + (if η i then 1 else 0)) * (k i).val) = 1 := by
    rw [hsignExp, pow_mul]
    norm_num
  have hsum : (∑ ν : Fin (alphaQ α) → Bool,
      (-1 : ℝ) ^ (∑ i : Fin (alphaQ α),
          (if η i then 1 else 0) * (if ν i then 1 else 0)) *
        (gridDeriv α f (alphaCoeffPoint α K k ν z) /
          (multiFactorial α : ℝ))) =
      gridDeriv α f (alphaCoeffPoint α K k (fun _ => false) z) /
          (multiFactorial α : ℝ) -
        gridDeriv α f (alphaCoeffPoint α K k (fun _ => true) z) /
          (multiFactorial α : ℝ) := by
    let F : Bool → ℝ := fun b =>
      (-1 : ℝ) ^ (∑ i : Fin (alphaQ α),
          (if η i then 1 else 0) *
            (if (fun _ : Fin (alphaQ α) => b) i then 1 else 0)) *
        (gridDeriv α f (alphaCoeffPoint α K k (fun _ => b) z) /
          (multiFactorial α : ℝ))
    have hfun : (fun ν : Fin (alphaQ α) → Bool =>
        (-1 : ℝ) ^ (∑ i : Fin (alphaQ α),
            (if η i then 1 else 0) * (if ν i then 1 else 0)) *
          (gridDeriv α f (alphaCoeffPoint α K k ν z) /
            (multiFactorial α : ℝ))) =
        (fun ν : Fin (alphaQ α) → Bool => F (ν z0)) := by
      funext ν
      have hν : ν = fun _ : Fin (alphaQ α) => ν z0 := by
        funext i
        rw [huniq i]
      rw [hν]
    rw [hfun]
    have hfalse : F false =
        gridDeriv α f (alphaCoeffPoint α K k (fun _ => false) z) /
          (multiFactorial α : ℝ) := by
      simp [F]
    have hsumTrue : (∑ i : Fin (alphaQ α),
        (if η i then 1 else 0) *
          (if (fun _ : Fin (alphaQ α) => true) i then (1 : ℕ) else 0)) = 1 := by
      rw [Finset.sum_eq_single z0]
      · simp [hη0]
      · intro i _ hiz
        exact False.elim (hiz (huniq i))
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ z0))
    have htrue : F true = -
        (gridDeriv α f (alphaCoeffPoint α K k (fun _ => true) z) /
          (multiFactorial α : ℝ)) := by
      change (-1 : ℝ) ^ (∑ i : Fin (alphaQ α),
          (if η i then 1 else 0) *
            (if (fun _ : Fin (alphaQ α) => true) i then (1 : ℕ) else 0)) *
        (gridDeriv α f (alphaCoeffPoint α K k (fun _ => true) z) /
          (multiFactorial α : ℝ)) = _
      rw [hsumTrue]
      norm_num
    calc
      (∑ ν : Fin (alphaQ α) → Bool, F (ν z0))
          = F false + F true := by simpa [z0] using (fin_unique_bool_sum hq F)
      _ = gridDeriv α f (alphaCoeffPoint α K k (fun _ => false) z) /
            (multiFactorial α : ℝ) -
          gridDeriv α f (alphaCoeffPoint α K k (fun _ => true) z) /
            (multiFactorial α : ℝ) := by
            rw [hfalse, htrue]
            ring
  unfold aEta
  change (-1 : ℝ) ^
      (∑ i : Fin (alphaQ α),
        (alphaActiveOrder α i + (if η i then 1 else 0)) * (k i).val) *
      (∑ ν : Fin (alphaQ α) → Bool,
        (-1 : ℝ) ^ (∑ i : Fin (alphaQ α),
            (if η i then 1 else 0) * (if ν i then 1 else 0)) *
          (gridDeriv α f (alphaCoeffPoint α K k ν z) /
            (multiFactorial α : ℝ))) = _
  rw [hsign, one_mul, hsum]

noncomputable def alphaRayPoint {d : ℕ} (α : MultiIndex d) {K : ℕ}
    (k : Fin (alphaQ α) → Fin K) (t : ℝ) (z : E (alphaM α)) : E d := by
  classical
  exact sliceEmbed (alphaInactiveFinset α) (alphaInactiveEquiv α)
    (fun j => if h : j ∈ alphaActiveFinset α then
      ((((k ((alphaActiveEquiv α).symm ⟨j, h⟩)).val : ℝ) + t) / (K : ℝ)) else 0) z

lemma alphaRayPoint_zero_eq {d : ℕ} (α : MultiIndex d) {K : ℕ}
    (k : Fin (alphaQ α) → Fin K) (z : E (alphaM α)) :
    alphaRayPoint α k 0 z = alphaCoeffPoint α K k (fun _ => false) z := by
  classical
  ext j
  simp only [alphaRayPoint, alphaCoeffPoint, alphaActivePoint, sliceEmbed_ofLp]
  by_cases h : j ∈ alphaInactiveFinset α <;> simp [h]

lemma alphaRayPoint_one_eq {d : ℕ} (α : MultiIndex d) {K : ℕ}
    (k : Fin (alphaQ α) → Fin K) (z : E (alphaM α)) :
    alphaRayPoint α k 1 z = alphaCoeffPoint α K k (fun _ => true) z := by
  classical
  ext j
  simp only [alphaRayPoint, alphaCoeffPoint, alphaActivePoint, sliceEmbed_ofLp]
  by_cases h : j ∈ alphaInactiveFinset α
  · simp [h]
  · simpa [h] using
      congrArg (fun r : ℝ => (r + 1) / (K : ℝ))
        (show ((k ((alphaActiveEquiv α).symm
          ⟨j, mem_alphaActiveFinset_of_not_mem_inactive α h⟩)).val : ℝ) =
          ((k ((alphaActiveEquiv α).symm
            ⟨j, mem_alphaActiveFinset_of_not_mem_inactive α h⟩)).val : ℝ) by rfl)

lemma alphaRayPoint_eq_center_add {d : ℕ} (α : MultiIndex d) (hα : multiOrder α = 1)
    {K : ℕ} (k : Fin (alphaQ α) → Fin K) (z : E (alphaM α)) (t : ℝ) :
    alphaRayPoint α k t z =
      alphaRayPoint α k (1 / 2) z +
        (((t - 1 / 2) / (K : ℝ)) • coord d
          (alphaActiveEquiv α (alphaFirst α (by omega))).1) := by
  classical
  let z0 : Fin (alphaQ α) := alphaFirst α (by omega)
  ext j
  rw [PiLp.add_apply, PiLp.smul_apply, coord_apply]
  simp only [smul_eq_mul]
  simp only [alphaRayPoint, sliceEmbed_ofLp]
  by_cases hj : j ∈ alphaInactiveFinset α
  · have hnot : j ∉ alphaActiveFinset α := by
      intro hja
      have h0 := (mem_alphaInactiveFinset_iff α j).mp hj
      have hpos := (mem_alphaActiveFinset_iff α j).mp hja
      omega
    have hne : j ≠ (alphaActiveEquiv α z0).1 := by
      intro hjeq
      apply hnot
      have hmem : (alphaActiveEquiv α z0).1 ∈ alphaActiveFinset α :=
        (alphaActiveEquiv α z0).2
      simpa [hjeq] using hmem
    rw [dif_pos hj, dif_pos hj, if_neg hne]
    ring
  · have hact : j ∈ alphaActiveFinset α :=
      mem_alphaActiveFinset_of_not_mem_inactive α hj
    rw [dif_neg hj, dif_neg hj]
    let e := (alphaActiveEquiv α).symm ⟨j, hact⟩
    have hq : alphaQ α = 1 := alphaQ_eq_one_of_multiOrder_eq_one α hα
    have he0 : e = z0 := by
      apply Fin.ext
      have := e.isLt
      change e.val = 0
      omega
    have hjeq : j = (alphaActiveEquiv α z0).1 := by
      have := congrArg (fun q : Fin (alphaQ α) => (alphaActiveEquiv α q).1) he0
      simpa [e] using this
    rw [dif_pos hact, dif_pos hact, if_pos hjeq]
    have heqval : ((k e).val : ℝ) = ((k z0).val : ℝ) := by rw [he0]
    field_simp [ne_of_gt (by
      have hKpos : 0 < K := by
        by_contra h
        have hK0 : K = 0 := Nat.eq_zero_of_not_pos h
        subst hK0
        have := (k z0).isLt
        omega
      exact_mod_cast hKpos : (0 : ℝ) < (K : ℝ))]
    ring

lemma alphaRayPoint_mem_cube {d : ℕ} (α : MultiIndex d) {K : ℕ} (hK : 0 < K)
    (k : Fin (alphaQ α) → Fin K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {z : E (alphaM α)} (hz : z ∈ cube (alphaM α)) :
    alphaRayPoint α k t z ∈ cube d := by
  classical
  refine sliceEmbed_mem_cube (alphaInactiveFinset α) (alphaInactiveEquiv α) ?_ hz
  intro j hj
  have hact : j ∈ alphaActiveFinset α :=
    mem_alphaActiveFinset_of_not_mem_inactive α hj
  simp only [alphaRayPoint, sliceEmbed_ofLp, dif_neg hj, dif_pos hact]
  let e := (alphaActiveEquiv α).symm ⟨j, hact⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hklt : ((k e).val : ℝ) + 1 ≤ (K : ℝ) := by
    have : (k e).val + 1 ≤ K := Nat.succ_le_of_lt (k e).isLt
    exact_mod_cast this
  constructor
  · exact div_nonneg (by positivity) hKpos.le
  · rw [div_le_one hKpos]
    linarith

end LipschitzNN
