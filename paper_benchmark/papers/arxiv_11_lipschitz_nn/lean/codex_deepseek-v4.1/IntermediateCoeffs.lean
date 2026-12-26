import IntermediateTensor
import DerivativeRegularity

set_option maxHeartbeats 8000000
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


/-! ## Hölder closure and coefficient bounds for the intermediate construction -/

private lemma iteratedFDerivWithin_const_mul_eval {d k : ℕ} {f : E d → ℝ}
    {c : ℝ} {x : E d} (hf : ContDiffWithinAt ℝ (k : WithTop ℕ∞) f (cube d) x)
    (hx : x ∈ cube d) (w : Fin k → Fin d) :
    (iteratedFDerivWithin ℝ k (fun y => c * f y) (cube d) x)
        (fun j => coord d (w j)) =
      c * (iteratedFDerivWithin ℝ k f (cube d) x) (fun j => coord d (w j)) := by
  have h1 := iteratedFDerivWithin_const_smul_apply (a := c) (f := f)
    (s := cube d) (x := x) (i := k) hf (cube_uniqueDiffOn d) hx
  have h2 := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k => E d) ℝ =>
      T (fun j => coord d (w j))) h1
  simpa [ContinuousMultilinearMap.smul_apply, smul_eq_mul] using h2

lemma inHolder_const_mul {d : ℕ} {γ B c : ℝ} {f : E d → ℝ}
    (hf : InHolder d γ B f) (hc : |c| ≤ 1) :
    InHolder d γ B (fun x => c * f x) := by
  classical
  refine ⟨hf.1, ?_, ?_, ?_⟩
  · simpa [smul_eq_mul] using hf.2.1.const_smul c
  · intro k hk w x hx
    have hfcont : ContDiffWithinAt ℝ (k : WithTop ℕ∞) f (cube d) x :=
      (hf.2.1 x hx).of_le (by exact_mod_cast hk)
    have hlin : partialDerivWithin w (fun y => c * f y) x =
        c * partialDerivWithin w f x := by
      exact iteratedFDerivWithin_const_mul_eval hfcont hx w
    rw [hlin, abs_mul]
    calc
      |c| * |partialDerivWithin w f x| ≤ 1 * B :=
        mul_le_mul hc (hf.2.2.1 k hk w x hx) (abs_nonneg _) (by norm_num)
      _ = B := one_mul B
  · intro w x hx y hy hxy
    have hfcontx : ContDiffWithinAt ℝ (holderOrder γ : WithTop ℕ∞) f (cube d) x :=
      hf.2.1 x hx
    have hfconty : ContDiffWithinAt ℝ (holderOrder γ : WithTop ℕ∞) f (cube d) y :=
      hf.2.1 y hy
    have hlinx : partialDerivWithin w (fun z => c * f z) x =
        c * partialDerivWithin w f x := by
      exact iteratedFDerivWithin_const_mul_eval hfcontx hx w
    have hlny : partialDerivWithin w (fun z => c * f z) y =
        c * partialDerivWithin w f y := by
      exact iteratedFDerivWithin_const_mul_eval hfconty hy w
    have hsub : partialDerivWithin w (fun z => c * f z) x -
        partialDerivWithin w (fun z => c * f z) y =
        c * (partialDerivWithin w f x - partialDerivWithin w f y) := by
      rw [hlinx, hlny]
      ring
    rw [hsub, abs_mul]
    calc
      |c| * |partialDerivWithin w f x - partialDerivWithin w f y|
          ≤ 1 * (B * ‖x - y‖ ^ holderExp γ) :=
        mul_le_mul hc (hf.2.2.2 w x hx y hy hxy) (abs_nonneg _) (by norm_num)
      _ = B * ‖x - y‖ ^ holderExp γ := one_mul _

lemma partialDerivWithin_finset_sum {d k : ℕ} {ι : Type*} [Fintype ι]
    {γ B : ℝ} {F : ι → E d → ℝ} (hF : ∀ i, InHolder d γ B (F i))
    (c : ι → ℝ) (w : Fin k → Fin d) {x : E d} (hx : x ∈ cube d) (hk : k ≤ holderOrder γ) :
    partialDerivWithin w (fun y => ∑ i, c i * F i y) x =
      ∑ i, c i * partialDerivWithin w (F i) x := by
  classical
  let G : ι → E d → ℝ := fun i y => c i * F i y
  have hGcont : ∀ i, ContDiffWithinAt ℝ k (G i) (cube d) x := by
    intro i
    have h0 : ContDiffWithinAt ℝ (holderOrder γ) (F i) (cube d) x :=
      (hF i).2.1 x hx
    have h1 : (k : WithTop ℕ∞) ≤ (holderOrder γ : WithTop ℕ∞) := by exact_mod_cast hk
    exact (h0.of_le h1).const_smul (c i)
  have hsumCont : ∀ i ∈ (Finset.univ : Finset ι), ContDiffWithinAt ℝ k (G i) (cube d) x :=
    fun i _ => hGcont i
  have hiter := iteratedFDerivWithin_sum_apply (𝕜 := ℝ) (E := E d) (F := ℝ)
    (s := cube d) (f := G) (u := Finset.univ) (i := k) (x := x)
    (cube_uniqueDiffOn d) hx hsumCont
  have hfun : (fun y : E d => ∑ i : ι, c i * F i y) = fun y => ∑ i : ι, G i y := rfl
  unfold partialDerivWithin
  change (iteratedFDerivWithin ℝ k (fun y : E d => ∑ i : ι, c i * F i y) (cube d) x)
      (fun j => coord d (w j)) =
    ∑ i : ι, c i * (iteratedFDerivWithin ℝ k (F i) (cube d) x)
      (fun j => coord d (w j))
  rw [hfun, hiter, ContinuousMultilinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hFi : ContDiffWithinAt ℝ (k : WithTop ℕ∞) (F i) (cube d) x := by
    have h0 : ContDiffWithinAt ℝ (holderOrder γ) (F i) (cube d) x := (hF i).2.1 x hx
    have h1 : (k : WithTop ℕ∞) ≤ (holderOrder γ : WithTop ℕ∞) := by exact_mod_cast hk
    exact h0.of_le h1
  change (iteratedFDerivWithin ℝ k (fun y => c i * F i y) (cube d) x)
      (fun j => coord d (w j)) =
    c i * (iteratedFDerivWithin ℝ k (F i) (cube d) x) (fun j => coord d (w j))
  exact iteratedFDerivWithin_const_mul_eval hFi hx w

lemma inHolder_finset_sum {d : ℕ} {ι : Type*} [Fintype ι]
    {γ B : ℝ} {F : ι → E d → ℝ} (hB : 0 ≤ B)
    (hF : ∀ i, InHolder d γ B (F i)) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    InHolder d γ ((Fintype.card ι : ℝ) * B)
      (fun x => ∑ i, c i * F i x) := by
  classical
  let G : E d → ℝ := fun x => ∑ i, c i * F i x
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · refine ContDiffOn.sum fun i _ => ?_
    simpa [Pi.smul_apply, smul_eq_mul] using (hF i).2.1.const_smul (c i)
  · intro k hk w x hx
    rw [partialDerivWithin_finset_sum hF c w hx hk]
    calc
      |∑ i, c i * partialDerivWithin w (F i) x|
          ≤ ∑ i, |c i * partialDerivWithin w (F i) x| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, B := by
            refine Finset.sum_le_sum ?_
            intro i _
            rw [abs_mul]
            calc
              |c i| * |partialDerivWithin w (F i) x| ≤ 1 * B :=
                mul_le_mul (hc i) ((hF i).2.2.1 k hk w x hx) (abs_nonneg _) (by norm_num)
              _ = B := one_mul B
      _ = (Fintype.card ι : ℝ) * B := by
            simp [Finset.sum_const, nsmul_eq_mul]
  · intro w x hx y hy hxy
    rw [partialDerivWithin_finset_sum hF c w hx (le_rfl)]
    rw [partialDerivWithin_finset_sum hF c w hy (le_rfl)]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i, (c i * partialDerivWithin w (F i) x -
          c i * partialDerivWithin w (F i) y)|
          ≤ ∑ i, |c i * partialDerivWithin w (F i) x -
              c i * partialDerivWithin w (F i) y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, B * ‖x - y‖ ^ holderExp γ := by
            refine Finset.sum_le_sum ?_
            intro i _
            rw [← mul_sub, abs_mul]
            calc
              |c i| * |partialDerivWithin w (F i) x - partialDerivWithin w (F i) y|
                  ≤ 1 * (B * ‖x - y‖ ^ holderExp γ) :=
                    mul_le_mul (hc i) ((hF i).2.2.2 w x hx y hy hxy)
                      (abs_nonneg _) (by norm_num)
              _ = B * ‖x - y‖ ^ holderExp γ := one_mul _
      _ = (Fintype.card ι : ℝ) * (B * ‖x - y‖ ^ holderExp γ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card ι : ℝ) * B * ‖x - y‖ ^ holderExp γ := by ring

lemma multiFactorial_cast_ge_one {d : ℕ} (α : MultiIndex d) :
    (1 : ℝ) ≤ (multiFactorial α : ℝ) := by
  exact_mod_cast multiFactorial_pos α

lemma aEta_inHolder {d : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) {α : MultiIndex d}
    (hr : multiOrder α ≤ holderOrder s) {K : ℕ} (hK : 0 < K)
    (η : Fin (alphaQ α) → Bool) (k : Fin (alphaQ α) → Fin K) :
    InHolder (alphaM α) (s - (multiOrder α : ℝ)) ((2 : ℝ) ^ (alphaQ α))
      (aEta α f K η k) := by
  classical
  let m := alphaM α
  let q := alphaQ α
  let outer : ℝ := (-1 : ℝ) ^
    (∑ i : Fin (alphaQ α),
      (alphaActiveOrder α i + (if η i then 1 else 0)) * (k i).val)
  let h : (Fin (alphaQ α) → Bool) → E m → ℝ := fun ν z =>
    (multiFactorial α : ℝ)⁻¹ *
      gridDeriv α f (alphaCoeffPoint α K k ν z)
  have hder : InHolder d (s - (multiOrder α : ℝ)) 1
      (fun y => partialDerivWithin (repeatIndex α) f y) :=
    partialDerivWithin_inHolder hf hr (repeatIndex α)
  have hν : ∀ ν : Fin q → Bool, InHolder m (s - (multiOrder α : ℝ)) 1 (h ν) := by
    intro ν
    let fixed : Fin d → ℝ := alphaActivePoint α K k ν
    have hfixed : ∀ i, i ∉ alphaInactiveFinset α → 0 ≤ fixed i ∧ fixed i ≤ 1 :=
      fun i _ => alphaActivePoint_mem_Icc α hK k ν i
    have hres := restriction_inHolder hder (alphaInactiveFinset α) (alphaInactiveEquiv α)
      (fixed := fixed) hfixed
    let scale : ℝ := (multiFactorial α : ℝ)⁻¹
    have hscale : |scale| ≤ 1 := by
      dsimp [scale]
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [multiFactorial_cast_ge_one α]))]
      have hge := multiFactorial_cast_ge_one α
      exact inv_le_one_of_one_le₀ hge
    have hscaled := inHolder_const_mul hres hscale
    simpa [h, fixed, alphaCoeffPoint, gridDeriv, scale] using hscaled
  let c : (Fin q → Bool) → ℝ := fun ν =>
    outer * ((-1 : ℝ) ^
      (∑ i : Fin q, (if η i then 1 else 0) * (if ν i then 1 else 0)))
  have houter : |outer| ≤ 1 := by
    dsimp [outer]
    rw [abs_pow]
    norm_num
  have hc : ∀ ν, |c ν| ≤ 1 := by
    intro ν
    calc
      |c ν| = |outer| * 1 := by
        dsimp [c]
        rw [abs_mul, abs_pow]
        norm_num
      _ = |outer| := mul_one _
      _ ≤ 1 := houter
  have hsum := inHolder_finset_sum (d := m) (γ := s - (multiOrder α : ℝ))
    (B := 1) (F := h) (ι := Fin q → Bool) (by norm_num) hν c hc
  have hcard : (Fintype.card (Fin q → Bool) : ℝ) = ((2 : ℝ) ^ q) := by
    simp
  have hsum' : InHolder m (s - (multiOrder α : ℝ)) ((2 : ℝ) ^ q)
      (fun z => ∑ ν : Fin q → Bool, c ν * h ν z) := by
    simpa [hcard] using hsum
  have heq : aEta α f K η k = fun z => ∑ ν : Fin q → Bool, c ν * h ν z := by
    funext z
    dsimp [aEta, c, h, outer, gridDeriv, m, q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ν _
    ring
  rw [heq]
  simpa [m, q] using hsum'

lemma zeroCoeff_inHolder_bound {m J : ℕ} {γ B : ℝ} {g : E m → ℝ}
    (hg : InHolder m γ B g) (hγ : 0 < γ)
    (σ : Fin m → Option (Fin J))
    (ε : ({i : Fin m // i ∈ inactiveList σ} → Bool))
    (x : E m) (hx : x ∈ cube m)
    (β : Fin (activeList σ).length → ℝ)
    (hβ0 : ∀ j, 0 ≤ β j) (hβ2 : ∀ j, β j ≤ 2)
    (hβs : (∑ j, β j) < γ) :
    |zeroCoeff σ ε g x hx| ≤
      (2 : ℝ) ^ (activeList σ).length * B *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ β j := by
  classical
  let r := (activeList σ).length
  let e := activeEquiv σ
  let H' : Fin r → ℝ := fun j => activeH σ (e j).1
  let gs : E r → ℝ := fun z => g (sliceEmbed (activeFinset σ) e
    (boundaryFixed σ ε) z)
  let y := activeMidPoint (activeList σ) σ x hx
  let z0 := sliceProj (activeFinset σ) e y
  have hgs : InHolder r γ B gs := by
    exact restriction_inHolder hg (activeFinset σ) e
      (fun i _ => boundaryFixed_mem_Icc σ ε i)
  have hH0 : ∀ j, 0 < H' j := fun j => activeH_pos σ _
  have hH1 : ∀ j, H' j ≤ 1 := fun j => activeH_le_one σ _
  have hz0cube : z0 ∈ cube r := by
    intro j
    have hmem := activeEquiv_mem σ j
    have hmid := (activeMidPoint_mem_cube (L := activeList σ) σ x hx) (e j).1
    simp only [sliceProj, z0, WithLp.ofLp_toLp]
    simpa [y] using hmid
  have hz0marg : ∀ j, H' j / 2 ≤ z0.ofLp j ∧ z0.ofLp j ≤ 1 - H' j / 2 := by
    intro j
    have hmem := activeEquiv_mem σ j
    have hAct : ∀ i ∈ activeList σ, (σ i).isSome = true :=
      fun i hi => (List.mem_filter.mp hi).2
    have hm := activeMidPoint_margin (L := activeList σ) σ x hx hAct hmem
    simpa [z0, y, sliceProj, H'] using hm
  have hdif : zeroCoeff σ ε g x hx = mixedDelta H' gs z0 := by
    simpa [r, e, H', gs, y, z0] using deltaList_active_eq_mixed σ g x hx ε
  rw [hdif]
  have hbound := mixed_centered_difference_bound hgs hγ hH0 hH1
    hz0cube hz0marg hβ0 hβ2 hβs
  simpa [H', r, mul_assoc] using hbound

lemma activeH_ge_inv_two_pow {m J : ℕ} (σ : Fin m → Option (Fin J)) (i : Fin m) :
    (((2 : ℕ) ^ J : ℕ) : ℝ)⁻¹ ≤ activeH σ i := by
  unfold activeH
  cases h : σ i with
  | none => 
      have hpowpos : (0 : ℝ) < (((2 : ℕ) ^ J : ℕ) : ℝ) := by positivity
      have hinvle : (((2 : ℕ) ^ J : ℕ) : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ hpowpos]
        exact_mod_cast Nat.one_le_pow J 2 (by norm_num)
      simpa using hinvle
  | some l =>
      have hlt : l.val < J := l.isLt
      have hpow_le : (2 : ℕ) ^ l.val ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hlt)
      have hpow_le' : (2 : ℝ) ^ l.val ≤ (2 : ℝ) ^ J := by exact_mod_cast hpow_le
      have hposl : (0 : ℝ) < (2 : ℝ) ^ l.val := by positivity
      have hcastJ : (((2 : ℕ) ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by norm_num
      rw [hcastJ]
      exact inv_anti₀ hposl hpow_le'

lemma intermediate_smoothness_margin {d : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) {q p : ℕ} (hpq : p + q ≤ d) (hq : 1 ≤ q) :
    (p : ℝ) * (1 / 2 + zeroZeta d s) + 1 + (q : ℝ) / 2 < s := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hζdef : zeroZeta d s ≤ (1 / 2 : ℝ) * ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) := by
    unfold zeroZeta
    gcongr
    exact min_le_right _ _
  have hpζ : (p : ℝ) * zeroZeta d s ≤ (d : ℝ) * zeroZeta d s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p ≤ d))
      (zeroZeta_pos (by omega) hs).le
  have hdζ : (d : ℝ) * zeroZeta d s ≤ (s - (d : ℝ) / 2 - 1) / 2 := by
    calc
      (d : ℝ) * zeroZeta d s ≤ (d : ℝ) * ((1 / 2 : ℝ) *
          ((s - (d : ℝ) / 2 - 1) / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hζdef hdpos.le
      _ = (s - (d : ℝ) / 2 - 1) / 2 := by field_simp [ne_of_gt hdpos]
  have hpqR : (p : ℝ) + (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hpq
  nlinarith

lemma holderOrder_lt_of_le {s : ℝ} {r : ℕ} (hs : 0 < s) (hr : r ≤ holderOrder s) :
    (r : ℝ) < s := by
  unfold holderOrder at hr
  have hceil_pos : 1 ≤ Nat.ceil s := by
    have := Nat.ceil_pos.mpr hs
    omega
  have hceil_lt : (Nat.ceil s : ℝ) < s + 1 := Nat.ceil_lt_add_one hs.le
  have hcast : ((Nat.ceil s - 1 : ℕ) : ℝ) = (Nat.ceil s : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_pos]
    norm_num
  have hrR : (r : ℝ) ≤ (Nat.ceil s : ℝ) - 1 := by
    rw [← hcast]
    exact_mod_cast hr
  linarith

lemma detailCoeff_bound_ge_two {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (α : MultiIndex d) (hr2 : 2 ≤ multiOrder α) (hrd : multiOrder α ≤ d)
    (hrs : multiOrder α ≤ holderOrder s)
    (η : Fin (alphaQ α) → Bool)
    (σ : Fin (alphaM α) → Option (Fin J))
    (ε : ({i : Fin (alphaM α) // i ∈ inactiveList σ} → Bool))
    (k : Fin (alphaQ α) → Fin (2 ^ J))
    (b : DetailCell σ) :
    let h : ℝ := (((2 : ℕ) ^ J : ℕ) : ℝ)⁻¹
    let r := multiOrder α
    let q := alphaQ α
    h ^ (r - 1 - (q : ℝ) / 2) * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
      (2 : ℝ) ^ d *
        ∏ j : Fin (activeList σ).length,
          (activeH σ (activeEquiv σ j).1) ^ (1 / 2 + zeroZeta d s) := by
  classical
  intro h r q
  let ζ := zeroZeta d s
  let p := (activeList σ).length
  let m := alphaM α
  let H : Fin p → ℝ := fun j => activeH σ (activeEquiv σ j).1
  let B : ℝ := (2 : ℝ) ^ q
  let e : ℝ := (r : ℝ) - 1 - (q : ℝ) / 2
  let a : ℝ := 1 / 2 + ζ
  have hqpos : 0 < q := alphaQ_pos α (by omega)
  have hqm : q + m = d := alphaQ_add_alphaM α
  have hp_le_m : p ≤ m := by
    dsimp [p, m]
    simpa using List.length_filter_le (fun i : Fin (alphaM α) => Option.isSome (σ i))
      (List.finRange (alphaM α))
  have hpq : p + q ≤ d := by omega
  have hqle_r : q ≤ r := by
    dsimp [q, r]
    simpa using alphaQ_le_multiOrder α
  have hsm : s - (r : ℝ) > 0 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hs0 : 0 < s := by linarith
    have := holderOrder_lt_of_le (s := s) (r := r) hs0 hrs
    linarith
  have hg : InHolder m (s - (r : ℝ)) B (aEta α f (2 ^ J) η k) := by
    have hg0 := aEta_inHolder (d := d) (s := s) hf (by simpa [r] using hrs)
      (K := 2 ^ J) (by positivity) η k
    simpa [m, B, q] using hg0
  have hqle_d : q ≤ d := by omega
  have he_nonneg : 0 ≤ e := by
    have hqR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqle_r
    have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    dsimp [e]
    nlinarith
  have hhpos : 0 < h := by dsimp [h]; positivity
  have hqle_one : (1 : ℝ) ≤ (((2 : ℕ) ^ J : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow J 2 (by norm_num)
  have hhle : h ≤ 1 := by
    dsimp [h]
    exact inv_le_one_of_one_le₀ hqle_one
  by_cases hp0 : p = 0
  · have hp0' : (activeList σ).length = 0 := by simpa [p] using hp0
    let β0 : Fin (activeList σ).length → ℝ := fun _ => 0
    have hz := zeroCoeff_inHolder_bound hg hsm σ ε
      (detailPoint σ b) (detailPoint_mem_cube σ b) β0
      (fun j => by simp [β0]) (fun j => by simp [β0]) (by simp [β0, hsm])
    have hz0 : |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        (2 : ℝ) ^ (activeList σ).length * B := by
      simpa [detailCoeff, β0] using hz
    have hz0' : |detailCoeff α f (2 ^ J) η σ ε k b| ≤ B := by
      rw [hp0'] at hz0
      simpa using hz0
    have hpow_one : h ^ e ≤ 1 := Real.rpow_le_one hhpos.le hhle he_nonneg
    have hB_le : B ≤ (2 : ℝ) ^ d := by
      dsimp [B]
      exact pow_le_pow_right₀ (by norm_num) hqle_d
    have hmain : h ^ e * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        (2 : ℝ) ^ d * ∏ j : Fin (activeList σ).length, H j ^ a := by
      calc
        h ^ e * |detailCoeff α f (2 ^ J) η σ ε k b|
            ≤ 1 * B := mul_le_mul hpow_one hz0' (abs_nonneg _) (by norm_num)
        _ = B := one_mul B
        _ ≤ (2 : ℝ) ^ d := hB_le
        _ = (2 : ℝ) ^ d * ∏ j : Fin (activeList σ).length, H j ^ a := by
            have hprod1 : (∏ j : Fin (activeList σ).length, H j ^ a) = 1 := by
              haveI : IsEmpty (Fin (activeList σ).length) := ⟨fun j => by
                have hj := j.isLt
                omega⟩
              simp
            rw [hprod1, mul_one]
    simpa [h, r, q, p, H, ζ, B, e, a] using hmain
  · let βv : ℝ := max 0 (a - e / (p : ℝ))
    let β : Fin p → ℝ := fun _ => βv
    have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hβ0 : ∀ j : Fin p, 0 ≤ β j := fun j => le_max_left _ _
    have hβ_le_a : βv ≤ a := by
      dsimp [βv]
      apply max_le
      · have hζpos : 0 < ζ := zeroZeta_pos (by omega) hs
        dsimp [a]
        linarith
      · have hdiv : 0 ≤ e / (p : ℝ) := div_nonneg he_nonneg hpR.le
        exact sub_le_self a hdiv
    have hβ2 : ∀ j : Fin p, β j ≤ 2 := by
      intro j
      have hζq : ζ ≤ 1 / 4 := zeroZeta_le_quarter d s
      dsimp [β, a] at hβ_le_a ⊢
      nlinarith
    have hβs : (∑ j : Fin p, β j) < s - (r : ℝ) := by
      have hsum_const : (∑ j : Fin p, β j) = (p : ℝ) * βv := by
        simp [β, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_const]
      by_cases hpos : 0 < βv
      · have hβeq : βv = a - e / (p : ℝ) := by
          have hdpos : 0 < a - e / (p : ℝ) := by
            by_contra hnot
            have hle : a - e / (p : ℝ) ≤ 0 := le_of_not_gt hnot
            have hzero : βv = 0 := by
              dsimp [βv]
              exact max_eq_left hle
            linarith
          dsimp [βv]
          exact max_eq_right (le_of_lt hdpos)
        have hmargin := intermediate_smoothness_margin hd hs (by simpa [p] using hpq)
          (Nat.succ_le_of_lt hqpos) (p := p) (q := q)
        have hcalc : (p : ℝ) * βv = (p : ℝ) * a - e := by
          rw [hβeq]
          field_simp [ne_of_gt hpR]
        rw [hcalc]
        dsimp [a, e, ζ] at hmargin ⊢
        nlinarith
      · have hβzero : βv = 0 := by
          exact le_antisymm (le_of_not_gt hpos) (le_max_left _ _)
        rw [hβzero, mul_zero]
        exact hsm
    have hz := zeroCoeff_inHolder_bound hg hsm σ ε
      (detailPoint σ b) (detailPoint_mem_cube σ b) β hβ0 hβ2 hβs
    have hcoeff : |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        (2 : ℝ) ^ p * B * ∏ j : Fin p, H j ^ βv := by
      simpa [detailCoeff, β, H, p] using hz
    have hβ_ge : a - e / (p : ℝ) ≤ βv := le_max_right _ _
    have hsub_le : a - βv ≤ e / (p : ℝ) := by linarith
    have hexp_le : (p : ℝ) * (a - βv) ≤ e := by
      have hmul := mul_le_mul_of_nonneg_left hsub_le hpR.le
      have hcancel : (p : ℝ) * (e / (p : ℝ)) = e := by
        field_simp [ne_of_gt hpR]
      simpa [hcancel] using hmul
    have hpow_le0 : h ^ e ≤ h ^ ((p : ℝ) * (a - βv)) :=
      Real.rpow_le_rpow_of_exponent_ge hhpos hhle hexp_le
    have hprod_h : h ^ ((p : ℝ) * (a - βv)) =
        ∏ j : Fin p, h ^ (a - βv) := by
      have hprod : (∏ _j : Fin p, h ^ (a - βv)) = (h ^ (a - βv)) ^ p := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, ← Real.rpow_natCast (h ^ (a - βv)) p,
        ← Real.rpow_mul hhpos.le]
      congr 1
      ring
    rw [hprod_h] at hpow_le0
    have ha_minus_beta_nonneg : 0 ≤ a - βv := sub_nonneg.mpr hβ_le_a
    have hterm_le : ∀ j : Fin p, h ^ (a - βv) ≤ H j ^ (a - βv) := by
      intro j
      have hhH : h ≤ H j := by
        dsimp [h, H]
        have hH := activeH_ge_inv_two_pow (m := m) σ (activeEquiv σ j).1
        simpa [h, m] using hH
      exact Real.rpow_le_rpow hhpos.le hhH ha_minus_beta_nonneg
    have hprod_le : (∏ j : Fin p, h ^ (a - βv)) ≤
        ∏ j : Fin p, H j ^ (a - βv) :=
      Finset.prod_le_prod (fun j _ => Real.rpow_nonneg hhpos.le _)
        (fun j _ => hterm_le j)
    have hcombine : (∏ j : Fin p, H j ^ (a - βv)) *
          (∏ j : Fin p, H j ^ βv) =
        ∏ j : Fin p, H j ^ a := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro j _
      rw [← Real.rpow_add (activeH_pos σ (activeEquiv σ j).1)]
      congr 1
      dsimp [a]
      ring
    have hprodβ0 : 0 ≤ ∏ j : Fin p, H j ^ βv :=
      Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _)
    have h1 : h ^ e * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        h ^ e * ((2 : ℝ) ^ p * B * ∏ j : Fin p, H j ^ βv) :=
      mul_le_mul_of_nonneg_left hcoeff (Real.rpow_nonneg hhpos.le e)
    have h2 : h ^ e * ((2 : ℝ) ^ p * B * ∏ j : Fin p, H j ^ βv) ≤
        (∏ j : Fin p, h ^ (a - βv)) *
          ((2 : ℝ) ^ p * B * ∏ j : Fin p, H j ^ βv) := by
      exact mul_le_mul_of_nonneg_right hpow_le0
        (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hprodβ0)
    have h3 : (∏ j : Fin p, h ^ (a - βv)) *
          ((2 : ℝ) ^ p * B * ∏ j : Fin p, H j ^ βv) =
        (2 : ℝ) ^ p * B *
          ((∏ j : Fin p, h ^ (a - βv)) * ∏ j : Fin p, H j ^ βv) := by ring
    have h4 : (2 : ℝ) ^ p * B *
          ((∏ j : Fin p, h ^ (a - βv)) * ∏ j : Fin p, H j ^ βv) ≤
        (2 : ℝ) ^ p * B *
          ((∏ j : Fin p, H j ^ (a - βv)) * ∏ j : Fin p, H j ^ βv) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hprod_le hprodβ0)
        (mul_nonneg (by positivity) (by positivity))
    have h5 : (2 : ℝ) ^ p * B *
          ((∏ j : Fin p, H j ^ (a - βv)) * ∏ j : Fin p, H j ^ βv) =
        (2 : ℝ) ^ (p + q) * ∏ j : Fin p, H j ^ a := by
      rw [hcombine]
      dsimp [B]
      rw [← pow_add]
    have h6 : (2 : ℝ) ^ (p + q) * ∏ j : Fin p, H j ^ a ≤
        (2 : ℝ) ^ d * ∏ j : Fin p, H j ^ a := by
      have h2pq : (2 : ℝ) ^ (p + q) ≤ (2 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num) hpq
      have hprod0 : 0 ≤ ∏ j : Fin p, H j ^ a :=
        Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (activeH_pos σ _).le _)
      exact mul_le_mul_of_nonneg_right h2pq hprod0
    have hmain : h ^ e * |detailCoeff α f (2 ^ J) η σ ε k b| ≤
        (2 : ℝ) ^ d * ∏ j : Fin p, H j ^ a :=
      le_trans h1 (le_trans h2 (le_trans (le_of_eq h3)
        (le_trans h4 (le_trans (le_of_eq h5) h6))))
    simpa [h, r, q, p, H, ζ, B, e, a] using hmain

end LipschitzNN

