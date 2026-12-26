import Residual

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private theorem suffix_addAccumulator {d : ℕ} (v : Vec (1+d)) (s : ℝ) :
    secondVec (p := 1) (q := d) (addAccumulator v s) = secondVec (p := 1) (q := d) v := by
  funext i
  simp [secondVec, addAccumulator]

private theorem head_addAccumulator {d : ℕ} (v : Vec (1+d)) (s : ℝ) :
    addAccumulator v s (Fin.castAdd d (0 : Fin 1)) = v (Fin.castAdd d (0 : Fin 1)) + s := by
  simp [addAccumulator]

private theorem addAccumulator_add {d : ℕ} (v : Vec (1+d)) (s t : ℝ) :
    addAccumulator (addAccumulator v s) t = addAccumulator v (s+t) := by
  unfold addAccumulator at ⊢
  rw [show secondVec (p := 1) (q := d)
      (Fin.append ![v (Fin.castAdd d (0 : Fin 1)) + s] (secondVec (p := 1) (q := d) v)) =
      secondVec (p := 1) (q := d) v from suffix_addAccumulator v s]
  simp [add_assoc]

private theorem addAccumulator_nonneg {d : ℕ} (v : Vec (1+d)) {s : ℝ}
    (h : 0 ≤ v (Fin.castAdd d (0 : Fin 1)) + s)
    (hx : ∀ i, 0 ≤ secondVec (p := 1) (q := d) v i) :
    ∀ i, 0 ≤ addAccumulator v s i := by
  intro i
  refine Fin.addCases (m := 1) (n := d) ?_ ?_ i <;> intro j
  · fin_cases j
    exact h
  · simpa [addAccumulator] using hx j

private theorem residualBlock_all {d : ℕ} (A : Network d 1) (hdepth : 0 < A.depth) :
    ∃ R : Network (1+d) (1+d), R.depth = A.depth + 1 ∧ R.width ≤ (1+d) + A.width ∧
      (R.ssnp : ℝ) ≤ 1 + (A.ssnp : ℝ) ∧
      ∀ v : Vec (1+d), (∀ i, 0 ≤ v i) →
        (∀ i, 0 ≤ addAccumulator v (A.scalar (secondVec (p := 1) (q := d) v)) i) →
        R.eval v = addAccumulator v (A.scalar (secondVec (p := 1) (q := d) v)) := by
  rcases (zero_le A.ssnp).eq_or_lt with he | hp
  · let b := Fin.append (![A.scalar 0] : Vec 1) (0 : Vec d)
    let B := Network.shift b
    let R := B.pad 0 (A.depth+1)
    have hB : B.ssnp ≤ 1 := (Network.ssnp_output_le _).trans (spectral_one_le _)
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · simp [R, B, Network.shift, Network.depth]
    · simp [R, B, Network.shift, Network.width]
    · have hR := (B.ssnp_pad_le 0 (A.depth+1)).trans hB
      simpa [R, ← he] using (NNReal.coe_le_coe.mpr hR)
    · intro v hv hv'
      have hconst : A.scalar (secondVec (p := 1) (q := d) v) = A.scalar 0 :=
        congrFun (A.eval_eq_of_ssnp_eq_zero he.symm _ _) 0
      have hEval : B.eval v = addAccumulator v (A.scalar (secondVec (p := 1) (q := d) v)) := by
        rw [hconst, show B.eval v = v+b from Network.eval_shift _ _]
        funext i
        refine Fin.addCases (m := 1) (n := d) ?_ ?_ i <;> intro j
        · fin_cases j
          rfl
        · simp [addAccumulator, b, secondVec]
      exact (Network.eval_pad B v 0 _ (by simpa only [hEval, Pi.zero_apply, add_zero] using hv')).trans hEval
  · exact residualBlock A hp hdepth

theorem serialAccumulator {d W : ℕ} (As : List (Network d 1))
    (M : Network d 1 → ℝ)
    (hA : ∀ A ∈ As, 0 < A.depth ∧ A.width ≤ W ∧ 0 ≤ M A)
    (hM : ∀ A ∈ As, ∀ x : Vec d, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → |A.scalar x| ≤ M A) :
    ∃ R : Network (1+d) (1+d),
      R.depth = (As.map fun A => A.depth + 1).sum ∧ R.width ≤ (1+d)+W ∧
      (R.ssnp : ℝ) ≤ Real.exp ((As.map fun A => (A.ssnp : ℝ)).sum) ∧
      ∀ v : Vec (1+d), (As.map M).sum ≤ v (Fin.castAdd d (0 : Fin 1)) →
        (∀ i, secondVec (p := 1) (q := d) v i ∈ Set.Icc (0 : ℝ) 1) →
        R.eval v = addAccumulator v
          ((As.map fun A => A.scalar (secondVec (p := 1) (q := d) v)).sum) := by
  induction As with
  | nil =>
    let R := Network.identity (1+d)
    refine ⟨R, rfl, by simp [R, Network.width, Network.identity], ?_, ?_⟩
    · have h : R.ssnp ≤ 1 := (Network.ssnp_output_le _).trans (spectral_one_le _)
      simpa using (NNReal.coe_le_coe.mpr h)
    · intro v _ _
      simp only [R, Network.identity, Network.eval, Affine.eval, Matrix.one_mulVec, add_zero,
        List.map_nil, List.sum_nil]
      funext i
      refine Fin.addCases (m := 1) (n := d) ?_ ?_ i <;> intro j
      · fin_cases j
        simp [addAccumulator]
      · simp [addAccumulator, secondVec]
  | cons A As ih =>
    obtain ⟨hd, hw, h0⟩ := hA A List.mem_cons_self
    have htail := fun B hB => hA B (List.mem_cons_of_mem A hB)
    have htailM := fun B hB => hM B (List.mem_cons_of_mem A hB)
    obtain ⟨Rt, htd, htw, hts, hte⟩ := ih htail htailM
    obtain ⟨Ra, had, haw, has, hae⟩ := residualBlock_all A hd
    refine ⟨Ra.comp Rt, ?_, ?_, ?_, ?_⟩
    · simp [had, htd]
    · exact (Ra.width_comp_le Rt).trans (max_le (haw.trans (Nat.add_le_add_left hw _)) htw)
    · refine (Ra.ssnp_comp_le_real Rt).trans
        ((mul_le_mul has hts (by positivity) (by positivity)).trans ?_)
      rw [List.map_cons, List.sum_cons, Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by simpa [add_comm] using Real.add_one_le_exp (A.ssnp : ℝ))
        (Real.exp_nonneg _)
    · intro v hS hx
      let x := secondVec (p := 1) (q := d) v
      let S := v (Fin.castAdd d (0 : Fin 1))
      let total := (As.map fun B => B.scalar x).sum
      let v' := addAccumulator v total
      have hMtail : (As.map M).sum ≤ S := by simp at hS; linarith
      have ht_eval : Rt.eval v = v' := hte v hMtail hx
      have hlist : -((As.map M).sum) ≤ total := by
        have hneg (Bs : List (Network d 1)) :
            -(Bs.map M).sum = (Bs.map fun B => -M B).sum := by
          induction Bs with
          | nil => simp
          | cons B Bs ih => simp [ih, add_comm]
        rw [hneg]
        exact List.sum_le_sum (fun B hB => (abs_le.mp (htailM B hB x hx)).1)
      have hv'_head : M A ≤ v' (Fin.castAdd d (0 : Fin 1)) := by
        show M A ≤ addAccumulator v total (Fin.castAdd d (0 : Fin 1))
        rw [head_addAccumulator]
        change M A ≤ S + total
        simp at hS
        linarith
      have hx' : secondVec (p := 1) (q := d) v' = x := suffix_addAccumulator _ _
      have hnon : ∀ i, 0 ≤ v' i := by
        refine Fin.addCases (m := 1) (n := d) ?_ ?_
        · intro i
          fin_cases i
          exact h0.trans hv'_head
        · intro j
          have h := congrFun hx' j
          change 0 ≤ secondVec (p := 1) (q := d) v' j
          rw [h]
          exact (hx j).1
      have hAn := (abs_le.mp (hM A List.mem_cons_self x hx)).1
      have hva' : ∀ i, 0 ≤ addAccumulator v' (A.scalar (secondVec (p := 1) (q := d) v')) i := by
        rw [hx']
        exact addAccumulator_nonneg _ (by linarith) (fun i => by rw [hx']; exact (hx i).1)
      rw [Network.eval_comp, ht_eval, hae _ hnon hva', hx']
      change addAccumulator (addAccumulator v total) (A.scalar x) =
        addAccumulator v (A.scalar x + total)
      rw [addAccumulator_add, add_comm total]

private def initializeSum (d : ℕ) (b : ℝ) : Affine d (1+d) :=
  ⟨Fin.append (fun _ : Fin 1 => 0) (1 : Matrix (Fin d) (Fin d) ℝ), Fin.append ![b] 0⟩

private def readSum (d : ℕ) (b : ℝ) : Affine (1+d) 1 :=
  ⟨fun _ => Pi.single (Fin.castAdd d (0 : Fin 1)) 1, ![-b]⟩

private theorem initializeSum_eval {d : ℕ} (b : ℝ) (x : Vec d) :
    (initializeSum d b).eval x = Fin.append ![b] x := by
  funext i
  refine Fin.addCases (m := 1) (n := d) ?_ ?_ i <;> intro j
  · fin_cases j
    simp [initializeSum, Affine.eval, Matrix.mulVec, dotProduct]
  · change ((initializeSum d b).weight *ᵥ x) (Fin.natAdd 1 j) + _ = _
    have h : ((initializeSum d b).weight *ᵥ x) (Fin.natAdd 1 j) = x j := by
      simpa only [initializeSum, Matrix.mulVec, Fin.append_right] using
        congrFun (Matrix.one_mulVec x) j
    rw [h]
    simp [initializeSum]

private theorem initializeSum_norm (d : ℕ) (b : ℝ) :
    (spectral (initializeSum d b).weight : ℝ) ≤ 1 := by
  apply spectral_le_of_sq _ zero_le_one
  intro x
  have h : (initializeSum d b).weight *ᵥ x = Fin.append (0 : Vec 1) x := by
    funext i
    refine Fin.addCases (m := 1) (n := d) ?_ ?_ i <;> intro j
    · fin_cases j
      simp [initializeSum, Matrix.mulVec, dotProduct]
    · simpa only [initializeSum, Matrix.mulVec, Fin.append_right] using
        congrFun (Matrix.one_mulVec x) j
  rw [h, Fin.sum_univ_add]
  simp

private theorem readSum_eval {d : ℕ} (b : ℝ) (v : Vec (1+d)) :
    (readSum d b).eval v 0 = v (Fin.castAdd d (0 : Fin 1)) - b := by
  simp [readSum, Affine.eval, Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul,
    sub_eq_add_neg]

private theorem readSum_norm (d : ℕ) (b : ℝ) :
    (spectral (readSum d b).weight : ℝ) ≤ 1 := by
  apply spectral_le_of_sq _ zero_le_one
  intro x
  simp only [Fin.sum_univ_one, readSum, Matrix.mulVec, dotProduct, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_pow]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem serialSum {d W : ℕ} (As : List (Network d 1)) (M : Network d 1 → ℝ)
    (hA : ∀ A ∈ As, 0 < A.depth ∧ A.width ≤ W ∧ 0 ≤ M A)
    (hM : ∀ A ∈ As, ∀ x : Vec d, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → |A.scalar x| ≤ M A) :
    ∃ R : Network d 1,
      R.depth = (As.map fun A => A.depth + 1).sum ∧ R.width ≤ (1+d)+W ∧
      (R.ssnp : ℝ) ≤ Real.exp ((As.map fun A => (A.ssnp : ℝ)).sum) ∧
      ∀ x : Vec d, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
        R.scalar x = (As.map fun A => A.scalar x).sum := by
  obtain ⟨A, hd, hw, hs, he⟩ := serialAccumulator As M hA hM
  let b := (As.map M).sum
  let I := Network.output (initializeSum d b)
  let O := Network.output (readSum d b)
  let R := O.comp (A.comp I)
  have hI : (I.ssnp : ℝ) ≤ 1 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (initializeSum_norm _ _)
  have hO : (O.ssnp : ℝ) ≤ 1 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (readSum_norm _ _)
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · simp [R, O, I, Network.depth, hd]
  · have hi : I.width ≤ 1+d+W := by
      change max d (1+d) ≤ _
      omega
    have ho : O.width ≤ 1+d+W := by
      change max (1+d) 1 ≤ _
      omega
    exact (O.width_comp_le _).trans (max_le ho ((A.width_comp_le _).trans (max_le hw hi)))
  · apply (O.ssnp_comp_le_real _).trans
    have hcomp := (A.ssnp_comp_le_real I).trans (mul_le_mul hs hI (by positivity) (by positivity))
    rw [mul_one] at hcomp
    simpa using mul_le_mul hO hcomp (by positivity) zero_le_one
  · intro x hx
    let v := Fin.append (![b] : Vec 1) x
    have hxv : secondVec (p := 1) (q := d) v = x := by
      funext i
      exact Fin.append_right _ _ i
    have hef := he v (by simp [v, b]) (by simpa only [hxv] using hx)
    simp only [hxv] at hef
    unfold R Network.scalar O I
    rw [Network.eval_comp, Network.eval_comp]
    change (readSum d b).eval (A.eval ((initializeSum d b).eval x)) 0 = _
    rw [initializeSum_eval]
    change (readSum d b).eval (A.eval v) 0 = _
    rw [hef, readSum_eval, head_addAccumulator]
    simp [v, Network.scalar]


theorem serialSumIndexed {ι : Type*} {d W : ℕ} (T : Finset ι)
    (A : ι → Network d 1) (M : ι → ℝ)
    (hA : ∀ i ∈ T, 0 < (A i).depth ∧ (A i).width ≤ W ∧ 0 ≤ M i)
    (hM : ∀ i ∈ T, ∀ x : Vec d, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
      |(A i).scalar x| ≤ M i) :
    ∃ R : Network d 1,
      R.depth = ∑ i ∈ T, ((A i).depth + 1) ∧ R.width ≤ (1+d)+W ∧
      (R.ssnp : ℝ) ≤ Real.exp (∑ i ∈ T, ((A i).ssnp : ℝ)) ∧
      ∀ x : Vec d, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
        R.scalar x = ∑ i ∈ T, (A i).scalar x := by
  classical
  let As := T.toList.map A
  let fiber (N : Network d 1) := T.filter (fun i => A i = N)
  let bound (N : Network d 1) :=
    if h : (fiber N).Nonempty then (fiber N).inf' h M else 0
  have hmember (N : Network d 1) (hN : N ∈ As) : (fiber N).Nonempty := by
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hN
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_toList.mp hi, he⟩⟩
  have hAs (N : Network d 1) (hN : N ∈ As) : 0 < N.depth ∧ N.width ≤ W ∧ 0 ≤ bound N := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hN
    refine ⟨(hA _ (Finset.mem_toList.mp hi)).1, (hA _ (Finset.mem_toList.mp hi)).2.1, ?_⟩
    simp only [bound, dif_pos (hmember _ hN)]
    exact Finset.le_inf' _ _ fun j hj => (hA j (Finset.mem_filter.mp hj).1).2.2
  have hbound (N : Network d 1) (hN : N ∈ As) (x : Vec d)
      (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) : |N.scalar x| ≤ bound N := by
    simp only [bound, dif_pos (hmember _ hN)]
    apply Finset.le_inf'
    intro i hi
    obtain ⟨hi, hNi⟩ := Finset.mem_filter.mp hi
    rw [← hNi]
    exact hM i hi x hx
  obtain ⟨R, hRd, hRw, hRs, hRe⟩ := serialSum As bound hAs hbound
  refine ⟨R, ?_, hRw, ?_, ?_⟩
  · simpa only [As, List.map_map, Function.comp_apply, Finset.sum_map_toList] using hRd
  · simpa only [As, List.map_map, Function.comp_apply, Finset.sum_map_toList] using hRs
  · intro x hx
    simpa only [As, List.map_map, Function.comp_apply, Finset.sum_map_toList] using hRe x hx

end LipschitzApproximation
