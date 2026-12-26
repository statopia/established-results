import Scale

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private def constantAtDepth (d q : ℕ) (y : Vec q) : ℕ → Network d q
  | 0 => .constant d y
  | k+1 => .hidden ⟨1, 0⟩ (constantAtDepth d q y k)

private theorem constantAtDepth_shape (d q : ℕ) (y : Vec q) (L : ℕ) :
    (constantAtDepth d q y L).depth = L ∧ (constantAtDepth d q y L).width = max d q := by
  induction L with
  | zero => exact ⟨rfl, rfl⟩
  | succ L ih => simp [constantAtDepth, Network.depth, Network.width, ih.1, ih.2]

private theorem constantAtDepth_eval (d q : ℕ) (y : Vec q) (L : ℕ) (x : Vec d) :
    (constantAtDepth d q y L).eval x = y := by
  induction L generalizing x with
  | zero => simp [constantAtDepth, Network.constant, Network.eval, Affine.eval]
  | succ L ih => simp [constantAtDepth, Network.eval, ih]

private theorem constantAtDepth_factors (d q : ℕ) (y : Vec q) (L : ℕ)
    (I : Finset (Finset (Fin d))) (G : ℝ≥0) :
    List.Forall₂ (· ≤ ·) ((constantAtDepth d q y L).factorsFrom I) (List.replicate L 1 ++ [G]) := by
  induction L generalizing I with
  | zero =>
    apply List.Forall₂.cons _ .nil
    exact (splitFactor_le_spectral (0 : Matrix (Fin q) (Fin d) ℝ) _ _).trans (by simp)
  | succ L ih =>
    simp only [constantAtDepth, Network.factorsFrom, List.replicate_succ, List.cons_append]
    exact .cons ((splitFactor_le_spectral _ _ _).trans (spectral_one_le _)) (ih _)

theorem Network.balance_to_depth {d q : ℕ} (A : Network d q) {L : ℕ} (G : ℝ≥0)
    (hL : A.depth ≤ L) (hG : A.ssnp ≤ G) (b : Vec q) :
    ∃ P : Network d q, P.depth = L ∧ P.width ≤ A.width ∧
      List.Forall₂ (· ≤ ·) (P.factorsFrom (fullSelection d)) (List.replicate L 1 ++ [G]) ∧
      ∀ x : Vec d, (∀ i, 0 ≤ A.eval x i + b i) → P.eval x = A.eval x := by
  have hW : max d q ≤ A.width := by
    have aux {i j : ℕ} (N : Network i j) : max i j ≤ N.width := by
      induction N with
      | output => exact le_rfl
      | hidden C T ih =>
        simp only [Network.width]
        exact max_le (le_max_left _ _) ((le_max_right _ _).trans (ih.trans (le_max_right _ _)))
    exact aux A
  let Q := A.pad b (L-A.depth)
  have hQ : Q.depth = L := by simp [Q, Nat.add_sub_of_le hL]
  have hQw : Q.width = A.width := by simp [Q]
  have hQg : Q.ssnp ≤ G := (A.ssnp_pad_le _ _).trans hG
  by_cases hz : Q.ssnp = 0
  · let P := constantAtDepth d q (Q.eval 0) L
    have hshape := constantAtDepth_shape d q (Q.eval 0) L
    refine ⟨P, hshape.1, hshape.2.le.trans hW, constantAtDepth_factors d q _ _ _ _, ?_⟩
    intro x hx
    rw [constantAtDepth_eval, Q.eval_eq_of_ssnp_eq_zero hz 0 x, A.eval_pad _ _ _ hx]
  · let P := Q.balanceFrom (fullSelection d) 1 1
    have hpos := lt_of_le_of_ne (zero_le Q.ssnp) (Ne.symm hz)
    refine ⟨P, by simp [P, hQ], by simp [P, hQw], ?_, ?_⟩
    · have he := Q.factors_balanceFrom_one (fullSelection d) 1 zero_lt_one hpos
      rw [show P.factorsFrom (fullSelection d) = _ from he, div_one, hQ]
      exact List.rel_append (Network.listFactor_le_refl _) (.cons hQg .nil)
    · intro x hx
      have he := Q.eval_balanceFrom (fullSelection d) 1 1 zero_lt_one zero_lt_one hpos x
      simpa [P, Q, A.eval_pad _ _ _ hx] using he

private def duplicateInput (d : ℕ) : Affine d (d+d) :=
  ⟨Fin.append (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ), 0⟩

private theorem duplicateInput_mulVec (d : ℕ) (x : Vec d) :
    (duplicateInput d).weight *ᵥ x = Fin.append x x := by
  funext i
  refine Fin.addCases (m := d) (n := d) ?_ ?_ i
  · intro j
    simp [duplicateInput, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · intro j
    change Fin.append (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)
      (Fin.natAdd d j) ⬝ᵥ x =
      Fin.append x x (Fin.natAdd d j)
    rw [Fin.append_right, Fin.append_right]
    simp [dotProduct, Matrix.one_apply]

private theorem duplicateInput_norm (d : ℕ) : (spectral (duplicateInput d).weight : ℝ) ≤ Real.sqrt 2 := by
  apply spectral_le_of_sq _ (Real.sqrt_nonneg _)
  intro x
  rw [duplicateInput_mulVec, Fin.sum_univ_add, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), two_mul]
  simp only [Fin.append_left, Fin.append_right, le_refl]

theorem sharedInputParallel {d p q : ℕ} (A : Network d p) (B : Network d q)
    {L : ℕ} (G : ℝ≥0) (hA : A.depth ≤ L) (hB : B.depth ≤ L)
    (hGA : A.ssnp ≤ G) (hGB : B.ssnp ≤ G) (a : Vec p) (b : Vec q) :
    ∃ N : Network d (p+q), N.depth = L ∧ N.width ≤ A.width+B.width ∧
      (N.ssnp : ℝ) ≤ Real.sqrt 2 * G ∧
      ∀ x : Vec d, (∀ i, 0 ≤ A.eval x i + a i) → (∀ i, 0 ≤ B.eval x i + b i) →
        N.eval x = Fin.append (A.eval x) (B.eval x) := by
  obtain ⟨P, hp, hpw, hpG, hPe⟩ := A.balance_to_depth G hA hGA a
  obtain ⟨Q, hq, hqw, hqG, hQe⟩ := B.balance_to_depth G hB hGB b
  have hL : P.depth = Q.depth := hp.trans hq.symm
  let R := P.parallel Q hL
  let C := Network.output (duplicateInput d)
  let N := R.comp C
  have hR : (R.ssnp : ℝ) ≤ (G : ℝ) := by
    have hh := Network.ssnp_parallel_le_of P Q hL _ hpG hqG
    simpa [R, List.prod_append] using NNReal.coe_le_coe.mpr hh
  have hC : (C.ssnp : ℝ) ≤ Real.sqrt 2 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (duplicateInput_norm _)
  refine ⟨N, by simp [N, C, R, Network.depth, hp], ?_, ?_, ?_⟩
  · apply (Network.width_comp_le _ _).trans
    apply max_le
    · exact (Network.width_parallel_le P Q hL).trans (Nat.add_le_add hpw hqw)
    · have ha : d ≤ A.width := by cases A <;> exact le_max_left _ _
      have hb : d ≤ B.width := by cases B <;> exact le_max_left _ _
      exact (max_le (by omega) (Nat.add_le_add ha hb) : max d (d+d) ≤ _)
  · exact (Network.ssnp_comp_le_real _ _).trans
      ((mul_le_mul hR hC (by positivity) G.coe_nonneg).trans_eq (mul_comm _ _))
  · intro x hAx hBx
    have hCx : C.eval x = Fin.append x x := by simp [C, Network.eval, Affine.eval, duplicateInput_mulVec,
      show (duplicateInput d).bias = 0 from rfl]
    change ((P.parallel Q hL).comp C).eval x = _
    rw [Network.eval_comp, hCx, Network.eval_parallel]
    have hx₁ : firstVec (Fin.append x x) = x := funext fun _ => Fin.append_left _ _ _
    have hx₂ : secondVec (Fin.append x x) = x := funext fun _ => Fin.append_right _ _ _
    rw [hx₁, hx₂, hPe x hAx, hQe x hBx]

theorem sharedInputSignals {d n L W : ℕ} (A : Fin n → Network d 1) (G : ℝ≥0)
    (hL : ∀ i, (A i).depth ≤ L) (hW : ∀ i, (A i).width ≤ W)
    (hG : ∀ i, (A i).ssnp ≤ G) (b : Vec n) :
    ∃ N : Network d n, N.depth = L ∧ N.width ≤ d+n*W ∧
      (N.ssnp : ℝ) ≤ (Real.sqrt 2)^n * G ∧
      ∀ x : Vec d, (∀ i, 0 ≤ (A i).scalar x + b i) → N.eval x = fun i => (A i).scalar x := by
  induction n with
  | zero =>
    let N := constantAtDepth d 0 0 L
    have hN := constantAtDepth_shape d 0 0 L
    refine ⟨N, hN.1, ?_, ?_, ?_⟩
    · rw [show N.width = max d 0 from hN.2]
      simp
    · have he := Network.listProd_mono
        (constantAtDepth_factors d 0 0 L (fullSelection d) G)
      simpa [N, Network.prod_factorsFrom, Network.ssnp, List.prod_append]
        using NNReal.coe_le_coe.mpr he
    · intro x _
      funext i
      exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨P, hPL, hPW, hPG, hPE⟩ :=
      ih (fun i => A i.castSucc) (fun i => hL i.castSucc) (fun i => hW i.castSucc)
        (fun i => hG i.castSucc) (fun i => b i.castSucc)
    let G' : ℝ≥0 := ⟨(Real.sqrt 2)^k * (G : ℝ), by positivity⟩
    have hG' : G ≤ G' := by
      exact NNReal.coe_le_coe.mp (le_mul_of_one_le_left G.coe_nonneg
        (one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num))))
    have hP' : P.ssnp ≤ G' := NNReal.coe_le_coe.mp hPG
    obtain ⟨N, hNL, hNW, hNG, hNE⟩ := sharedInputParallel P (A (Fin.last k)) G'
      hPL.le (hL _) hP' ((hG _).trans hG') (fun i => b i.castSucc) ![b (Fin.last k)]
    refine ⟨N, hNL, hNW.trans ((Nat.add_le_add hPW (hW _)).trans_eq
      (by rw [Nat.succ_mul]; omega)), ?_, ?_⟩
    · exact hNG.trans_eq (by simp [G', pow_succ]; ring)
    · intro x hx
      have hP := hPE x (fun i => hx i.castSucc)
      have hB : ∀ i, 0 ≤ (A (Fin.last k)).eval x i + (![b (Fin.last k)] : Vec 1) i := by
        intro i
        fin_cases i
        exact hx (Fin.last k)
      rw [hNE x (fun i => by rw [hP]; exact hx _) hB, hP]
      funext i
      refine Fin.addCases (m := k) (n := 1) ?_ ?_ i
      · intro j
        exact Fin.append_left _ _ j
      · intro j
        fin_cases j
        exact Fin.append_right _ _ (0 : Fin 1)

private def subtractionRead : Affine 2 1 := ⟨!![1, -1], 0⟩

private theorem subtractionRead_norm : (spectral subtractionRead.weight : ℝ) ≤ Real.sqrt 2 := by
  apply spectral_le_of_sq _ (Real.sqrt_nonneg _)
  intro x
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mulVec, dotProduct, subtractionRead,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    one_mul, neg_mul]
  nlinarith [sq_nonneg (x 0 + x 1)]

theorem sharedInputDifference {d L : ℕ} (A B : Network d 1) (G : ℝ≥0)
    (hA : A.depth ≤ L) (hB : B.depth ≤ L) (hGA : A.ssnp ≤ G) (hGB : B.ssnp ≤ G)
    (a b : ℝ) :
    ∃ N : Network d 1, N.depth = L ∧ N.width ≤ max 2 (A.width+B.width) ∧
      (N.ssnp : ℝ) ≤ 2 * G ∧
      ∀ x : Vec d, 0 ≤ A.scalar x + a → 0 ≤ B.scalar x + b → N.scalar x = A.scalar x - B.scalar x := by
  obtain ⟨P, hPL, hPW, hPG, hPE⟩ := sharedInputParallel A B G hA hB hGA hGB ![a] ![b]
  let R := Network.output subtractionRead
  let N := R.comp P
  have hR : (R.ssnp : ℝ) ≤ Real.sqrt 2 :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans subtractionRead_norm
  refine ⟨N, by simp [N, R, hPL, Network.depth], ?_, ?_, ?_⟩
  · exact (Network.width_comp_le _ _).trans
      (max_le (le_max_left _ _) (hPW.trans (le_max_right _ _)))
  · refine (Network.ssnp_comp_le_real _ _).trans ((mul_le_mul hR hPG (by positivity)
      (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · intro x hx hy
    change (R.comp P).eval x 0 = _
    rw [Network.eval_comp, hPE x (fun i => by fin_cases i; exact hx) (fun i => by fin_cases i; exact hy)]
    change subtractionRead.eval (Fin.append (A.eval x) (B.eval x)) 0 = _
    simp [subtractionRead, Affine.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Network.scalar, sub_eq_add_neg]
    rfl

end LipschitzApproximation
