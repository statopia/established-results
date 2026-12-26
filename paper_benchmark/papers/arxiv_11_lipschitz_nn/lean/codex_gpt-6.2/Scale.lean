import Parallel

open scoped BigOperators Matrix NNReal
open WithLp

namespace LipschitzApproximation

theorem matrixCLM_smul {p q : ℕ} (a : ℝ) (W : Matrix (Fin q) (Fin p) ℝ) :
    matrixCLM (a • W) = a • matrixCLM W := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := toLp_surjective 2 v
  simp [matrixCLM_apply, Matrix.smul_mulVec, ← toLp_smul]

theorem spectral_smul {p q : ℕ} (a : ℝ≥0) (W : Matrix (Fin q) (Fin p) ℝ) :
    spectral ((a : ℝ) • W) = a * spectral W := by
  apply NNReal.eq
  simp [spectral, matrixCLM_smul, norm_smul, abs_of_nonneg a.coe_nonneg]

theorem masked_smul {p q : ℕ} (a : ℝ) (W : Matrix (Fin q) (Fin p) ℝ)
    (I : Finset (Fin q)) (J : Finset (Fin p)) :
    masked (a • W) I J = a • masked W I J := by
  ext i j
  by_cases h : i ∈ I ∧ j ∈ J <;> simp [masked, h]

theorem splitFactor_smul {p q : ℕ} (a : ℝ≥0) (W : Matrix (Fin q) (Fin p) ℝ)
    (O : Finset (Finset (Fin q))) (I : Finset (Finset (Fin p))) :
    splitFactor ((a : ℝ) • W) O I = a * splitFactor W O I := by
  simp only [splitFactor, masked_smul, spectral_smul]
  rw [Finset.mul_sup₀]

noncomputable def Affine.rescale {p q : ℕ} (A : Affine p q) (a b : ℝ≥0) : Affine p q :=
  ⟨((b / a : ℝ≥0) : ℝ) • A.weight, (b : ℝ) • A.bias⟩

theorem Affine.eval_rescale {p q : ℕ} (A : Affine p q) (a b : ℝ≥0)
    (ha : 0 < a) (x : Vec p) :
    (A.rescale a b).eval ((a : ℝ) • x) = (b : ℝ) • A.eval x := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs : (a : ℝ) * ((b : ℝ) / (a : ℝ)) = b := by field_simp
  simp [Affine.rescale, Affine.eval, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, hs, smul_add]

theorem Affine.selections_rescale {p q : ℕ} (A : Affine p q) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) :
    (A.rescale a b).selections = A.selections := by
  have hab : (0 : ℝ) < (b : ℝ) / a := by positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  ext I
  simp only [Affine.mem_selections, Affine.admissible, Affine.rescale,
    Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, NNReal.coe_div]
  simp only [← mul_neg, mul_right_inj' hab.ne', mul_right_inj' hb'.ne']

theorem relu_smul (a : ℝ≥0) (x : ℝ) : relu ((a : ℝ) * x) = (a : ℝ) * relu x := by
  rcases le_total 0 x with hx | hx
  · simp [relu, max_eq_left hx, max_eq_left (mul_nonneg a.coe_nonneg hx)]
  · simp [relu, max_eq_right hx, max_eq_right (mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg hx)]

theorem Affine.singleton_mem_selections {p q : ℕ} (A : Affine p q) (i : Fin q) :
    {i} ∈ A.selections := by
  apply Affine.mem_selections.mpr
  intro j hj k hk hne
  have hj' : j = i := Finset.mem_singleton.mp hj
  have hk' : k = i := Finset.mem_singleton.mp hk
  exact (hne (hj'.trans hk'.symm)).elim

theorem splitFactor_eq_zero_imp_weight_eq_zero {p q : ℕ}
    (W : Matrix (Fin q) (Fin p) ℝ) (O : Finset (Finset (Fin q))) (I : Finset (Finset (Fin p)))
    (hO : ∀ i, ∃ w ∈ O, i ∈ w) (hI : ∀ j, ∃ w ∈ I, j ∈ w)
    (h : splitFactor W O I = 0) : W = 0 := by
  ext i j
  obtain ⟨o, ho, hi⟩ := hO i
  obtain ⟨ins, hins, hj⟩ := hI j
  have hs := spectral_masked_le_splitFactor (W := W) ho hins
  rw [h] at hs
  have hclm : matrixCLM (masked W o ins) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (NNReal.coe_le_coe.mpr hs) (norm_nonneg _)
  have hv := congrArg (fun A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q) =>
    A (toLp 2 (Pi.single j (1 : ℝ)))) hclm
  simp only [matrixCLM_apply, ContinuousLinearMap.zero_apply] at hv
  rw [← WithLp.toLp_zero] at hv
  have he := congrFun (WithLp.toLp_injective 2 hv) i
  simpa [Matrix.mulVec_single, masked, hi, hj] using he

namespace Network

noncomputable def balanceFrom {p q : ℕ} (A : Network p q)
    (I : Finset (Finset (Fin p))) (a c : ℝ≥0) : Network p q :=
  match A with
  | .output B => .output (B.rescale a 1)
  | .hidden B tail =>
    let b := a * c / splitFactor B.weight B.selections I
    .hidden (B.rescale a b) (tail.balanceFrom B.selections b 1)

theorem eval_balanceFrom {p q : ℕ} (A : Network p q)
    (I : Finset (Finset (Fin p))) (a c : ℝ≥0) (ha : 0 < a) (hc : 0 < c)
    (hρ : 0 < A.splitProductFrom I) (x : Vec p) :
    (A.balanceFrom I a c).eval ((a : ℝ) • x) = A.eval x := by
  induction A generalizing a c with
  | output B =>
    simpa [balanceFrom, eval] using B.eval_rescale a 1 ha x
  | hidden B tail ih =>
    have hp := pos_of_mul_pos_left hρ (zero_le _)
    have ht := pos_of_mul_pos_right hρ (zero_le _)
    let b := a * c / splitFactor B.weight B.selections I
    have hB : 0 < b := div_pos (mul_pos ha hc) hp
    simp only [balanceFrom, eval]
    rw [Affine.eval_rescale _ _ _ ha]
    simpa only [Pi.smul_apply, smul_eq_mul, relu_smul] using
      ih B.selections b 1 hB zero_lt_one ht (fun i => relu (B.eval x i))

@[simp] theorem depth_balanceFrom {p q : ℕ} (A : Network p q)
    (I : Finset (Finset (Fin p))) (a c : ℝ≥0) :
    (A.balanceFrom I a c).depth = A.depth := by
  induction A generalizing a c with
  | output B => rfl
  | hidden B tail ih => simp [balanceFrom, depth, ih]

@[simp] theorem width_balanceFrom {p q : ℕ} (A : Network p q)
    (I : Finset (Finset (Fin p))) (a c : ℝ≥0) :
    (A.balanceFrom I a c).width = A.width := by
  induction A generalizing a c with
  | output B => rfl
  | hidden B tail ih => simp [balanceFrom, width, ih]

theorem first_factor_balanceFrom {p q r : ℕ} (B : Affine p r) (tail : Network r q)
    (I : Finset (Finset (Fin p))) (a c : ℝ≥0) (ha : 0 < a) (hc : 0 < c)
    (hρ : 0 < (Network.hidden B tail).splitProductFrom I) :
    ((Network.hidden B tail).balanceFrom I a c).factorsFrom I =
      c :: (tail.balanceFrom B.selections
        (a * c / splitFactor B.weight B.selections I) 1).factorsFrom B.selections := by
  have hp : 0 < splitFactor B.weight B.selections I := pos_of_mul_pos_left hρ (zero_le _)
  have hb : 0 < a * c / splitFactor B.weight B.selections I := div_pos (mul_pos ha hc) hp
  simp only [balanceFrom, factorsFrom]
  rw [Affine.selections_rescale _ ha hb]
  simp only [Affine.rescale, splitFactor_smul]
  congr 1
  field_simp [ha.ne', hp.ne']

theorem factors_balanceFrom_one {p q : ℕ} (A : Network p q)
    (I : Finset (Finset (Fin p))) (a : ℝ≥0) (ha : 0 < a)
    (hρ : 0 < A.splitProductFrom I) :
    (A.balanceFrom I a 1).factorsFrom I =
      List.replicate A.depth 1 ++ [A.splitProductFrom I / a] := by
  induction A generalizing a with
  | output B =>
    simp only [balanceFrom, factorsFrom, depth, splitProductFrom, Affine.rescale,
      splitFactor_smul, List.replicate_zero, List.nil_append, List.cons.injEq, and_true]
    simp [div_eq_mul_inv, mul_comm]
  | hidden B tail ih =>
    have hp : 0 < splitFactor B.weight B.selections I := pos_of_mul_pos_left hρ (zero_le _)
    have ht : 0 < tail.splitProductFrom B.selections := pos_of_mul_pos_right hρ (zero_le _)
    rw [first_factor_balanceFrom _ _ _ _ _ ha zero_lt_one hρ,
      ih _ _ (div_pos (mul_pos ha zero_lt_one) hp) ht]
    have he : tail.splitProductFrom B.selections /
        (a * 1 / splitFactor B.weight B.selections I) =
        splitFactor B.weight B.selections I * tail.splitProductFrom B.selections / a := by
      field_simp [ha.ne', hp.ne']
    rw [he]
    simp [depth, List.replicate_succ, splitProductFrom]

theorem factors_balanceFrom {p q : ℕ} (A : Network p q)
    (I : Finset (Finset (Fin p))) (a c : ℝ≥0) (ha : 0 < a) (hc : 0 < c)
    (hρ : 0 < A.splitProductFrom I) (hdepth : 0 < A.depth) :
    (A.balanceFrom I a c).factorsFrom I =
      c :: (List.replicate (A.depth - 1) 1 ++ [A.splitProductFrom I / (a * c)]) := by
  cases A with
  | output B => simp [depth] at hdepth
  | hidden B tail =>
    have hp : 0 < splitFactor B.weight B.selections I := pos_of_mul_pos_left hρ (zero_le _)
    have ht : 0 < tail.splitProductFrom B.selections := pos_of_mul_pos_right hρ (zero_le _)
    rw [first_factor_balanceFrom _ _ _ _ _ ha hc hρ,
      factors_balanceFrom_one _ _ _ (div_pos (mul_pos ha hc) hp) ht]
    have he : tail.splitProductFrom B.selections /
        (a * c / splitFactor B.weight B.selections I) =
        splitFactor B.weight B.selections I * tail.splitProductFrom B.selections / (a * c) := by
      field_simp [ha.ne', hc.ne', hp.ne']
    rw [he]
    simp [depth, splitProductFrom]

theorem eval_eq_of_splitProductFrom_eq_zero {p q : ℕ} (A : Network p q)
    (I : Finset (Finset (Fin p))) (hI : ∀ j, ∃ w ∈ I, j ∈ w)
    (h : A.splitProductFrom I = 0) (x y : Vec p) :
    A.eval x = A.eval y := by
  induction A with
  | output C =>
    have he := splitFactor_eq_zero_imp_weight_eq_zero C.weight (fullSelection _) I
      (fun i => ⟨Finset.univ, by simp [fullSelection], Finset.mem_univ i⟩) hI h
    simp [eval, Affine.eval, he]
  | hidden C tail ih =>
    change splitFactor C.weight C.selections I * tail.splitProductFrom C.selections = 0 at h
    rcases mul_eq_zero.mp h with h | ht
    · have he := splitFactor_eq_zero_imp_weight_eq_zero C.weight C.selections I
        (fun i => ⟨{i}, C.singleton_mem_selections i, by simp⟩) hI h
      simp [eval, Affine.eval, he]
    · exact ih C.selections (fun i => ⟨{i}, C.singleton_mem_selections i, by simp⟩) ht _ _

theorem eval_eq_of_ssnp_eq_zero {p q : ℕ} (A : Network p q)
    (h : A.ssnp = 0) (x y : Vec p) : A.eval x = A.eval y :=
  A.eval_eq_of_splitProductFrom_eq_zero (fullSelection p)
    (fun i => ⟨Finset.univ, by simp [fullSelection], Finset.mem_univ i⟩) h x y

end Network
end LipschitzApproximation
