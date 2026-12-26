import Square

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

lemma norm_core2_le (t a : ℝ) (ht : t ^ 2 = 1) (ha : 0 ≤ a) :
    ‖Matrix.of (fun i j : Fin 2 =>
      if i.val = 0 then (if j.val = 0 then t else 0)
      else (if j.val = 0 then a else 1))‖ ≤
        (Real.sqrt (4 + a ^ 2) + a) / 2 := by
  classical
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 0 then t else 0)
    else (if j.val = 0 then a else 1)
  let s : ℝ := Real.sqrt (4 + a ^ 2)
  let f : ℝ := (s + a) / 2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hf0 : 0 ≤ f := by dsimp [f]; positivity
  have hfpos : 0 < f := by
    dsimp [f]
    have : 0 < s + a := by
      have : 0 < Real.sqrt 4 := by norm_num
      have hle : Real.sqrt 4 ≤ s := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
      linarith
    positivity
  have hs2 : s ^ 2 = 4 + a ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg a])]
  have hrel : f ^ 2 = a * f + 1 := by
    dsimp [f]
    nlinarith [hs2]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hf0 ?_
  intro x
  change ‖Matrix.toEuclideanLin M x‖ ≤ f * ‖x‖
  let y := Matrix.toEuclideanLin M x
  have hy0 : y.ofLp 0 = t * x.ofLp 0 := by
    simp only [y, M, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  have hy1 : y.ofLp 1 = a * x.ofLp 0 + x.ofLp 1 := by
    simp only [y, M, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  have hy_norm : ‖y‖ ^ 2 = (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Fin.sum_univ_two]
  have hx_norm : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Fin.sum_univ_two]
  have hquad : (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 ≤
      f ^ 2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := by
    rw [hy0, hy1]
    have hsq0 : (t * x.ofLp 0) ^ 2 = (x.ofLp 0) ^ 2 := by
      rw [mul_pow, ht, one_mul]
    rw [hsq0]
    have hcoef1 : f ^ 2 - 1 = a * f := by linarith
    have hcoef2 : f ^ 2 - 1 - a ^ 2 = a / f := by
      rw [hcoef1]
      field_simp [ne_of_gt hfpos]
      nlinarith [hrel]
    have hdiff : f ^ 2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) -
        ((x.ofLp 0) ^ 2 + (a * x.ofLp 0 + x.ofLp 1) ^ 2) =
        (a / f) * (x.ofLp 0 - f * x.ofLp 1) ^ 2 := by
      calc
        f ^ 2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) -
            ((x.ofLp 0) ^ 2 + (a * x.ofLp 0 + x.ofLp 1) ^ 2)
            = (f ^ 2 - 1 - a ^ 2) * (x.ofLp 0) ^ 2 -
                2 * a * x.ofLp 0 * x.ofLp 1 + (f ^ 2 - 1) * (x.ofLp 1) ^ 2 := by ring
        _ = (a / f) * (x.ofLp 0) ^ 2 - 2 * a * x.ofLp 0 * x.ofLp 1 +
              (a * f) * (x.ofLp 1) ^ 2 := by rw [hcoef2, hcoef1]
        _ = (a / f) * (x.ofLp 0 - f * x.ofLp 1) ^ 2 := by
              field_simp [ne_of_gt hfpos]
              nlinarith [hrel]
    have hnonneg : 0 ≤ (a / f) * (x.ofLp 0 - f * x.ofLp 1) ^ 2 := by
      have : 0 ≤ a / f := div_nonneg ha hf0
      exact mul_nonneg this (sq_nonneg _)
    linarith
  have hsq : ‖y‖ ^ 2 ≤ (f * ‖x‖) ^ 2 := by
    have hxnonneg : 0 ≤ ‖x‖ := norm_nonneg x
    rw [mul_pow, hx_norm]
    rw [hy_norm]
    exact hquad
  have hmain : ‖y‖ ≤ f * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (mul_nonneg hf0 (norm_nonneg x))]
    exact Real.sqrt_le_sqrt hsq
  exact hmain

lemma norm_submatrix_rows_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {S S0 : Finset (Fin m)} (hS : S ⊆ S0) (T : Finset (Fin n)) :
    ‖A.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1)‖ ≤
    ‖A.submatrix (fun i : {i // i ∈ S0} => i.1)
        (fun j : {j // j ∈ T} => j.1)‖ := by
  classical
  let B : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)
  let B0 : Matrix {i // i ∈ S0} {j // j ∈ T} ℝ :=
    A.submatrix (fun i : {i // i ∈ S0} => i.1) (fun j : {j // j ∈ T} => j.1)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B0) ?_
  intro x
  change ‖Matrix.toEuclideanLin B x‖ ≤ ‖B0‖ * ‖x‖
  let y := Matrix.toEuclideanLin B x
  let y0 := Matrix.toEuclideanLin B0 x
  have hcoord : ∀ i : {i // i ∈ S},
      y.ofLp i = y0.ofLp ⟨i.1, hS i.2⟩ := by
    intro i
    simp only [y, y0, B, B0, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  have hyle : ‖y‖ ≤ ‖y0‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      (∑ i : {i // i ∈ S}, ‖y.ofLp i‖ ^ 2)
          = ∑ i : {i // i ∈ S}, ‖y0.ofLp ⟨i.1, hS i.2⟩‖ ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [hcoord i]
      _ ≤ ∑ i : {i // i ∈ S0}, ‖y0.ofLp i‖ ^ 2 := by
              classical
              let f : {i // i ∈ S} → {i // i ∈ S0} := fun i => ⟨i.1, hS i.2⟩
              have hf : Function.Injective f := by
                intro i j hij
                exact Subtype.ext (congrArg (fun z : {i // i ∈ S0} => z.1) hij)
              let R : Finset {i // i ∈ S0} := Finset.univ.image f
              have hsum1 : (∑ i : {i // i ∈ S}, ‖y0.ofLp (f i)‖ ^ 2) =
                  ∑ r ∈ R, ‖y0.ofLp r‖ ^ 2 := by
                rw [Finset.sum_image (by intro x _ y _ hxy; exact hf hxy)]
              have hsum2 : (∑ r ∈ R, ‖y0.ofLp r‖ ^ 2) ≤
                  ∑ r : {i // i ∈ S0}, ‖y0.ofLp r‖ ^ 2 := by
                simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
                  (by intro i _ _; exact sq_nonneg _)
              exact hsum1.trans_le hsum2
  have hB0 := Matrix.l2_opNorm_mulVec B0 x
  exact hyle.trans hB0

lemma norm_submatrix_cols_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) {T T0 : Finset (Fin n)} (hT : T ⊆ T0) :
    ‖A.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1)‖ ≤
    ‖A.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T0} => j.1)‖ := by
  classical
  let C1 : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)
  let C2 : Matrix {i // i ∈ S} {j // j ∈ T0} ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T0} => j.1)
  have h := norm_submatrix_rows_le (Aᵀ) hT S
  have h1 : (Aᵀ).submatrix (fun j : {j // j ∈ T} => j.1)
        (fun i : {i // i ∈ S} => i.1) = C1ᵀ := by
    ext i j
    simp [C1, Matrix.submatrix_apply, Matrix.transpose_apply]
  have h2 : (Aᵀ).submatrix (fun j : {j // j ∈ T0} => j.1)
        (fun i : {i // i ∈ S} => i.1) = C2ᵀ := by
    ext i j
    simp [C2, Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [h1, h2] at h
  have hc1 : C1ᴴ = C1ᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hc2 : C2ᴴ = C2ᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have e1 : ‖C1‖ = ‖C1ᵀ‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose C1, hc1]
  have e2 : ‖C2‖ = ‖C2ᵀ‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose C2, hc2]
  simpa [C1, C2, e1, e2] using h

end LipschitzNN

namespace LipschitzNN

lemma submatrixNorm_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {S S0 : Finset (Fin m)} (hS : S ⊆ S0)
    {T T0 : Finset (Fin n)} (hT : T ⊆ T0) :
    submatrixNorm A S T ≤ submatrixNorm A S0 T0 := by
  unfold submatrixNorm
  exact (norm_submatrix_rows_le A hS T).trans
    (norm_submatrix_cols_le A S0 hT)

lemma admissible_omits_zero_one {n : ℕ} {A : Matrix (Fin 3) (Fin n) ℝ} {b : Fin 3 → ℝ}
    (hOpp : OppositeRow A b 0 1) {S : Finset (Fin 3)}
    (hS : Admissible A b S) : (0 : Fin 3) ∉ S ∨ (1 : Fin 3) ∉ S := by
  by_contra h
  push_neg at h
  exact hS 0 h.1 1 h.2 (by decide) hOpp

lemma card_le_two_of_omits_zero_one {S : Finset (Fin 3)}
    (h : (0 : Fin 3) ∉ S ∨ (1 : Fin 3) ∉ S) : S.card ≤ 2 := by
  rcases h with h0 | h1
  · have hsub : S ⊆ ({1, 2} : Finset (Fin 3)) := by
      intro x hx
      fin_cases x <;> simp_all
    calc
      S.card ≤ ({1, 2} : Finset (Fin 3)).card := Finset.card_le_card hsub
      _ = 2 := by decide
  · have hsub : S ⊆ ({0, 2} : Finset (Fin 3)) := by
      intro x hx
      fin_cases x <;> simp_all
    calc
      S.card ≤ ({0, 2} : Finset (Fin 3)).card := Finset.card_le_card hsub
      _ = 2 := by decide

noncomputable def equiv02 : {i : Fin 3 // i ∈ ({(0 : Fin 3), 2} : Finset (Fin 3))} ≃ Fin 2 where
  toFun i := if i.1.val = 0 then 0 else 1
  invFun j := if j = 0 then ⟨0, by simp⟩ else ⟨2, by simp⟩
  left_inv := by
    intro i
    rcases i with ⟨i, hi⟩
    fin_cases i
    · simp
    · simp at hi
    · simp
  right_inv := by
    intro j
    fin_cases j <;> simp

noncomputable def equiv12 : {i : Fin 3 // i ∈ ({(1 : Fin 3), 2} : Finset (Fin 3))} ≃ Fin 2 where
  toFun i := if i.1.val = 1 then 0 else 1
  invFun j := if j = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩
  left_inv := by
    intro i
    rcases i with ⟨i, hi⟩
    fin_cases i
    · simp at hi
    · simp
    · simp
  right_inv := by
    intro j
    fin_cases j <;> simp

noncomputable def sqRefineFactor (i : ℕ) : ℝ :=
  (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2

noncomputable def sqOutFactor (D : ℕ) : ℝ := Real.sqrt (1 + (dyadicA D) ^ 2)

lemma sqRefineFactor_nonneg (i : ℕ) : 0 ≤ sqRefineFactor i := by
  unfold sqRefineFactor
  have := dyadicA_nonneg i
  positivity

lemma sqOutFactor_nonneg (D : ℕ) : 0 ≤ sqOutFactor D := Real.sqrt_nonneg _

end LipschitzNN

namespace LipschitzNN

noncomputable def coreMat (t a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 0 then t else 0)
    else (if j.val = 0 then a else 1)

lemma sqLayer1_opposite : OppositeRow sqLayer1.W sqLayer1.b 0 1 := by
  constructor
  · funext j
    fin_cases j
    simp [sqLayer1, OppositeRow]
  · simp [sqLayer1]

lemma sqRefineLayer_opposite (i : ℕ) :
    OppositeRow (sqRefineLayer i).W (sqRefineLayer i).b 0 1 := by
  constructor
  · funext c
    fin_cases c <;> simp [sqRefineLayer]
  · simp [sqRefineLayer]

lemma submatrix_sqRefine_02_02_le (i : ℕ) :
    submatrixNorm (sqRefineLayer i).W
      ({(0 : Fin 3), 2} : Finset (Fin 3))
      ({(0 : Fin 3), 2} : Finset (Fin 3)) ≤
    (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
  classical
  let B : Matrix {x : Fin 3 // x ∈ ({(0 : Fin 3), 2} : Finset (Fin 3))}
      {x : Fin 3 // x ∈ ({(0 : Fin 3), 2} : Finset (Fin 3))} ℝ :=
    (sqRefineLayer i).W.submatrix (fun r => r.1) (fun c => c.1)
  have hB : submatrixNorm (sqRefineLayer i).W
      ({(0 : Fin 3), 2} : Finset (Fin 3))
      ({(0 : Fin 3), 2} : Finset (Fin 3)) = ‖B‖ := rfl
  rw [hB]
  have hre : B.reindex equiv02 equiv02 = coreMat (-1) (dyadicA i) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [B, coreMat, sqRefineLayer, Matrix.reindex_apply,
        Matrix.submatrix_apply, equiv02]
  calc
    ‖B‖ = ‖B.reindex equiv02 equiv02‖ := (Matrix.norm_reindex_eq equiv02 equiv02 B).symm
    _ = ‖coreMat (-1) (dyadicA i)‖ := by rw [hre]
    _ ≤ (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
      simpa [coreMat] using norm_core2_le (-1) (dyadicA i) (by norm_num) (dyadicA_nonneg i)

end LipschitzNN

namespace LipschitzNN

lemma submatrix_sqRefine_02_12_le (i : ℕ) :
    submatrixNorm (sqRefineLayer i).W
      ({(0 : Fin 3), 2} : Finset (Fin 3))
      ({(1 : Fin 3), 2} : Finset (Fin 3)) ≤
    (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
  classical
  let B : Matrix {x : Fin 3 // x ∈ ({(0 : Fin 3), 2} : Finset (Fin 3))}
      {x : Fin 3 // x ∈ ({(1 : Fin 3), 2} : Finset (Fin 3))} ℝ :=
    (sqRefineLayer i).W.submatrix (fun r => r.1) (fun c => c.1)
  have hB : submatrixNorm (sqRefineLayer i).W
      ({(0 : Fin 3), 2} : Finset (Fin 3))
      ({(1 : Fin 3), 2} : Finset (Fin 3)) = ‖B‖ := rfl
  rw [hB]
  have hre : B.reindex equiv02 equiv12 = coreMat (-1) (dyadicA i) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [B, coreMat, sqRefineLayer, Matrix.reindex_apply,
        Matrix.submatrix_apply, equiv02, equiv12]
  calc
    ‖B‖ = ‖B.reindex equiv02 equiv12‖ := (Matrix.norm_reindex_eq equiv02 equiv12 B).symm
    _ = ‖coreMat (-1) (dyadicA i)‖ := by rw [hre]
    _ ≤ (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
      simpa [coreMat] using norm_core2_le (-1) (dyadicA i) (by norm_num) (dyadicA_nonneg i)

lemma submatrix_sqRefine_12_02_le (i : ℕ) :
    submatrixNorm (sqRefineLayer i).W
      ({(1 : Fin 3), 2} : Finset (Fin 3))
      ({(0 : Fin 3), 2} : Finset (Fin 3)) ≤
    (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
  classical
  let B : Matrix {x : Fin 3 // x ∈ ({(1 : Fin 3), 2} : Finset (Fin 3))}
      {x : Fin 3 // x ∈ ({(0 : Fin 3), 2} : Finset (Fin 3))} ℝ :=
    (sqRefineLayer i).W.submatrix (fun r => r.1) (fun c => c.1)
  have hB : submatrixNorm (sqRefineLayer i).W
      ({(1 : Fin 3), 2} : Finset (Fin 3))
      ({(0 : Fin 3), 2} : Finset (Fin 3)) = ‖B‖ := rfl
  rw [hB]
  have hre : B.reindex equiv12 equiv02 = coreMat 1 (dyadicA i) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [B, coreMat, sqRefineLayer, Matrix.reindex_apply,
        Matrix.submatrix_apply, equiv12, equiv02]
  calc
    ‖B‖ = ‖B.reindex equiv12 equiv02‖ := (Matrix.norm_reindex_eq equiv12 equiv02 B).symm
    _ = ‖coreMat 1 (dyadicA i)‖ := by rw [hre]
    _ ≤ (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
      simpa [coreMat] using norm_core2_le 1 (dyadicA i) (by norm_num) (dyadicA_nonneg i)

lemma submatrix_sqRefine_12_12_le (i : ℕ) :
    submatrixNorm (sqRefineLayer i).W
      ({(1 : Fin 3), 2} : Finset (Fin 3))
      ({(1 : Fin 3), 2} : Finset (Fin 3)) ≤
    (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
  classical
  let B : Matrix {x : Fin 3 // x ∈ ({(1 : Fin 3), 2} : Finset (Fin 3))}
      {x : Fin 3 // x ∈ ({(1 : Fin 3), 2} : Finset (Fin 3))} ℝ :=
    (sqRefineLayer i).W.submatrix (fun r => r.1) (fun c => c.1)
  have hB : submatrixNorm (sqRefineLayer i).W
      ({(1 : Fin 3), 2} : Finset (Fin 3))
      ({(1 : Fin 3), 2} : Finset (Fin 3)) = ‖B‖ := rfl
  rw [hB]
  have hre : B.reindex equiv12 equiv12 = coreMat 1 (dyadicA i) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [B, coreMat, sqRefineLayer, Matrix.reindex_apply,
        Matrix.submatrix_apply, equiv12]
  calc
    ‖B‖ = ‖B.reindex equiv12 equiv12‖ := (Matrix.norm_reindex_eq equiv12 equiv12 B).symm
    _ = ‖coreMat 1 (dyadicA i)‖ := by rw [hre]
    _ ≤ (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
      simpa [coreMat] using norm_core2_le 1 (dyadicA i) (by norm_num) (dyadicA_nonneg i)

lemma submatrixNorm_sqRefine_le (i : ℕ) {S T : Finset (Fin 3)}
    (hS : (0 : Fin 3) ∉ S ∨ (1 : Fin 3) ∉ S)
    (hT : (0 : Fin 3) ∉ T ∨ (1 : Fin 3) ∉ T) :
    submatrixNorm (sqRefineLayer i).W S T ≤
      (Real.sqrt (4 + (dyadicA i) ^ 2) + dyadicA i) / 2 := by
  have hSsub : S ⊆ ({(0 : Fin 3), 2} : Finset (Fin 3)) ∨
      S ⊆ ({(1 : Fin 3), 2} : Finset (Fin 3)) := by
    rcases hS with h0 | h1
    · right
      intro x hx
      fin_cases x <;> simp_all
    · left
      intro x hx
      fin_cases x <;> simp_all
  have hTsub : T ⊆ ({(0 : Fin 3), 2} : Finset (Fin 3)) ∨
      T ⊆ ({(1 : Fin 3), 2} : Finset (Fin 3)) := by
    rcases hT with h0 | h1
    · right
      intro x hx
      fin_cases x <;> simp_all
    · left
      intro x hx
      fin_cases x <;> simp_all
  rcases hSsub with hS02 | hS12 <;> rcases hTsub with hT02 | hT12
  · exact (submatrixNorm_mono (sqRefineLayer i).W hS02 hT02).trans
      (submatrix_sqRefine_02_02_le i)
  · exact (submatrixNorm_mono (sqRefineLayer i).W hS02 hT12).trans
      (submatrix_sqRefine_02_12_le i)
  · exact (submatrixNorm_mono (sqRefineLayer i).W hS12 hT02).trans
      (submatrix_sqRefine_12_02_le i)
  · exact (submatrixNorm_mono (sqRefineLayer i).W hS12 hT12).trans
      (submatrix_sqRefine_12_12_le i)

end LipschitzNN

namespace LipschitzNN

lemma sqLayer1_boundOn (prevFam : Finset (Finset (Fin 1))) :
    Layer.BoundOn sqLayer1.W sqLayer1.b prevFam (Real.sqrt 2) := by
  classical
  intro S T hS hT
  unfold submatrixNorm
  let B : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    sqLayer1.W.submatrix (fun i => i.1) (fun j => j.1)
  have hnot : (0 : Fin 3) ∉ S ∨ (1 : Fin 3) ∉ S :=
    admissible_omits_zero_one sqLayer1_opposite hS
  have hcard : S.card ≤ 2 := card_le_two_of_omits_zero_one hnot
  refine Matrix.norm_le_of_col_orth B (Real.sqrt_nonneg 2) ?_ ?_
  · intro j k hjk
    have hjkval : j.1 = k.1 := Subsingleton.elim _ _
    exact False.elim (hjk (Subtype.ext hjkval))
  · intro j
    change (∑ i : {i // i ∈ S}, (sqLayer1.W i.1 j.1) ^ 2) ≤ (Real.sqrt 2) ^ 2
    have hsum : (∑ i : {i // i ∈ S}, (sqLayer1.W i.1 j.1) ^ 2) = (S.card : ℝ) := by
      rw [Finset.sum_coe_sort S (fun i => (sqLayer1.W i j.1) ^ 2)]
      calc
        (∑ i ∈ S, (sqLayer1.W i j.1) ^ 2) = ∑ _i ∈ S, (1 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          simp [sqLayer1]
        _ = (S.card : ℝ) := by simp
    rw [hsum, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact_mod_cast hcard

lemma sqRefineLayer_boundOn (i : ℕ) {n : ℕ} {A : Matrix (Fin 3) (Fin n) ℝ} {b : Fin 3 → ℝ}
    (hOpp : OppositeRow A b 0 1) :
    Layer.BoundOn (sqRefineLayer i).W (sqRefineLayer i).b
      (admissibleSets A b) (sqRefineFactor i) := by
  intro S T hS hT
  have hSomit := admissible_omits_zero_one (sqRefineLayer_opposite i) hS
  have hTad : Admissible A b T := by simpa [admissibleSets] using hT
  have hTomit := admissible_omits_zero_one hOpp hTad
  exact submatrixNorm_sqRefine_le i hSomit hTomit

end LipschitzNN

namespace LipschitzNN

lemma sqOutLayer_boundOn (D : ℕ) {n : ℕ} {A : Matrix (Fin 3) (Fin n) ℝ} {b : Fin 3 → ℝ}
    (hOpp : OppositeRow A b 0 1) :
    Layer.BoundOn (sqOutLayer D).W (sqOutLayer D).b
      (admissibleSets A b) (sqOutFactor D) := by
  classical
  intro S T hS hT
  unfold submatrixNorm
  let B : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    (sqOutLayer D).W.submatrix (fun i => i.1) (fun j => j.1)
  have hTad : Admissible A b T := by simpa [admissibleSets] using hT
  have hTomit := admissible_omits_zero_one hOpp hTad
  refine Matrix.norm_le_of_row_orth B (sqOutFactor_nonneg D) ?_ ?_
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i
    change (∑ j : {j // j ∈ T}, ((sqOutLayer D).W i.1 j.1) ^ 2) ≤
      (sqOutFactor D) ^ 2
    have hsqfactor : (sqOutFactor D) ^ 2 = 1 + (dyadicA D) ^ 2 := by
      unfold sqOutFactor
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg (dyadicA D)] : (0 : ℝ) ≤ 1 + (dyadicA D) ^ 2)]
    rw [hsqfactor]
    have hsum : (∑ j : {j // j ∈ T}, ((sqOutLayer D).W i.1 j.1) ^ 2) ≤ 1 + (dyadicA D) ^ 2 := by
      rw [Finset.sum_coe_sort T (fun j => ((sqOutLayer D).W i.1 j) ^ 2)]
      rcases hTomit with h0 | h1
      · have hsub : T ⊆ ({(1 : Fin 3), 2} : Finset (Fin 3)) := by
          intro x hx
          fin_cases x <;> simp_all
        calc
          (∑ j ∈ T, ((sqOutLayer D).W i.1 j) ^ 2) ≤
              ∑ j ∈ ({(1 : Fin 3), 2} : Finset (Fin 3)), ((sqOutLayer D).W i.1 j) ^ 2 := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro j _ _; exact sq_nonneg _)
          _ = 1 + (dyadicA D) ^ 2 := by
            simp [sqOutLayer]
            ring
      · have hsub : T ⊆ ({(0 : Fin 3), 2} : Finset (Fin 3)) := by
          intro x hx
          fin_cases x <;> simp_all
        calc
          (∑ j ∈ T, ((sqOutLayer D).W i.1 j) ^ 2) ≤
              ∑ j ∈ ({(0 : Fin 3), 2} : Finset (Fin 3)), ((sqOutLayer D).W i.1 j) ^ 2 := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro j _ _; exact sq_nonneg _)
          _ = 1 + (dyadicA D) ^ 2 := by
            simp [sqOutLayer]
            ring
    exact hsum

end LipschitzNN

namespace LipschitzNN
namespace ActNet

lemma fineBound_append : {n m : ℕ} → (net : ActNet n m) → {p : ℕ} → (A : Layer p m) →
    {prev : Finset (Finset (Fin n))} → {g h : ℝ} →
    FineBound net prev g → 0 ≤ h →
    Layer.BoundOn A.W A.b (tailPrev net prev) h →
    FineBound (append net A) prev (g * h)
  | _, _, .id n, p, A, prev, g, h, hF, hh, hA => by
      cases hF with
      | id _ _ =>
          simp only [append]
          have hFid : FineBound (ActNet.id p) (admissibleSets A.W A.b) 1 :=
            FineBound.id p (admissibleSets A.W A.b)
          have hres := FineBound.relu A (ActNet.id p) prev h 1 hh (by norm_num) hA hFid
          simpa [mul_comm] using hres
  | _, _, .relu L rest, p, A, prev, g, h, hF, hh, hA => by
      cases hF with
      | relu _ _ _ g₁ g₂ hg₁ hg₂ hL hRest =>
          simp only [append, tailPrev] at hA ⊢
          have ih := fineBound_append rest A hRest hh hA
          have hres := FineBound.relu L (append rest A) prev g₁ (g₂ * h)
            hg₁ (mul_nonneg (fineBound_nonneg hRest) hh) hL ih
          simpa [mul_assoc] using hres

lemma tailPrev_sqActFrom_opposite (k : ℕ) :
    ∃ (n : ℕ) (A : Matrix (Fin 3) (Fin n) ℝ) (b : Fin 3 → ℝ),
      OppositeRow A b 0 1 ∧ tailPrev (sqActFrom k) {Finset.univ} = admissibleSets A b := by
  cases k with
  | zero =>
      refine ⟨1, sqLayer1.W, sqLayer1.b, sqLayer1_opposite, ?_⟩
      simpa [sqActFrom] using (tailPrev_start sqLayer1 {Finset.univ})
  | succ k =>
      refine ⟨3, (sqRefineLayer (k + 1)).W, (sqRefineLayer (k + 1)).b,
        sqRefineLayer_opposite (k + 1), ?_⟩
      simpa [sqActFrom] using
        (tailPrev_append (sqActFrom k) (sqRefineLayer (k + 1)) {Finset.univ})

lemma sqActFrom_fineBound (k : ℕ) :
    FineBound (sqActFrom k) {Finset.univ}
      (Real.sqrt 2 * ∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) := by
  induction k with
  | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      have hFid : FineBound (ActNet.id 3) (admissibleSets sqLayer1.W sqLayer1.b) 1 :=
        FineBound.id 3 (admissibleSets sqLayer1.W sqLayer1.b)
      have hres := FineBound.relu sqLayer1 (ActNet.id 3) {Finset.univ}
        (Real.sqrt 2) 1 (Real.sqrt_nonneg 2) (by norm_num)
        (sqLayer1_boundOn {Finset.univ}) hFid
      simpa [sqActFrom, ActNet.start] using hres
  | succ k ih =>
      let A := sqRefineLayer (k + 1)
      obtain ⟨n0, A0, b0, hOpp, htail⟩ := tailPrev_sqActFrom_opposite k
      have hBound : Layer.BoundOn A.W A.b (ActNet.tailPrev (sqActFrom k) {Finset.univ})
          (sqRefineFactor (k + 1)) := by
        rw [htail]
        exact sqRefineLayer_boundOn (k + 1) hOpp
      have hApp := fineBound_append (sqActFrom k) A ih
        (sqRefineFactor_nonneg (k + 1)) hBound
      simp only [sqActFrom, Finset.prod_range_succ]
      simpa [A, mul_assoc] using hApp

end ActNet
end LipschitzNN

namespace LipschitzNN

lemma arsinh_le_self {t : ℝ} (ht : 0 ≤ t) : Real.arsinh t ≤ t := by
  have hdiff : Differentiable ℝ (fun x : ℝ => x - Real.arsinh x) :=
    differentiable_id.sub Real.differentiable_arsinh
  have hderiv : ∀ x : ℝ, 0 ≤ deriv (fun y : ℝ => y - Real.arsinh y) x := by
    intro x
    have hx : HasDerivAt (fun y : ℝ => y - Real.arsinh y)
        (1 - (Real.sqrt (1 + x ^ 2))⁻¹) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_arsinh x)
    rw [hx.deriv]
    have hsqrt1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      apply Real.one_le_sqrt.mpr
      nlinarith [sq_nonneg x]
    have hinv : (Real.sqrt (1 + x ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt1
    linarith
  have hmono : Monotone (fun x : ℝ => x - Real.arsinh x) :=
    monotone_of_deriv_nonneg hdiff hderiv
  have h0 : 0 - Real.arsinh 0 = (0 : ℝ) := by simp
  have h := hmono (show (0 : ℝ) ≤ t from ht)
  simp at h
  linarith

lemma sqRefineFactor_le_exp (i : ℕ) :
    sqRefineFactor i ≤ Real.exp (dyadicA i / 2) := by
  let a := dyadicA i
  let t := a / 2
  have ha0 : 0 ≤ a := dyadicA_nonneg i
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hsqrt : Real.sqrt (4 + a ^ 2) = 2 * Real.sqrt (1 + t ^ 2) := by
    have harg : 4 + a ^ 2 = 4 * (1 + t ^ 2) := by dsimp [t]; ring
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hsimp : sqRefineFactor i = t + Real.sqrt (1 + t ^ 2) := by
    unfold sqRefineFactor
    dsimp [a, t]
    rw [hsqrt]
    ring
  rw [hsimp, ← Real.exp_arsinh t]
  exact Real.exp_le_exp.mpr (arsinh_le_self ht0)

lemma sqrt_one_add_sq_le_exp_half (t : ℝ) :
    Real.sqrt (1 + t ^ 2) ≤ Real.exp (t ^ 2 / 2) := by
  rw [Real.exp_half]
  apply Real.sqrt_le_sqrt
  linarith [Real.add_one_le_exp (t ^ 2)]

lemma sqOutFactor_le_exp (D : ℕ) :
    sqOutFactor D ≤ Real.exp ((dyadicA D) ^ 2 / 2) := by
  unfold sqOutFactor
  exact sqrt_one_add_sq_le_exp_half (dyadicA D)

lemma sqRefine_prod_le (D : ℕ) (hD : 1 ≤ D) :
    Real.sqrt 2 * (∏ i ∈ Finset.range (D - 1), sqRefineFactor (i + 1)) *
        sqOutFactor D ≤ Real.sqrt (2 * Real.exp 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  change Real.sqrt 2 * (∏ i ∈ Finset.range k, sqRefineFactor (i + 1)) *
        sqOutFactor (k + 1) ≤ Real.sqrt (2 * Real.exp 1)
  have hsum : (∑ i ∈ Finset.range k, dyadicA (i + 1) / 2) =
      (1 / 2 : ℝ) - dyadicA (k + 1) := by
    have h1 : (∑ i ∈ Finset.range k, dyadicA (i + 1)) = 1 - dyadicA k :=
      dyadicA_sum_range_eq k
    have hak : dyadicA k = 2 * dyadicA (k + 1) := dyadicA_eq_two_mul_succ k
    rw [← Finset.sum_div, h1, hak]
    ring
  have hprod_exp : (∏ i ∈ Finset.range k, sqRefineFactor (i + 1)) ≤
      Real.exp ((1 / 2 : ℝ) - dyadicA (k + 1)) := by
    calc
      (∏ i ∈ Finset.range k, sqRefineFactor (i + 1))
          ≤ ∏ i ∈ Finset.range k, Real.exp (dyadicA (i + 1) / 2) := by
            refine Finset.prod_le_prod ?_ ?_
            · intro i _
              exact sqRefineFactor_nonneg (i + 1)
            · intro i _
              exact sqRefineFactor_le_exp (i + 1)
      _ = Real.exp (∑ i ∈ Finset.range k, dyadicA (i + 1) / 2) := by
            rw [Real.exp_sum]
      _ = Real.exp ((1 / 2 : ℝ) - dyadicA (k + 1)) := by rw [hsum]
  have hout := sqOutFactor_le_exp (k + 1)
  have hcombine : (∏ i ∈ Finset.range k, sqRefineFactor (i + 1)) *
      sqOutFactor (k + 1) ≤ Real.exp (1 / 2) := by
    calc
      (∏ i ∈ Finset.range k, sqRefineFactor (i + 1)) * sqOutFactor (k + 1)
          ≤ Real.exp ((1 / 2 : ℝ) - dyadicA (k + 1)) *
              Real.exp ((dyadicA (k + 1)) ^ 2 / 2) := by
            exact mul_le_mul hprod_exp hout (sqOutFactor_nonneg (k + 1))
              (le_of_lt (Real.exp_pos _))
      _ = Real.exp (((1 / 2 : ℝ) - dyadicA (k + 1)) +
              (dyadicA (k + 1)) ^ 2 / 2) := by rw [← Real.exp_add]
      _ ≤ Real.exp (1 / 2) := by
            apply Real.exp_le_exp.mpr
            have ha1 := dyadicA_le_one (k + 1)
            have ha0 := dyadicA_nonneg (k + 1)
            nlinarith
  have hsqrt : Real.sqrt 2 * Real.exp (1 / 2) = Real.sqrt (2 * Real.exp 1) := by
    rw [Real.exp_half 1, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    Real.sqrt 2 * (∏ i ∈ Finset.range k, sqRefineFactor (i + 1)) *
        sqOutFactor (k + 1)
        = Real.sqrt 2 * ((∏ i ∈ Finset.range k, sqRefineFactor (i + 1)) *
            sqOutFactor (k + 1)) := by ring
    _ ≤ Real.sqrt 2 * Real.exp (1 / 2) :=
          mul_le_mul_of_nonneg_left hcombine (Real.sqrt_nonneg 2)
    _ = Real.sqrt (2 * Real.exp 1) := hsqrt

lemma squareNet_ssnpp_le (D : ℕ) (hD : 1 ≤ D) :
    Net.ssnpp (squareNet D) ≤ Real.sqrt (2 * Real.exp 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  have hF : ActNet.FineBound (sqActFrom k) {Finset.univ}
      (Real.sqrt 2 * ∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) :=
    ActNet.sqActFrom_fineBound k
  obtain ⟨n0, A0, b0, hOpp, htail⟩ := ActNet.tailPrev_sqActFrom_opposite k
  have hBound : Layer.BoundOn (sqOutLayer (k + 1)).W (sqOutLayer (k + 1)).b
      (ActNet.tailPrev (sqActFrom k) {Finset.univ}) (sqOutFactor (k + 1)) := by
    rw [htail]
    exact sqOutLayer_boundOn (k + 1) hOpp
  have hss := ActNet.ssnppAux_finish_le_fineBound (sqActFrom k) (sqOutLayer (k + 1))
    {Finset.univ} (by simp) hF hBound
  have hfin : squareNet (k + 1) = ActNet.finish (sqAct (k + 1)) (sqOutLayer (k + 1)) := rfl
  have hgoal : Net.ssnpp (squareNet (k + 1)) =
      Net.ssnppAux (ActNet.finish (sqActFrom k) (sqOutLayer (k + 1)))
        {Finset.univ} (by simp) := by
    simp [squareNet, sqAct, Net.ssnpp]
  rw [hgoal]
  exact hss.trans (sqRefine_prod_le (k + 1) (by omega))

lemma sqInterp_zero_arg (i : ℕ) : sqInterp i 0 = 0 := by
  simp [sqInterp]

lemma squareNet_zero {D : ℕ} (hD : 1 ≤ D) :
    Net.eval (squareNet D) 0 = 0 := by
  rw [squareNet_eval hD 0 (zero_mem_cube 1)]
  simpa using sqInterp_zero_arg D

lemma squareNet_nonneg {D : ℕ} (hD : 1 ≤ D) (x : E 1) (hx : x ∈ cube 1) :
    0 ≤ Net.eval (squareNet D) x := by
  rw [squareNet_eval hD x hx]
  exact sqInterp_nonneg (hx 0).1 (hx 0).2

lemma squareNet_le_one {D : ℕ} (hD : 1 ≤ D) (x : E 1) (hx : x ∈ cube 1) :
    Net.eval (squareNet D) x ≤ 1 := by
  rw [squareNet_eval hD x hx]
  exact sqInterp_le_one hD (hx 0).1 (hx 0).2

lemma depth_squareNet {D : ℕ} (hD : 1 ≤ D) : (squareNet D).depth = D := by
  rw [squareNet, ActNet.depth_finish, depth_sqAct hD]

lemma squareNet_mem_Icc {D : ℕ} (hD : 1 ≤ D) (x : E 1) (hx : x ∈ cube 1) :
    Net.eval (squareNet D) x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨squareNet_nonneg hD x hx, squareNet_le_one hD x hx⟩

end LipschitzNN
