import Mathlib

open scoped Matrix
open Matrix

lemma trace_mul_nonneg_test {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  let U : Matrix n n ℝ := (hA.1.eigenvectorUnitary : Matrix n n ℝ)
  have hUstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hAeq : A = U * diagonal (fun i => hA.1.eigenvalues i) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.1.spectral_theorem
  have hC : (Uᵀ * B * U).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (hB.conjTranspose_mul_mul_same U)
  have hCdiag : ∀ i, 0 ≤ (Uᵀ * B * U) i i := by
    intro i
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (Pi.single i (1 : ℝ))
    simpa [dotProduct, mulVec, Pi.single_apply] using h2
  have htr : (A * B).trace = (U * diagonal (fun i => hA.1.eigenvalues i) * Uᵀ * B).trace := by
    have hAeq' : A = U * diagonal (fun i => hA.1.eigenvalues i) * Uᵀ := by
      exact hAeq.trans (by rw [hUstar])
    exact congrArg (fun M => (M * B).trace) hAeq'
  have htr2 : (U * diagonal (fun i => hA.1.eigenvalues i) * Uᵀ * B).trace =
      (diagonal (fun i => hA.1.eigenvalues i) * (Uᵀ * B * U)).trace := by
    calc
      (U * diagonal (fun i => hA.1.eigenvalues i) * Uᵀ * B).trace
          = (U * diagonal (fun i => hA.1.eigenvalues i) * (Uᵀ * B)).trace := by simp [Matrix.mul_assoc]
      _ = ((Uᵀ * B) * U * diagonal (fun i => hA.1.eigenvalues i)).trace :=
          Matrix.trace_mul_cycle _ _ _
      _ = ((Uᵀ * B * U) * diagonal (fun i => hA.1.eigenvalues i)).trace := by simp [Matrix.mul_assoc]
      _ = (diagonal (fun i => hA.1.eigenvalues i) * (Uᵀ * B * U)).trace :=
          Matrix.trace_mul_comm _ _
  rw [htr, htr2]
  rw [show (diagonal (fun i => hA.1.eigenvalues i) * (Uᵀ * B * U)).trace =
      ∑ i, hA.1.eigenvalues i * ((Uᵀ * B * U) i i) by
    simp [Matrix.trace, Matrix.diagonal_mul]]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (Matrix.PosSemidef.eigenvalues_nonneg hA i) (hCdiag i))

lemma inv_shift_le {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((lam⁻¹) • (1 : Matrix n n ℝ) - (B + lam • (1 : Matrix n n ℝ))⁻¹).PosSemidef := by
  classical
  set A : Matrix n n ℝ := B + lam • (1 : Matrix n n ℝ)
  have hA : A.PosDef := by
    have h1 : (lam • (1 : Matrix n n ℝ)).PosDef :=
      Matrix.PosDef.smul Matrix.PosDef.one hlam
    simpa [A] using (Matrix.PosDef.posSemidef_add hB h1)
  letI := hA.isUnit.invertible
  have hAA : A * A⁻¹ = 1 := Matrix.mul_inv_of_invertible A
  have hAherm : A.IsHermitian := hA.isHermitian
  have hCinvherm : (A⁻¹).IsHermitian := hA.inv.isHermitian
  have hsmul : ((lam⁻¹) • (1 : Matrix n n ℝ)).IsHermitian := by
    exact Matrix.isHermitian_iff_isSelfAdjoint.mpr
      (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (inv_nonneg.mpr hlam.le))
        (Matrix.PosDef.one.isHermitian).isSelfAdjoint)
  have hHerm : ((lam⁻¹) • (1 : Matrix n n ℝ) - A⁻¹).IsHermitian :=
    hsmul.sub hCinvherm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (M := (lam⁻¹) • (1 : Matrix n n ℝ) - A⁻¹) ?_ ?_
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm
  intro x
  change 0 ≤ x ⬝ᵥ (((lam⁻¹) • (1 : Matrix n n ℝ) - A⁻¹) *ᵥ x)
  let y : n → ℝ := A⁻¹ *ᵥ x
  have hAy : A *ᵥ y = x := by
    calc
      A *ᵥ y = (A * A⁻¹) *ᵥ x := by
        simpa [y] using (Matrix.mulVec_mulVec x A A⁻¹).symm
      _ = x := by simp [hAA]
  have hsym : x ⬝ᵥ y = y ⬝ᵥ (A *ᵥ y) := by
    calc
      x ⬝ᵥ y = (A *ᵥ y) ⬝ᵥ y := by rw [hAy]
      _ = y ⬝ᵥ (A *ᵥ y) := dotProduct_comm _ _
  have hAy' : y ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (B *ᵥ y) + lam * (y ⬝ᵥ y) := by
    change y ⬝ᵥ ((B + lam • (1 : Matrix n n ℝ)) *ᵥ y) = _
    rw [add_mulVec, smul_mulVec, dotProduct_add]
    simp [dotProduct_smul, mul_comm]
  have hBy : 0 ≤ y ⬝ᵥ (B *ᵥ y) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 y
  have hyy : 0 ≤ y ⬝ᵥ y := by simpa using dotProduct_self_star_nonneg (R := ℝ) y
  have hq_nonneg : 0 ≤ x ⬝ᵥ y := by
    rw [hsym, hAy']
    positivity
  have hq_ge : lam * (y ⬝ᵥ y) ≤ x ⬝ᵥ y := by
    rw [hsym, hAy']
    linarith
  have hCS : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simpa [dotProduct, sq] using (Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) x y)
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg (R := ℝ) x
  have target : x ⬝ᵥ y ≤ lam⁻¹ * (x ⬝ᵥ x) := by
    rcases eq_or_lt_of_le hq_nonneg with hq0 | hqpos
    · rw [← hq0]
      positivity
    · have hyy_le : y ⬝ᵥ y ≤ (x ⬝ᵥ y) / lam := by
        rw [le_div_iff₀ hlam]
        simpa [mul_comm] using hq_ge
      have hstep : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * ((x ⬝ᵥ y) / lam) :=
        hCS.trans (mul_le_mul_of_nonneg_left hyy_le hxx_nonneg)
      have hstep' : (x ⬝ᵥ y) * (lam * (x ⬝ᵥ y)) ≤ (x ⬝ᵥ y) * (x ⬝ᵥ x) := by
        field_simp [hlam.ne'] at hstep
        nlinarith
      have hdiv : lam * (x ⬝ᵥ y) ≤ x ⬝ᵥ x := by
        exact (mul_le_mul_iff_right₀ hqpos).mp hstep'
      calc
        x ⬝ᵥ y = lam⁻¹ * (lam * (x ⬝ᵥ y)) := by field_simp [hlam.ne']
        _ ≤ lam⁻¹ * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hlam.le)
  have hcalc : x ⬝ᵥ (((lam⁻¹) • (1 : Matrix n n ℝ) - A⁻¹) *ᵥ x) =
      lam⁻¹ * (x ⬝ᵥ x) - x ⬝ᵥ y := by
    have hy : A⁻¹ *ᵥ x = y := rfl
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, hy]
    simp [dotProduct_smul]
  rw [hcalc]
  linarith

lemma trace_mul_le_of_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ C * (x ⬝ᵥ x)) :
    (A * B).trace ≤ C * B.trace := by
  classical
  have hHerm : (C • (1 : Matrix n n ℝ) - A).IsHermitian := by
    have hsmul : (C • (1 : Matrix n n ℝ)).IsHermitian := by
      exact Matrix.isHermitian_iff_isSelfAdjoint.mpr
        (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg hC)
          (Matrix.PosDef.one.isHermitian).isSelfAdjoint)
    exact hsmul.sub hA.isHermitian
  have hPSD : (C • (1 : Matrix n n ℝ) - A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm ?_
    intro x
    have hx := hbound x
    have h0 : star x ⬝ᵥ (C • (1 : Matrix n n ℝ) - A) *ᵥ x =
        C * (x ⬝ᵥ x) - x ⬝ᵥ A *ᵥ x := by
      rw [sub_mulVec, smul_mulVec, dotProduct_sub]
      simp [dotProduct_smul]
    rw [h0]
    linarith
  have hnonneg := trace_mul_nonneg_test hPSD hB
  have htr : ((C • (1 : Matrix n n ℝ) - A) * B).trace =
      C * B.trace - (A * B).trace := by
    calc
      ((C • (1 : Matrix n n ℝ) - A) * B).trace =
          ((C • (1 : Matrix n n ℝ)) * B - A * B).trace := by rw [Matrix.sub_mul]
      _ = ((C • (1 : Matrix n n ℝ)) * B).trace - (A * B).trace := by rw [Matrix.trace_sub]
      _ = (C • B).trace - (A * B).trace := by rw [smul_mul, Matrix.one_mul]
      _ = C * B.trace - (A * B).trace := by simp [Matrix.trace_smul, smul_eq_mul]
  rw [htr] at hnonneg
  linarith

lemma inv_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let B := (S + lam • (1 : Matrix n n ℝ))⁻¹
    (lam⁻¹ • B - B * B).PosSemidef := by
  classical
  intro B
  set A : Matrix n n ℝ := S + lam • (1 : Matrix n n ℝ)
  have hA : A.PosDef := by
    have h1 : (lam • (1 : Matrix n n ℝ)).PosDef :=
      Matrix.PosDef.smul Matrix.PosDef.one hlam
    simpa [A] using (Matrix.PosDef.posSemidef_add hS h1)
  letI := hA.isUnit.invertible
  have hBA : B * A = 1 := Matrix.inv_mul_of_invertible A
  have hBsymm : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have hS' : (lam⁻¹ • S).PosSemidef := by
    have := hS.smul (inv_nonneg.mpr hlam.le)
    simpa [smul_smul, inv_mul_eq_div, mul_comm] using this
  have hconj : (Bᴴ * (lam⁻¹ • S) * B).PosSemidef :=
    hS'.conjTranspose_mul_mul_same B
  have hconj' : (B * (lam⁻¹ • S) * B).PosSemidef := by
    simpa [hBsymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hconj
  have heq : B * (lam⁻¹ • S) * B = lam⁻¹ • B - B * B := by
    have hS_eq : S = A - lam • (1 : Matrix n n ℝ) := by simp [A]
    rw [hS_eq]
    simp [smul_sub, mul_sub, sub_mul, smul_smul, hlam.ne', hBA, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  rwa [← heq]
