import Mathlib

open scoped Matrix
open Matrix

noncomputable def cplxMat {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ :=
  A.map (fun r : ℝ => (r : ℂ))

@[simp] lemma cplxMat_zero {m n : Type*} : cplxMat (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp [cplxMat]

@[simp] lemma cplxMat_one {n : Type*} [DecidableEq n] :
    cplxMat (1 : Matrix n n ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [cplxMat, Matrix.one_apply, h]

@[simp] lemma cplxMat_add {m n : Type*} (A B : Matrix m n ℝ) :
    cplxMat (A + B) = cplxMat A + cplxMat B := by
  ext i j; simp [cplxMat]

@[simp] lemma cplxMat_sub {m n : Type*} (A B : Matrix m n ℝ) :
    cplxMat (A - B) = cplxMat A - cplxMat B := by
  ext i j; simp [cplxMat]

@[simp] lemma cplxMat_smul {m n : Type*} (r : ℝ) (A : Matrix m n ℝ) :
    cplxMat (r • A) = (r : ℂ) • cplxMat A := by
  ext i j; simp [cplxMat]

@[simp] lemma cplxMat_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    cplxMat (A * B) = cplxMat A * cplxMat B := by
  ext i j
  simp [cplxMat, Matrix.mul_apply]

@[simp] lemma cplxMat_transpose {m n : Type*} (A : Matrix m n ℝ) :
    cplxMat Aᵀ = (cplxMat A)ᵀ := by
  ext i j; simp [cplxMat]

@[simp] lemma cplxMat_trace {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (cplxMat A).trace = (A.trace : ℂ) := by
  simp [cplxMat, Matrix.trace]

@[simp] lemma cplxMat_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    cplxMat (diagonal d) = diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [cplxMat, Matrix.diagonal, h]

lemma cplxMat_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) [Invertible A] :
    cplxMat A⁻¹ = (cplxMat A)⁻¹ := by
  have h : cplxMat A * cplxMat A⁻¹ = 1 := by
    rw [← cplxMat_mul, Matrix.mul_inv_of_invertible]
    simp
  exact (Matrix.inv_eq_right_inv h).symm

lemma cplxMat_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hU : U * Uᵀ = 1) :
    cplxMat U * (cplxMat U)ᵀ = 1 := by
  rw [← cplxMat_transpose, ← cplxMat_mul, hU, cplxMat_one]

lemma cplxMat_orthogonal' {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hU : Uᵀ * U = 1) :
    (cplxMat U)ᵀ * cplxMat U = 1 := by
  rw [← cplxMat_transpose, ← cplxMat_mul, hU, cplxMat_one]

lemma complex_resolvent_eq {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) (z : ℂ) :
    let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
    let d : n → ℝ := hS.1.eigenvalues
    cplxMat S + z • (1 : Matrix n n ℂ) =
      cplxMat U * diagonal (fun i => (d i : ℂ) + z) * (cplxMat U)ᵀ := by
  classical
  let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hS.1.eigenvalues
  have hUstar : star (hS.1.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hSrep : S = U * diagonal d * Uᵀ := by
    have := hS.1.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, hUstar] using this
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hmap := congrArg cplxMat hSrep
  dsimp only
  rw [hmap]
  simp only [cplxMat_mul, cplxMat_diagonal, cplxMat_transpose, cplxMat_one]
  have hUc : cplxMat U * (cplxMat U)ᵀ = 1 := cplxMat_orthogonal U hU1
  have hz : cplxMat U * (z • (1 : Matrix n n ℂ)) * (cplxMat U)ᵀ = z • 1 := by
    simp [Matrix.mul_smul, Matrix.smul_mul, hUc]
  calc
    cplxMat U * diagonal (fun i => (d i : ℂ)) * (cplxMat U)ᵀ +
        z • (1 : Matrix n n ℂ)
      = cplxMat U * diagonal (fun i => (d i : ℂ)) * (cplxMat U)ᵀ +
        cplxMat U * (z • (1 : Matrix n n ℂ)) * (cplxMat U)ᵀ := by
          rw [hz]
    _ = cplxMat U * (diagonal (fun i => (d i : ℂ)) +
          z • (1 : Matrix n n ℂ)) * (cplxMat U)ᵀ := by
          simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = cplxMat U * diagonal (fun i => (d i : ℂ) + z) * (cplxMat U)ᵀ := by
          congr 2
          ext i j
          by_cases h : i = j <;> simp [Matrix.diagonal, h]

lemma trace_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (f : n → ℂ) :
    (M * diagonal f).trace = ∑ i, M i i * f i := by
  simp [Matrix.trace, Matrix.mul_diagonal]

lemma complex_resolvent_inv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) (z : ℂ) (hz : 0 < z.re) :
    let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
    let d : n → ℝ := hS.1.eigenvalues
    (cplxMat S + z • (1 : Matrix n n ℂ))⁻¹ =
      cplxMat U * diagonal (fun i => ((d i : ℂ) + z)⁻¹) * (cplxMat U)ᵀ := by
  classical
  let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hS.1.eigenvalues
  let D : Matrix n n ℂ := diagonal (fun i => (d i : ℂ) + z)
  let Dinv : Matrix n n ℂ := diagonal (fun i => ((d i : ℂ) + z)⁻¹)
  have hUstar : star (hS.1.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hU2 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hUc1 : cplxMat U * (cplxMat U)ᵀ = 1 := cplxMat_orthogonal U hU1
  have hUc2 : (cplxMat U)ᵀ * cplxMat U = 1 := cplxMat_orthogonal' U hU2
  have hDinv : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Dinv, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hne : (d i : ℂ) + z ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        have hd : 0 ≤ d i := hS.eigenvalues_nonneg i
        simp [Complex.add_re] at hre
        linarith
      exact inv_mul_cancel₀ hne
    · simp [D, Dinv, Matrix.diagonal, Matrix.one_apply, hij]
  have hA : cplxMat S + z • (1 : Matrix n n ℂ) = cplxMat U * D * (cplxMat U)ᵀ := by
    simpa [D, U, d] using complex_resolvent_eq S hS z
  apply Matrix.inv_eq_left_inv
  rw [hA]
  calc
    (cplxMat U * Dinv * (cplxMat U)ᵀ) * (cplxMat U * D * (cplxMat U)ᵀ)
        = cplxMat U * Dinv * ((cplxMat U)ᵀ * cplxMat U) * D * (cplxMat U)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = cplxMat U * Dinv * D * (cplxMat U)ᵀ := by rw [hUc2]; simp
    _ = cplxMat U * (cplxMat U)ᵀ := by
          rw [show cplxMat U * Dinv * D * (cplxMat U)ᵀ =
              cplxMat U * (Dinv * D) * (cplxMat U)ᵀ by simp [Matrix.mul_assoc]]
          rw [hDinv]; simp
    _ = 1 := hUc1

lemma trace_resolvent_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (hS : S.PosSemidef) (z : ℂ) (hz : 0 < z.re) :
    let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
    let d : n → ℝ := hS.1.eigenvalues
    (cplxMat A * (cplxMat S + z • (1 : Matrix n n ℂ))⁻¹).trace =
      ∑ i, (((cplxMat U)ᵀ * cplxMat A * cplxMat U) i i) * ((d i : ℂ) + z)⁻¹ := by
  classical
  let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hS.1.eigenvalues
  have hUstar : star (hS.1.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hU2 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hUc2 : (cplxMat U)ᵀ * cplxMat U = 1 := cplxMat_orthogonal' U hU2
  have hinv := complex_resolvent_inv S hS z hz
  dsimp only
  rw [show (cplxMat S + z • (1 : Matrix n n ℂ))⁻¹ =
      cplxMat U * diagonal (fun i => ((d i : ℂ) + z)⁻¹) * (cplxMat U)ᵀ by
    simpa [U, d] using hinv]
  have hcyc : (cplxMat A * (cplxMat U * diagonal (fun i => ((d i : ℂ) + z)⁻¹) *
      (cplxMat U)ᵀ)).trace =
      (((cplxMat U)ᵀ * cplxMat A * cplxMat U) *
        diagonal (fun i => ((d i : ℂ) + z)⁻¹)).trace := by
    calc
      (cplxMat A * (cplxMat U * diagonal (fun i => ((d i : ℂ) + z)⁻¹) *
          (cplxMat U)ᵀ)).trace
          = ((cplxMat A * cplxMat U * diagonal (fun i => ((d i : ℂ) + z)⁻¹)) *
              (cplxMat U)ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = ((cplxMat U)ᵀ *
              (cplxMat A * cplxMat U * diagonal (fun i => ((d i : ℂ) + z)⁻¹))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((cplxMat U)ᵀ * cplxMat A * cplxMat U) *
              diagonal (fun i => ((d i : ℂ) + z)⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hcyc]
  rw [trace_mul_diagonal]

lemma diag_conj_real {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (i : n) :
    (((cplxMat U)ᵀ * cplxMat A * cplxMat U) i i) =
      ((∑ a : n, U a i * ∑ b : n, A a b * U b i : ℝ) : ℂ) := by
  have h : (((cplxMat U)ᵀ * cplxMat A * cplxMat U) i i) =
      ∑ b : n, ∑ a : n, (U a i : ℂ) * (A a b : ℂ) * (U b i : ℂ) := by
    simp [cplxMat, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [h]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma diag_conj_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (hA : A.PosSemidef) (i : n) :
    0 ≤ (∑ a : n, U a i * ∑ b : n, A a b * U b i) := by
  let v : n → ℝ := fun a => U a i
  have hv : (∑ a : n, U a i * ∑ b : n, A a b * U b i) =
      star v ⬝ᵥ (A *ᵥ v) := by
    simp [v, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hv]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v

lemma sum_diag_conj_real {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (hU : U * Uᵀ = 1) :
    (∑ i : n, ∑ a : n, U a i * ∑ b : n, A a b * U b i) = A.trace := by
  classical
  have h1 : (∑ i : n, ∑ a : n, U a i * ∑ b : n, A a b * U b i) =
      ∑ a : n, ∑ b : n, A a b * (∑ i : n, U a i * U b i) := by
    calc
      (∑ i : n, ∑ a : n, U a i * ∑ b : n, A a b * U b i)
          = ∑ i : n, ∑ a : n, ∑ b : n, U a i * (A a b * U b i) := by
            simp [Finset.mul_sum]
      _ = ∑ a : n, ∑ i : n, ∑ b : n, U a i * (A a b * U b i) := by
            rw [Finset.sum_comm]
      _ = ∑ a : n, ∑ b : n, ∑ i : n, U a i * (A a b * U b i) := by
            congr 1; ext a; rw [Finset.sum_comm]
      _ = ∑ a : n, ∑ b : n, A a b * (∑ i : n, U a i * U b i) := by
            congr 1; ext a; congr 1; ext b
            have hstep : (∑ i : n, U a i * (A a b * U b i)) =
                ∑ i : n, A a b * (U a i * U b i) := by
              congr 1; ext i; ring
            rw [hstep, ← Finset.mul_sum]
  have hUU : ∀ a b : n, (∑ i : n, U a i * U b i) = (U * Uᵀ) a b := by
    intro a b; simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [h1]
  calc
    (∑ a : n, ∑ b : n, A a b * (∑ i : n, U a i * U b i))
        = ∑ a : n, ∑ b : n, A a b * (U * Uᵀ) a b := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [hUU]
    _ = ∑ a : n, ∑ b : n, A a b * (1 : Matrix n n ℝ) a b := by rw [hU]
    _ = A.trace := by simp [Matrix.trace, Matrix.one_apply]

lemma norm_trace_resolvent_le {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (z : ℂ) (hz : 0 < z.re) :
    ‖(cplxMat A * (cplxMat S + z • (1 : Matrix n n ℂ))⁻¹).trace‖ ≤
      A.trace / z.re := by
  classical
  let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hS.1.eigenvalues
  have hUstar : star (hS.1.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have htr := trace_resolvent_eq_sum A S hS z hz
  have htr' : (cplxMat A * (cplxMat S + z • (1 : Matrix n n ℂ))⁻¹).trace =
      ∑ i : n, (((cplxMat U)ᵀ * cplxMat A * cplxMat U) i i) *
        ((d i : ℂ) + z)⁻¹ := by
    simpa [U, d] using htr
  rw [htr']
  let r : n → ℝ := fun i => ∑ a : n, U a i * ∑ b : n, A a b * U b i
  have hdiag : ∀ i : n, (((cplxMat U)ᵀ * cplxMat A * cplxMat U) i i) = (r i : ℂ) := by
    intro i; simpa [r] using diag_conj_real U A i
  have hr_nonneg : ∀ i : n, 0 ≤ r i := by
    intro i; exact diag_conj_nonneg U A hA i
  have hterm : ∀ i : n,
      ‖(r i : ℂ) * ((d i : ℂ) + z)⁻¹‖ ≤ r i * z.re⁻¹ := by
    intro i
    have hri : 0 ≤ r i := hr_nonneg i
    have hdi : 0 ≤ d i := hS.eigenvalues_nonneg i
    have hw_re : z.re ≤ ((d i : ℂ) + z).re := by
      simp [Complex.add_re, hdi]
    have hw_abs : z.re ≤ ‖(d i : ℂ) + z‖ := by
      have := Complex.abs_re_le_norm ((d i : ℂ) + z)
      have hre_nonneg : 0 ≤ ((d i : ℂ) + z).re := by linarith
      rw [abs_of_nonneg hre_nonneg] at this
      linarith
    have hinv_norm : ‖(((d i : ℂ) + z)⁻¹)‖ ≤ z.re⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hz hw_abs
    calc
      ‖(r i : ℂ) * ((d i : ℂ) + z)⁻¹‖
          = ‖(r i : ℂ)‖ * ‖((d i : ℂ) + z)⁻¹‖ := norm_mul _ _
      _ = r i * ‖((d i : ℂ) + z)⁻¹‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hri]
      _ ≤ r i * z.re⁻¹ := mul_le_mul_of_nonneg_left hinv_norm hri
  calc
    ‖∑ i : n, (((cplxMat U)ᵀ * cplxMat A * cplxMat U) i i) *
        ((d i : ℂ) + z)⁻¹‖
        = ‖∑ i : n, (r i : ℂ) * ((d i : ℂ) + z)⁻¹‖ := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [hdiag i]
    _ ≤ ∑ i : n, ‖(r i : ℂ) * ((d i : ℂ) + z)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, r i * z.re⁻¹ := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (∑ i : n, r i) * z.re⁻¹ := by rw [Finset.sum_mul]
    _ = A.trace / z.re := by
          rw [sum_diag_conj_real U A hU1]
          ring

lemma complex_resolvent_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) (z : ℂ) (hz : 0 < z.re) :
    IsUnit (cplxMat S + z • (1 : Matrix n n ℂ)) := by
  classical
  let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hS.1.eigenvalues
  let D : Matrix n n ℂ := diagonal (fun i => (d i : ℂ) + z)
  let Dinv : Matrix n n ℂ := diagonal (fun i => ((d i : ℂ) + z)⁻¹)
  have hUstar : star (hS.1.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hU2 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hUc1 : cplxMat U * (cplxMat U)ᵀ = 1 := cplxMat_orthogonal U hU1
  have hUc2 : (cplxMat U)ᵀ * cplxMat U = 1 := cplxMat_orthogonal' U hU2
  have hDinv : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Dinv, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hne : (d i : ℂ) + z ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        have hd : 0 ≤ d i := hS.eigenvalues_nonneg i
        simp [Complex.add_re] at hre
        linarith
      exact inv_mul_cancel₀ hne
    · simp [D, Dinv, Matrix.diagonal, hij]
  have hA : cplxMat S + z • (1 : Matrix n n ℂ) = cplxMat U * D * (cplxMat U)ᵀ := by
    simpa [D, U, d] using complex_resolvent_eq S hS z
  let E : Matrix n n ℂ := cplxMat U * Dinv * (cplxMat U)ᵀ
  have hEA : E * (cplxMat S + z • (1 : Matrix n n ℂ)) = 1 := by
    rw [hA]
    calc
      (cplxMat U * Dinv * (cplxMat U)ᵀ) * (cplxMat U * D * (cplxMat U)ᵀ)
          = cplxMat U * Dinv * ((cplxMat U)ᵀ * cplxMat U) * D * (cplxMat U)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = cplxMat U * Dinv * D * (cplxMat U)ᵀ := by rw [hUc2]; simp
      _ = cplxMat U * (cplxMat U)ᵀ := by
            rw [show cplxMat U * Dinv * D * (cplxMat U)ᵀ =
                cplxMat U * (Dinv * D) * (cplxMat U)ᵀ by simp [Matrix.mul_assoc]]
            rw [hDinv]; simp
      _ = 1 := hUc1
  exact isUnit_iff_exists_inv'.mpr ⟨E, hEA⟩

lemma hasDerivAt_trace_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (hS : S.PosSemidef) (z : ℂ) (hz : 0 < z.re) :
    let B : Matrix n n ℂ := (cplxMat S + z • (1 : Matrix n n ℂ))⁻¹
    HasDerivAt (fun w : ℂ => (cplxMat A * (cplxMat S + w • (1 : Matrix n n ℂ))⁻¹).trace)
      (-(cplxMat A * (B * B)).trace) z := by
  classical
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  letI : HasSummableGeomSeries (Matrix n n ℂ) := inferInstance
  let M : ℂ → Matrix n n ℂ := fun w => cplxMat S + w • (1 : Matrix n n ℂ)
  let A0 : Matrix n n ℂ := M z
  let B : Matrix n n ℂ := A0⁻¹
  have hUnit : IsUnit A0 := by
    simpa [A0, M] using complex_resolvent_isUnit S hS z hz
  let u : (Matrix n n ℂ)ˣ := hUnit.unit
  have hu : (u : Matrix n n ℂ) = A0 := by
    simpa [u] using hUnit.unit_spec
  have hu_inv : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = B := by
    calc
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
          = Ring.inverse (u : Matrix n n ℂ) := (Ring.inverse_unit u).symm
      _ = Ring.inverse A0 := by rw [hu]
      _ = A0⁻¹ := (Matrix.nonsing_inv_eq_ringInverse A0).symm
      _ = B := rfl
  have hlin : HasDerivAt M (1 : Matrix n n ℂ) z := by
    have hsm : HasDerivAt (fun w : ℂ => w • (1 : Matrix n n ℂ)) (1 : Matrix n n ℂ) z := by
      simpa using (hasDerivAt_id z).smul_const (1 : Matrix n n ℂ)
    have h0 := (hasDerivAt_const z (cplxMat S)).add hsm
    change HasDerivAt (fun w : ℂ => cplxMat S + w • (1 : Matrix n n ℂ)) 1 z
    simpa only [Pi.add_apply, zero_add] using h0
  have hderRingF : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix n n ℂ) B B) A0 := by
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℂ) u
    rw [hu, hu_inv] at h0
    exact h0
  have hcomp := hderRingF.comp_hasDerivAt z hlin
  have hderRing : HasDerivAt (fun w : ℂ => Ring.inverse (M w)) (-(B * B)) z := by
    simpa [M, ContinuousLinearMap.mulLeftRight_apply] using hcomp
  have hderInv : HasDerivAt (fun w : ℂ => (M w)⁻¹) (-(B * B)) z := by
    simpa [Matrix.nonsing_inv_eq_ringInverse] using hderRing
  have hmul : HasDerivAt (fun w : ℂ => cplxMat A * (M w)⁻¹)
      (cplxMat A * (-(B * B))) z := hderInv.const_mul (cplxMat A)
  let trCLM : Matrix n n ℂ →L[ℂ] ℂ :=
    (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
  have htrace := (trCLM.hasFDerivAt).comp_hasDerivAt z hmul
  have htrace' : HasDerivAt (fun w : ℂ => (cplxMat A * (M w)⁻¹).trace)
      (trCLM (cplxMat A * (-(B * B)))) z := by
    simpa [trCLM, Matrix.traceLinearMap_apply, Function.comp_def] using htrace
  have hval : trCLM (cplxMat A * (-(B * B))) = -(cplxMat A * (B * B)).trace := by
    simp [trCLM, Matrix.traceLinearMap_apply]
  rw [hval] at htrace'
  simpa [M, B] using htrace'

lemma real_resolvent_inv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) (lam : ℝ) (hlam : 0 < lam) :
    let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
    let d : n → ℝ := hS.1.eigenvalues
    (S + lam • (1 : Matrix n n ℝ))⁻¹ =
      U * diagonal (fun i => (d i + lam)⁻¹) * Uᵀ := by
  classical
  let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hS.1.eigenvalues
  let D : Matrix n n ℝ := diagonal (fun i => d i + lam)
  let Dinv : Matrix n n ℝ := diagonal (fun i => (d i + lam)⁻¹)
  have hUstar : star (hS.1.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hU2 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hDinv : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hd : 0 ≤ d i := hS.eigenvalues_nonneg i
      have hne : d i + lam ≠ 0 := by linarith
      exact inv_mul_cancel₀ hne
    · simp [Matrix.diagonal, hij]
  have hSrep : S = U * diagonal d * Uᵀ := by
    have := hS.1.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, hUstar] using this
  have hD : D = diagonal d + lam • (1 : Matrix n n ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [D, Matrix.diagonal, Matrix.one_apply, hij]
  have hA : S + lam • (1 : Matrix n n ℝ) = U * D * Uᵀ := by
    calc
      S + lam • (1 : Matrix n n ℝ)
          = U * diagonal d * Uᵀ + lam • (1 : Matrix n n ℝ) := by rw [hSrep]
      _ = U * diagonal d * Uᵀ + U * (lam • (1 : Matrix n n ℝ)) * Uᵀ := by
            have hz : U * (lam • (1 : Matrix n n ℝ)) * Uᵀ = lam • 1 := by
              simp [Matrix.mul_smul, Matrix.smul_mul, hU1]
            rw [hz]
      _ = U * (diagonal d + lam • (1 : Matrix n n ℝ)) * Uᵀ := by
            simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = U * D * Uᵀ := by rw [hD]
  apply Matrix.inv_eq_left_inv
  rw [hA]
  calc
    (U * Dinv * Uᵀ) * (U * D * Uᵀ)
        = U * Dinv * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Dinv * D * Uᵀ := by rw [hU2]; simp
    _ = U * Uᵀ := by
          rw [show U * Dinv * D * Uᵀ = U * (Dinv * D) * Uᵀ by simp [Matrix.mul_assoc]]
          rw [hDinv]; simp
    _ = 1 := hU1

lemma diag_conj_real_real {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (i : n) :
    (Uᵀ * A * U) i i = ∑ a : n, U a i * ∑ b : n, A a b * U b i := by
  have h : (Uᵀ * A * U) i i = ∑ b : n, ∑ a : n, U a i * A a b * U b i := by
    simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma diag_conj_nonneg_real {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (hA : A.PosSemidef) (i : n) :
    0 ≤ (Uᵀ * A * U) i i := by
  rw [diag_conj_real_real]
  let v : n → ℝ := fun a => U a i
  have hv : (∑ a : n, U a i * ∑ b : n, A a b * U b i) =
      star v ⬝ᵥ (A *ᵥ v) := by
    simp [v, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hv]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v

lemma trace_mul_diagonal_real {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (f : n → ℝ) :
    (M * diagonal f).trace = ∑ i, M i i * f i := by
  simp [Matrix.trace, Matrix.mul_diagonal]

lemma conj_pow_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (U D : Matrix n n ℝ) (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) (k : ℕ) :
    (U * D * Uᵀ) ^ k = U * (D ^ k) * Uᵀ := by
  induction k with
  | zero =>
      simp only [pow_zero, Matrix.mul_one]
      rw [hU1]
  | succ k ih =>
      rw [pow_succ, ih]
      calc
        (U * D ^ k * Uᵀ) * (U * D * Uᵀ)
            = U * D ^ k * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ k * D) * Uᵀ := by
              rw [hU2]; simp [Matrix.mul_assoc]
        _ = U * D ^ (k + 1) * Uᵀ := by rw [pow_succ]

lemma trace_mul_resolvent_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (hA : A.PosSemidef) (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (A * ((S + lam • (1 : Matrix n n ℝ))⁻¹) ^ k).trace ≤
      A.trace * (lam⁻¹) ^ k := by
  classical
  let U : Matrix n n ℝ := (hS.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := hS.1.eigenvalues
  let Dinv : Matrix n n ℝ := diagonal (fun i => (d i + lam)⁻¹)
  have hUstar : star (hS.1.eigenvectorUnitary : Matrix n n ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hU2 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hB : (S + lam • (1 : Matrix n n ℝ))⁻¹ = U * Dinv * Uᵀ := by
    simpa [U, d, Dinv] using real_resolvent_inv S hS lam hlam
  have hBpow : ((S + lam • (1 : Matrix n n ℝ))⁻¹) ^ k = U * (Dinv ^ k) * Uᵀ := by
    rw [hB]
    exact conj_pow_of_orthogonal U Dinv hU1 hU2 k
  have hDpow : Dinv ^ k = diagonal (fun i => ((d i + lam)⁻¹) ^ k) := by
    simpa only [Dinv, Pi.pow_apply] using
      (Matrix.diagonal_pow (fun i => (d i + lam)⁻¹) k)
  have htr : (A * ((S + lam • (1 : Matrix n n ℝ))⁻¹) ^ k).trace =
      ∑ i : n, (Uᵀ * A * U) i i * ((d i + lam)⁻¹) ^ k := by
    rw [hBpow, hDpow]
    have hcyc : (A * (U * diagonal (fun i => ((d i + lam)⁻¹) ^ k) * Uᵀ)).trace =
        ((Uᵀ * A * U) * diagonal (fun i => ((d i + lam)⁻¹) ^ k)).trace := by
      calc
        (A * (U * diagonal (fun i => ((d i + lam)⁻¹) ^ k) * Uᵀ)).trace
            = ((A * U * diagonal (fun i => ((d i + lam)⁻¹) ^ k)) * Uᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Uᵀ * (A * U * diagonal (fun i => ((d i + lam)⁻¹) ^ k))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((Uᵀ * A * U) * diagonal (fun i => ((d i + lam)⁻¹) ^ k)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, trace_mul_diagonal_real]
  rw [htr]
  have hdiag_nonneg : ∀ i : n, 0 ≤ (Uᵀ * A * U) i i :=
    fun i => diag_conj_nonneg_real U A hA i
  have hpow_le : ∀ i : n, ((d i + lam)⁻¹) ^ k ≤ (lam⁻¹) ^ k := by
    intro i
    have hd : 0 ≤ d i := hS.eigenvalues_nonneg i
    have hpos : 0 < d i + lam := by linarith
    have hinv : (d i + lam)⁻¹ ≤ lam⁻¹ := by
      exact inv_anti₀ hlam (by linarith)
    exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv k
  calc
    (∑ i : n, (Uᵀ * A * U) i i * ((d i + lam)⁻¹) ^ k)
        ≤ ∑ i : n, (Uᵀ * A * U) i i * (lam⁻¹) ^ k :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (hpow_le i) (hdiag_nonneg i))
    _ = (∑ i : n, (Uᵀ * A * U) i i) * (lam⁻¹) ^ k := by rw [Finset.sum_mul]
    _ = A.trace * (lam⁻¹) ^ k := by
          have hsum : (∑ i : n, (Uᵀ * A * U) i i) = A.trace := by
            have h := sum_diag_conj_real U A hU1
            simpa [diag_conj_real_real] using h
          rw [hsum]

lemma real_resolvent_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (S + lam • (1 : Matrix n n ℝ)) := by
  have h1 : (lam • (1 : Matrix n n ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hlam
  have hpos : (S + lam • (1 : Matrix n n ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hS h1
  exact hpos.isUnit

lemma hasDerivAt_trace_resolvent_real {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let B : Matrix n n ℝ := (S + lam • (1 : Matrix n n ℝ))⁻¹
    HasDerivAt (fun t : ℝ => (A * (S + t • (1 : Matrix n n ℝ))⁻¹).trace)
      (-(A * (B * B)).trace) lam := by
  classical
  letI : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  letI : HasSummableGeomSeries (Matrix n n ℝ) := inferInstance
  let M : ℝ → Matrix n n ℝ := fun t => S + t • (1 : Matrix n n ℝ)
  let A0 : Matrix n n ℝ := M lam
  let B : Matrix n n ℝ := A0⁻¹
  have hUnit : IsUnit A0 := by
    simpa [A0, M] using real_resolvent_isUnit S hS hlam
  let u : (Matrix n n ℝ)ˣ := hUnit.unit
  have hu : (u : Matrix n n ℝ) = A0 := by
    simpa [u] using hUnit.unit_spec
  have hu_inv : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = B := by
    calc
      ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ)
          = Ring.inverse (u : Matrix n n ℝ) := (Ring.inverse_unit u).symm
      _ = Ring.inverse A0 := by rw [hu]
      _ = A0⁻¹ := (Matrix.nonsing_inv_eq_ringInverse A0).symm
      _ = B := rfl
  have hlin : HasDerivAt M (1 : Matrix n n ℝ) lam := by
    have hsm : HasDerivAt (fun t : ℝ => t • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ) lam := by
      simpa using (hasDerivAt_id lam).smul_const (1 : Matrix n n ℝ)
    have h0 := (hasDerivAt_const lam S).add hsm
    change HasDerivAt (fun t : ℝ => S + t • (1 : Matrix n n ℝ)) 1 lam
    simpa only [Pi.add_apply, zero_add] using h0
  have hderRingF : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) B B) A0 := by
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu, hu_inv] at h0
    exact h0
  have hcomp := hderRingF.comp_hasDerivAt lam hlin
  have hderRing : HasDerivAt (fun t : ℝ => Ring.inverse (M t)) (-(B * B)) lam := by
    simpa [M, ContinuousLinearMap.mulLeftRight_apply] using hcomp
  have hderInv : HasDerivAt (fun t : ℝ => (M t)⁻¹) (-(B * B)) lam := by
    simpa [Matrix.nonsing_inv_eq_ringInverse] using hderRing
  have hmul : HasDerivAt (fun t : ℝ => A * (M t)⁻¹) (A * (-(B * B))) lam :=
    hderInv.const_mul A
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  have htrace := (trCLM.hasFDerivAt).comp_hasDerivAt lam hmul
  have htrace' : HasDerivAt (fun t : ℝ => (A * (M t)⁻¹).trace)
      (trCLM (A * (-(B * B)))) lam := by
    simpa [trCLM, Matrix.traceLinearMap_apply, Function.comp_def] using htrace
  have hval : trCLM (A * (-(B * B))) = -(A * (B * B)).trace := by
    simp [trCLM, Matrix.traceLinearMap_apply]
  rw [hval] at htrace'
  simpa [M, B] using htrace'

lemma hasDerivAt_trace_resolvent_sq_real {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let B : Matrix n n ℝ := (S + lam • (1 : Matrix n n ℝ))⁻¹
    HasDerivAt (fun t : ℝ => (A * ((S + t • (1 : Matrix n n ℝ))⁻¹) ^ 2).trace)
      (-(2 * (A * (B * B * B)).trace)) lam := by
  classical
  let B : Matrix n n ℝ := (S + lam • (1 : Matrix n n ℝ))⁻¹
  have hB := hasDerivAt_trace_resolvent_real A S hS hlam
  -- Prove derivative of B^2 using the inverse derivative directly.
  letI : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  letI : HasSummableGeomSeries (Matrix n n ℝ) := inferInstance
  let M : ℝ → Matrix n n ℝ := fun t => S + t • (1 : Matrix n n ℝ)
  let A0 : Matrix n n ℝ := M lam
  have hUnit : IsUnit A0 := by
    simpa [A0, M] using real_resolvent_isUnit S hS hlam
  let u : (Matrix n n ℝ)ˣ := hUnit.unit
  have hu : (u : Matrix n n ℝ) = A0 := by simpa [u] using hUnit.unit_spec
  have hu_inv : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = B := by
    calc
      ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ)
          = Ring.inverse (u : Matrix n n ℝ) := (Ring.inverse_unit u).symm
      _ = Ring.inverse A0 := by rw [hu]
      _ = A0⁻¹ := (Matrix.nonsing_inv_eq_ringInverse A0).symm
      _ = B := rfl
  have hlin : HasDerivAt M (1 : Matrix n n ℝ) lam := by
    have hsm : HasDerivAt (fun t : ℝ => t • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ) lam := by
      simpa using (hasDerivAt_id lam).smul_const (1 : Matrix n n ℝ)
    have h0 := (hasDerivAt_const lam S).add hsm
    change HasDerivAt (fun t : ℝ => S + t • (1 : Matrix n n ℝ)) 1 lam
    simpa only [Pi.add_apply, zero_add] using h0
  have hderRingF : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) B B) A0 := by
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu, hu_inv] at h0
    exact h0
  have hcomp := hderRingF.comp_hasDerivAt lam hlin
  have hderRing : HasDerivAt (fun t : ℝ => Ring.inverse (M t)) (-(B * B)) lam := by
    simpa [M, ContinuousLinearMap.mulLeftRight_apply] using hcomp
  have hderInv : HasDerivAt (fun t : ℝ => (M t)⁻¹) (-(B * B)) lam := by
    simpa [Matrix.nonsing_inv_eq_ringInverse] using hderRing
  have hsq : HasDerivAt (fun t : ℝ => (M t)⁻¹ * (M t)⁻¹)
      ((-(B * B)) * B + B * (-(B * B))) lam := hderInv.mul hderInv
  have hpow : (fun t : ℝ => (M t)⁻¹ * (M t)⁻¹) =
      (fun t : ℝ => ((M t)⁻¹) ^ 2) := by
    funext t; rw [pow_two]
  rw [hpow] at hsq
  have hmul : HasDerivAt (fun t : ℝ => A * ((M t)⁻¹) ^ 2)
      (A * ((-(B * B)) * B + B * (-(B * B)))) lam := hsq.const_mul A
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  have htrace := (trCLM.hasFDerivAt).comp_hasDerivAt lam hmul
  have htrace' : HasDerivAt (fun t : ℝ => (A * ((M t)⁻¹) ^ 2).trace)
      (trCLM (A * ((-(B * B)) * B + B * (-(B * B))))) lam := by
    simpa [trCLM, Matrix.traceLinearMap_apply, Function.comp_def] using htrace
  have hval : trCLM (A * ((-(B * B)) * B + B * (-(B * B)))) =
      -(2 * (A * (B * B * B)).trace) := by
    simp [trCLM, Matrix.traceLinearMap_apply, Matrix.mul_add, Matrix.mul_assoc]
    ring
  rw [hval] at htrace'
  simpa [M, B] using htrace'
