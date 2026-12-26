import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

open Filter Set MeasureTheory Matrix ProbabilityTheory
open scoped Topology Matrix BigOperators ENNReal NNReal

noncomputable section
namespace RidgeRMT

abbrev Sq (p : ℕ) := Matrix (Fin p) (Fin p) ℝ

def gram {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Sq p :=
  (n : ℝ)⁻¹ • (Xᵀ * X)

def companionGram {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Sq n :=
  gram Xᵀ

theorem gram_psd {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : (gram X).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (by positivity)
  simpa using Matrix.posSemidef_conjTranspose_mul_self X

section Spectral
variable {p : ℕ} {A : Sq p} (hA : A.PosSemidef)

def basisMatrix : Sq p := hA.isHermitian.eigenvectorUnitary

def diagonalInBasis (f : ℝ → ℝ) : Sq p :=
  basisMatrix hA * diagonal (f ∘ hA.isHermitian.eigenvalues) * (basisMatrix hA)ᵀ

theorem basis_left : (basisMatrix hA)ᵀ * basisMatrix hA = 1 := by
  simpa only [basisMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary

theorem basis_right : basisMatrix hA * (basisMatrix hA)ᵀ = 1 := by
  simpa only [basisMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary

theorem diagonalInBasis_mul (f g : ℝ → ℝ) :
    diagonalInBasis hA f * diagonalInBasis hA g = diagonalInBasis hA (fun x => f x * g x) := by
  unfold diagonalInBasis
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basisMatrix hA)ᵀ, basis_left, one_mul]
  rw [← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  rfl

theorem diagonalInBasis_one : diagonalInBasis hA (fun _ => 1) = 1 := by
  rw [diagonalInBasis, show ((fun _ : ℝ => (1 : ℝ)) ∘ hA.isHermitian.eigenvalues) = 1 from rfl,
    Matrix.diagonal_one', Matrix.mul_one, basis_right]

theorem diagonalInBasis_add (f g : ℝ → ℝ) :
    diagonalInBasis hA (fun x => f x + g x) = diagonalInBasis hA f + diagonalInBasis hA g := by
  unfold diagonalInBasis
  change basisMatrix hA * Matrix.diagonal (fun i =>
    (f ∘ hA.isHermitian.eigenvalues) i + (g ∘ hA.isHermitian.eigenvalues) i) * _ = _
  rw [← diagonal_add, Matrix.mul_add, Matrix.add_mul]

theorem diagonalInBasis_smul (c : ℝ) (f : ℝ → ℝ) :
    diagonalInBasis hA (fun x => c * f x) = c • diagonalInBasis hA f := by
  unfold diagonalInBasis
  change basisMatrix hA * Matrix.diagonal (c • (f ∘ hA.isHermitian.eigenvalues)) * _ = _
  rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem diagonalInBasis_id : diagonalInBasis hA id = A := by
  conv_rhs => rw [hA.isHermitian.spectral_theorem]
  simp [diagonalInBasis, basisMatrix, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem diagonalInBasis_transpose (f : ℝ → ℝ) :
    (diagonalInBasis hA f)ᵀ = diagonalInBasis hA f := by
  simp [diagonalInBasis, Matrix.transpose_mul, Matrix.mul_assoc]

theorem diagonalInBasis_congr {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.isHermitian.eigenvalues i) = g (hA.isHermitian.eigenvalues i)) :
    diagonalInBasis hA f = diagonalInBasis hA g := by
  have : f ∘ hA.isHermitian.eigenvalues = g ∘ hA.isHermitian.eigenvalues := funext h
  simp only [diagonalInBasis, this]

def resolvent (A : Sq p) (lam : ℝ) : Sq p := (A + lam • 1)⁻¹

theorem resolvent_eq_diagonalInBasis {lam : ℝ} (hlam : 0 < lam) :
    resolvent A lam = diagonalInBasis hA (fun t => (t + lam)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have hshift : A + lam • 1 = diagonalInBasis hA (fun t => t + lam) := by
    rw [show (fun t : ℝ => t + lam) = fun t => id t + lam * 1 by ext t; simp,
      diagonalInBasis_add, diagonalInBasis_smul, diagonalInBasis_id, diagonalInBasis_one]
  rw [hshift, diagonalInBasis_mul, ← diagonalInBasis_one hA]
  apply diagonalInBasis_congr
  intro i
  exact mul_inv_cancel₀ (by have := hA.eigenvalues_nonneg i; positivity)

def spectralWeight (Sigma : Sq p) (i : Fin p) : ℝ :=
  ((basisMatrix hA)ᵀ * Sigma * basisMatrix hA) i i

theorem spectralWeight_nonneg {Sigma : Sq p} (hSigma : Sigma.PosSemidef) (i : Fin p) :
    0 ≤ spectralWeight hA Sigma i := by
  exact (hSigma.conjTranspose_mul_mul_same (basisMatrix hA)).diag_nonneg (i := i)

theorem sum_spectralWeight (Sigma : Sq p) :
    ∑ i, spectralWeight hA Sigma i = Sigma.trace := by
  change (((basisMatrix hA)ᵀ * Sigma) * basisMatrix hA).trace = Sigma.trace
  rw [Matrix.trace_mul_cycle, basis_right, one_mul]

theorem trace_diagonalInBasis (Sigma : Sq p) (f : ℝ → ℝ) :
    (Sigma * diagonalInBasis hA f).trace =
      ∑ i, spectralWeight hA Sigma i * f (hA.isHermitian.eigenvalues i) := by
  unfold diagonalInBasis
  rw [← Matrix.mul_assoc Sigma, ← Matrix.mul_assoc Sigma, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc (basisMatrix hA)ᵀ]
  simp only [spectralWeight, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Function.comp_apply, Matrix.mul_assoc]

end Spectral

section TraceFunctions
variable {p : ℕ} {A : Sq p} (hA : A.PosSemidef) (Sigma : Sq p)

def tracePower (k : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ)⁻¹ * ∑ i, spectralWeight hA Sigma i * (hA.isHermitian.eigenvalues i + s)⁻¹ ^ k

def complexTrace (z : ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ i, (spectralWeight hA Sigma i : ℂ) *
    ((hA.isHermitian.eigenvalues i : ℂ) + z)⁻¹

theorem tracePower_one {s : ℝ} (hs : 0 < s) :
    tracePower hA Sigma 1 s = (p : ℝ)⁻¹ * (Sigma * resolvent A s).trace := by
  rw [resolvent_eq_diagonalInBasis hA hs, trace_diagonalInBasis]
  simp [tracePower]

theorem tracePower_two {s : ℝ} (hs : 0 < s) :
    tracePower hA Sigma 2 s = (p : ℝ)⁻¹ * (Sigma * resolvent A s ^ 2).trace := by
  rw [resolvent_eq_diagonalInBasis hA hs, pow_two, diagonalInBasis_mul, trace_diagonalInBasis]
  simp [tracePower, pow_two]

theorem complexTrace_real (s : ℝ) :
    complexTrace hA Sigma s = (tracePower hA Sigma 1 s : ℂ) := by
  simp [complexTrace, tracePower]

theorem norm_inv_shift_le {t b : ℝ} (ht : 0 ≤ t) {z : ℂ} (hb : 0 < b) (hz : b ≤ z.re) :
    ‖((t : ℂ) + z)⁻¹‖ ≤ b⁻¹ := by
  have h : b ≤ ‖(t : ℂ) + z‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp
    linarith
  rw [norm_inv]
  exact inv_anti₀ hb h

theorem inv_shift_re_pos {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.re) :
    0 < (((t : ℂ) + z)⁻¹ : ℂ).re := by
  rw [Complex.inv_re, Complex.add_re, Complex.ofReal_re]
  have h : 0 < t + z.re := add_pos_of_nonneg_of_pos ht hz
  exact div_pos h (Complex.normSq_pos.mpr (by
    intro he
    have h' := congrArg Complex.re he
    simp at h'
    linarith))

/-- The denominator bound used in the right-half-plane form of the
Ledoit–Péché residual estimate. -/
theorem weighted_denominator_bound {z : ℂ} (hz : 0 < z.re)
    (hSigma : Sigma.PosSemidef) {g : ℝ} (hg : 0 ≤ g) :
    1 ≤ ‖1 + (g : ℂ) * complexTrace hA Sigma z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  have hre : 0 ≤ (complexTrace hA Sigma z).re := by
    rw [complexTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    apply mul_nonneg (by positivity)
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (spectralWeight_nonneg hA hSigma i)
      (inv_shift_re_pos (hA.eigenvalues_nonneg i) hz).le
  simpa only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, le_add_iff_nonneg_right]
    using mul_nonneg hg hre

theorem inv_shift_derivative {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun u : ℂ => ((t : ℂ) + u)⁻¹) (-(((t : ℂ) + z)⁻¹)^2) z := by
  have hne : (t : ℂ) + z ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  convert ((hasDerivAt_id z).const_add (t : ℂ)).inv hne using 1
  simp [inv_pow, div_eq_mul_inv]

theorem complexTrace_eq_trace {z : ℂ} (hz : 0 < z.re) :
    complexTrace hA Sigma z = (p : ℂ)⁻¹ *
      (Sigma.map Complex.ofRealHom * (A.map Complex.ofRealHom + z • 1)⁻¹).trace := by
  let U := (basisMatrix hA).map Complex.ofRealHom
  let V := (basisMatrix hA)ᵀ.map Complex.ofRealHom
  let t := fun i : Fin p => (hA.isHermitian.eigenvalues i : ℂ)
  have hUV : U * V = 1 := by
    simpa only [U, V, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] using congrArg (fun B : Sq p =>
        B.map Complex.ofRealHom) (basis_right hA)
  have hVU : V * U = 1 := by
    simpa only [U, V, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] using congrArg (fun B : Sq p =>
        B.map Complex.ofRealHom) (basis_left hA)
  have hA' : A.map Complex.ofRealHom = U * Matrix.diagonal t * V := by
    have h := congrArg (fun B : Sq p => B.map Complex.ofRealHom) (diagonalInBasis_id hA)
    symm
    simpa only [diagonalInBasis, U, V, t, Matrix.map_mul,
      Matrix.diagonal_map, map_zero, Function.comp_apply, id_eq, Complex.ofRealHom_eq_coe] using h
  have hshift : A.map Complex.ofRealHom + z • 1 = U * Matrix.diagonal (fun i => t i + z) * V := by
    have hzpart : z • (U * V) = U * (z • 1) * V := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [hA', ← hUV, hzpart, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  have hInv : (A.map Complex.ofRealHom + z • 1)⁻¹ =
      U * Matrix.diagonal (fun i => (t i + z)⁻¹) * V := by
    apply Matrix.inv_eq_right_inv
    rw [hshift]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, hVU, one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    have hd : (fun i => (t i + z) * (t i + z)⁻¹) = fun _ => (1 : ℂ) := by
      funext i
      apply mul_inv_cancel₀
      intro he
      have hr := congrArg Complex.re he
      simp [t] at hr
      have := hA.eigenvalues_nonneg i
      linarith
    rw [hd, Matrix.diagonal_one, Matrix.one_mul, hUV]
  rw [hInv]
  unfold complexTrace
  congr 1
  rw [← Matrix.mul_assoc (Sigma.map _), ← Matrix.mul_assoc (Sigma.map _), Matrix.trace_mul_comm,
    ← Matrix.mul_assoc V]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have h : V * (Sigma.map Complex.ofRealHom * U) =
      ((basisMatrix hA)ᵀ * (Sigma * basisMatrix hA)).map Complex.ofRealHom := by
    simp only [U, V, Matrix.map_mul]
  rw [h, Matrix.map_apply, ← Matrix.mul_assoc]
  rfl

theorem complexTrace_derivative {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (complexTrace hA Sigma)
      (-((p : ℂ)⁻¹ * ∑ i, (spectralWeight hA Sigma i : ℂ) *
        ((hA.isHermitian.eigenvalues i : ℂ) + z)⁻¹ ^ 2)) z := by
  unfold complexTrace
  have h := (HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin p))) =>
    (inv_shift_derivative (hA.eigenvalues_nonneg i) hz).const_mul
      (spectralWeight hA Sigma i : ℂ)).const_mul ((p : ℂ)⁻¹)
  simpa only [Finset.sum_apply, mul_neg, Finset.sum_neg_distrib] using h

theorem complexTrace_derivative_real {s : ℝ} (hs : 0 < s) :
    HasDerivAt (complexTrace hA Sigma) (-(tracePower hA Sigma 2 s : ℂ)) (s : ℂ) := by
  simpa [tracePower] using complexTrace_derivative hA Sigma (z := (s : ℂ)) (by simpa using hs)

theorem complexTrace_bound {b C : ℝ} (hb : 0 < b) (hSigma : Sigma.PosSemidef)
    (htrace : Sigma.trace ≤ p * C) (hp : 0 < p) {z : ℂ} (hz : b ≤ z.re) :
    ‖complexTrace hA Sigma z‖ ≤ C / b := by
  have hweights : ∀ i, 0 ≤ spectralWeight hA Sigma i := spectralWeight_nonneg hA hSigma
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hbound : ‖∑ i, (spectralWeight hA Sigma i : ℂ) *
      ((hA.isHermitian.eigenvalues i : ℂ) + z)⁻¹‖ ≤ Sigma.trace * b⁻¹ := by
    calc
      _ ≤ ∑ i, ‖(spectralWeight hA Sigma i : ℂ) *
            ((hA.isHermitian.eigenvalues i : ℂ) + z)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ i, spectralWeight hA Sigma i * b⁻¹ := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweights i)]
            exact mul_le_mul_of_nonneg_left (norm_inv_shift_le (hA.eigenvalues_nonneg i) hb hz)
              (hweights i)
      _ = _ := by rw [← Finset.sum_mul, sum_spectralWeight]
  simp only [complexTrace, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (p : ℝ)⁻¹ * (Sigma.trace * b⁻¹) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ((p * C) * b⁻¹) := by gcongr
    _ = C / b := by field_simp

end TraceFunctions


section PredictiveRisk

variable {Ω Ωtest Ωnoise : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Ωtest] [MeasurableSpace Ωnoise]
variable {I J : Type*} [Fintype I] [Fintype J]

def secondMoment (mu : Measure Ω) (u : Ω → I → ℝ) : Matrix I I ℝ :=
  fun i j => ∫ a, u a i * u a j ∂mu

theorem integral_quadratic (mu : Measure Ω) (u : Ω → I → ℝ)
    (hu : ∀ i, MemLp (fun a => u a i) 2 mu) (M : Matrix I I ℝ) :
    (∫ a, u a ⬝ᵥ (M *ᵥ u a) ∂mu) = ∑ i, ∑ j, M i j * secondMoment mu u i j := by
  have hh (i j : I) : Integrable (fun a => M i j * (u a i * u a j)) mu :=
    ((hu i).integrable_mul (hu j)).const_mul _
  have hpoint (a : Ω) :
      u a ⬝ᵥ (M *ᵥ u a) = ∑ i, ∑ j, M i j * (u a i * u a j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hpoint]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hh i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hh i j)]
  simp [secondMoment, integral_const_mul]

theorem integral_quadratic_trace (mu : Measure Ω) (u : Ω → I → ℝ)
    (hu : ∀ i, MemLp (fun a => u a i) 2 mu)
    (M : Matrix I I ℝ) :
    (∫ a, u a ⬝ᵥ (M *ᵥ u a) ∂mu) = (M * (secondMoment mu u)ᵀ).trace := by
  rw [integral_quadratic mu u hu M]
  rfl

omit [Fintype J] in
theorem secondMoment_mulVec (mu : Measure Ω) (u : Ω → I → ℝ)
    (hu : ∀ i, MemLp (fun a => u a i) 2 mu) (B : Matrix J I ℝ) :
    secondMoment mu (fun a => B *ᵥ u a) = B * secondMoment mu u * Bᵀ := by
  ext i j
  simp only [secondMoment, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have hh (k l : I) : Integrable (fun a => (B i k * u a k) * (B j l * u a l)) mu :=
    ((hu k).const_mul _).integrable_mul ((hu l).const_mul _)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ fun l _ => hh k l)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_finset_sum _ (fun k _ => hh l k)]
  apply Finset.sum_congr rfl
  intro k _
  have hpoint : (fun a => (B i l * u a l) * (B j k * u a k)) =
      fun a => (B i l * B j k) * (u a l * u a k) := by ext a; ring
  rw [hpoint, integral_const_mul]
  ring

omit [Fintype J] in
theorem memLp_mulVec (mu : Measure Ω) (u : Ω → I → ℝ)
    (hu : ∀ i, MemLp (fun a => u a i) 2 mu) (B : Matrix J I ℝ) (j : J) :
    MemLp (fun a => (B *ᵥ u a) j) 2 mu := by
  exact memLp_finset_sum _ fun i _ => (hu i).const_mul _

theorem test_mse (muX : Measure Ωtest) (muE : Measure Ωnoise)
    [IsProbabilityMeasure muX] [IsProbabilityMeasure muE]
    (x : Ωtest → I → ℝ) (e : Ωnoise → ℝ)
    (hx : ∀ i, MemLp (fun a => x a i) 2 muX)
    (he : MemLp e 2 muE)
    (he0 : ∫ a, e a ∂muE = 0)
    (he2 : ∫ a, e a ^ 2 ∂muE = 1)
    (d : I → ℝ) :
    (∫ a, (∫ b, (x a ⬝ᵥ d - e b)^2 ∂muE) ∂muX) =
      1 + d ⬝ᵥ (secondMoment muX x *ᵥ d) := by
  have hinner (a : Ωtest) : (∫ b, (x a ⬝ᵥ d - e b)^2 ∂muE) = 1 + (x a ⬝ᵥ d)^2 := by
    have ha : Integrable e muE := he.integrable (by norm_num)
    have heSq : Integrable (fun b => e b ^ 2) muE := by
      simpa [pow_two] using he.integrable_mul he
    have hexp (b : Ωnoise) : (x a ⬝ᵥ d - e b)^2 =
        ((x a ⬝ᵥ d)^2 - (2 * (x a ⬝ᵥ d)) * e b) + e b^2 := by ring
    simp_rw [hexp]
    rw [integral_add (f := fun b => (x a ⬝ᵥ d)^2 - (2 * (x a ⬝ᵥ d)) * e b)
      ((integrable_const _).sub (ha.const_mul _)) heSq,
      integral_sub (f := fun _ => (x a ⬝ᵥ d)^2) (g := fun b => (2 * (x a ⬝ᵥ d)) * e b)
      (integrable_const _) (ha.const_mul _), integral_const_mul, he0, he2]
    simp [add_comm]
  simp_rw [hinner]
  have hd : MemLp (fun a => x a ⬝ᵥ d) 2 muX :=
    memLp_finset_sum _ fun i _ => (hx i).mul_const _
  rw [integral_add (integrable_const _) (by simpa [pow_two] using hd.integrable_mul hd),
    integral_const]
  simp only [probReal_univ, one_smul]
  congr 1
  have hpoint (a : Ωtest) : (x a ⬝ᵥ d)^2 = x a ⬝ᵥ ((Matrix.vecMulVec d d) *ᵥ x a) := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm d, pow_two]
    rfl
  simp_rw [hpoint]
  rw [integral_quadratic muX x hx]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end PredictiveRisk

section FiniteSample

variable {n p : ℕ}
variable (X : Matrix (Fin n) (Fin p) ℝ)

def ridge (s : ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  (Xᵀ * X + (s * n) • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y)

def ridgeNoiseMap (s : ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (n : ℝ)⁻¹ • (resolvent (gram X) s * Xᵀ)

def ridgeBiasMap (s : ℝ) : Sq p := (-s) • resolvent (gram X) s

theorem shift_resolvent_mul {A : Sq p} (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) :
    (A + s • 1) * resolvent A s = 1 := by
  rw [resolvent_eq_diagonalInBasis hA hs]
  have hshift : A + s • 1 = diagonalInBasis hA (fun t => t + s) := by
    rw [show (fun t : ℝ => t + s) = fun t => id t + s * 1 by ext t; simp,
      diagonalInBasis_add, diagonalInBasis_smul, diagonalInBasis_id, diagonalInBasis_one]
  rw [hshift, diagonalInBasis_mul, ← diagonalInBasis_one hA]
  apply diagonalInBasis_congr
  intro i
  exact mul_inv_cancel₀ (by have := hA.eigenvalues_nonneg i; positivity)

theorem ridge_error (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (w : Fin p → ℝ) (e : Fin n → ℝ) :
    ridge X s (X *ᵥ w + e) - w =
      ridgeBiasMap X s *ᵥ w + ridgeNoiseMap X s *ᵥ e := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let Q := resolvent (gram X) s
  have hi : (gram X + s • 1) * Q = 1 := shift_resolvent_mul (gram_psd X) hs
  have hij : Q * (gram X + s • 1) = 1 := mul_eq_one_comm.1 hi
  have hshift : Xᵀ * X + (s * n) • 1 = (n : ℝ) • (gram X + s • 1) := by
    rw [gram, smul_add, smul_smul, mul_inv_cancel₀ hn', one_smul, smul_smul, mul_comm (n : ℝ)]
  have hinv : (Xᵀ * X + (s * n) • 1)⁻¹ = (n : ℝ)⁻¹ • Q := by
    apply Matrix.inv_eq_right_inv
    rw [hshift, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn', one_smul, hi]
  have hb : Q * gram X = 1 + (-s) • Q := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hij
    rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact hij
  unfold ridge ridgeBiasMap ridgeNoiseMap
  simp only [hinv, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.smul_mul]
  rw [← Matrix.mul_smul]
  change (Q * gram X) *ᵥ w + _ - w = ((-s) • Q) *ᵥ w + _
  rw [hb, Matrix.add_mulVec, Matrix.one_mulVec]
  abel

theorem trace_error_covariance (Sigma : Sq p) (s a : ℝ) (hs : 0 < s) :
    (Sigma * (a • (ridgeBiasMap X s * (ridgeBiasMap X s)ᵀ) +
      ridgeNoiseMap X s * (ridgeNoiseMap X s)ᵀ)).trace =
    ∑ i, spectralWeight (gram_psd X) Sigma i *
      ((a * s^2 + (n : ℝ)⁻¹ * (gram_psd X).isHermitian.eigenvalues i) *
        ((gram_psd X).isHermitian.eigenvalues i + s)⁻¹ ^ 2) := by
  let Q := resolvent (gram X) s
  have hQ : Qᵀ = Q := by
    dsimp [Q]
    rw [resolvent_eq_diagonalInBasis (gram_psd X) hs, diagonalInBasis_transpose]
  have hb : a • (ridgeBiasMap X s * (ridgeBiasMap X s)ᵀ) = (a * s^2) • (Q * Q) := by
    unfold ridgeBiasMap
    change a • (((-s) • Q) * (((-s) • Q)ᵀ)) = _
    rw [Matrix.transpose_smul, hQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have hd : ridgeNoiseMap X s * (ridgeNoiseMap X s)ᵀ =
      (n : ℝ)⁻¹ • (Q * gram X * Q) := by
    have haux : (n : ℝ)⁻¹ • (Q * (Xᵀ * X) * Q) = Q * gram X * Q := by
      rw [gram, Matrix.mul_smul, Matrix.smul_mul]
    unfold ridgeNoiseMap
    change ((n : ℝ)⁻¹ • (Q * Xᵀ)) * (((n : ℝ)⁻¹ • (Q * Xᵀ))ᵀ) = _
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ,
      Matrix.smul_mul, Matrix.mul_smul, ← haux, smul_smul, smul_smul]
    simp only [Matrix.mul_assoc]
  rw [hb, hd]
  dsimp [Q]
  conv_lhs =>
    rw [resolvent_eq_diagonalInBasis (gram_psd X) hs]
    enter [1, 2, 2, 2, 1, 2]
    rw [← diagonalInBasis_id (gram_psd X)]
  simp only [diagonalInBasis_mul, ← diagonalInBasis_smul, ← diagonalInBasis_add,
    trace_diagonalInBasis]
  apply Finset.sum_congr rfl
  intro i _
  simp only [id_eq]
  ring

end FiniteSample


section IndependentSamples

variable {TW TE TX TN : Type*}
variable [MeasurableSpace TW] [MeasurableSpace TE] [MeasurableSpace TX] [MeasurableSpace TN]
variable {n p : ℕ}

/-- The signal and noise draws, on an independent copy of the design space.
The two draws also use independent coordinates of their product probability law. -/
structure RandomEffects (n p : ℕ) (a2 : ℝ) where
  muW : Measure TW
  muE : Measure TE
  probW : IsProbabilityMeasure muW
  probE : IsProbabilityMeasure muE
  w : TW → Fin p → ℝ
  e : TE → Fin n → ℝ
  wLp : ∀ i, MemLp (fun a => w a i) 2 muW
  eLp : ∀ i, MemLp (fun a => e a i) 2 muE
  wMean : ∀ i, ∫ a, w a i ∂muW = 0
  eMean : ∀ i, ∫ a, e a i ∂muE = 0
  wMoment : secondMoment muW w = (a2 / p) • 1
  eIndep : iIndepFun (fun i : Fin n => fun a => e a i) muE
  eVariance : ∀ i, ∫ a, (e a i)^2 ∂muE = 1

structure TestDraw (p : ℕ) where
  muX : Measure TX
  muN : Measure TN
  probX : IsProbabilityMeasure muX
  probN : IsProbabilityMeasure muN
  x : TX → Fin p → ℝ
  e0 : TN → ℝ
  xLp : ∀ i, MemLp (fun a => x a i) 2 muX
  e0Lp : MemLp e0 2 muN
  e0Mean : ∫ a, e0 a ∂muN = 0
  e0Moment : ∫ a, e0 a ^ 2 ∂muN = 1

variable {a2 : ℝ}
variable (W : RandomEffects (TW := TW) (TE := TE) n p a2)
variable (T : TestDraw (TX := TX) (TN := TN) p)

def jointDraw (a : TW × TE) : Fin p ⊕ Fin n → ℝ := Sum.elim (W.w a.1) (W.e a.2)

theorem jointDraw_Lp (i : Fin p ⊕ Fin n) :
    MemLp (fun a => jointDraw W a i) 2 (W.muW.prod W.muE) := by
  letI := W.probW
  letI := W.probE
  cases i with
  | inl j =>
      exact (W.wLp j).comp_measurePreserving measurePreserving_fst
  | inr j =>
      exact (W.eLp j).comp_measurePreserving measurePreserving_snd

theorem noise_moment : secondMoment W.muE W.e = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simpa [secondMoment, pow_two] using W.eVariance i
  · have hmul := (W.eIndep.indepFun h).integral_mul_eq_mul_integral
      (W.eLp i).aestronglyMeasurable (W.eLp j).aestronglyMeasurable
    change (∫ a, W.e a i * W.e a j ∂W.muE) =
      (∫ a, W.e a i ∂W.muE) * (∫ a, W.e a j ∂W.muE) at hmul
    change (∫ a, W.e a i * W.e a j ∂W.muE) = _
    rw [hmul, W.eMean, W.eMean, zero_mul]
    simp [h]

theorem jointDraw_moment :
    secondMoment (W.muW.prod W.muE) (jointDraw W) =
      Matrix.fromBlocks ((a2 / p) • 1) 0 0 1 := by
  letI := W.probW
  letI := W.probE
  ext (i | i) (j | j)
  · change (∫ a : TW × TE, W.w a.1 i * W.w a.1 j ∂W.muW.prod W.muE) = _
    have h := integral_prod_mul (μ := W.muW) (ν := W.muE)
      (fun a => W.w a i * W.w a j) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h
    exact h.trans (congrFun (congrFun W.wMoment i) j)
  · change (∫ a : TW × TE, W.w a.1 i * W.e a.2 j ∂W.muW.prod W.muE) = 0
    rw [integral_prod_mul (fun a => W.w a i) (fun a => W.e a j), W.wMean, zero_mul]
  · change (∫ a : TW × TE, W.e a.2 i * W.w a.1 j ∂W.muW.prod W.muE) = 0
    simp_rw [mul_comm (W.e _ _)]
    rw [integral_prod_mul (fun a => W.w a j) (fun a => W.e a i), W.wMean, zero_mul]
  · change (∫ a : TW × TE, W.e a.2 i * W.e a.2 j ∂W.muW.prod W.muE) = _
    have h := integral_prod_mul (μ := W.muW) (ν := W.muE)
      (fun _ => (1 : ℝ)) (fun a => W.e a i * W.e a j)
    simp only [one_mul, integral_const, probReal_univ, one_smul] at h
    exact h.trans (congrFun (congrFun (noise_moment W) i) j)

/-- Predictive squared error at the fixed design. The independent fresh feature
and noise are integrated with the same realized regression coefficient. -/
def risk (X : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) : ℝ :=
  ∫ a : TW × TE, (∫ b, (∫ c,
      (T.x b ⬝ᵥ (ridge X s (X *ᵥ W.w a.1 + W.e a.2)) -
        (T.x b ⬝ᵥ W.w a.1 + T.e0 c)) ^ 2 ∂T.muN) ∂T.muX)
    ∂W.muW.prod W.muE

theorem risk_spectral (X : Matrix (Fin n) (Fin p) ℝ) {s : ℝ} (hs : 0 < s) (hn : 0 < n) :
    risk W T X s = 1 + ∑ i, spectralWeight (gram_psd X) (secondMoment T.muX T.x) i *
      (((a2 / p) * s^2 + (n : ℝ)⁻¹ * (gram_psd X).isHermitian.eigenvalues i) *
        ((gram_psd X).isHermitian.eigenvalues i + s)⁻¹ ^ 2) := by
  letI := W.probW
  letI := W.probE
  letI := T.probX
  letI := T.probN
  let B := Matrix.fromCols (ridgeBiasMap X s) (ridgeNoiseMap X s)
  let d := fun a => B *ᵥ jointDraw W a
  let Sigma := secondMoment T.muX T.x
  have hd (a : TW × TE) :
      ridge X s (X *ᵥ W.w a.1 + W.e a.2) - W.w a.1 = d a := by
    rw [ridge_error X hn hs]
    exact (Matrix.fromCols_mulVec_sumElim ..).symm
  have hpoint (a : TW × TE) (b : TX) (c : TN) :
      T.x b ⬝ᵥ ridge X s (X *ᵥ W.w a.1 + W.e a.2) - (T.x b ⬝ᵥ W.w a.1 + T.e0 c) =
        T.x b ⬝ᵥ d a - T.e0 c := by
    rw [← hd, dotProduct_sub]
    ring
  have hdlp := memLp_mulVec _ _ (jointDraw_Lp W) B
  have hint : Integrable (fun a => d a ⬝ᵥ (Sigma *ᵥ d a)) (W.muW.prod W.muE) := by
    have hh (i j : Fin p) := ((hdlp i).integrable_mul (hdlp j)).const_mul (Sigma i j)
    have hsum (a : TW × TE) :
        d a ⬝ᵥ (Sigma *ᵥ d a) = ∑ i, ∑ j, Sigma i j * (d a i * d a j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hsum]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hh i j
  unfold risk
  simp_rw [hpoint, test_mse T.muX T.muN T.x T.e0 T.xLp T.e0Lp T.e0Mean T.e0Moment]
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_quadratic_trace _ _ hdlp, secondMoment_mulVec _ _ (jointDraw_Lp W), jointDraw_moment]
  have hblock : B * Matrix.fromBlocks ((a2 / p) • 1) (0 : Matrix (Fin p) (Fin n) ℝ)
      (0 : Matrix (Fin n) (Fin p) ℝ) 1 * Bᵀ =
        (a2 / p) • (ridgeBiasMap X s * (ridgeBiasMap X s)ᵀ) +
          ridgeNoiseMap X s * (ridgeNoiseMap X s)ᵀ := by
    simp [B, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
      Matrix.transpose_fromCols]
  rw [hblock, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    trace_error_covariance X (secondMoment T.muX T.x) s (a2 / p) hs]

end IndependentSamples


def aspect (n p : ℕ) : ℝ := (p : ℝ) / n

def optimalPenalty (a2 : ℝ) (n p : ℕ) : ℝ := aspect n p / a2

section FiniteRiskFormula
variable {TW TE TX TN : Type*}
  [MeasurableSpace TW] [MeasurableSpace TE] [MeasurableSpace TX] [MeasurableSpace TN]
variable {n p : ℕ} {a2 : ℝ}
variable (W : RandomEffects (TW := TW) (TE := TE) n p a2)
  (T : TestDraw (TX := TX) (TN := TN) p)
  (X : Matrix (Fin n) (Fin p) ℝ)

theorem risk_eq14 (hn : 0 < n) (hp : 0 < p) {s : ℝ} (hs : 0 < s) :
    risk W T X s = 1 + aspect n p * tracePower (gram_psd X) (secondMoment T.muX T.x) 1 s +
      (s * a2 - aspect n p) * s * tracePower (gram_psd X) (secondMoment T.muX T.x) 2 s := by
  rw [risk_spectral W T X hs hn]
  simp only [tracePower, ← mul_assoc, Finset.mul_sum, pow_one]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let t := (gram_psd X).isHermitian.eigenvalues i
  have hts : t + s ≠ 0 := by have := (gram_psd X).eigenvalues_nonneg i; dsimp [t]; positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp' : (p : ℝ) ≠ 0 := by positivity
  unfold aspect
  field_simp
  ring

theorem risk_eq6 (hn : 0 < n) (hp : 0 < p) (ha : 0 < a2) :
    risk W T X (optimalPenalty a2 n p) =
      1 + aspect n p * ((p : ℝ)⁻¹ *
        (secondMoment T.muX T.x * resolvent (gram X) (optimalPenalty a2 n p)).trace) := by
  have hs : 0 < optimalPenalty a2 n p := by unfold optimalPenalty aspect; positivity
  rw [risk_eq14 W T X hn hp hs, tracePower_one _ _ hs]
  have h : optimalPenalty a2 n p * a2 = aspect n p := by
    unfold optimalPenalty
    exact div_mul_cancel₀ _ ha.ne'
  rw [h, sub_self, zero_mul, zero_mul, add_zero]

/-- The finite-sample Bayes choice used in §6.1 minimizes risk among ridge rules.
The excess risk calculation holds for every random-effects law with these moments. -/
theorem risk_finite_minimum (hn : 0 < n) (hp : 0 < p) (ha : 0 < a2)
    (hSigma : (secondMoment T.muX T.x).PosSemidef) {s : ℝ} (hs : 0 < s) :
    risk W T X (optimalPenalty a2 n p) ≤ risk W T X s := by
  let s₀ := optimalPenalty a2 n p
  let a := a2 / (p : ℝ)
  have hs₀ : 0 < s₀ := by unfold s₀ optimalPenalty aspect; positivity
  have ha' : 0 < a := by dsimp [a]; positivity
  have h₀ : a * s₀ = (n : ℝ)⁻¹ := by
    dsimp [a, s₀, optimalPenalty, aspect]
    have hp' : (p : ℝ) ≠ 0 := by positivity
    field_simp
  rw [risk_spectral W T X hs₀ hn, risk_spectral W T X hs hn]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (spectralWeight_nonneg _ hSigma i)
  let t := (gram_psd X).isHermitian.eigenvalues i
  have ht : 0 ≤ t := (gram_psd X).eigenvalues_nonneg i
  change (a * s₀^2 + (n : ℝ)⁻¹ * t) * (t + s₀)⁻¹ ^ 2 ≤
    (a * s^2 + (n : ℝ)⁻¹ * t) * (t + s)⁻¹ ^ 2
  rw [← h₀]
  have hdiff :
      (a * s^2 + a * s₀ * t) * (t + s)⁻¹ ^ 2 -
      (a * s₀^2 + a * s₀ * t) * (t + s₀)⁻¹ ^ 2 =
        a * t * (s - s₀)^2 / ((t+s)^2 * (t+s₀)) := by
    have h1 : t + s ≠ 0 := by positivity
    have h2 : t + s₀ ≠ 0 := by positivity
    field_simp
    ring
  exact sub_nonneg.mp (hdiff.symm ▸ (by positivity : 0 ≤ a * t * (s - s₀)^2 / ((t+s)^2 * (t+s₀))))

end FiniteRiskFormula


/-- The Stieltjes transform at `-z` of a probability law on the nonnegative axis. -/
def shiftedStieltjes (G : ProbabilityMeasure ℝ≥0) (z : ℂ) : ℂ :=
  ∫ t : ℝ≥0, ((t : ℝ) + z)⁻¹ ∂(G : Measure ℝ≥0)

def companionV (G : ProbabilityMeasure ℝ≥0) (s : ℝ) : ℝ :=
  (shiftedStieltjes G s).re

def shiftedStieltjesPrime (G : ProbabilityMeasure ℝ≥0) (z : ℂ) : ℂ :=
  ∫ t : ℝ≥0, (((t : ℝ) + z)⁻¹)^2 ∂(G : Measure ℝ≥0)

def companionVPrime (G : ProbabilityMeasure ℝ≥0) (s : ℝ) : ℝ :=
  (shiftedStieltjesPrime G s).re

private theorem measurable_inv_shift (z : ℂ) :
    Measurable (fun t : ℝ≥0 => ((t : ℝ) + z)⁻¹) :=
  (show Measurable (fun t : ℝ≥0 => (t : ℝ) + z) by fun_prop).inv

theorem shiftedStieltjes_integrable (G : ProbabilityMeasure ℝ≥0) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ≥0 => ((t : ℝ) + z)⁻¹) (G : Measure ℝ≥0) := by
  refine (integrable_const (z.re⁻¹ : ℝ)).mono' (measurable_inv_shift z).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => norm_inv_shift_le t.coe_nonneg hz le_rfl

theorem shiftedStieltjes_tendsto {Gs : ℕ → ProbabilityMeasure ℝ≥0}
    {G : ProbabilityMeasure ℝ≥0} (h : Tendsto Gs atTop (𝓝 G))
    {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun k => shiftedStieltjes (Gs k) z) atTop (𝓝 (shiftedStieltjes G z)) := by
  let f : C(ℝ≥0, ℂ) := ⟨fun t => ((t : ℝ) + z)⁻¹, by
    apply Continuous.inv₀ (by fun_prop)
    intro t ht
    have hre := congrArg Complex.re ht
    simp at hre
    exact (add_pos_of_nonneg_of_pos t.coe_nonneg hz).ne' hre⟩
  let fb := BoundedContinuousFunction.mkOfBound f (2 * z.re⁻¹) fun x y => by
    have hx := norm_inv_shift_le x.coe_nonneg hz le_rfl
    have hy := norm_inv_shift_le y.coe_nonneg hz le_rfl
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by change ‖f x‖ + ‖f y‖ ≤ _; dsimp [f]; linarith)
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h fb

theorem shiftedStieltjes_derivative (G : ProbabilityMeasure ℝ≥0) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (shiftedStieltjes G) (-shiftedStieltjesPrime G z) z := by
  have hnb : {u : ℂ | z.re / 2 < u.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      change z.re / 2 < z.re
      linarith)
  have hh : 0 < z.re / 2 := by positivity
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (u : ℂ) (t : ℝ≥0) => ((t : ℝ) + u)⁻¹)
    (F' := fun (u : ℂ) (t : ℝ≥0) => -(((t : ℝ) + u)⁻¹)^2)
    (μ := (G : Measure ℝ≥0)) (bound := fun _ => (z.re / 2)⁻¹ ^ 2)
    hnb
    (Eventually.of_forall (fun w => (measurable_inv_shift w).aestronglyMeasurable))
    (shiftedStieltjes_integrable G hz) ((measurable_inv_shift z).pow_const 2).neg.aestronglyMeasurable
    (Eventually.of_forall fun t u hu => by
      simp only [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inv_shift_le t.coe_nonneg hh hu.le) 2)
    (integrable_const _)
    (Eventually.of_forall fun t u hu => inv_shift_derivative t.coe_nonneg (hh.trans hu))).2
  simpa [shiftedStieltjes, shiftedStieltjesPrime, integral_neg] using hd

theorem shiftedStieltjes_re_pos (G : ProbabilityMeasure ℝ≥0) {z : ℂ} (hz : 0 < z.re) :
    0 < (shiftedStieltjes G z).re := by
  have hi := shiftedStieltjes_integrable G hz
  rw [shiftedStieltjes, ← show (∫ t : ℝ≥0, (((t : ℝ) + z)⁻¹ : ℂ).re ∂(G : Measure ℝ≥0)) =
    (∫ t : ℝ≥0, ((t : ℝ) + z)⁻¹ ∂(G : Measure ℝ≥0)).re from integral_re hi]
  have hpos (t : ℝ≥0) : 0 < (((t : ℝ) + z)⁻¹ : ℂ).re :=
    inv_shift_re_pos t.coe_nonneg hz
  apply (integral_pos_iff_support_of_nonneg (fun t => (hpos t).le)
    (hi.re)).2
  rw [show Function.support (fun t : ℝ≥0 => (((t : ℝ) + z)⁻¹ : ℂ).re) = Set.univ from
    Set.eq_univ_of_forall fun t => (hpos t).ne', measure_univ]
  norm_num

theorem shiftedStieltjes_real (G : ProbabilityMeasure ℝ≥0) (s : ℝ) :
    shiftedStieltjes G s = (companionV G s : ℂ) := by
  have h : (fun t : ℝ≥0 => ((t : ℝ) + (s : ℂ))⁻¹) =
      fun t : ℝ≥0 => ((((t : ℝ) + s)⁻¹ : ℝ) : ℂ) := by
    ext t
    simp
  simp only [shiftedStieltjes, h, integral_complex_ofReal, companionV, Complex.ofReal_re]

theorem shiftedStieltjesPrime_real (G : ProbabilityMeasure ℝ≥0) (s : ℝ) :
    shiftedStieltjesPrime G s = (companionVPrime G s : ℂ) := by
  have h : (fun t : ℝ≥0 => (((t : ℝ) + (s : ℂ))⁻¹)^2) =
      fun t : ℝ≥0 => (((((t : ℝ) + s)⁻¹)^2 : ℝ) : ℂ) := by
    ext t
    simp
  simp only [shiftedStieltjesPrime, h, integral_complex_ofReal, companionVPrime, Complex.ofReal_re]

def kappaComplex (G : ProbabilityMeasure ℝ≥0) (gamma : ℝ) (z : ℂ) :=
  (gamma : ℂ)⁻¹ * ((z * shiftedStieltjes G z)⁻¹ - 1)

def kappa (G : ProbabilityMeasure ℝ≥0) (gamma s : ℝ) :=
  gamma⁻¹ * ((s * companionV G s)⁻¹ - 1)

def minusKappaPrime (G : ProbabilityMeasure ℝ≥0) (gamma s : ℝ) :=
  (companionV G s - s * companionVPrime G s) / (gamma * (s * companionV G s)^2)

theorem companionV_hasDerivAt (G : ProbabilityMeasure ℝ≥0) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (companionV G) (-companionVPrime G s) s := by
  simpa only [companionV, companionVPrime, Complex.neg_re]
    using (shiftedStieltjes_derivative G (z := (s : ℂ)) (by simpa using hs)).real_of_complex

theorem kappaComplex_real (G : ProbabilityMeasure ℝ≥0) (gamma s : ℝ) :
    kappaComplex G gamma s = (kappa G gamma s : ℂ) := by
  simp [kappaComplex, kappa, shiftedStieltjes_real]

theorem kappaComplex_derivative (G : ProbabilityMeasure ℝ≥0) (gamma : ℝ)
    {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (kappaComplex G gamma)
      (-((shiftedStieltjes G z - z * shiftedStieltjesPrime G z) /
         ((gamma : ℂ) * (z * shiftedStieltjes G z)^2))) z := by
  have hz' : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hv : shiftedStieltjes G z ≠ 0 := by
    have := shiftedStieltjes_re_pos G hz
    intro h
    simp [h] at this
  have h := ((((hasDerivAt_id z).mul (shiftedStieltjes_derivative G hz)).inv
    (mul_ne_zero hz' hv)).sub_const 1).const_mul (gamma : ℂ)⁻¹
  convert h using 1
  simp only [id_eq, Pi.mul_apply, one_mul, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- Bai and Silverstein (2010), Lemma 2.14, in the form stated in the
supplement as Lemma 7.8. The application below uses an open disk. -/
axiom baiSilverstein_vitali {D : Set ℂ} (ho : IsOpen D) (hc : IsConnected D)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {C : ℝ}
    (hf : ∀ j, DifferentiableOn ℂ (f j) D) (hg : DifferentiableOn ℂ g D)
    (hb : ∀ j z, z ∈ D → ‖f j z‖ ≤ C)
    (ht : ∀ z ∈ D, Tendsto (fun j => f j z) atTop (𝓝 (g z))) :
    ∀ z ∈ D, Tendsto (fun j => deriv (f j) z) atTop (𝓝 (deriv g z))


def features (k : ℕ) : ℕ := k + 1

def spectralMeasure {d : ℕ} (hd : 0 < d) {S : Sq d} (hS : S.PosSemidef) :
    ProbabilityMeasure ℝ≥0 := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let P := PMF.uniformOfFintype (Fin d)
  let emp : ProbabilityMeasure (Fin d) := ⟨P.toMeasure, inferInstance⟩
  exact emp.map (f := fun i => ⟨hS.isHermitian.eigenvalues i, hS.eigenvalues_nonneg i⟩)
    (Measurable.of_discrete (f := fun i : Fin d =>
      (⟨hS.isHermitian.eigenvalues i, hS.eigenvalues_nonneg i⟩ : ℝ≥0))).aemeasurable

def sqrtCov {p : ℕ} {Sigma : Sq p} (hSigma : Sigma.PosSemidef) : Sq p :=
  diagonalInBasis hSigma Real.sqrt

theorem sqrtCov_product {p : ℕ} {Sigma : Sq p} (hSigma : Sigma.PosSemidef) :
    (sqrtCov hSigma)ᵀ * sqrtCov hSigma = Sigma := by
  rw [sqrtCov, diagonalInBasis_transpose, diagonalInBasis_mul]
  refine Eq.trans ?_ (diagonalInBasis_id hSigma)
  apply diagonalInBasis_congr
  intro i
  exact Real.mul_self_sqrt (hSigma.eigenvalues_nonneg i)

structure DesignSequence {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) where
  n : ℕ → ℕ
  nPos : ∀ k, 0 < n k
  nLimit : Tendsto n atTop atTop
  gamma : ℝ
  gammaPos : 0 < gamma
  ratioLimit : Tendsto (fun k => aspect (n k) (features k)) atTop (𝓝 gamma)
  Sigma : (k : ℕ) → Sq (features k)
  psd : ∀ k, (Sigma k).PosSemidef
  H : ProbabilityMeasure ℝ≥0
  populationLimit : Tendsto (fun k => spectralMeasure (Nat.succ_pos k) (psd k)) atTop (𝓝 H)
  C : ℝ
  bound : ∀ k i, (psd k).isHermitian.eigenvalues i ≤ C
  Z : (k : ℕ) → Ω → Matrix (Fin (n k)) (Fin (features k)) ℝ
  entryMeasurable : ∀ k i j, Measurable (fun a => Z k a i j)
  iid : ∀ k, iIndepFun (fun ij : Fin (n k) × Fin (features k) => fun a => Z k a ij.1 ij.2) mu
  identical : ∀ k i j i' j', IdentDistrib (fun a => Z k a i j) (fun a => Z k a i' j') mu mu
  secondLp : ∀ k i j, MemLp (fun a => Z k a i j) 2 mu
  centered : ∀ k i j, ∫ a, Z k a i j ∂mu = 0
  standardized : ∀ k i j, ∫ a, (Z k a i j)^2 ∂mu = 1
  twelfthLp : ∀ k i j, MemLp (fun a => Z k a i j) 12 mu
  twelfthBound : ∀ k i j, ∫ a, |Z k a i j|^12 ∂mu ≤ C

section Design
variable {Ω : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
variable (M : DesignSequence mu)

def DesignSequence.X (k : ℕ) (a : Ω) := M.Z k a * sqrtCov (M.psd k)

def DesignSequence.xTest (k : ℕ) (a : Ω) := M.X k a ⟨0, M.nPos k⟩

theorem population_trace_bound (k : ℕ) : (M.Sigma k).trace ≤ features k * M.C := by
  rw [(M.psd k).isHermitian.trace_eq_sum_eigenvalues]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => M.bound k i)

theorem row_moment (k : ℕ) (i : Fin (M.n k)) :
    secondMoment mu (fun a => M.Z k a i) = 1 := by
  ext j l
  by_cases h : j = l
  · subst l
    simpa [secondMoment, pow_two] using M.standardized k i j
  · have hin := (M.iid k).indepFun (i := (i, j)) (j := (i, l))
      (by simpa using h)
    change (∫ a, M.Z k a i j * M.Z k a i l ∂mu) = _
    have hmul := hin.integral_mul_eq_mul_integral
      (M.entryMeasurable k i j).aestronglyMeasurable (M.entryMeasurable k i l).aestronglyMeasurable
    change (∫ a, M.Z k a i j * M.Z k a i l ∂mu) =
      (∫ a, M.Z k a i j ∂mu) * (∫ a, M.Z k a i l ∂mu) at hmul
    rw [hmul, M.centered, M.centered, zero_mul]
    simp [h]

theorem xTest_mulVec (k : ℕ) (a : Ω) :
    M.xTest k a = (sqrtCov (M.psd k))ᵀ *ᵥ M.Z k a ⟨0, M.nPos k⟩ := by
  ext i
  simp only [DesignSequence.xTest, DesignSequence.X, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem xTest_moment (k : ℕ) : secondMoment mu (M.xTest k) = M.Sigma k := by
  rw [show M.xTest k = _ from funext (xTest_mulVec M k)]
  rw [secondMoment_mulVec _ _ (M.secondLp k _), row_moment, Matrix.mul_one,
    Matrix.transpose_transpose, sqrtCov_product]

theorem xTest_Lp (k : ℕ) (j : Fin (features k)) : MemLp (fun a => M.xTest k a j) 2 mu := by
  simp_rw [xTest_mulVec]
  exact memLp_mulVec _ _ (M.secondLp k _) _ j

theorem xTest_identDistrib [IsProbabilityMeasure mu] (k : ℕ) (i : Fin (M.n k)) :
    IdentDistrib (M.xTest k) (fun a => M.X k a i) mu mu := by
  have hi (row : Fin (M.n k)) : iIndepFun (fun j : Fin (features k) => fun a =>
      M.Z k a row j) mu :=
    (M.iid k).precomp (g := fun j => (row, j)) (fun _ _ h => congrArg Prod.snd h)
  have hmap (row : Fin (M.n k)) := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j => (M.entryMeasurable k row j).aemeasurable)).1 (hi row)
  have hm (row : Fin (M.n k)) : Measurable (fun a => M.Z k a row) :=
    measurable_pi_lambda _ (M.entryMeasurable k row)
  have he : IdentDistrib (fun a => M.Z k a ⟨0, M.nPos k⟩) (fun a => M.Z k a i) mu mu := by
    refine ⟨(hm _).aemeasurable, (hm _).aemeasurable, ?_⟩
    rw [hmap, hmap]
    congr 1
    funext j
    exact (M.identical k _ j i j).map_eq
  have htrans (a : Ω) (row : Fin (M.n k)) :
      (sqrtCov (M.psd k))ᵀ *ᵥ M.Z k a row = M.X k a row := by
    ext j
    simp only [DesignSequence.X, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hcomp := he.comp (u := fun v => (sqrtCov (M.psd k))ᵀ *ᵥ v)
    (measurable_pi_lambda _ (fun j => by unfold Matrix.mulVec dotProduct; fun_prop))
  simpa only [Function.comp_def, htrans, DesignSequence.xTest] using hcomp

def DesignSequence.companionESD (k : ℕ) (a : Ω) : ProbabilityMeasure ℝ≥0 :=
  spectralMeasure (M.nPos k) (gram_psd (M.X k a)ᵀ)

/-- Marchenko–Pastur (1967), Silverstein (1995), and the companion
Silverstein equation cited in §5. This is the companion form of the law. -/
axiom marchenkoPastur_companion [IsProbabilityMeasure mu] :
    ∃ G : ProbabilityMeasure ℝ≥0,
      (∀ᵐ a ∂mu, Tendsto (fun k => M.companionESD k a) atTop (𝓝 G)) ∧
      ∀ z : ℂ, 0 < z.re →
        (shiftedStieltjes G z)⁻¹ = z + (M.gamma : ℂ) *
          (∫ t : ℝ≥0, (t : ℝ) / (1 + (t : ℝ) * shiftedStieltjes G z) ∂(M.H : Measure ℝ≥0))

/-- Ledoit–Péché (2011), Lemma 2.2, equations (16)–(19), expressed in
companion notation. In the right half-plane for the shifted resolvent, all
the denominators in the residual estimate have real part at least one.
The leave-one-out estimates (17) and (18) use the upper spectral bound
and the twelfth-moment bound. -/
axiom ledoitPeche_residual [IsProbabilityMeasure mu] :
    ∀ᵐ a ∂mu, ∀ z : ℂ, 0 < z.re →
      Tendsto (fun k =>
        z * shiftedStieltjes (M.companionESD k a) z -
          (1 + (aspect (M.n k) (features k) : ℂ) *
            ((features k : ℂ)⁻¹ *
              ((M.Sigma k).map Complex.ofRealHom *
                ((gram (M.X k a)).map Complex.ofRealHom + z • 1)⁻¹).trace))⁻¹)
        atTop (𝓝 0)

theorem weightedResolventLaw [IsProbabilityMeasure mu] (G : ProbabilityMeasure ℝ≥0)
    (hG : ∀ᵐ a ∂mu, Tendsto (fun k => M.companionESD k a) atTop (𝓝 G)) :
    ∀ᵐ a ∂mu, ∀ z : ℂ, 0 < z.re →
      Tendsto (fun k => complexTrace (gram_psd (M.X k a)) (M.Sigma k) z)
        atTop (𝓝 (kappaComplex G M.gamma z)) := by
  filter_upwards [hG, ledoitPeche_residual M] with a ha hr
  intro z hz
  have hst := shiftedStieltjes_tendsto ha hz
  have hr' : Tendsto (fun k => z * shiftedStieltjes (M.companionESD k a) z -
      (1 + (aspect (M.n k) (features k) : ℂ) *
        complexTrace (gram_psd (M.X k a)) (M.Sigma k) z)⁻¹) atTop (𝓝 0) := by
    apply (hr z hz).congr'
    exact Eventually.of_forall fun k => by
      dsimp only
      rw [complexTrace_eq_trace (gram_psd (M.X k a)) (M.Sigma k) hz]
  have hlim := (hst.const_mul z).sub hr'
  have ht : Tendsto (fun k => (1 + (aspect (M.n k) (features k) : ℂ) *
      complexTrace (gram_psd (M.X k a)) (M.Sigma k) z)⁻¹)
      atTop (𝓝 (z * shiftedStieltjes G z)) := by
    simpa only [sub_zero, sub_sub_cancel] using hlim
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hv0 : shiftedStieltjes G z ≠ 0 := by
    have hh := shiftedStieltjes_re_pos G hz
    intro he
    simp [he] at hh
  have ht' := (ht.inv₀ (mul_ne_zero hz0 hv0)).sub (tendsto_const_nhds (x := (1 : ℂ)))
  have hgamma : Tendsto (fun k => (aspect (M.n k) (features k) : ℂ)) atTop (𝓝 (M.gamma : ℂ)) :=
    (Complex.continuous_ofReal.tendsto M.gamma).comp M.ratioLimit
  have hg : (M.gamma : ℂ) ≠ 0 := by exact_mod_cast M.gammaPos.ne'
  have hstep := ht'.div hgamma hg
  convert hstep using 1
  · ext k
    have hpos : 0 < aspect (M.n k) (features k) := by
      have := M.nPos k
      unfold aspect features
      positivity
    have hnz : (aspect (M.n k) (features k) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [inv_inv, add_sub_cancel_left]
    exact (mul_div_cancel_left₀ _ hnz).symm
  · congr 1
    unfold kappaComplex
    ring

theorem tracePower_limits (G : ProbabilityMeasure ℝ≥0) (a : Ω)
    (h : ∀ z : ℂ, 0 < z.re → Tendsto
      (fun k => complexTrace (gram_psd (M.X k a)) (M.Sigma k) z)
      atTop (𝓝 (kappaComplex G M.gamma z))) (s : ℝ) (hs : 0 < s) :
    Tendsto (fun k => tracePower (gram_psd (M.X k a)) (M.Sigma k) 1 s)
      atTop (𝓝 (kappa G M.gamma s)) ∧
    Tendsto (fun k => tracePower (gram_psd (M.X k a)) (M.Sigma k) 2 s)
      atTop (𝓝 (minusKappaPrime G M.gamma s)) := by
  have hsC : 0 < (s : ℂ).re := by simpa
  constructor
  · have hh := (Complex.continuous_re.tendsto _).comp (h (s : ℂ) hsC)
    simpa [Function.comp_def, complexTrace_real, kappaComplex_real] using hh
  · let D := Metric.ball (s : ℂ) (s / 2)
    have hb (z : ℂ) (hz : z ∈ D) : s / 2 ≤ z.re := by
      have hd := Metric.mem_ball.mp hz
      rw [Complex.dist_eq] at hd
      have hh := Complex.re_le_norm ((s : ℂ) - z)
      rw [norm_sub_rev] at hh
      simp only [Complex.sub_re, Complex.ofReal_re] at hh
      linarith
    have hp (z : ℂ) (hz : z ∈ D) : 0 < z.re := lt_of_lt_of_le (by positivity) (hb z hz)
    have hh := baiSilverstein_vitali Metric.isOpen_ball
      ((convex_ball (s : ℂ) (s/2)).isConnected ⟨s, Metric.mem_ball_self (by positivity)⟩)
      (f := fun k => complexTrace (gram_psd (M.X k a)) (M.Sigma k))
      (g := kappaComplex G M.gamma) (C := M.C / (s/2))
      (fun k z hz => (complexTrace_derivative _ _ (hp z hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (kappaComplex_derivative G M.gamma (hp z hz)).differentiableAt.differentiableWithinAt)
      (fun k z hz => complexTrace_bound _ _ (by positivity) (M.psd k)
        (population_trace_bound M k) (Nat.succ_pos k) (hb z hz))
      (fun z hz => h z (hp z hz))
      (s : ℂ) (Metric.mem_ball_self (by positivity))
    have he (k : ℕ) := (complexTrace_derivative_real (gram_psd (M.X k a)) (M.Sigma k) hs).deriv
    have hk := (kappaComplex_derivative G M.gamma hsC).deriv
    simp_rw [he, hk, shiftedStieltjes_real, shiftedStieltjesPrime_real] at hh
    have ht := (Complex.continuous_re.tendsto _).comp hh
    have heq : ((companionV G s : ℂ) - (s : ℂ) * (companionVPrime G s : ℂ)) /
        ((M.gamma : ℂ) * ((s : ℂ) * (companionV G s : ℂ))^2) =
      (minusKappaPrime G M.gamma s : ℂ) := by unfold minusKappaPrime; push_cast; rfl
    simpa [Function.comp_def, heq] using ht.neg

end Design


section MovingPenalty

theorem inv_difference_bound {t x y b : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hx : b ≤ x) (hy : b ≤ y) :
    |(t + x)⁻¹ - (t + y)⁻¹| ≤ b⁻¹ ^ 2 * |x-y| := by
  have hx' : 0 < t + x := by linarith
  have hy' : 0 < t + y := by linarith
  have h1 : (t+x)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith)
  have h2 : (t+y)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith)
  rw [inv_sub_inv' hx'.ne' hy'.ne', abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hx'.le), abs_of_nonneg (inv_nonneg.mpr hy'.le),
    show t + y - (t + x) = -(x-y) by ring, abs_neg, pow_two]
  calc
    _ = ((t+x)⁻¹ * (t+y)⁻¹) * |x-y| := by ring
    _ ≤ _ := by gcongr

theorem inv_sq_difference_bound {t x y b : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hx : b ≤ x) (hy : b ≤ y) :
    |(t + x)⁻¹ ^ 2 - (t + y)⁻¹ ^ 2| ≤ (2 * b⁻¹ ^ 3) * |x-y| := by
  have hx' : 0 < t + x := by linarith
  have hy' : 0 < t + y := by linarith
  have h1 : (t+x)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith)
  have h2 : (t+y)⁻¹ ≤ b⁻¹ := inv_anti₀ hb (by linarith)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t+x)⁻¹ + (t+y)⁻¹)]
  calc
    _ ≤ (b⁻¹ ^ 2 * |x-y|) * (2 * b⁻¹) := by
      rw [mul_comm (b⁻¹ ^ 2 * |x-y|)]
      exact mul_le_mul (by linarith) (inv_difference_bound ht hb hx hy) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem tracePower_equicontinuity {p : ℕ} (hp : 0 < p) {A Sigma : Sq p}
    (hA : A.PosSemidef) (hSigma : Sigma.PosSemidef)
    {C : ℝ} (htrace : Sigma.trace ≤ p * C) {x y : ℝ} (k : ℕ) (K : ℝ)
    (hk : ∀ t : ℝ, 0 ≤ t → |(t+x)⁻¹ ^ k - (t+y)⁻¹ ^ k| ≤ K * |x-y|) :
    |tracePower hA Sigma k x - tracePower hA Sigma k y| ≤ C * (K * |x-y|) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hK : 0 ≤ K * |x-y| := (abs_nonneg _).trans (hk 0 le_rfl)
  rw [tracePower, tracePower, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹),
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ (p : ℝ)⁻¹ * ∑ i, |spectralWeight hA Sigma i *
        ((hA.isHermitian.eigenvalues i + x)⁻¹ ^ k -
         (hA.isHermitian.eigenvalues i + y)⁻¹ ^ k)| := by
      simp_rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ i, spectralWeight hA Sigma i * (K * |x-y|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (spectralWeight_nonneg hA hSigma i)]
      exact mul_le_mul_of_nonneg_left (hk _ (hA.eigenvalues_nonneg i))
        (spectralWeight_nonneg hA hSigma i)
    _ = (p : ℝ)⁻¹ * (Sigma.trace * (K * |x-y|)) := by
      rw [← Finset.sum_mul, sum_spectralWeight]
    _ ≤ (p : ℝ)⁻¹ * ((p * C) * (K * |x-y|)) := by gcongr
    _ = _ := by field_simp

theorem moving_limit {f : ℕ → ℝ → ℝ} {z : ℕ → ℝ} {x L C : ℝ}
    (hz : Tendsto z atTop (𝓝 x))
    (hf : Tendsto (fun i => f i x) atTop (𝓝 L))
    (he : ∀ᶠ i in atTop, |f i (z i) - f i x| ≤ C * |z i - x|) :
    Tendsto (fun i => f i (z i)) atTop (𝓝 L) := by
  have hh := ((hz.sub (tendsto_const_nhds (x := x))).abs.const_mul C)
  rw [sub_self, abs_zero, mul_zero] at hh
  apply tendsto_of_tendsto_of_dist hf
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (he.mono fun i hi => by rwa [abs_sub_comm]) hh

/-- The limit comparison in Lemma 6.1. The moving-point convergence is
established separately by the equicontinuity estimate. -/
theorem lemma6_1 {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {z : ℕ → ℝ} {x y : ℝ}
    (hm : ∀ᶠ i in atTop, f i (z i) ≤ f i y)
    (hx : Tendsto (fun i => f i (z i)) atTop (𝓝 (g x)))
    (hy : Tendsto (fun i => f i y) atTop (𝓝 (g y))) :
    g x ≤ g y := le_of_tendsto_of_tendsto hx hy hm

end MovingPenalty

def limitingRisk (G : ProbabilityMeasure ℝ≥0) (a2 gamma s : ℝ) : ℝ :=
  (s * companionV G s)⁻¹ *
    (1 + (s * a2 / gamma - 1) * (1 - s * companionVPrime G s / companionV G s))

theorem limitingRisk_eq14 (G : ProbabilityMeasure ℝ≥0) (a2 gamma : ℝ)
    (hg : 0 < gamma) {s : ℝ} (hs : 0 < s) :
    1 + gamma * kappa G gamma s + (s * a2 - gamma) * s * minusKappaPrime G gamma s =
      limitingRisk G a2 gamma s := by
  have hv : companionV G s ≠ 0 := (shiftedStieltjes_re_pos G (by simpa using hs : 0 < (s : ℂ).re)).ne'
  unfold kappa minusKappaPrime limitingRisk
  field_simp [hg.ne', hs.ne', hv]
  ring

theorem limitingRisk_optimal_value (G : ProbabilityMeasure ℝ≥0) (a2 gamma : ℝ)
    (ha : 0 < a2) (hg : 0 < gamma) :
    limitingRisk G a2 gamma (gamma / a2) = ((gamma / a2) * companionV G (gamma / a2))⁻¹ := by
  unfold limitingRisk
  rw [div_mul_cancel₀ _ ha.ne', div_self hg.ne', sub_self, zero_mul, add_zero, mul_one]

/-- Independent test noise may have a different law at each dimension. -/
structure TestNoise (TN : Type*) [MeasurableSpace TN] where
  law : Measure TN
  probability : IsProbabilityMeasure law
  draw : TN → ℝ
  squareIntegrable : MemLp draw 2 law
  centered : ∫ a, draw a ∂law = 0
  varianceOne : ∫ a, draw a ^ 2 ∂law = 1

section Main

variable {Ω TW TE TN : Type*} [MeasurableSpace Ω] [MeasurableSpace TW]
  [MeasurableSpace TE] [MeasurableSpace TN] {mu : Measure Ω} [IsProbabilityMeasure mu]
variable (M : DesignSequence mu) {a2 : ℝ}
variable (W : ∀ k, RandomEffects (TW := TW) (TE := TE) (M.n k) (features k) a2)
variable (N : ℕ → TestNoise TN)

def testAt (k : ℕ) : TestDraw (TX := Ω) (TN := TN) (features k) where
  muX := mu
  muN := (N k).law
  probX := inferInstance
  probN := (N k).probability
  x := M.xTest k
  e0 := (N k).draw
  xLp := xTest_Lp M k
  e0Lp := (N k).squareIntegrable
  e0Mean := (N k).centered
  e0Moment := (N k).varianceOne

def riskAt (k : ℕ) (a : Ω) (s : ℝ) :=
  risk (W k) (testAt M N k) (M.X k a) s

local notation "r" => riskAt M W N

theorem riskAt_eq14 (k : ℕ) (a : Ω) {s : ℝ} (hs : 0 < s) :
    r k a s = 1 + aspect (M.n k) (features k) * tracePower (gram_psd (M.X k a)) (M.Sigma k) 1 s +
      (s * a2 - aspect (M.n k) (features k)) * s *
        tracePower (gram_psd (M.X k a)) (M.Sigma k) 2 s := by
  unfold riskAt
  rw [risk_eq14 _ _ _ (M.nPos k) (Nat.succ_pos k) hs]
  simp only [testAt]
  rw [xTest_moment M k]
  rfl

theorem riskAt_moving_limit (G : ProbabilityMeasure ℝ≥0) (a : Ω)
    (h : ∀ z : ℂ, 0 < z.re → Tendsto
      (fun k => complexTrace (gram_psd (M.X k a)) (M.Sigma k) z)
      atTop (𝓝 (kappaComplex G M.gamma z))) {s : ℝ} (hs : 0 < s)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun k => r k a (u k)) atTop (𝓝 (limitingRisk G a2 M.gamma s)) := by
  have hf := tracePower_limits M G a h s hs
  have hb : 0 < s / 2 := by positivity
  have hnear : ∀ᶠ k in atTop, s / 2 ≤ u k :=
    (hu.eventually (lt_mem_nhds (by linarith : s / 2 < s))).mono fun _ h' => h'.le
  have hbs : s / 2 ≤ s := by linarith
  have h1 := moving_limit hu hf.1 (C := M.C * (s/2)⁻¹ ^ 2) (f := fun k x =>
    tracePower (gram_psd (M.X k a)) (M.Sigma k) 1 x) (hnear.mono fun k hk => by
      have hh := tracePower_equicontinuity (Nat.succ_pos k) (gram_psd (M.X k a)) (M.psd k)
        (population_trace_bound M k) (x := u k) (y := s) 1 ((s/2)⁻¹^2)
        (fun t ht => by simpa using inv_difference_bound ht hb hk hbs)
      simpa only [mul_assoc] using hh)
  have h2 := moving_limit hu hf.2 (C := M.C * (2 * (s/2)⁻¹ ^ 3)) (f := fun k x =>
    tracePower (gram_psd (M.X k a)) (M.Sigma k) 2 x) (hnear.mono fun k hk => by
      have hh := tracePower_equicontinuity (Nat.succ_pos k) (gram_psd (M.X k a)) (M.psd k)
        (population_trace_bound M k) (x := u k) (y := s) 2 (2 * (s/2)⁻¹^3)
        (fun _ ht => inv_sq_difference_bound ht hb hk hbs)
      simpa only [mul_assoc] using hh)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add (M.ratioLimit.mul h1)).add
    ((((hu.mul_const a2).sub M.ratioLimit).mul hu).mul h2)
  rw [limitingRisk_eq14 G a2 M.gamma M.gammaPos hs] at hlim
  exact hlim.congr' (hnear.mono fun k hk => (riskAt_eq14 M W N k a (hb.trans_le hk)).symm)

/-- Dobriban and Wager, Theorem 2.1, in the independent random-effects model
used in the proof of §6.1. Both limits hold on the same full-measure event. -/
theorem theorem_2_1 (ha : 0 < a2) :
    ∃ G : ProbabilityMeasure ℝ≥0,
      (∀ᵐ a ∂mu, Tendsto (fun k => M.companionESD k a) atTop (𝓝 G)) ∧
      (∀ k a, r k a (optimalPenalty a2 (M.n k) (features k)) =
        1 + aspect (M.n k) (features k) / features k *
          (M.Sigma k * resolvent (gram (M.X k a)) (optimalPenalty a2 (M.n k) (features k))).trace) ∧
      (∀ᵐ a ∂mu,
        Tendsto (fun k => r k a (optimalPenalty a2 (M.n k) (features k))) atTop
          (𝓝 (((M.gamma / a2) * companionV G (M.gamma / a2))⁻¹)) ∧
        ∀ s : ℝ, 0 < s → Tendsto (fun k => r k a s) atTop (𝓝 (limitingRisk G a2 M.gamma s))) ∧
      ∀ s : ℝ, 0 < s → limitingRisk G a2 M.gamma (M.gamma / a2) ≤ limitingRisk G a2 M.gamma s := by
  obtain ⟨G, hG, _⟩ := marchenkoPastur_companion M
  have h := weightedResolventLaw M G hG
  have hstar : Tendsto (fun k => optimalPenalty a2 (M.n k) (features k))
      atTop (𝓝 (M.gamma / a2)) := M.ratioLimit.div_const a2
  have hstar_pos : 0 < M.gamma / a2 := div_pos M.gammaPos ha
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · intro k a
    unfold riskAt
    rw [risk_eq6 (W k) (testAt M N k) (M.X k a)
      (M.nPos k) (show 0 < features k from Nat.succ_pos k) ha]
    simp only [testAt]
    rw [xTest_moment M k]
    ring
  · filter_upwards [h] with a hp
    have ht := riskAt_moving_limit M W N G a hp hstar_pos hstar
    rw [limitingRisk_optimal_value G a2 M.gamma ha M.gammaPos] at ht
    exact ⟨ht, fun s hs =>
      riskAt_moving_limit M W N G a hp hs tendsto_const_nhds⟩
  · intro s hs
    obtain ⟨a, hp⟩ := h.exists
    apply lemma6_1 (f := fun k => r k a) (z := fun k => optimalPenalty a2 (M.n k) (features k))
      (Eventually.of_forall fun k => ?_)
      (riskAt_moving_limit M W N G a hp hstar_pos hstar)
      (riskAt_moving_limit M W N G a hp hs tendsto_const_nhds)
    apply risk_finite_minimum _ _ _ (M.nPos k) (Nat.succ_pos k) ha _ hs
    change (secondMoment mu (M.xTest k)).PosSemidef
    rw [xTest_moment M k]
    exact M.psd k

end Main
end RidgeRMT

#print axioms RidgeRMT.theorem_2_1
