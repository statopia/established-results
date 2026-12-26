import Mathlib

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

noncomputable section
open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator BigOperators Topology ENNReal

namespace SkewFactors

attribute [local instance] Classical.propDecidable

abbrev Upper := {p : ℕ × ℕ // p.1 < p.2}
abbrev Dim (r n : ℕ) := Fin (n + (2*r+1))
abbrev Spike (r : ℕ) := Fin r × Bool

/-- Assumption 2.1, with zero-based indices for the infinite array. -/
structure Noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (σ : ℝ) where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  entry : Upper → Ω → ℝ
  measurable_entry : ∀ i, Measurable (entry i)
  independent : iIndepFun entry μ
  distribution : ∀ i, Measure.map (entry i) μ = law
  mean : ∫ x, x ∂law = 0
  variance : ∫ x, x^2 ∂law = σ^2
  fourth : Integrable (fun x : ℝ => x^4) law

/-- All moments assumption A.6. -/
def AllMoments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    (e : Noise μ σ) : Prop := ∀ k : ℕ, Integrable (fun x : ℝ => x^k) e.law

/-- The real signal directions in Assumption 2.2.  The size is shifted by a
fixed integer, which leaves all limits as the size tends to infinity unchanged. -/
structure Signal (r : ℕ) where
  θ : Fin r → ℝ
  positive : ∀ j, 0 < θ j
  ordered : Antitone θ
  u : (n : ℕ) → Fin r → Dim r n → ℝ
  v : (n : ℕ) → Fin r → Dim r n → ℝ
  uu : ∀ n j k, ∑ a, u n j a * u n k a = if j = k then 1 else 0
  vv : ∀ n j k, ∑ a, v n j a * v n k a = if j = k then 1 else 0
  uv : ∀ n j k, ∑ a, u n j a * v n k a = 0

/-- Real skew-symmetric array, including zero diagonal. -/
def skew {Ω : Type*} (e : Upper → Ω → ℝ) (r n : ℕ) (ω : Ω) :
    Matrix (Dim r n) (Dim r n) ℝ := fun a b =>
  if h : a.val < b.val then e ⟨(a.val,b.val), h⟩ ω
  else if h' : b.val < a.val then -e ⟨(b.val,a.val),h'⟩ ω else 0

def W {Ω : Type*} (e : Upper → Ω → ℝ) (r n : ℕ) (ω : Ω) :
    Matrix (Dim r n) (Dim r n) ℂ := fun a b =>
  Complex.I * (skew e r n ω a b : ℂ) / (Real.sqrt (n + (2*r+1) : ℕ) : ℂ)

lemma skew_trans {Ω : Type*} (e : Upper → Ω → ℝ) (r n : ℕ) (ω : Ω)
    (a b : Dim r n) : skew e r n ω b a = -skew e r n ω a b := by
  unfold skew
  split_ifs <;> first | rfl | exact neg_neg _ | exact (neg_neg _).symm | exact neg_zero.symm | omega

lemma W_hermitian {Ω : Type*} (e : Upper → Ω → ℝ) (r n : ℕ) (ω : Ω) :
    (W e r n ω).IsHermitian := by
  ext a b
  simp [W, Matrix.conjTranspose_apply, skew_trans e r n ω a b, Complex.conj_I]

/-- Complex spike columns, ordered in pairs, with the positive sign first. -/
def U {r} (s : Signal r) (n : ℕ) : Matrix (Dim r n) (Spike r) ℂ := fun a j =>
  ((s.u n j.1 a : ℂ) + (if j.2 then 1 else -1) * Complex.I * (s.v n j.1 a : ℂ)) /
    (Real.sqrt 2 : ℂ)

def strength {r} (s : Signal r) (j : Spike r) : ℝ := if j.2 then -s.θ j.1 else s.θ j.1

def Θ {r} (s : Signal r) : Matrix (Spike r) (Spike r) ℂ := Matrix.diagonal (fun j => (strength s j : ℂ))

def S {r} (s : Signal r) (n : ℕ) : Matrix (Dim r n) (Dim r n) ℝ := fun a b =>
  ∑ j, s.θ j * (s.u n j a * s.v n j b - s.v n j a * s.u n j b)

def perturb {r} (s : Signal r) (n : ℕ) := U s n * Θ s * (U s n)ᴴ

def H {Ω : Type*} {r} (e : Upper → Ω → ℝ) (s : Signal r) (n : ℕ) (ω : Ω) :=
  W e r n ω + perturb s n

lemma perturb_hermitian {r} (s : Signal r) (n : ℕ) : (perturb s n).IsHermitian := by
  have hd : (Θ s)ᴴ = Θ s := by
    simp [Θ, Matrix.diagonal_conjTranspose]
  change (perturb s n)ᴴ = perturb s n
  simp [perturb, Matrix.conjTranspose_mul, hd, Matrix.mul_assoc]

lemma H_hermitian {Ω : Type*} {r} (e : Upper → Ω → ℝ) (s : Signal r) (n : ℕ) (ω : Ω) :
    (H e s n ω).IsHermitian := (W_hermitian e r n ω).add (perturb_hermitian s n)

/-- Ordered, zero-indexed eigenvalues. -/
def eig {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (j : Fin N) : ℝ :=
  hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm j)

lemma eig_antitone {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Antitone (eig hA) := fun _ _ hij => hA.eigenvalues₀_antitone hij

def eigen {Ω : Type*} {r} (e : Upper → Ω → ℝ) (s : Signal r) (n : ℕ) (ω : Ω) (j : ℕ) : ℝ :=
  if h : j < n + (2*r+1) then eig (H_hermitian e s n ω) ⟨j,h⟩ else 0

def m {r} (s : Signal r) (σ : ℝ) : ℕ := (Finset.univ.filter fun j => σ < s.θ j).card

def location {r} (s : Signal r) (σ : ℝ) (j : Fin r) := s.θ j + σ^2 / s.θ j

def limit {r} (s : Signal r) (σ : ℝ) (j : ℕ) : ℝ :=
  if h : j < r then if σ < s.θ ⟨j,h⟩ then location s σ ⟨j,h⟩ else 2*σ else 2*σ

/-- The shift of the noise matrix appearing in the resolvent. -/
def shift {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) := A - z • (1 : Matrix (Fin N) (Fin N) ℂ)

def G {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) := (shift A z)⁻¹

def M {N r : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (V : Matrix (Fin N) (Spike r) ℂ) (z : ℂ) :=
  Vᴴ * G A z * V

def Fₙ {N r : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (V : Matrix (Fin N) (Spike r) ℂ)
    (D : Matrix (Spike r) (Spike r) ℂ) (z : ℂ) := (1 + D * M A V z).det

/-- Lemma A.1, equation (12). -/
lemma determinant_identity {N r : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix (Fin N) (Spike r) ℂ) (D : Matrix (Spike r) (Spike r) ℂ) (z : ℂ)
    (h : (shift A z).det ≠ 0) :
    (shift (A + V * D * Vᴴ) z).det = (shift A z).det * Fₙ A V D z := by
  have he : shift (A + V * D * Vᴴ) z = shift A z + V * (D * Vᴴ) := by
    unfold shift
    rw [← Matrix.mul_assoc]
    abel
  rw [he, Matrix.det_add_mul V (D * Vᴴ) (isUnit_iff_ne_zero.mpr h)]
  simp [Fₙ, M, G, Matrix.mul_assoc]

/-- Lemma A.1, equation (11), in characteristic-determinant form. -/
lemma determinant_criterion {N r : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix (Fin N) (Spike r) ℂ) (D : Matrix (Spike r) (Spike r) ℂ) (z : ℂ)
    (h : (shift A z).det ≠ 0) :
    (shift (A+V*D*Vᴴ) z).det = 0 ↔ Fₙ A V D z = 0 := by
  rw [determinant_identity A V D z h, mul_eq_zero, or_iff_right h]

/-- Equation (10): the columns are orthonormal. -/
lemma U_isometry {r} (s : Signal r) (n : ℕ) : (U s n)ᴴ * U s n = 1 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have huu (j k : Fin r) : ∑ a, (s.u n j a : ℂ) * (s.u n k a : ℂ) =
      if j = k then 1 else 0 := by
    by_cases h : j = k <;> simpa [h] using congrArg Complex.ofReal (s.uu n j k)
  have hvv (j k : Fin r) : ∑ a, (s.v n j a : ℂ) * (s.v n k a : ℂ) =
      if j = k then 1 else 0 := by
    by_cases h : j = k <;> simpa [h] using congrArg Complex.ofReal (s.vv n j k)
  have huv (j k : Fin r) : ∑ a, (s.u n j a : ℂ) * (s.v n k a : ℂ) = 0 := by
    exact_mod_cast s.uv n j k
  have hvu (j k : Fin r) : ∑ a, (s.v n j a : ℂ) * (s.u n k a : ℂ) = 0 := by
    simpa only [mul_comm] using huv k j
  ext ⟨j,b⟩ ⟨k,c⟩
  change (∑ a, star (U s n a (j,b)) * U s n a (k,c)) = _
  let B : ℂ := if b then 1 else -1
  let C : ℂ := if c then 1 else -1
  have hi : ∀ a : Dim r n, star (U s n a (j,b)) * U s n a (k,c) =
      ((s.u n j a : ℂ) * s.u n k a + C * Complex.I * ((s.u n j a : ℂ) * s.v n k a) -
        B * Complex.I * ((s.v n j a : ℂ) * s.u n k a) + B * C * ((s.v n j a : ℂ) * s.v n k a)) / 2 := by
    intro a
    have hb : star B = B := by cases b <;> simp [B]
    simp only [U, Prod.fst, Prod.snd]
    change star (((s.u n j a : ℂ) + B * Complex.I * s.v n j a) / (Real.sqrt 2 : ℂ)) * _ = _
    simp only [star_div₀, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    have hb' : (starRingEnd ℂ) B = B := hb
    rw [hb']
    change (((s.u n j a : ℂ) + B * (-Complex.I) * s.v n j a) / (Real.sqrt 2 : ℂ)) *
      (((s.u n k a : ℂ) + C * Complex.I * s.v n k a) / (Real.sqrt 2 : ℂ)) = _
    rw [div_mul_div_comm, ← pow_two, hs]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hi]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    huu, hvv, huv, hvu, mul_zero, add_zero, sub_zero]
  by_cases hj : j = k <;> cases b <;> cases c <;> simp [B,C,hj,Matrix.one_apply]

/-- Equation (10): the complex perturbation is exactly i times the real signal. -/
lemma perturb_eq {r} (s : Signal r) (n : ℕ) (a b : Dim r n) :
    perturb s n a b = Complex.I * (S s n a b : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  unfold perturb Θ
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, strength, U, Bool.false_eq_true, if_false, if_true, S,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [star_div₀, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    map_neg, map_one, map_mul, Complex.ofReal_neg, one_mul, neg_mul, neg_neg]
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp
  linear_combination - (Complex.I * ((s.u n j a : ℂ) * s.v n j b - s.v n j a * s.u n j b) * s.θ j) * hs


lemma norm_U_le {r} (s : Signal r) (n : ℕ) : ‖U s n‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (U s n)
  rw [U_isometry] at h
  have ho : ‖(1 : Matrix (Spike r) (Spike r) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun i => by simp)
  nlinarith [norm_nonneg (U s n)]

lemma norm_perturb_le {r} (s : Signal r) (n : ℕ) : ‖perturb s n‖ ≤ ‖Θ s‖ := by
  have h := norm_U_le s n
  have h₁ := Matrix.l2_opNorm_mul (U s n * Θ s) (U s n)ᴴ
  have h₂ := Matrix.l2_opNorm_mul (U s n) (Θ s)
  rw [Matrix.l2_opNorm_conjTranspose] at h₁
  calc
    ‖perturb s n‖ ≤ ‖U s n * Θ s‖ * ‖U s n‖ := h₁
    _ ≤ (‖U s n‖ * ‖Θ s‖) * 1 := mul_le_mul h₂ h (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖Θ s‖ := by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (Θ s))

lemma rank_perturb {r} (s : Signal r) (n : ℕ) : (perturb s n).rank ≤ 2*r := by
  calc
    (perturb s n).rank ≤ (U s n * Θ s).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Spike r) := Matrix.rank_le_card_width _
    _ = 2*r := by simp [Spike, mul_comm]

lemma eig_mem_spectrum {N} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (j : Fin N) :
    eig hA j ∈ spectrum ℝ A := by
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  obtain ⟨i, hi⟩ := e.surjective (Fin.cast (Fintype.card_fin N).symm j)
  have h := hA.eigenvalues_mem_spectrum_real i
  simpa [eig, Matrix.IsHermitian.eigenvalues, e, ← hi] using h

lemma eig_abs_le_norm {N} [NeZero N] {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (j : Fin N) :
    |eig hA j| ≤ ‖A‖ := by
  simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem (eig_mem_spectrum hA j)

lemma shift_det_product {N} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (z : ℂ) :
    (shift A z).det = (-1 : ℂ)^N * ∏ j : Fin N, (z - (eig hA j : ℂ)) := by
  have h := congrArg (Polynomial.eval z) hA.charpoly_eq
  simp only [Matrix.eval_charpoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at h
  have he : (Matrix.scalar (Fin N)) z - A = -shift A z := by
    simp [shift, Matrix.scalar, Matrix.smul_eq_diagonal_mul, Matrix.diagonal_one, Matrix.mul_one]
  rw [he, Matrix.det_neg, Fintype.card_fin] at h
  have hp : (∏ i : Fin N, (z - (hA.eigenvalues i : ℂ))) = ∏ j : Fin N, (z - (eig hA j : ℂ)) := by
    unfold Matrix.IsHermitian.eigenvalues eig
    let e : Fin N ≃ Fin N := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (Fin.castOrderIso (Fintype.card_fin N)).toEquiv
    exact Fintype.prod_equiv e _ _ (fun i => by simp [e])
  change (-1 : ℂ)^N * (shift A z).det = ∏ i : Fin N, (z - (hA.eigenvalues i : ℂ)) at h
  rw [hp] at h
  calc
    _ = (-1 : ℂ)^N * ((-1 : ℂ)^N * (shift A z).det) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    _ = _ := by rw [h]

/-- The upper-tail count of the empirical spectral measure (with multiplicity). -/
def countAbove {N} (v : Fin N → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun i => t < v i).card

lemma countAbove_gt_iff {N} {v : Fin N → ℝ} (hv : Antitone v) (j : Fin N) (t : ℝ) :
    j.val < countAbove v t ↔ t < v j := by
  classical
  constructor
  · intro hc
    by_contra hn
    have hs : (Finset.univ.filter fun i => t < v i) ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hi ⊢
      by_contra! hij
      exact hn (hi.trans_le (hv hij))
    have := Finset.card_le_card hs
    rw [Fin.card_Iio] at this
    exact (not_le_of_gt hc) this
  · intro hj
    have hs : Finset.Iic j ⊆ (Finset.univ.filter fun i => t < v i) := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp [hj.trans_le (hv hi)]
    have := Finset.card_le_card hs
    rw [Fin.card_Iic] at this
    unfold countAbove
    omega

lemma countAbove_le_iff {N} {v : Fin N → ℝ} (hv : Antitone v) (j : Fin N) (t : ℝ) :
    countAbove v t ≤ j.val ↔ v j ≤ t := by
  simpa only [not_lt] using not_congr (countAbove_gt_iff hv j t)

lemma supercritical_iff {r} (s : Signal r) (σ : ℝ) (j : Fin r) : j.val < m s σ ↔ σ < s.θ j :=
  countAbove_gt_iff s.ordered j σ

lemma location_gt_edge {r} (s : Signal r) {σ : ℝ} (j : Fin r) (hj : σ < s.θ j) :
    2*σ < location s σ j := by
  unfold location
  have h := s.positive j
  have hp : 0 < (s.θ j - σ)^2 := sq_pos_of_pos (sub_pos.mpr hj)
  have he : 2*σ - s.θ j < σ^2 / s.θ j := (lt_div_iff₀ h).2 (by nlinarith)
  linarith


/-- The density and Stieltjes transform of the variance-σ² semicircle law. -/
def scDensity (σ x : ℝ) := if |x| ≤ 2*σ then Real.sqrt (4*σ^2-x^2) / (2*Real.pi*σ^2) else 0

def scTail (σ t : ℝ) : ℝ := ∫ x in Set.Ioi t, scDensity σ x

def sc (σ : ℝ) (z : ℂ) : ℂ := ∫ x : ℝ, (scDensity σ x : ℂ) / ((x : ℂ)-z)

def rightDomain (σ : ℝ) : Set ℂ := {z | 2*σ < z.re}

/-! External results. All random matrix inputs below are specialized to the
purely imaginary Hermitian Wigner ensemble of Assumption 2.1. -/

/-- Bai and Silverstein (2010), Theorem 2.5: semicircle law, evaluated at a
continuity point of its distribution function. -/
axiom baiSilverstein_semicircle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (r : ℕ) (t : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (countAbove (eig (W_hermitian e.entry r n ω)) t : ℝ) /
      (n + (2*r+1) : ℕ)) atTop (𝓝 (scTail σ t))

/-- Bai (1999), Theorem 2.12 / Bai and Silverstein (2010), Theorem 5.2:
Bai–Yin norm limit for a Hermitian Wigner array. -/
axiom baiYin_norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (r : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ‖W e.entry r n ω‖) atTop (𝓝 (2*σ))

/-- Bai and Silverstein (2010), Theorem A.43 (Lemma A.3 in the paper).
Unnormalized empirical spectral tail counts differ by at most the rank. -/
axiom rank_inequality {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    countAbove (eig hA) t ≤ countAbove (eig hB) t + (A-B).rank

/-- Weyl's eigenvalue inequality, used in Appendix B.1 (also follows from
Courant–Fischer, Lemma A.2). -/
axiom weyl {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin N) :
    |eig hA j - eig hB j| ≤ ‖A-B‖

/-- Semicircle Stieltjes transform identities (Bai and Silverstein (2010),
semicircle law and its Stieltjes transform). -/
axiom semicircle_transform {σ : ℝ} (hσ : 0 < σ) :
    AnalyticOnNhd ℂ (sc σ) (rightDomain σ) ∧
      ∀ z ∈ rightDomain σ, (σ : ℂ)^2 * (sc σ z)^2 + z * sc σ z + 1 = 0 ∧
        ‖sc σ z‖ < 1/σ

/-- Erdős et al. (2013b), Theorem 2.3, and Bloemendal et al. (2014), Theorem 2.14.
Fixed nonreal spectral parameter, in the normalization of (2). The stochastic
 domination bound gives summable exceptional probabilities for each fixed
 error tolerance. Here the two unit vectors are columns of an isometry. -/
axiom isotropic_local_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ)
    (ha : AllMoments e) (r : ℕ) (V : (n : ℕ) → Matrix (Dim r n) (Spike r) ℂ)
    (hv : ∀ n, (V n)ᴴ * V n = 1) (z : ℂ) (hz : z.im ≠ 0) (i j : Spike r)
    (ε : ℝ) (hε : 0 < ε) :
    (∑' n, μ {ω | ε ≤ ‖M (W e.entry r n ω) (V n) z i j -
      (sc σ z • (1 : Matrix (Spike r) (Spike r) ℂ)) i j‖}) ≠ ∞

/-- Classical Rouché theorem, in its factored form. Each factor z-a contributes
one zero, including repetitions. The analytic factors are nonvanishing on
the entire closed disk. -/
axiom rouche_factored {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Finset ι) (B : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (f g : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R))
    (hnf : ∀ z ∈ Metric.closedBall c R, f z ≠ 0)
    (hng : ∀ z ∈ Metric.closedBall c R, g z ≠ 0)
    (hclose : ∀ z ∈ Metric.sphere c R,
      ‖g z * (∏ i ∈ B, (z - b i)) - f z * (∏ i ∈ A, (z - a i))‖ <
      ‖f z * (∏ i ∈ A, (z - a i))‖) :
    (A.filter fun i => a i ∈ Metric.ball c R).card =
      (B.filter fun i => b i ∈ Metric.ball c R).card

/-- Pointwise convergence in Proposition A.8 at nonreal parameters, by
Borel–Cantelli and countable error tolerances. -/
lemma local_law_pointwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) (z : ℂ) (hz : z.im ≠ 0) (i j : Spike r) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => M (W e.entry r n ω) (U s n) z i j) atTop
      (𝓝 ((sc σ z • (1 : Matrix (Spike r) (Spike r) ℂ)) i j)) := by
  have h (k : ℕ) := ae_eventually_notMem (isotropic_local_law μ hσ e ha r (U s) (U_isometry s) z hz i j
    (1 / (k+1 : ℝ)) (by positivity))
  filter_upwards [ae_all_iff.mpr h] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hω k)
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  exact (lt_of_not_ge hn').trans_le (le_of_lt hk)

lemma local_law_matrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) (z : ℂ) (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => M (W e.entry r n ω) (U s n) z) atTop
      (𝓝 (sc σ z • (1 : Matrix (Spike r) (Spike r) ℂ))) := by
  have h : ∀ᵐ ω ∂μ, ∀ i j : Spike r,
      Tendsto (fun n => M (W e.entry r n ω) (U s n) z i j) atTop
        (𝓝 ((sc σ z • (1 : Matrix (Spike r) (Spike r) ℂ)) i j)) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => local_law_pointwise hσ e ha s z hz i j
  filter_upwards [h] with ω hω
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j

/-- Resolvent bound away from the spectral-norm disk. -/
lemma resolvent_unit {N} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (hz : ‖A‖ < z.re) : IsUnit (shift A z) := by
  have hn : ‖A‖ < ‖z‖ := hz.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have h : z ∉ spectrum ℂ A := fun h => (not_le_of_gt hn) (spectrum.norm_le_norm_of_mem h)
  have hz' : IsUnit (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - A) := spectrum.notMem_iff.mp h
  have he : shift A z = -(algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - A) := by
    simp [shift, Algebra.algebraMap_eq_smul_one]
  rw [he]
  exact hz'.neg

lemma resolvent_bound {N} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (hz : ‖A‖ < z.re) : ‖G A z‖ ≤ 1 / (z.re - ‖A‖) := by
  have hu := resolvent_unit A z hz
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he := Matrix.mul_nonsing_inv (shift A z) hdet
  have he' : z • G A z = A * G A z - 1 := by
    unfold G
    rw [shift, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at he
    change A * (shift A z)⁻¹ - z • (shift A z)⁻¹ = 1 at he
    rw [← he]
    abel
  have hh : ‖z‖ * ‖G A z‖ ≤ ‖A‖ * ‖G A z‖ + 1 := by
    rw [← norm_smul, he']
    exact (norm_sub_le _ _).trans (by rw [norm_one]; gcongr; exact norm_mul_le _ _)
  have hre : z.re * ‖G A z‖ ≤ ‖z‖ * ‖G A z‖ :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Complex.abs_re_le_norm z)) (norm_nonneg _)
  apply (le_div_iff₀ (sub_pos.mpr hz)).2
  nlinarith

lemma resolvent_difference {N} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (a b : ℂ)
    (ha : ‖A‖ < a.re) (hb : ‖A‖ < b.re) : G A a - G A b = (a-b) • (G A a * G A b) := by
  have h₁ := Matrix.nonsing_inv_mul (shift A a) ((Matrix.isUnit_iff_isUnit_det _).mp (resolvent_unit A a ha))
  have h₂ := Matrix.mul_nonsing_inv (shift A b) ((Matrix.isUnit_iff_isUnit_det _).mp (resolvent_unit A b hb))
  have he : shift A b - shift A a = (a-b) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    unfold shift
    rw [sub_smul]
    abel
  calc
    _ = G A a * (shift A b - shift A a) * G A b := by
      unfold G
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h₂, h₁, Matrix.mul_one, Matrix.one_mul]
    _ = _ := by rw [he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]


lemma compressed_lipschitz {N r} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (V : Matrix (Fin N) (Spike r) ℂ) (hV : ‖V‖ ≤ 1) (a b : ℂ) (d : ℝ)
    (hd : 0 < d) (ha : ‖A‖ + d ≤ a.re) (hb : ‖A‖ + d ≤ b.re) :
    ‖M A V a - M A V b‖ ≤ (1/d)^2 * dist a b := by
  have ha' : ‖A‖ < a.re := by linarith
  have hb' : ‖A‖ < b.re := by linarith
  have hGa : ‖G A a‖ ≤ 1/d := (resolvent_bound A a ha').trans (by gcongr; linarith)
  have hGb : ‖G A b‖ ≤ 1/d := (resolvent_bound A b hb').trans (by gcongr; linarith)
  have hdiff : ‖G A a - G A b‖ ≤ ‖a-b‖ * ((1/d)*(1/d)) := by
    rw [resolvent_difference A a b ha' hb', norm_smul]
    gcongr
    exact (norm_mul_le _ _).trans (mul_le_mul hGa hGb (norm_nonneg _) (by positivity))
  have he : M A V a - M A V b = Vᴴ * (G A a - G A b) * V := by
    simp [M, Matrix.mul_sub, Matrix.sub_mul]
  rw [he]
  calc
    _ ≤ ‖Vᴴ * (G A a - G A b)‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Vᴴ‖ * ‖G A a - G A b‖) * ‖V‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * (‖a-b‖ * ((1/d)*(1/d)))) * 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
    _ = _ := by rw [dist_eq_norm]; ring

def Q (σ : ℝ) (r : ℕ) (z : ℂ) : Matrix (Spike r) (Spike r) ℂ := sc σ z • 1

lemma Q_continuous {σ : ℝ} (hσ : 0 < σ) (r : ℕ) : ContinuousOn (Q σ r) (rightDomain σ) :=
  (semicircle_transform hσ).1.continuousOn.smul continuousOn_const

/-- A nonreal point can be chosen arbitrarily close while keeping the real part. -/
lemma nearby_nonreal (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℂ, w.re = z.re ∧ w.im ≠ 0 ∧ dist w z < δ := by
  by_cases hz : z.im = 0
  · refine ⟨z + (δ/2 : ℝ) * Complex.I, ?_, ?_, ?_⟩
    · simp [Complex.add_re, Complex.mul_re]
    · simp [Complex.add_im, Complex.mul_im, hz]; positivity
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
  · exact ⟨z, rfl, hz, by simpa⟩

/-- Lemma A.9: compact uniform convergence via the resolvent identity and a
finite cover by nonreal test points. The finite covers for countably many
error tolerances give a single full-measure event. -/
lemma uniform_compression {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ rightDomain σ) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n z => M (W e.entry r n ω) (U s n) z) (Q σ r) atTop K := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    let δ := (z₀.re - 2*σ)/2
    have hd : 0 < δ := by have := hKD hz₀; change 2*σ < z₀.re at this; dsimp [δ]; linarith
    have hKre : ∀ z ∈ K, 2*σ + 2*δ ≤ z.re := by
      intro z hz
      have h := hmin hz
      dsimp [δ, IsMinOn, IsMinFilter] at *
      linarith
    have hε (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
        ∀ z ∈ K, dist (Q σ r z) (M (W e.entry r n ω) (U s n) z) < ε := by
      let η := ε / (8 * ((1/δ)^2 + 1))
      have hη : 0 < η := by dsimp [η]; positivity
      have heq : (1/δ)^2 * (2*η) < ε/3 := by
        dsimp [η]
        have hh : 0 < (8 * ((1/δ)^2 + 1)) := by positivity
        apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
        field_simp
        nlinarith [sq_nonneg (1/δ)]
      have hchoice : ∀ x : K, ∃ d : ℝ, 0 < d ∧ d ≤ η ∧
          ∃ w : ℂ, w.re = x.val.re ∧ w.im ≠ 0 ∧ dist w x.val < d ∧
            dist (Q σ r w) (Q σ r x.val) < ε/6 ∧
            ∀ z ∈ K, dist z x.val < d → dist (Q σ r z) (Q σ r x.val) < ε/6 := by
        intro x
        have hc := Q_continuous hσ r x.val (hKD x.property)
        obtain ⟨d,hd',hcont⟩ := (Metric.continuousWithinAt_iff.mp hc) (ε/6) (by positivity)
        let d' := min d η
        have hd'' : 0 < d' := lt_min hd' hη
        obtain ⟨w,hwr,hwi,hwd⟩ := nearby_nonreal x.val hd''
        refine ⟨d',hd'',min_le_right _ _,w,hwr,hwi,hwd,?_,?_⟩
        · apply hcont
          · change 2*σ < w.re
            rw [hwr]
            exact hKD x.property
          · exact hwd.trans_le (min_le_left _ _)
        · intro z hz hzx
          exact hcont (hKD hz) (hzx.trans_le (min_le_left _ _))
      choose d hdpos hdη w hwre hwim hwd hwQ hzQ using hchoice
      have hcover : K ⊆ ⋃ x : K, Metric.ball x.val (d x) := by
        intro z hz
        exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩, Metric.mem_ball_self (hdpos ⟨z,hz⟩)⟩
      obtain ⟨T,hT⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.val (d x))
        (fun _ => Metric.isOpen_ball) hcover
      have hpoints : ∀ᵐ ω ∂μ, ∀ x : T,
          Tendsto (fun n => M (W e.entry r n ω) (U s n) (w x.val)) atTop (𝓝 (Q σ r (w x.val))) :=
        ae_all_iff.mpr fun x => local_law_matrix hσ e ha s (w x.val) (hwim x.val)
      filter_upwards [baiYin_norm μ hσ e r, hpoints] with ω hnorm hpts
      have hn := hnorm.eventually_lt_const (show 2*σ < 2*σ+δ by linarith)
      have hp : ∀ᶠ n in atTop, ∀ x : T,
          dist (M (W e.entry r n ω) (U s n) (w x.val)) (Q σ r (w x.val)) < ε/3 :=
        eventually_all.mpr (fun x => (Metric.tendsto_nhds.mp (hpts x)) (ε/3) (by positivity))
      -- T is finite; use a finite intersection of the eventual assertions.
      filter_upwards [hn,hp] with n hn hp z hz
      obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hT hz)
      obtain ⟨hxT,hzx⟩ := Set.mem_iUnion.mp hx
      have hzx' : dist z x.val < d x := hzx
      have hzw : dist z (w x) < 2*η := by
        calc
          _ ≤ dist z x.val + dist x.val (w x) := dist_triangle _ _ _
          _ < 2*η := by rw [dist_comm x.val (w x)]; linarith [hdη x, hwd x]
      have hnz : ‖W e.entry r n ω‖ + δ ≤ z.re := by linarith [hKre z hz]
      have hnw : ‖W e.entry r n ω‖ + δ ≤ (w x).re := by rw [hwre]; linarith [hKre x.val x.property]
      have hc := compressed_lipschitz (W e.entry r n ω) (U s n) (norm_U_le s n) z (w x) δ hd hnz hnw
      have hdist : dist (M (W e.entry r n ω) (U s n) z) (M (W e.entry r n ω) (U s n) (w x)) < ε/3 := by
        rw [dist_eq_norm]
        exact hc.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hzw.le (sq_nonneg _)) heq)
      have hQ := dist_triangle (Q σ r z) (Q σ r x.val) (Q σ r (w x))
      rw [dist_comm (Q σ r x.val) (Q σ r (w x))] at hQ
      have hQ' : dist (Q σ r z) (Q σ r (w x)) < ε/3 := by linarith [hzQ x z hz hzx', hwQ x]
      calc
        _ ≤ dist (Q σ r z) (Q σ r (w x)) + dist (Q σ r (w x)) (M (W e.entry r n ω) (U s n) z) := dist_triangle _ _ _
        _ ≤ dist (Q σ r z) (Q σ r (w x)) + (dist (Q σ r (w x)) (M (W e.entry r n ω) (U s n) (w x)) + dist (M (W e.entry r n ω) (U s n) (w x)) (M (W e.entry r n ω) (U s n) z)) := by gcongr; exact dist_triangle _ _ _
        _ < ε := by
          have hp' := hp ⟨x,hxT⟩
          change dist (M (W e.entry r n ω) (U s n) (w x)) (Q σ r (w x)) < ε/3 at hp'
          rw [dist_comm] at hp' hdist
          linarith
    have hcount : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop,
        ∀ z ∈ K, dist (Q σ r z) (M (W e.entry r n ω) (U s n) z) < 1/(k+1 : ℝ) :=
      ae_all_iff.mpr fun k => hε _ (by positivity)
    filter_upwards [hcount] with ω hω
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε'
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε'
    filter_upwards [hω k] with n hn z hz
    exact (hn z hz).trans hk
  · have he : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [he, tendstoUniformlyOn_empty]


def F {r} (s : Signal r) (σ : ℝ) (z : ℂ) : ℂ := (1 + Θ s * Q σ r z).det

lemma norm_Q_le {σ : ℝ} (hσ : 0 < σ) (r : ℕ) {z : ℂ} (hz : z ∈ rightDomain σ) :
    ‖Q σ r z‖ ≤ 1/σ := by
  have h1 : ‖(1 : Matrix (Spike r) (Spike r) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 (by simp)
  rw [Q, norm_smul]
  calc
    _ ≤ (1/σ) * 1 := mul_le_mul ((semicircle_transform hσ).2 z hz).2.le h1 (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- Determinant convergence (21) in Lemma A.9. -/
lemma uniform_determinant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ rightDomain σ) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n z => Fₙ (W e.entry r n ω) (U s n) (Θ s) z) (F s σ) atTop K := by
  filter_upwards [uniform_compression hσ e ha s K hK hKD] with ω hω
  let f : Matrix (Spike r) (Spike r) ℂ → ℂ := fun X => (1 + Θ s * X).det
  have hf : Continuous f := by dsimp [f]; fun_prop
  let B := Metric.closedBall (0 : Matrix (Spike r) (Spike r) ℂ) (1/σ+1)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hQ : ∀ z ∈ K, Q σ r z ∈ B := by
    intro z hz
    simpa [B, Metric.mem_closedBall, dist_zero_right] using (norm_Q_le hσ r (hKD hz)).trans (by linarith : 1/σ ≤ 1/σ+1)
  have hM : ∀ᶠ n in atTop, ∀ z ∈ K, M (W e.entry r n ω) (U s n) z ∈ B := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hω) 1 zero_lt_one] with n hn z hz
    change dist (M (W e.entry r n ω) (U s n) z) 0 ≤ 1/σ+1
    have h := (dist_triangle (M (W e.entry r n ω) (U s n) z) (Q σ r z) 0)
    rw [dist_zero_right, dist_comm (M _ _ z)] at h
    have hq := norm_Q_le hσ r (hKD hz)
    rw [dist_zero_right] at h
    rw [dist_zero_right]
    linarith [hn z hz]
  exact (hB.uniformContinuousOn_of_continuous hf.continuousOn).comp_tendstoUniformlyOn_eventually hM hQ hω

/-- A.10: no finite-n determinant zeros on a compact set on which the
limiting determinant is nonzero. -/
lemma compact_exclusion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ rightDomain σ)
    (hF : ∀ z ∈ K, F s σ z ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ z ∈ K, Fₙ (W e.entry r n ω) (U s n) (Θ s) z ≠ 0 := by
  by_cases hne : K.Nonempty
  · have hc : ContinuousOn (F s σ) K := by
      unfold F
      have hc : Continuous (fun X : Matrix (Spike r) (Spike r) ℂ => (1 + Θ s * X).det) := by fun_prop
      exact hc.comp_continuousOn ((Q_continuous hσ r).mono hKD)
    obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne hc.norm
    have hp : 0 < ‖F s σ z‖ := norm_pos_iff.mpr (hF z hz)
    filter_upwards [uniform_determinant hσ e ha s K hK hKD] with ω hω
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hω _ hp] with n hn a hka
    intro he
    have hh := hn a hka
    rw [he, dist_zero_right] at hh
    exact (not_lt_of_ge (hmin hka)) hh
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

lemma F_product {r} (s : Signal r) (σ : ℝ) (z : ℂ) :
    F s σ z = ∏ j : Fin r, (1+(s.θ j : ℂ)*sc σ z)*(1-(s.θ j : ℂ)*sc σ z) := by
  have he : 1 + Θ s * Q σ r z = Matrix.diagonal (fun j => 1+(strength s j : ℂ)*sc σ z) := by
    rw [Q, Matrix.mul_smul, Matrix.mul_one, Θ]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, hij, smul_eq_mul, mul_comm]
  rw [F, he, Matrix.det_diagonal, Fintype.prod_prod_type]
  simp [Fintype.prod_bool, strength, sub_eq_add_neg, mul_comm]

lemma sc_ne_zero {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : z ∈ rightDomain σ) : sc σ z ≠ 0 := by
  intro h
  have hq := ((semicircle_transform hσ).2 z hz).1
  simp [h] at hq

lemma one_add_sc_ne {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) (ha' : a ≤ σ)
    {z : ℂ} (hz : z ∈ rightDomain σ) : 1+(a : ℂ)*sc σ z ≠ 0 := by
  intro h
  have he : (a : ℂ)*sc σ z = -1 := by linear_combination h
  have hn := congrArg norm he
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, norm_neg, norm_one] at hn
  have hlt := ((semicircle_transform hσ).2 z hz).2
  have hp : σ * ‖sc σ z‖ < 1 := by
    have := (lt_div_iff₀ hσ).mp hlt
    nlinarith
  have := mul_le_mul_of_nonneg_right ha' (norm_nonneg (sc σ z))
  linarith

lemma one_sub_sc_ne {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    {z : ℂ} (hz : z ∈ rightDomain σ) : 1-(a : ℂ)*sc σ z ≠ 0 := by
  intro h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hm : sc σ z = 1/(a : ℂ) := by apply (eq_div_iff ha0).2; linear_combination -h
  have hq := ((semicircle_transform hσ).2 z hz).1
  rw [hm] at hq
  have he : z = -((a : ℂ)+(σ : ℂ)^2/(a : ℂ)) := by
    field_simp at hq ⊢
    linear_combination hq
  have hre := congrArg Complex.re he
  have hneg : 0 < a+σ^2/a := by positivity
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.ofReal_re] at hre
  change 2*σ < z.re at hz
  linarith

/-- A single supercritical factor has one simple zero at its predicted
location. The other factor is analytic and nonvanishing. -/
def factor {r} (s : Signal r) (σ : ℝ) (j : Fin r) (z : ℂ) : ℂ :=
  if σ < s.θ j then
    (-sc σ z / (1+((σ^2/s.θ j : ℝ) : ℂ)*sc σ z)) * (1-(s.θ j : ℂ)*sc σ z)
  else (1+(s.θ j : ℂ)*sc σ z)*(1-(s.θ j : ℂ)*sc σ z)

def multiplier {r} (s : Signal r) (σ : ℝ) (z : ℂ) : ℂ := ∏ j, factor s σ j z

lemma factor_analytic_nonzero {r} (s : Signal r) {σ : ℝ} (hσ : 0 < σ) (j : Fin r) :
    AnalyticOnNhd ℂ (factor s σ j) (rightDomain σ) ∧
      ∀ z ∈ rightDomain σ, factor s σ j z ≠ 0 := by
  have hsc := (semicircle_transform hσ).1
  have h1 : AnalyticOnNhd ℂ (fun z => 1+(s.θ j : ℂ)*sc σ z) (rightDomain σ) :=
    analyticOnNhd_const.add (analyticOnNhd_const.mul hsc)
  have h2 : AnalyticOnNhd ℂ (fun z => 1-(s.θ j : ℂ)*sc σ z) (rightDomain σ) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul hsc)
  by_cases hj : σ < s.θ j
  · have hcoef : σ^2/s.θ j ≤ σ := by apply (div_le_iff₀ (s.positive j)).2; nlinarith
    have hn : ∀ z ∈ rightDomain σ, 1+((σ^2/s.θ j : ℝ) : ℂ)*sc σ z ≠ 0 :=
      fun z hz => one_add_sc_ne hσ (div_nonneg (sq_nonneg _) (s.positive j).le) hcoef hz
    have hden : AnalyticOnNhd ℂ (fun z => 1+((σ^2/s.θ j : ℝ) : ℂ)*sc σ z) (rightDomain σ) :=
      analyticOnNhd_const.add (analyticOnNhd_const.mul hsc)
    unfold factor
    simp only [if_pos hj]
    exact ⟨(hsc.neg.div hden hn).mul h2, fun z hz =>
      mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (sc_ne_zero hσ hz)) (hn z hz)) (one_sub_sc_ne hσ (s.positive j) hz)⟩
  · unfold factor
    simp only [if_neg hj]
    exact ⟨h1.mul h2, fun z hz => mul_ne_zero (one_add_sc_ne hσ (s.positive j).le (le_of_not_gt hj) hz)
      (one_sub_sc_ne hσ (s.positive j) hz)⟩

lemma multiplier_analytic {r} (s : Signal r) {σ : ℝ} (hσ : 0 < σ) :
    AnalyticOnNhd ℂ (multiplier s σ) (rightDomain σ) :=
  Finset.analyticOnNhd_fun_prod _ (fun j _ => (factor_analytic_nonzero s hσ j).1)

lemma multiplier_ne_zero {r} (s : Signal r) {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : z ∈ rightDomain σ) :
    multiplier s σ z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (factor_analytic_nonzero s hσ j).2 z hz

lemma F_factorization {r} (s : Signal r) {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : z ∈ rightDomain σ) :
    F s σ z = multiplier s σ z * ∏ j ∈ (Finset.univ.filter fun j => σ < s.θ j), (z-(location s σ j : ℂ)) := by
  rw [F_product, multiplier, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : σ < s.θ j
  · have hcoef : σ^2/s.θ j ≤ σ := by apply (div_le_iff₀ (s.positive j)).2; nlinarith
    have hn := one_add_sc_ne hσ (div_nonneg (sq_nonneg _) (s.positive j).le) hcoef hz
    have hq := ((semicircle_transform hσ).2 z hz).1
    have hθ : (s.θ j : ℂ) ≠ 0 := by exact_mod_cast (s.positive j).ne'
    have hlin : 1+(s.θ j : ℂ)*sc σ z =
        (-sc σ z / (1+((σ^2/s.θ j : ℝ) : ℂ)*sc σ z)) * (z-(location s σ j : ℂ)) := by
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hn).2
      simp only [location, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow]
      field_simp [hθ]
      linear_combination (s.θ j : ℂ) * hq
    simp only [factor, if_pos hj]
    rw [hlin]
    ring
  · simp [factor, hj]


lemma disk_real_mem {t L x : ℝ} (_h : t < L) :
    (x : ℂ) ∈ Metric.ball (((t+L)/2 : ℝ) : ℂ) ((L-t)/2) ↔ t < x ∧ x < L := by
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]

lemma disk_real_sphere {t L x : ℝ} (h : t < L) :
    (x : ℂ) ∈ Metric.sphere (((t+L)/2 : ℝ) : ℂ) ((L-t)/2) ↔ x = t ∨ x = L := by
  rw [Metric.mem_sphere, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · intro h'
    rcases abs_choice (x-(t+L)/2) with he | he <;> rw [he] at h' <;> [right; left] <;> linarith
  · rintro (rfl|rfl)
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

lemma disk_re_ge {t L : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (((t+L)/2 : ℝ) : ℂ) ((L-t)/2)) : t ≤ z.re := by
  have h := Metric.mem_closedBall.mp hz
  rw [dist_eq_norm] at h
  have hh := Complex.abs_re_le_norm (z - (((t+L)/2 : ℝ) : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hh
  have hh' := neg_le_abs (z.re - (t+L)/2)
  linarith

/-- Analytic nonvanishing factor of the finite-n determinant: the inverse of
its noise characteristic polynomial. -/
def noiseFactor {N} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (z : ℂ) : ℂ :=
    (∏ j : Fin N, (z-(eig hA j : ℂ)))⁻¹

lemma noiseFactor_analytic {N} [NeZero N] {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (t : ℝ) (h : ‖A‖ < t) : AnalyticOnNhd ℂ (noiseFactor hA) {z | t ≤ z.re} := by
  unfold noiseFactor
  apply AnalyticOnNhd.inv
  · apply Finset.analyticOnNhd_fun_prod
    intro j _
    exact analyticOnNhd_id.sub analyticOnNhd_const
  · intro z hz
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ hj
    have he := congrArg Complex.re (sub_eq_zero.mp hj)
    simp only [Complex.ofReal_re] at he
    have hh := (le_abs_self _).trans (eig_abs_le_norm hA j)
    change t ≤ z.re at hz
    linarith

lemma noiseFactor_nonzero {N} [NeZero N] {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (h : ‖A‖ < z.re) : noiseFactor hA z ≠ 0 := by
  apply inv_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ hj
  have he := congrArg Complex.re (sub_eq_zero.mp hj)
  simp only [Complex.ofReal_re] at he
  linarith [(le_abs_self _).trans (eig_abs_le_norm hA j)]

lemma finite_factorization {N r} [NeZero N] {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (V : Matrix (Fin N) (Spike r) ℂ) (D : Matrix (Spike r) (Spike r) ℂ)
    (hB : (A+V*D*Vᴴ).IsHermitian) (z : ℂ) (hz : ‖A‖ < z.re) :
    Fₙ A V D z = noiseFactor hA z * ∏ j : Fin N, (z-(eig hB j : ℂ)) := by
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp (resolvent_unit A z hz)).ne_zero
  have h := determinant_identity A V D z hdet
  rw [shift_det_product hA, shift_det_product hB] at h
  have hp : (∏ j : Fin N, (z-(eig hA j : ℂ))) ≠ 0 := by
    intro hh
    exact noiseFactor_nonzero hA hz (by simp [noiseFactor, hh])
  unfold noiseFactor
  apply (eq_inv_mul_iff_mul_eq₀ hp).2
  exact mul_left_cancel₀ (pow_ne_zero N (by norm_num : (-1:ℂ) ≠ 0)) (by rw [← mul_assoc, ← h])

/-- Nonvanishing of the limiting determinant on a circle avoiding the outlier locations. -/
lemma F_nonzero_sphere {r} (s : Signal r) {σ t L : ℝ} (hσ : 0 < σ) (ht : 2*σ < t)
    (htL : t < L) (htroot : ∀ j : Fin r, σ < s.θ j → location s σ j ≠ t)
    (hrootL : ∀ j : Fin r, location s σ j < L) {z : ℂ}
    (hz : z ∈ Metric.sphere (((t+L)/2 : ℝ) : ℂ) ((L-t)/2)) : F s σ z ≠ 0 := by
  have hzr : z ∈ rightDomain σ := ht.trans_le (disk_re_ge (t:=t) (L:=L) (Metric.sphere_subset_closedBall hz))
  rw [F_factorization s hσ hzr]
  apply mul_ne_zero (multiplier_ne_zero s hσ hzr)
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have hsuper := (Finset.mem_filter.mp hj).2
  rw [sub_eq_zero.mp he] at hz
  rcases (disk_real_sphere htL).mp hz with hh | hh
  · exact htroot j hsuper hh
  · exact (hrootL j).ne hh

/-- Deterministic Rouché count on the disk whose real diameter is (t,L). -/
lemma rouche_count_disk {N r : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (s : Signal r) (V : Matrix (Fin N) (Spike r) ℂ)
    (hB : (A+V*Θ s*Vᴴ).IsHermitian) {σ t L : ℝ} (hσ : 0 < σ)
    (ht : 2*σ < t) (htL : t < L) (hn : ‖A‖ < t) (hBnorm : ‖A+V*Θ s*Vᴴ‖ < L)
    (hrootL : ∀ j : Fin r, location s σ j < L)
    (hclose : ∀ z ∈ Metric.sphere (((t+L)/2 : ℝ) : ℂ) ((L-t)/2),
      ‖Fₙ A V (Θ s) z - F s σ z‖ < ‖F s σ z‖) :
    countAbove (eig hB) t = ((Finset.univ.filter fun j => σ < s.θ j).filter fun j => t < location s σ j).card := by
  let c : ℂ := (((t+L)/2 : ℝ) : ℂ)
  let R : ℝ := (L-t)/2
  have hR : 0 < R := by dsimp [R]; linarith
  have hKD : Metric.closedBall c R ⊆ rightDomain σ := fun z hz => ht.trans_le (disk_re_ge (t:=t) (L:=L) hz)
  have hfactor : ∀ z ∈ Metric.closedBall c R, Fₙ A V (Θ s) z = noiseFactor hA z * ∏ j : Fin N, (z-(eig hB j : ℂ)) := by
    intro z hz
    exact finite_factorization hA V (Θ s) hB z (hn.trans_le (disk_re_ge (t:=t) (L:=L) hz))
  have hc' : ∀ z ∈ Metric.sphere c R,
      ‖noiseFactor hA z * (∏ j : Fin N, (z-(eig hB j : ℂ))) -
      multiplier s σ z * (∏ j ∈ Finset.univ.filter fun j => σ < s.θ j, (z-(location s σ j : ℂ)))‖ <
        ‖multiplier s σ z * (∏ j ∈ Finset.univ.filter fun j => σ < s.θ j, (z-(location s σ j : ℂ)))‖ := by
    intro z hz
    have hz' := Metric.sphere_subset_closedBall hz
    rw [← hfactor z hz', ← F_factorization s hσ (hKD hz')]
    exact hclose z hz
  have hcount := rouche_factored (Finset.univ.filter fun j : Fin r => σ < s.θ j) (Finset.univ : Finset (Fin N))
      (fun j => (location s σ j : ℂ)) (fun j => (eig hB j : ℂ))
      (multiplier s σ) (noiseFactor hA) c R hR
      ((multiplier_analytic s hσ).mono hKD)
      ((noiseFactor_analytic hA t hn).mono fun _ hz => disk_re_ge (t:=t) (L:=L) hz)
      (fun z hz => multiplier_ne_zero s hσ (hKD hz))
      (fun z hz => noiseFactor_nonzero hA (hn.trans_le (disk_re_ge (t:=t) (L:=L) hz))) hc'
  have hleft : ((Finset.univ.filter fun j : Fin r => σ < s.θ j).filter
      fun j => (location s σ j : ℂ) ∈ Metric.ball c R) =
      ((Finset.univ.filter fun j : Fin r => σ < s.θ j).filter fun j => t < location s σ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (location s σ j : ℂ) ∈ Metric.ball c R ↔ t < location s σ j ∧ location s σ j < L from disk_real_mem htL]
    simp [hrootL j]
  have hright : (Finset.univ.filter fun j : Fin N => (eig hB j : ℂ) ∈ Metric.ball c R) =
      (Finset.univ.filter fun j : Fin N => t < eig hB j) := by
    ext j
    have hj : eig hB j < L := ((le_abs_self _).trans (eig_abs_le_norm hB j)).trans_lt hBnorm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (eig hB j : ℂ) ∈ Metric.ball c R ↔ t < eig hB j ∧ eig hB j < L from disk_real_mem htL]
    simp [hj]
  rw [hleft,hright] at hcount
  exact hcount.symm

lemma choose_L {r} (s : Signal r) {σ t : ℝ} (hσ : 0 < σ) (ht : 2*σ < t) :
    ∃ L : ℝ, t < L ∧ 2*σ+‖Θ s‖ < L ∧ (∀ j : Fin r, location s σ j < L) := by
  let L := max (t+1) (2*σ+‖Θ s‖+1) + ∑ j : Fin r, |location s σ j|
  have hsumn : 0 ≤ ∑ j : Fin r, |location s σ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htL : t < L := by dsimp [L]; linarith [le_max_left (t+1) (2*σ+‖Θ s‖+1)]
  have hnormL : 2*σ+‖Θ s‖ < L := by dsimp [L]; linarith [le_max_right (t+1) (2*σ+‖Θ s‖+1)]
  have hrootL : ∀ j : Fin r, location s σ j < L := by
    intro j
    have hs := Finset.single_le_sum (f := fun j : Fin r => |location s σ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    dsimp [L]
    linarith [le_abs_self (location s σ j), le_max_left (t+1) (2*σ+‖Θ s‖+1)]
  exact ⟨L, htL, hnormL, hrootL⟩

lemma norm_H_le {Ω : Type*} {r : ℕ} (e : Upper → Ω → ℝ) (s : Signal r) (n : ℕ) (ω : Ω) :
    ‖H e s n ω‖ ≤ ‖W e r n ω‖ + ‖Θ s‖ := by
  change ‖W e r n ω + perturb s n‖ ≤ _
  exact (norm_add_le (W e r n ω) (perturb s n)).trans (add_le_add (le_refl _) (norm_perturb_le s n))

/-- Rouché counting on a disk with real diameter (t,L). The same count as in
Appendix B.1 is obtained by enclosing all outlier locations above t in one
disk; real eigenvalues and their algebraic multiplicities are retained. -/
lemma threshold_count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) (t : ℝ) (ht : 2*σ < t)
    (htroot : ∀ j : Fin r, σ < s.θ j → location s σ j ≠ t) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      countAbove (eig (H_hermitian e.entry s n ω)) t =
        ((Finset.univ.filter fun j => σ < s.θ j).filter fun j => t < location s σ j).card := by
  obtain ⟨L,htL,hnormL,hrootL⟩ := choose_L s hσ ht
  let c : ℂ := (((t+L)/2 : ℝ) : ℂ)
  let R : ℝ := (L-t)/2
  let E := Metric.sphere c R
  have hED : E ⊆ rightDomain σ := fun z hz => ht.trans_le (disk_re_ge (t:=t) (L:=L) (Metric.sphere_subset_closedBall hz))
  have hFc : ContinuousOn (F s σ) E := by
    have hc : Continuous (fun X : Matrix (Spike r) (Spike r) ℂ => (1+Θ s*X).det) := by fun_prop
    exact hc.comp_continuousOn ((Q_continuous hσ r).mono hED)
  have hEcomp : IsCompact E := isCompact_sphere _ _
  have hEne : E.Nonempty := ⟨(t : ℂ), (disk_real_sphere htL).2 (Or.inl rfl)⟩
  obtain ⟨z₀,hz₀,hmin⟩ := hEcomp.exists_isMinOn hEne hFc.norm
  have hpos : 0 < ‖F s σ z₀‖ := norm_pos_iff.mpr (F_nonzero_sphere s hσ ht htL htroot hrootL hz₀)
  filter_upwards [baiYin_norm μ hσ e r, uniform_determinant hσ e ha s E hEcomp hED] with ω hnorm hconv
  filter_upwards [hnorm.eventually_lt_const ht, hnorm.eventually_lt_const (show 2*σ < L-‖Θ s‖ by linarith),
    Metric.tendstoUniformlyOn_iff.mp hconv _ hpos] with n hn hn' hclose
  have hBnorm : ‖H e.entry s n ω‖ < L :=
    (norm_H_le e.entry s n ω).trans_lt (lt_sub_iff_add_lt.mp hn')
  letI : NeZero (n+(2*r+1)) := ⟨by omega⟩
  apply rouche_count_disk (N := n+(2*r+1)) (r := r) (W e.entry r n ω) (W_hermitian e.entry r n ω) s (U s n)
    (H_hermitian e.entry s n ω) hσ ht htL hn hBnorm hrootL
  intro z hz
  have hh := hclose z hz
  rw [dist_comm,dist_eq_norm] at hh
  exact hh.trans_le (hmin hz)

lemma scDensity_formula {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    scDensity σ x = Real.sqrt (4*σ^2-x^2) / (2*Real.pi*σ^2) := by
  unfold scDensity
  split_ifs with h
  · rfl
  · have hn : 4*σ^2-x^2 ≤ 0 := by
      have h' : 2*σ < |x| := lt_of_not_ge h
      have hsq := sq_abs x
      nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hn, zero_div]

lemma scTail_pos {σ t : ℝ} (hσ : 0 < σ) (ht : t < 2*σ) : 0 < scTail σ t := by
  have hc : Continuous (scDensity σ) := by
    have he : scDensity σ = fun x => Real.sqrt (4*σ^2-x^2)/(2*Real.pi*σ^2) := funext (scDensity_formula hσ)
    rw [he]
    fun_prop
  have hsupp : Function.support (scDensity σ) ⊆ Set.Icc (-2*σ) (2*σ) := by
    intro x hx
    change scDensity σ x ≠ 0 at hx
    by_contra h
    have hh : ¬ |x| ≤ 2*σ := by simpa [abs_le] using h
    exact hx (by simp [scDensity, hh])
  have hi : Integrable (scDensity σ) := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  have hnon : ∀ x, 0 ≤ scDensity σ x := fun x => by rw [scDensity_formula hσ]; positivity
  unfold scTail
  apply (integral_pos_iff_support_of_nonneg hnon hi.integrableOn).2
  let a := max t (-2*σ)
  have ha : a < 2*σ := max_lt ht (by linarith)
  have hsub : Set.Ioo a (2*σ) ⊆ Function.support (scDensity σ) := by
    intro x hx
    have h1 : -2*σ < x := (le_max_right t (-2*σ)).trans_lt hx.1
    have h2 : x < 2*σ := hx.2
    have hsq : 0 < 4*σ^2-x^2 := by nlinarith [mul_pos (show 0 < x+2*σ by linarith) (show 0 < 2*σ-x by linarith)]
    change scDensity σ x ≠ 0
    rw [scDensity_formula hσ]
    exact (div_pos (Real.sqrt_pos.2 hsq) (by positivity)).ne'
  have hvol : 0 < (volume : Measure ℝ).restrict (Set.Ioi t) (Set.Ioo a (2*σ)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr]
    · simp [Real.volume_Ioo, ha]
    · intro x hx
      exact (le_max_left t (-2*σ)).trans_lt hx.1
  exact hvol.trans_le (measure_mono hsub)

/-- The semicircle law and rank inequality give arbitrarily many eigenvalues
in every fixed interval to the right of a point strictly below the edge. -/
lemma bulk_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ)
    {r : ℕ} (s : Signal r) (t : ℝ) (ht : t < 2*σ) (q : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, t < eigen e.entry s n ω q := by
  have hpos := scTail_pos hσ ht
  filter_upwards [baiSilverstein_semicircle μ hσ e r t] with ω hω
  have hd := hω.eventually_const_lt (show scTail σ t/2 < scTail σ t by linarith)
  have hbig : ∀ᶠ n : ℕ in atTop, (q+2*r : ℝ) < (scTail σ t/2)*(n+(2*r+1) : ℕ) := by
    obtain ⟨N,hN⟩ := exists_nat_gt ((q+2*r : ℝ)/(scTail σ t/2))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hh := (div_lt_iff₀ (show 0 < scTail σ t/2 by positivity)).1 hN
    push_cast
    nlinarith
  filter_upwards [hd,hbig,eventually_ge_atTop q] with n hdn hbn hn
  have hq : q < n+(2*r+1) := by omega
  have hcount : q+2*r < countAbove (eig (W_hermitian e.entry r n ω)) t := by
    have hh := (lt_div_iff₀ (show (0 : ℝ) < (n+(2*r+1) : ℕ) by positivity)).1 hdn
    have hc := hbn.trans hh
    exact_mod_cast hc
  have hRank := rank_inequality (W_hermitian e.entry r n ω) (H_hermitian e.entry s n ω) t
  have he : W e.entry r n ω - H e.entry s n ω = -perturb s n := by unfold H; abel
  rw [he] at hRank
  have hrank : (-perturb s n).rank ≤ (perturb s n).rank := by
    rw [← neg_one_mul]
    exact Matrix.rank_mul_le_right _ _
  have hpert := rank_perturb s n
  have hcount' : q < countAbove (eig (H_hermitian e.entry s n ω)) t := by omega
  rw [eigen, dif_pos hq]
  exact (countAbove_gt_iff (eig_antitone _) ⟨q,hq⟩ t).mp hcount'

/-- The map θ ↦ θ+σ²/θ is increasing above the threshold. -/
lemma location_mono {r} (s : Signal r) {σ : ℝ} (hσ : 0 < σ) {i j : Fin r}
    (hij : i ≤ j) (hj : σ < s.θ j) : location s σ j ≤ location s σ i := by
  have hθ := s.ordered hij
  have hi := s.positive i
  have hj' := s.positive j
  have hp : σ^2 ≤ s.θ i * s.θ j := by nlinarith [mul_nonneg (show 0 ≤ s.θ i-σ by linarith) (show 0 ≤ s.θ j by linarith)]
  have he : location s σ i - location s σ j =
      (s.θ i-s.θ j)*(1-σ^2/(s.θ i*s.θ j)) := by unfold location; field_simp [hi.ne',hj'.ne']; ring
  have hn := mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr ((div_le_iff₀ (mul_pos hi hj')).2 (by simpa only [one_mul] using hp : σ^2 ≤ (1:ℝ)*(s.θ i*s.θ j))))
  linarith

def target {r} (s : Signal r) (σ : ℝ) (j : Fin r) :=
  if σ < s.θ j then location s σ j else 2*σ

lemma target_antitone {r} (s : Signal r) {σ : ℝ} (hσ : 0 < σ) : Antitone (target s σ) := by
  intro i j hij
  by_cases hj : σ < s.θ j
  · have hi := hj.trans_le (s.ordered hij)
    simpa [target, hi, hj] using location_mono s hσ hij hj
  · by_cases hi : σ < s.θ i
    · simpa [target, hi, hj] using (location_gt_edge s i hi).le
    · simp [target, hi, hj]

lemma edge_le_limit {r} (s : Signal r) (σ : ℝ) (j : ℕ) : 2*σ ≤ limit s σ j := by
  unfold limit
  split_ifs with h h' <;> try exact le_rfl
  exact (location_gt_edge s ⟨j,h⟩ h').le

lemma target_count {r} (s : Signal r) (σ t : ℝ) (ht : 2*σ < t) :
    countAbove (target s σ) t = ((Finset.univ.filter fun j => σ < s.θ j).filter fun j => t < location s σ j).card := by
  unfold countAbove
  congr 1
  ext j
  by_cases hj : σ < s.θ j <;> simp [target, hj, not_lt_of_gt ht]

lemma choose_threshold {r} (s : Signal r) (σ a b : ℝ) (hab : a < b) :
    ∃ t : ℝ, a < t ∧ t < b ∧ ∀ j : Fin r, σ < s.θ j → location s σ j ≠ t := by
  have hinf := (Set.Ioo_infinite hab).diff (Set.finite_range (location s σ))
  obtain ⟨t, ht₁, ht₂⟩ := hinf.nonempty
  exact ⟨t,ht₁.1,ht₁.2, fun j _ hj => ht₂ ⟨j,hj⟩⟩

/-- For each fixed index, Rouché upper counts and the bulk lower count squeeze
its ordered eigenvalue into any prescribed neighborhood of the limit. -/
lemma all_moments_squeeze {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |eigen e.entry s n ω q - limit s σ q| < ε := by
  let l := limit s σ q
  have hle := edge_le_limit s σ q
  obtain ⟨t,ht,ht',htr⟩ := choose_threshold s σ l (l+ε) (by linarith)
  have hte : 2*σ < t := hle.trans_lt ht
  have hu := threshold_count hσ e ha s t hte htr
  have hc : countAbove (target s σ) t ≤ q := by
    by_cases hq : q < r
    · apply (countAbove_le_iff (target_antitone s hσ) ⟨q,hq⟩ t).2
      have he : target s σ ⟨q,hq⟩ = l := by simp [l, limit, hq, target]
      rw [he]
      exact ht.le
    · exact (Finset.card_filter_le _ _).trans (by simp; omega)
  have upper : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, eigen e.entry s n ω q ≤ t := by
    filter_upwards [hu] with ω hω
    filter_upwards [hω,eventually_ge_atTop q] with n hn hqn
    have hq : q < n+(2*r+1) := by omega
    rw [← target_count s σ t hte] at hn
    rw [eigen, dif_pos hq]
    exact (countAbove_le_iff (eig_antitone _) ⟨q,hq⟩ t).mp (hn.trans_le hc)
  by_cases hlt : 2*σ < l
  · obtain ⟨u,hu₁,hu₂,hur⟩ := choose_threshold s σ (max (2*σ) (l-ε)) l (max_lt hlt (by linarith))
    have hue : 2*σ < u := (le_max_left _ _).trans_lt hu₁
    have hul : l-ε < u := (le_max_right _ _).trans_lt hu₁
    have hq : q < r := by
      by_contra! h
      simp [l,limit,not_lt_of_ge h] at hlt
    have hc' : q < countAbove (target s σ) u := by
      apply (countAbove_gt_iff (target_antitone s hσ) ⟨q,hq⟩ u).2
      simpa [l,limit,hq,target] using hu₂
    have lower := threshold_count hσ e ha s u hue hur
    filter_upwards [upper,lower] with ω hupper hlower
    filter_upwards [hupper,hlower,eventually_ge_atTop q] with n hupper hlower hn
    have hqn : q < n+(2*r+1) := by omega
    rw [← target_count s σ u hue] at hlower
    have he := (countAbove_gt_iff (eig_antitone (H_hermitian e.entry s n ω)) ⟨q,hqn⟩ u).mp (by rw [hlower]; exact hc')
    have he' : u < eigen e.entry s n ω q := by simpa [eigen,hqn] using he
    rw [abs_lt]
    change -ε < eigen e.entry s n ω q-l ∧ eigen e.entry s n ω q-l < ε
    constructor <;> linarith [he']
  · have heq : l = 2*σ := le_antisymm (le_of_not_gt hlt) hle
    have lower := bulk_lower hσ e s (l-ε/2) (by rw [heq]; linarith) q
    filter_upwards [upper,lower] with ω hupper hlower
    filter_upwards [hupper,hlower] with n hu hl
    rw [abs_lt]
    change -ε < eigen e.entry s n ω q-l ∧ eigen e.entry s n ω q-l < ε
    constructor <;> linarith

/-- Appendix B.1, first part (all moments). -/
lemma all_moments_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) : ∀ᵐ ω ∂μ, ∀ q : ℕ,
      Tendsto (fun n => eigen e.entry s n ω q) atTop (𝓝 (limit s σ q)) := by
  apply ae_all_iff.mpr
  intro q
  have h := ae_all_iff.mpr (fun k : ℕ => all_moments_squeeze hσ e ha s q (1/(k+1 : ℝ)) (by positivity))
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hN n hn).trans hk


/-! Appendix A.4: variance-preserving truncation on the common entry law. -/

lemma fourth_memLp {ν : Measure ℝ} (h : Integrable (fun x : ℝ => x^4) ν) :
    MemLp (fun x : ℝ => x) 4 ν := by
  apply (integrable_norm_rpow_iff (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num : (4:ℝ≥0∞) ≠ ∞)).1
  have he : (fun x : ℝ => ‖x‖ ^ ((4:ℝ≥0∞).toReal)) = fun x : ℝ => x^4 := by
    funext x
    norm_num [Real.norm_eq_abs, Real.rpow_natCast, ← abs_pow, abs_of_nonneg (show 0 ≤ x^4 by nlinarith [sq_nonneg (x^2)])]
  rwa [he]

lemma fourth_implies_first {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => x^4) ν) : Integrable (fun x : ℝ => x) ν :=
  ((fourth_memLp h).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 4)).integrable (by norm_num)

lemma fourth_implies_second {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => x^4) ν) : Integrable (fun x : ℝ => x^2) ν := by
  have hi := ((fourth_memLp h).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)).integrable_norm_pow (p := 2) (by norm_num)
  simpa [Real.norm_eq_abs, sq_abs] using hi

/-- Hard cutoff including both endpoints. -/
def cut (L : ℕ) (x : ℝ) : ℝ := if |x| ≤ L then x else 0

lemma cut_measurable (L : ℕ) : Measurable (cut L) := by
  unfold cut
  exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const

lemma cut_abs_self (L : ℕ) (x : ℝ) : |cut L x| ≤ |x| := by
  unfold cut; split_ifs <;> simp

lemma cut_abs_bound (L : ℕ) (x : ℝ) : |cut L x| ≤ L := by
  unfold cut; split_ifs <;> simp_all

lemma cut_tendsto (x : ℝ) : Tendsto (fun L => cut L x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with L hL
  have hcast : (N : ℝ) ≤ L := by exact_mod_cast hL
  simp [cut, hN.le.trans hcast]

lemma cut_memLp (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ) (p : ℝ≥0∞) : MemLp (cut L) p ν :=
  MemLp.of_bound (cut_measurable L).aestronglyMeasurable L
    (ae_of_all ν fun x => by simpa [Real.norm_eq_abs] using cut_abs_bound L x)

lemma cut_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ) : Integrable (cut L) ν :=
  (cut_memLp ν L 1).integrable (by norm_num)

lemma cut_sq_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ) :
    Integrable (fun x => (cut L x)^2) ν := by
  simpa [Real.norm_eq_abs,sq_abs] using (cut_memLp ν L 2).integrable_norm_pow (p := 2) (by norm_num)

def cutMean (ν : Measure ℝ) (L : ℕ) := ∫ x, cut L x ∂ν

def centered (ν : Measure ℝ) (L : ℕ) (x : ℝ) := cut L x - cutMean ν L

def cutVar (ν : Measure ℝ) (L : ℕ) := ∫ x, (centered ν L x)^2 ∂ν

def cutSD (ν : Measure ℝ) (L : ℕ) := Real.sqrt (cutVar ν L)

def trunc (ν : Measure ℝ) (σ : ℝ) (L : ℕ) (x : ℝ) := σ / cutSD ν L * centered ν L x

lemma centered_measurable (ν : Measure ℝ) (L : ℕ) : Measurable (centered ν L) :=
  (cut_measurable L).sub measurable_const

lemma trunc_measurable (ν : Measure ℝ) (σ : ℝ) (L : ℕ) : Measurable (trunc ν σ L) :=
  measurable_const.mul (centered_measurable ν L)

lemma centered_memLp (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ) (p : ℝ≥0∞) :
    MemLp (centered ν L) p ν := (cut_memLp ν L p).sub (memLp_const _)

lemma trunc_memLp (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ : ℝ) (L : ℕ) (p : ℝ≥0∞) :
    MemLp (trunc ν σ L) p ν := by
  simpa [trunc, smul_eq_mul] using (centered_memLp ν L p).const_smul (σ/cutSD ν L)

lemma trunc_integrable_pow (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ : ℝ) (L k : ℕ) :
    Integrable (fun x => (trunc ν σ L x)^k) ν := by
  have h := (trunc_memLp ν σ L k).integrable_norm_pow' (p := k)
  apply h.mono' ((trunc_measurable ν σ L).pow_const k).aestronglyMeasurable
  exact ae_of_all ν fun x => by simp [norm_pow]

lemma centered_integral (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ) :
    ∫ x, centered ν L x ∂ν = 0 := by
  unfold centered
  rw [integral_sub (cut_integrable ν L) (integrable_const _)]
  simp [cutMean]

lemma cutVar_identity (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ) :
    cutVar ν L = (∫ x, (cut L x)^2 ∂ν) - (cutMean ν L)^2 := by
  unfold cutVar centered
  have he : (fun x => (cut L x - cutMean ν L)^2) =
      fun x => (cut L x)^2 - (2*cutMean ν L)*cut L x + (cutMean ν L)^2 := by funext x; ring
  rw [he, integral_add, integral_sub, integral_const_mul]
  · simp [cutMean]; ring
  · exact cut_sq_integrable ν L
  · exact (cut_integrable ν L).const_mul _
  · exact (cut_sq_integrable ν L).sub ((cut_integrable ν L).const_mul _)
  · exact integrable_const _

lemma cutMean_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => x^4) ν) (hm : ∫ x, x ∂ν = 0) :
    Tendsto (cutMean ν) atTop (𝓝 0) := by
  rw [← hm]
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => |x|)
  · exact fun L => (cut_measurable L).aestronglyMeasurable
  · exact (fourth_implies_first h).abs
  · exact fun L => ae_of_all ν fun x => by simpa [Real.norm_eq_abs] using cut_abs_self L x
  · exact ae_of_all ν cut_tendsto

lemma cutSq_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Integrable (fun x : ℝ => x^4) ν) :
    Tendsto (fun L => ∫ x, (cut L x)^2 ∂ν) atTop (𝓝 (∫ x, x^2 ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => x^2)
  · exact fun L => ((cut_measurable L).pow_const 2).aestronglyMeasurable
  · exact fourth_implies_second h
  · intro L
    apply ae_of_all ν
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh := cut_abs_self L x
    nlinarith [sq_abs (cut L x), sq_abs x, mul_nonneg (abs_nonneg (cut L x)) (sub_nonneg.mpr hh)]
  · exact ae_of_all ν fun x => (cut_tendsto x).pow 2

lemma cutSD_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν] {σ : ℝ} (hσ : 0 < σ)
    (h : Integrable (fun x : ℝ => x^4) ν) (hm : ∫ x, x ∂ν = 0) (hv : ∫ x, x^2 ∂ν = σ^2) :
    Tendsto (cutSD ν) atTop (𝓝 σ) := by
  have hcv : Tendsto (cutVar ν) atTop (𝓝 (σ^2)) := by
    have he : cutVar ν = fun L => (∫ x, (cut L x)^2 ∂ν)-(cutMean ν L)^2 := funext (cutVar_identity ν)
    rw [he]
    have ht := (cutSq_tendsto ν h).sub ((cutMean_tendsto ν h hm).pow 2)
    simpa [hv] using ht
  simpa [cutSD, Real.sqrt_sq hσ.le] using hcv.sqrt

lemma trunc_mean (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ : ℝ) (L : ℕ) :
    ∫ x, trunc ν σ L x ∂ν = 0 := by
  unfold trunc
  rw [integral_const_mul, centered_integral, mul_zero]

lemma trunc_variance (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ : ℝ) (L : ℕ)
    (hL : 0 < cutSD ν L) : ∫ x, (trunc ν σ L x)^2 ∂ν = σ^2 := by
  simp only [trunc, mul_pow, integral_const_mul]
  change (σ / cutSD ν L)^2 * cutVar ν L = σ^2
  have hcv : cutSD ν L ^ 2 = cutVar ν L := Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  rw [← hcv]
  field_simp

/-- Measurable transformations preserve the common iid array. -/
def Noise.transform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ τ : ℝ}
    (e : Noise μ σ) (f : ℝ → ℝ) (hf : Measurable f)
    (hm : ∫ x, f x ∂e.law = 0) (hv : ∫ x, (f x)^2 ∂e.law = τ^2)
    (h4 : Integrable (fun x => (f x)^4) e.law) : Noise μ τ where
  law := Measure.map f e.law
  probability := by letI := e.probability; exact Measure.isProbabilityMeasure_map hf.aemeasurable
  entry := fun i => f ∘ e.entry i
  measurable_entry := fun i => hf.comp (e.measurable_entry i)
  independent := e.independent.comp (fun _ => f) (fun _ => hf)
  distribution := fun i => by rw [← Measure.map_map hf (e.measurable_entry i), e.distribution]
  mean := by
    calc
      _ = ∫ x, f x ∂e.law := integral_map hf.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      _ = 0 := hm
  variance := by
    calc
      _ = ∫ x, (f x)^2 ∂e.law := integral_map hf.aemeasurable (f := fun x : ℝ => x^2) (measurable_id.pow_const 2).aestronglyMeasurable
      _ = τ^2 := hv
  fourth := by
    exact (integrable_map_measure ((measurable_id.pow_const 4).aestronglyMeasurable) hf.aemeasurable).2 h4

/-- The law of the truncated and renormalized entries (Lemma A.11). -/
def truncatedNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    (e : Noise μ σ) (L : ℕ) (hL : 0 < cutSD e.law L) : Noise μ σ := by
  letI := e.probability
  exact e.transform (trunc e.law σ L) (trunc_measurable _ _ _)
    (trunc_mean _ _ _) (trunc_variance _ _ _ hL) (trunc_integrable_pow _ _ _ 4)

lemma truncated_allMoments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    (e : Noise μ σ) (L : ℕ) (hL : 0 < cutSD e.law L) : AllMoments (truncatedNoise e L hL) := by
  letI := e.probability
  intro k
  change Integrable (fun x : ℝ => x^k) (Measure.map (trunc e.law σ L) e.law)
  apply (integrable_map_measure ((measurable_id.pow_const k).aestronglyMeasurable) (trunc_measurable _ _ _).aemeasurable).2
  exact trunc_integrable_pow _ _ _ _

/-- The error standard deviation τ_L tends to zero. -/
def errorSD (ν : Measure ℝ) (σ : ℝ) (L : ℕ) :=
  Real.sqrt (∫ x, (x-trunc ν σ L x)^2 ∂ν)

lemma trunc_pointwise (ν : Measure ℝ) [IsProbabilityMeasure ν] {σ : ℝ} (hσ : 0 < σ)
    (h : Integrable (fun x : ℝ => x^4) ν) (hm : ∫ x, x ∂ν = 0) (hv : ∫ x, x^2 ∂ν = σ^2) (x : ℝ) :
    Tendsto (fun L => trunc ν σ L x) atTop (𝓝 x) := by
  have hsd := cutSD_tendsto ν hσ h hm hv
  have hscale := (tendsto_const_nhds (x := σ)).div hsd hσ.ne'
  have hc := (cut_tendsto x).sub (cutMean_tendsto ν h hm)
  have ht := hscale.mul hc
  simpa [trunc, centered, div_self hσ.ne'] using ht

lemma errorSD_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν] {σ : ℝ} (hσ : 0 < σ)
    (h : Integrable (fun x : ℝ => x^4) ν) (hm : ∫ x, x ∂ν = 0) (hv : ∫ x, x^2 ∂ν = σ^2) :
    Tendsto (errorSD ν σ) atTop (𝓝 0) := by
  have hscale : Tendsto (fun L => σ / cutSD ν L) atTop (𝓝 1) := by
    simpa [div_self hσ.ne'] using (tendsto_const_nhds (x := σ)).div (cutSD_tendsto ν hσ h hm hv) hσ.ne'
  have hm' := cutMean_tendsto ν h hm
  have hsc : ∀ᶠ L in atTop, |σ / cutSD ν L| < 2 := by
    have ht := hscale.abs
    simpa using ht.eventually_lt_const (by norm_num : |(1:ℝ)| < 2)
  have hcm : ∀ᶠ L in atTop, |cutMean ν L| < 1 := by
    have ht := hm'.abs
    simpa using ht.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)
  have hdom : ∀ᶠ L in atTop, ∀ᵐ x ∂ν, ‖(x-trunc ν σ L x)^2‖ ≤ 32*(x^2+1) := by
    filter_upwards [hsc, hcm] with L hsc hcm
    apply ae_of_all ν
    intro x
    have hc : |centered ν L x| ≤ |x|+1 := by
      unfold centered
      exact (abs_sub _ _).trans (add_le_add (cut_abs_self L x) hcm.le)
    have htr : |trunc ν σ L x| ≤ 2*(|x|+1) := by
      rw [trunc, abs_mul]
      exact mul_le_mul hsc.le hc (abs_nonneg _) (by norm_num)
    have hdiff : |x-trunc ν σ L x| ≤ 3*|x|+2 := by
      have hh := (abs_sub x (trunc ν σ L x)).trans (add_le_add (le_refl _) htr)
      linarith
    have hsq : |x-trunc ν σ L x|^2 ≤ (3*|x|+2)^2 := by gcongr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (x-trunc ν σ L x), sq_abs x, sq_nonneg (|x|-1)]
  have hd : Tendsto (fun L => ∫ x, (x-trunc ν σ L x)^2 ∂ν) atTop (𝓝 0) := by
    have he := tendsto_integral_filter_of_dominated_convergence (μ := ν) (F := fun L x => (x-trunc ν σ L x)^2)
      (f := fun _ : ℝ => (0:ℝ)) (fun x => 32*(x^2+1))
      (Eventually.of_forall fun L => ((measurable_id.sub (trunc_measurable ν σ L)).pow_const 2).aestronglyMeasurable)
      hdom (((fourth_implies_second h).add (integrable_const 1)).const_mul 32)
      (ae_of_all ν fun x => by simpa using ((tendsto_const_nhds (x := x)).sub (trunc_pointwise ν hσ h hm hv x)).pow 2)
    simpa using he
  simpa [errorSD] using hd.sqrt


/-- The difference between the original and truncated entries is another
centered, iid, finite-fourth-moment array. -/
def differenceNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : ℝ}
    (e : Noise μ σ) (L : ℕ) : Noise μ (errorSD e.law σ L) := by
  letI := e.probability
  let f : ℝ → ℝ := fun x => x-trunc e.law σ L x
  have hf : Measurable f := measurable_id.sub (trunc_measurable _ _ _)
  have ht : Integrable (trunc e.law σ L) e.law := (trunc_memLp _ _ _ 1).integrable (by norm_num)
  have hm : ∫ x, f x ∂e.law = 0 := by
    unfold f
    rw [integral_sub (fourth_implies_first e.fourth) ht, e.mean, trunc_mean, sub_zero]
  have hv : ∫ x, (f x)^2 ∂e.law = (errorSD e.law σ L)^2 := by
    exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  have hmem : MemLp f 4 e.law := (fourth_memLp e.fourth).sub (trunc_memLp _ _ _ 4)
  have h4 : Integrable (fun x => (f x)^4) e.law := by
    have hi := hmem.integrable_norm_pow (p := 4) (by norm_num)
    apply hi.mono' (hf.pow_const 4).aestronglyMeasurable
    exact ae_of_all _ fun x => by simp [norm_pow]
  exact e.transform f hf hm hv h4

lemma W_sub_transform {Ω : Type*} (e : Upper → Ω → ℝ) (f : ℝ → ℝ) (r n : ℕ) (ω : Ω) :
    W e r n ω - W (fun i => f ∘ e i) r n ω = W (fun i ω => e i ω-f (e i ω)) r n ω := by
  ext a b
  simp only [Matrix.sub_apply, W, skew, Function.comp_apply]
  split_ifs <;> push_cast <;> ring

/-- The zero-variance case of the Bai–Yin application, handled separately in
Lemma A.11. -/
lemma zero_noise_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ℝ} (e : Noise μ σ) (hσ : σ = 0) (r : ℕ) : ∀ᵐ ω ∂μ, Tendsto (fun n => ‖W e.entry r n ω‖) atTop (𝓝 0) := by
  letI := e.probability
  have h : ∀ᵐ x ∂e.law, x^2 = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (fourth_implies_second e.fourth)).mp
    simpa [hσ] using e.variance
  have he : ∀ᵐ x ∂e.law, x = 0 := h.mono (fun x hx => by nlinarith)
  have hent : ∀ i, ∀ᵐ ω ∂μ, e.entry i ω = 0 := by
    intro i
    rw [← e.distribution i] at he
    exact ae_of_ae_map (e.measurable_entry i).aemeasurable he
  filter_upwards [ae_all_iff.mpr hent] with ω hω
  have hW (n : ℕ) : W e.entry r n ω = 0 := by
    ext a b
    simp only [W, skew, Matrix.zero_apply]
    split_ifs <;> simp [hω]
  simp_rw [hW, norm_zero]
  exact tendsto_const_nhds

/-- Equation (22), for each fixed admissible cutoff. -/
lemma truncation_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (e : Noise μ σ) (r L : ℕ)
    (hL : 0 < cutSD e.law L) : ∀ᵐ ω ∂μ,
    Tendsto (fun n => ‖W e.entry r n ω - W (truncatedNoise e L hL).entry r n ω‖) atTop
      (𝓝 (2*errorSD e.law σ L)) := by
  let τ := errorSD e.law σ L
  have he : ∀ n ω, W e.entry r n ω - W (truncatedNoise e L hL).entry r n ω =
      W (differenceNoise e L).entry r n ω := by
    intro n ω
    exact W_sub_transform e.entry (trunc e.law σ L) r n ω
  by_cases hτ : 0 < τ
  · filter_upwards [baiYin_norm μ hτ (differenceNoise e L) r] with ω hω
    simpa only [he] using hω
  · have hz : τ = 0 := le_antisymm (le_of_not_gt hτ) (Real.sqrt_nonneg _)
    filter_upwards [zero_noise_norm (differenceNoise e L) hz r] with ω hω
    simpa only [he, show errorSD e.law σ L = 0 from hz, mul_zero] using hω

/-- Weyl comparison in Appendix B.1. -/
lemma eigen_comparison {Ω : Type*} {r} (s : Signal r) (e e' : Upper → Ω → ℝ)
    (ω : Ω) (n q : ℕ) (hq : q < n+(2*r+1)) :
    |eigen e s n ω q - eigen e' s n ω q| ≤ ‖W e r n ω-W e' r n ω‖ := by
  have he : H e s n ω - H e' s n ω = W e r n ω-W e' r n ω := by unfold H; abel
  simpa [eigen,hq,he] using weyl (H_hermitian e s n ω) (H_hermitian e' s n ω) ⟨q,hq⟩

lemma S_skew {r} (s : Signal r) (n : ℕ) (a b : Dim r n) : S s n b a = -S s n a b := by
  unfold S
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma H_transpose_neg {Ω : Type*} {r} (e : Upper → Ω → ℝ) (s : Signal r) (n : ℕ) (ω : Ω) :
    (H e s n ω)ᵀ = -H e s n ω := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, H, Matrix.add_apply]
  rw [perturb_eq s n b a, perturb_eq s n a b, S_skew s n a b]
  simp [W, skew_trans e r n ω a b]
  ring

/-- A real skew-symmetric matrix multiplied by i has its eigenvalues paired
with their negatives, including algebraic multiplicities. -/
lemma eig_multiset_neg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hAT : Aᵀ = -A) :
    (Finset.univ : Finset (Fin N)).val.map (eig hA) =
      (Finset.univ : Finset (Fin N)).val.map (fun j => -eig hA j) := by
  have hpoly : (∏ j : Fin N, (Polynomial.X-Polynomial.C (eig hA j : ℂ))) =
      ∏ j : Fin N, (Polynomial.X-Polynomial.C (-(eig hA j : ℂ))) := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hshift : shift A (-z) = - (shift A z)ᵀ := by
      unfold shift
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hAT, neg_smul]
      abel
    have hn : (shift A (-z)).det = (-1 : ℂ)^N * (shift A z).det := by
      rw [hshift, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin]
    have hp : (∏ j : Fin N, (-z-(eig hA j : ℂ))) = (-1 : ℂ)^N * ∏ j : Fin N, (z-(-(eig hA j : ℂ))) := by
      calc
        _ = ∏ j : Fin N, (-1 : ℂ)*(z-(-(eig hA j : ℂ))) := by apply Finset.prod_congr rfl; intro j _; ring
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    rw [shift_det_product hA (-z), shift_det_product hA z, hp] at hn
    have hne : (-1 : ℂ)^N ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_left_cancel₀ hne (mul_left_cancel₀ hne hn)).symm
  have hr := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _),
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _)] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have hre := congrArg (Multiset.map Complex.re) hr
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Complex.neg_re] at hre
  exact hre

lemma eig_symmetry {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hAT : Aᵀ = -A) (j : Fin N) : eig hA j.rev = -eig hA j := by
  let u : Fin N → ℝ := fun i => -eig hA i.rev
  have hu : Antitone u := by
    intro i k hik
    exact neg_le_neg (eig_antitone hA (Fin.rev_le_rev.mpr hik))
  have hr := eig_multiset_neg hA hAT
  have he : (Finset.univ : Finset (Fin N)).val.map u =
      (Finset.univ : Finset (Fin N)).val.map (fun j => -eig hA j) := by
    have hf := congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm : Equiv.Perm (Fin N)))
    have hg := congrArg (Multiset.map (fun i => -eig hA i)) hf
    change Multiset.map (fun i => -eig hA i) (Multiset.map (Fin.revPerm : Equiv.Perm (Fin N)) (Finset.univ : Finset (Fin N)).val) = _ at hg
    rw [Multiset.map_map] at hg
    exact hg
  have hcount (t : ℝ) : countAbove (eig hA) t = countAbove u t := by
    have h := congrArg (fun m : Multiset ℝ => (m.filter fun x => t < x).card) (hr.trans he.symm)
    simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def] at h
    rw [← Finset.filter_val, ← Finset.filter_val] at h
    exact h
  have hval : eig hA j = u j := by
    apply le_antisymm
    · by_contra! hh
      have h1 := (countAbove_gt_iff (eig_antitone hA) j (u j)).mpr hh
      rw [hcount] at h1
      exact (lt_irrefl _) ((countAbove_gt_iff hu j (u j)).mp h1)
    · by_contra! hh
      have h1 := (countAbove_gt_iff hu j (eig hA j)).mpr hh
      rw [← hcount] at h1
      exact (lt_irrefl _) ((countAbove_gt_iff (eig_antitone hA) j (eig hA j)).mp h1)
  change eig hA j = -eig hA j.rev at hval
  linarith

lemma H_eig_symmetry {Ω : Type*} {r} (e : Upper → Ω → ℝ) (s : Signal r) (n : ℕ) (ω : Ω) (j : Dim r n) :
    eig (H_hermitian e s n ω) j.rev = -eig (H_hermitian e s n ω) j :=
  eig_symmetry (H_hermitian e s n ω) (H_transpose_neg e s n ω) j

/-- The eigenvalue form of Lemma A.10, on the right of the bulk. -/
lemma eigenvalue_exclusion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) (ha : AllMoments e)
    {r : ℕ} (s : Signal r) (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ rightDomain σ)
    (hF : ∀ z ∈ K, F s σ z ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ j : Dim r n, (eig (H_hermitian e.entry s n ω) j : ℂ) ∉ K := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    filter_upwards [baiYin_norm μ hσ e r, compact_exclusion hσ e ha s K hK hKD hF] with ω hnorm hω
    filter_upwards [hnorm.eventually_lt_const (hKD hz₀), hω] with n hn hFn j hj
    let z : ℂ := (eig (H_hermitian e.entry s n ω) j : ℂ)
    have hz : ‖W e.entry r n ω‖ < z.re := hn.trans_le (hmin hj)
    have hd := ((Matrix.isUnit_iff_isUnit_det _).mp (resolvent_unit (W e.entry r n ω) z hz)).ne_zero
    have hdet := determinant_identity (W e.entry r n ω) (U s n) (Θ s) z hd
    change (shift (H e.entry s n ω) z).det = _ at hdet
    rw [shift_det_product (H_hermitian e.entry s n ω)] at hdet
    have hp : (∏ i : Dim r n, (z-(eig (H_hermitian e.entry s n ω) i : ℂ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [z])
    rw [hp, mul_zero] at hdet
    exact (mul_ne_zero hd (hFn z hj)) hdet.symm
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- A single event for all admissible integer cutoffs and all fixed indices. -/
lemma truncation_common_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) {r : ℕ} (s : Signal r) :
    ∀ᵐ ω ∂μ, ∀ L : {L : ℕ // 0 < cutSD e.law L},
      (∀ q : ℕ, Tendsto (fun n => eigen (truncatedNoise e L.val L.property).entry s n ω q) atTop
        (𝓝 (limit s σ q))) ∧
      Tendsto (fun n => ‖W e.entry r n ω-W (truncatedNoise e L.val L.property).entry r n ω‖) atTop
        (𝓝 (2*errorSD e.law σ L.val)) := by
  apply ae_all_iff.mpr
  intro L
  filter_upwards [all_moments_limit hσ (truncatedNoise e L.val L.property)
    (truncated_allMoments e L.val L.property) s, truncation_norm e r L.val L.property] with ω hlim hnorm
  exact ⟨hlim,hnorm⟩

/-- Appendix B.1, second part: convergence with only a finite fourth moment,
using the variance-preserving truncation and the Weyl estimate. -/
lemma finite_fourth_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) {r : ℕ} (s : Signal r) :
    ∀ᵐ ω ∂μ, ∀ q : ℕ, Tendsto (fun n => eigen e.entry s n ω q) atTop (𝓝 (limit s σ q)) := by
  letI := e.probability
  have hcut := cutSD_tendsto e.law hσ e.fourth e.mean e.variance
  have herr := errorSD_tendsto e.law hσ e.fourth e.mean e.variance
  have hsqueeze (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |eigen e.entry s n ω q - limit s σ q| < ε := by
    have hgood : ∀ᶠ L in atTop, 0 < cutSD e.law L ∧ errorSD e.law σ L < ε/8 :=
      (hcut.eventually_const_lt hσ).and (herr.eventually_lt_const (by positivity))
    obtain ⟨L,hL,hτ⟩ := hgood.exists
    let eL := truncatedNoise e L hL
    filter_upwards [truncation_common_event hσ e s] with ω hcommon
    have hω := (hcommon ⟨L,hL⟩).1
    have hd := (hcommon ⟨L,hL⟩).2
    have hE := Metric.tendsto_nhds.mp (hω q) (ε/2) (by positivity)
    have hD := hd.eventually_lt_const (show 2*errorSD e.law σ L < ε/2 by linarith)
    filter_upwards [hE,hD,eventually_ge_atTop q] with n hn hdn hqn
    have hq : q < n+(2*r+1) := by omega
    have hc := eigen_comparison s e.entry eL.entry ω n q hq
    rw [Real.dist_eq] at hn
    have htri' : |eigen e.entry s n ω q - limit s σ q| ≤
        |eigen e.entry s n ω q-eigen eL.entry s n ω q| + |eigen eL.entry s n ω q-limit s σ q| := by
      calc
        _ = |(eigen e.entry s n ω q-eigen eL.entry s n ω q) + (eigen eL.entry s n ω q-limit s σ q)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    change ‖W e.entry r n ω-W eL.entry r n ω‖ < ε/2 at hdn
    linarith
  apply ae_all_iff.mpr
  intro q
  have h := ae_all_iff.mpr (fun k : ℕ => hsqueeze q (1/(k+1 : ℝ)) (by positivity))
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hω k)
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn).trans hk⟩

/-- Theorem 3.2, arXiv:2611.28301v1, equation (3). The eigenvalue function uses
zero-based indices, so the first displayed family is λ_(j+1) and the second
is λ_(m+k) for positive k. -/
theorem Theorem_3_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) {r : ℕ} (s : Signal r) :
    ∀ᵐ ω ∂μ,
      (∀ j : Fin r, j.val < m s σ → Tendsto (fun n => eigen e.entry s n ω j.val) atTop
          (𝓝 (s.θ j + σ^2/s.θ j))) ∧
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => eigen e.entry s n ω (m s σ+k-1)) atTop (𝓝 (2*σ))) := by
  filter_upwards [finite_fourth_limit hσ e s] with ω hω
  constructor
  · intro j hj
    have hsuper := (supercritical_iff s σ j).mp hj
    simpa [limit,j.isLt,hsuper,location] using hω j.val
  · intro k hk
    let q := m s σ+k-1
    have hq : m s σ ≤ q := by dsimp [q]; omega
    have hlimit : limit s σ q = 2*σ := by
      unfold limit
      split_ifs with h h'
      · exact False.elim ((not_lt_of_ge hq) ((supercritical_iff s σ ⟨q,h⟩).mpr h'))
      · rfl
      · rfl
    simpa only [hlimit] using hω q

/-- Ordered eigenvalues from the lower end of the spectrum, zero-based. -/
def lowerEigen {Ω : Type*} {r} (e : Upper → Ω → ℝ) (s : Signal r) (n : ℕ) (ω : Ω) (j : ℕ) : ℝ :=
  if h : j < n+(2*r+1) then eig (H_hermitian e s n ω) (Fin.rev ⟨j,h⟩) else 0

lemma lowerEigen_eq_neg {Ω : Type*} {r} (e : Upper → Ω → ℝ) (s : Signal r)
    (n : ℕ) (ω : Ω) (j : ℕ) : lowerEigen e s n ω j = -eigen e s n ω j := by
  unfold lowerEigen eigen
  split_ifs with h
  · exact H_eig_symmetry e s n ω ⟨j,h⟩
  · simp

/-- The lower-edge limits stated immediately after equation (3). -/
theorem Theorem_3_2_lower_edge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (e : Noise μ σ) {r : ℕ} (s : Signal r) :
    ∀ᵐ ω ∂μ,
      (∀ j : Fin r, j.val < m s σ → Tendsto (fun n => lowerEigen e.entry s n ω j.val) atTop
          (𝓝 (-(s.θ j + σ^2/s.θ j)))) ∧
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n => lowerEigen e.entry s n ω (m s σ+k-1)) atTop (𝓝 (-(2*σ)))) := by
  filter_upwards [Theorem_3_2 μ hσ e s] with ω hω
  exact ⟨fun j hj => by simpa only [lowerEigen_eq_neg] using (hω.1 j hj).neg,
    fun k hk => by simpa only [lowerEigen_eq_neg] using (hω.2 k hk).neg⟩

#print axioms Theorem_3_2
#print axioms Theorem_3_2_lower_edge

end SkewFactors
