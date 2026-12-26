import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Polson--Scott--Windle (2013), Theorem 1

This file formalizes Theorem 1 of Polson, Scott, and Windle,
"Bayesian Inference for Logistic Models Using Pólya-Gamma Latent Variables",
JASA 108(504), 1339--1349, arXiv:1205.0310v3.

The base measure `pgBaseMeasure b` represents `PG(b, 0)`.  The general
`PG(b, c)` law is formalized through Mathlib's exponential tilt
`Measure.tilted`, matching Equation (5) of the paper.  The only axiomatized
external input is the existence of the base Pólya--Gamma law together with
its support and Laplace transform (Definition 1 and Equation (3), obtained
from the Weierstrass factorization theorem).
-/

open MeasureTheory Set
open scoped ENNReal

namespace PolyaGamma

/-- Property package for the base `PG(b,0)` probability measure, as specified
in Definition 1 and Equation (3) of Polson, Scott, and Windle (2013). -/
structure IsPGBase (b : ℝ) (μ : Measure ℝ) : Prop where
  isProbability : IsProbabilityMeasure μ
  support_positive : μ (Set.Iic 0) = 0
  laplace : ∀ t : ℝ, 0 ≤ t →
    ∫ ω, Real.exp (-t * ω) ∂μ = (Real.cosh (Real.sqrt (t / 2))) ^ (-b)

/-- Existence of the base `PG(b,0)` measure and its Laplace transform.

The paper constructs `PG(b,0)` in Definition 1 as an infinite convolution of
gamma laws and derives its Laplace transform in Equation (3) from the
Weierstrass factorization theorem.  Mathlib does not contain this infinite
convolution construction, so it is recorded here as the single external
axiom used by this file. -/
axiom exists_pgBaseMeasure (b : ℝ) (hb : 0 < b) : ∃ μ : Measure ℝ, IsPGBase b μ

/-- The base `PG(b,0)` measure.  For `b ≤ 0` the definition is immaterial for
the theorem; we use a Dirac measure so that the definition is total. -/
noncomputable def pgBaseMeasure (b : ℝ) : Measure ℝ :=
  if hb : 0 < b then Classical.choose (exists_pgBaseMeasure b hb) else Measure.dirac 0

lemma pgBaseMeasure_isProbability {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (pgBaseMeasure b) := by
  unfold pgBaseMeasure
  rw [dif_pos hb]
  exact (Classical.choose_spec (exists_pgBaseMeasure b hb)).isProbability

lemma pgBaseMeasure_support {b : ℝ} (hb : 0 < b) :
    pgBaseMeasure b (Set.Iic 0) = 0 := by
  unfold pgBaseMeasure
  rw [dif_pos hb]
  exact (Classical.choose_spec (exists_pgBaseMeasure b hb)).support_positive

lemma pgBaseMeasure_laplace {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-t * ω) ∂(pgBaseMeasure b) =
      (Real.cosh (Real.sqrt (t / 2))) ^ (-b) := by
  unfold pgBaseMeasure
  rw [dif_pos hb]
  exact (Classical.choose_spec (exists_pgBaseMeasure b hb)).laplace t ht

lemma pgBaseMeasure_isProbability' (b : ℝ) : IsProbabilityMeasure (pgBaseMeasure b) := by
  unfold pgBaseMeasure
  split_ifs with hb
  · exact (Classical.choose_spec (exists_pgBaseMeasure b hb)).isProbability
  · infer_instance

/-- The quadratic tilt exponent `-ω c^2 / 2` in Equation (5). -/
noncomputable def tiltExponent (c ω : ℝ) : ℝ :=
  -(ω * c ^ 2) / 2

/-- The general `PG(b,c)` law, defined as the exponential tilt (5) of `PG(b,0)`
by the density `exp (-c^2 ω / 2)`. -/
noncomputable def pgMeasure (b c : ℝ) : Measure ℝ :=
  (pgBaseMeasure b).tilted (tiltExponent c)

/-- The logistic-binomial likelihood kernel `(e^ψ)^a / (1+e^ψ)^b`. -/
noncomputable def logisticBinomialKernel (a b ψ : ℝ) : ℝ :=
  (Real.exp ψ) ^ a / (1 + Real.exp ψ) ^ b

/-- The `PG(b,0)` Laplace integral over the positive half-line appearing in
Theorem 1, Equation (7). -/
noncomputable def pgMoment (b ψ : ℝ) : ℝ :=
  ∫ ω in Set.Ioi 0, Real.exp (tiltExponent ψ ω) ∂(pgBaseMeasure b)

lemma pgBaseMeasure_ae_mem_Ioi {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂(pgBaseMeasure b), ω ∈ Set.Ioi 0 := by
  rw [ae_iff]
  simpa [compl_Ioi] using pgBaseMeasure_support hb

lemma pgMoment_eq_integral {b ψ : ℝ} (hb : 0 < b) :
    pgMoment b ψ = ∫ ω, Real.exp (tiltExponent ψ ω) ∂(pgBaseMeasure b) := by
  unfold pgMoment
  calc
    ∫ ω in Set.Ioi 0, Real.exp (tiltExponent ψ ω) ∂(pgBaseMeasure b)
        = ∫ ω, Real.exp (tiltExponent ψ ω) ∂((pgBaseMeasure b).restrict (Set.Ioi 0)) := rfl
    _ = ∫ ω, Real.exp (tiltExponent ψ ω) ∂(pgBaseMeasure b) := by
      rw [Measure.restrict_eq_self_of_ae_mem (pgBaseMeasure_ae_mem_Ioi hb)]

lemma sqrt_half_sq_eq_abs_half (ψ : ℝ) :
    Real.sqrt ((ψ ^ 2 / 2) / 2) = |ψ| / 2 := by
  have h : (ψ ^ 2 / 2) / 2 = (|ψ| / 2) ^ 2 := by
    rw [div_pow, sq_abs]
    ring
  rw [h, Real.sqrt_sq (by positivity)]

lemma pgMoment_eq_cosh_inv_pow {b ψ : ℝ} (hb : 0 < b) :
    pgMoment b ψ = (Real.cosh (ψ / 2)) ^ (-b) := by
  rw [pgMoment_eq_integral hb]
  have ht : 0 ≤ ψ ^ 2 / 2 := by positivity
  have hlaplace := pgBaseMeasure_laplace hb ht
  have harg : Real.sqrt ((ψ ^ 2 / 2) / 2) = |ψ| / 2 := sqrt_half_sq_eq_abs_half ψ
  calc
    ∫ ω, Real.exp (tiltExponent ψ ω) ∂(pgBaseMeasure b)
        = ∫ ω, Real.exp (-(ψ ^ 2 / 2) * ω) ∂(pgBaseMeasure b) := by
          congr 1 with ω
          unfold tiltExponent
          ring_nf
    _ = (Real.cosh (Real.sqrt ((ψ ^ 2 / 2) / 2))) ^ (-b) := hlaplace
    _ = (Real.cosh (|ψ| / 2)) ^ (-b) := by rw [harg]
    _ = (Real.cosh (ψ / 2)) ^ (-b) := by
      have hcosh : Real.cosh (|ψ| / 2) = Real.cosh (ψ / 2) := by
        have hcorr : |ψ| / 2 = |ψ / 2| := by
          rw [abs_div]
          norm_num
        rw [hcorr, Real.cosh_abs]
      rw [hcosh]

lemma integral_tiltExponent_eq {b ψ : ℝ} (hb : 0 < b) :
    ∫ ω, Real.exp (tiltExponent ψ ω) ∂(pgBaseMeasure b) =
      (Real.cosh (ψ / 2)) ^ (-b) := by
  rw [← pgMoment_eq_integral hb]
  exact pgMoment_eq_cosh_inv_pow hb

lemma integrable_tiltExponent {b ψ : ℝ} (hb : 0 < b) :
    Integrable (fun ω => Real.exp (tiltExponent ψ ω)) (pgBaseMeasure b) := by
  have h := integral_tiltExponent_eq (b := b) (ψ := ψ) hb
  have hpos : 0 < (Real.cosh (ψ / 2)) ^ (-b) :=
    Real.rpow_pos_of_pos (Real.cosh_pos (ψ / 2)) (-b)
  by_contra hni
  rw [integral_undef hni] at h
  exact hpos.ne' h.symm

lemma isProbabilityMeasure_pgMeasure {b c : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (pgMeasure b c) := by
  haveI : IsProbabilityMeasure (pgBaseMeasure b) := pgBaseMeasure_isProbability' b
  unfold pgMeasure
  exact isProbabilityMeasure_tilted (integrable_tiltExponent (b := b) (ψ := c) hb)

/-- The `PG(b,c)` density relative to `PG(b,0)`, using the normalization
`cosh(c/2)^(-b)` from Equations (3) and (5). -/
lemma pgMeasure_eq_withDensity {b c : ℝ} (hb : 0 < b) :
    pgMeasure b c = (pgBaseMeasure b).withDensity (fun ω =>
      ENNReal.ofReal (Real.exp (tiltExponent c ω) /
        (Real.cosh (c / 2)) ^ (-b))) := by
  unfold pgMeasure Measure.tilted
  rw [integral_tiltExponent_eq hb]

/-- The conditional distribution of `ω` given `ψ`, written as the normalized
exponential tilt with density `exp(-ω ψ² / 2) / ∫ exp(-ω ψ² / 2) p(ω) dω`. -/
noncomputable def pgConditionalMeasure (b ψ : ℝ) : Measure ℝ :=
  (pgBaseMeasure b).withDensity (fun ω =>
    ENNReal.ofReal (Real.exp (tiltExponent ψ ω) / pgMoment b ψ))

lemma pgConditionalMeasure_eq_pgMeasure {b ψ : ℝ} (hb : 0 < b) :
    pgConditionalMeasure b ψ = pgMeasure b ψ := by
  unfold pgConditionalMeasure pgMeasure Measure.tilted
  rw [pgMoment_eq_integral hb]

lemma pgMeasure_apply_eq_conditional {b ψ : ℝ} (hb : 0 < b) {s : Set ℝ}
    (hs : MeasurableSet s) :
    pgMeasure b ψ s =
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (tiltExponent ψ ω) / pgMoment b ψ)
        ∂(pgBaseMeasure b) := by
  rw [pgMeasure, tilted_apply' _ _ hs, ← pgMoment_eq_integral hb]

lemma pgMeasure_zero (b : ℝ) : pgMeasure b 0 = pgBaseMeasure b := by
  have hf : tiltExponent 0 = (fun _ : ℝ => (0 : ℝ)) := by
    funext ω
    unfold tiltExponent
    ring
  rw [pgMeasure, hf]
  haveI : IsProbabilityMeasure (pgBaseMeasure b) := pgBaseMeasure_isProbability' b
  exact tilted_zero (pgBaseMeasure b)

lemma one_add_exp_eq (ψ : ℝ) :
    1 + Real.exp ψ = 2 * Real.exp (ψ / 2) * Real.cosh (ψ / 2) := by
  have hsq : Real.exp (ψ / 2) * Real.exp (ψ / 2) = Real.exp ψ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcosh : Real.cosh (ψ / 2) =
      (Real.exp (ψ / 2) + Real.exp (-(ψ / 2))) / 2 := Real.cosh_eq _
  rw [hcosh]
  rw [← hsq]
  have hcancel : Real.exp (ψ / 2) * Real.exp (-(ψ / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [← hcancel]
  ring

lemma logisticBinomialKernel_eq (a b ψ : ℝ) :
    logisticBinomialKernel a b ψ =
      2 ^ (-b) * Real.exp ((a - b / 2) * ψ) * (Real.cosh (ψ / 2)) ^ (-b) := by
  unfold logisticBinomialKernel
  have hnum : (Real.exp ψ) ^ a = Real.exp (a * ψ) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hden : 1 + Real.exp ψ = 2 * Real.exp (ψ / 2) * Real.cosh (ψ / 2) :=
    one_add_exp_eq ψ
  have hdenPow : (1 + Real.exp ψ) ^ b =
      (2 : ℝ) ^ b * Real.exp (b * (ψ / 2)) * (Real.cosh (ψ / 2)) ^ b := by
    rw [hden]
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (Real.exp_pos (ψ / 2)).le)
      (Real.cosh_pos (ψ / 2)).le]
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos (ψ / 2)).le]
    have hexp : Real.exp (ψ / 2) ^ b = Real.exp (b * (ψ / 2)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [hexp]
  rw [hnum, hdenPow]
  have h2 : (2 : ℝ) ^ (-b) = ((2 : ℝ) ^ b)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
  have hc : (Real.cosh (ψ / 2)) ^ (-b) = ((Real.cosh (ψ / 2)) ^ b)⁻¹ := by
    rw [Real.rpow_neg (Real.cosh_pos (ψ / 2)).le]
  rw [h2, hc]
  have h2b : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos two_pos b).ne'
  have hcb : (Real.cosh (ψ / 2)) ^ b ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.cosh_pos (ψ / 2)) b).ne'
  have heb : Real.exp (b * (ψ / 2)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [h2b, hcb, heb, Real.exp_ne_zero]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Theorem 1, first claim (Equation (7)): the binomial likelihood kernel is
the Gaussian mixture over `PG(b,0)`, with `κ = a - b/2`. -/
theorem theorem1_integral_identity {a b ψ : ℝ} (hb : 0 < b) :
    logisticBinomialKernel a b ψ =
      2 ^ (-b) * Real.exp ((a - b / 2) * ψ) * pgMoment b ψ := by
  rw [logisticBinomialKernel_eq, pgMoment_eq_cosh_inv_pow hb]

lemma pgConditionalMeasure_apply {b ψ : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    pgConditionalMeasure b ψ s =
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (tiltExponent ψ ω) / pgMoment b ψ)
        ∂(pgBaseMeasure b) := by
  unfold pgConditionalMeasure
  exact withDensity_apply _ hs

/-- Theorem 1, second claim: the conditional law of `ω` given `ψ` is the
`PG(b,ψ)` law obtained by exponentially tilting `PG(b,0)` by `-ω ψ² / 2`. -/
theorem theorem1_conditional {b ψ : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (pgMeasure b ψ) ∧
    pgConditionalMeasure b ψ = pgMeasure b ψ ∧
    (∀ s : Set ℝ, MeasurableSet s →
      pgConditionalMeasure b ψ s =
        ∫⁻ ω in s, ENNReal.ofReal
          (Real.exp (tiltExponent ψ ω) / pgMoment b ψ) ∂(pgBaseMeasure b)) := by
  refine ⟨isProbabilityMeasure_pgMeasure hb, pgConditionalMeasure_eq_pgMeasure hb, ?_⟩
  intro s hs
  exact pgConditionalMeasure_apply hs

/-- Theorem 1 of Polson, Scott, and Windle (2013), stated faithfully in the
measure-theoretic form of Equations (5) and (7):

* the logistic-binomial likelihood equals the `PG(b,0)` Gaussian mixture;
* the conditional law of `ω` given `ψ` is the probability law `PG(b,ψ)`,
  whose density relative to `PG(b,0)` is `exp(-ω ψ² / 2) / pgMoment b ψ`.
-/
theorem theorem1 {a b ψ : ℝ} (hb : 0 < b) :
    (Real.exp ψ) ^ a / (1 + Real.exp ψ) ^ b =
      2 ^ (-b) * Real.exp ((a - b / 2) * ψ) * pgMoment b ψ ∧
    IsProbabilityMeasure (pgMeasure b ψ) ∧
    pgConditionalMeasure b ψ = pgMeasure b ψ ∧
    (∀ s : Set ℝ, MeasurableSet s →
      pgConditionalMeasure b ψ s =
        ∫⁻ ω in s, ENNReal.ofReal
          (Real.exp (tiltExponent ψ ω) / pgMoment b ψ) ∂(pgBaseMeasure b)) := by
  refine ⟨?_, (theorem1_conditional hb).1, (theorem1_conditional hb).2.1,
    (theorem1_conditional hb).2.2⟩
  simpa only [logisticBinomialKernel] using theorem1_integral_identity (a := a) (b := b) (ψ := ψ) hb

end PolyaGamma

#print axioms PolyaGamma.theorem1
