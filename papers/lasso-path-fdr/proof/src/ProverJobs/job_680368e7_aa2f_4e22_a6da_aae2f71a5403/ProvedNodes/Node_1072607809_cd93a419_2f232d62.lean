import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_centered_square_moments_cd93a419 : ∀ (v : ℝ≥0) (hv : 0 < v),
    let a : ℝ := (v : ℝ)
    let μ : Measure ℝ := gaussianReal 0 v
    let H : ℝ → ℝ := fun x => x ^ 2 - a
    (∫ x, H x ∂μ) = 0 ∧
    (∫ x, (H x) ^ 2 ∂μ) = 2 * a ^ 2 ∧
    (∫ x, (H x) ^ 4 ∂μ) = 60 * a ^ 4 := by
  /- @proof-region region.target-node.session.597436197cfa4b2e begin -/
  intro v hv
  let a : ℝ := (v : ℝ)
  let μ : Measure ℝ := gaussianReal 0 v
  change (∫ x, (x ^ 2 - a) ∂μ) = 0 ∧
    (∫ x, (x ^ 2 - a) ^ 2 ∂μ) = 2 * a ^ 2 ∧
    (∫ x, (x ^ 2 - a) ^ 4 ∂μ) = 60 * a ^ 4
  have ha : 0 < a := by exact_mod_cast hv
  have ipow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) μ := by
    exact (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
      (μ₀ := 0) (v := v) n 1 (by simp)).integrable le_rfl
  let b : ℝ := 1 / (2 * a)
  have hb : 0 < b := by dsimp [b]; positivity
  let f (k : ℕ) (x : ℝ) := x ^ (2 * k) * Real.exp (-b * x ^ (2 : ℕ))
  have half (k : ℕ) :
      (∫ x in Set.Ioi (0 : ℝ), f k x) =
        b ^ (-(2 * (k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma ((2 * (k : ℝ) + 1) / 2) := by
    have hq : -1 < 2 * (k : ℝ) := by
      have hn : 0 ≤ 2 * (k : ℝ) := by positivity
      linarith
    rw [← integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * (k : ℝ)) (by norm_num) hq hb]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have e : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
    simp only [f, ← e, Real.rpow_natCast]
    norm_num
  have full (k : ℕ) : (∫ x : ℝ, f k x) = 2 * ∫ x in Set.Ioi (0 : ℝ), f k x := by
    have intf : Integrable (f k) := by
      have hq : -1 < ((2 * k : ℕ) : ℝ) := by
        have hn : 0 ≤ ((2 * k : ℕ) : ℝ) := by positivity
        linarith
      simpa only [Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq hb hq)
    have sym : (fun x : ℝ => f k (-x)) = f k := by
      funext x
      have e : (-x) ^ (2 * k) = x ^ (2 * k) := by simp only [pow_mul, neg_sq]
      simp only [f, e, neg_sq]
    have hneg := integral_comp_neg_Ioi 0 (f k)
    rw [sym, neg_zero] at hneg
    have hs := integral_add_compl measurableSet_Ioi intf (s := Set.Ioi (0 : ℝ))
    rw [Set.compl_Ioi, ← hneg] at hs
    linarith
  have repr (k : ℕ) : (∫ x, x ^ (2 * k) ∂μ) =
      (Real.sqrt (2 * Real.pi * a))⁻¹ * (2 * ∫ x in Set.Ioi (0 : ℝ), f k x) := by
    rw [show μ = gaussianReal 0 v from rfl, integral_gaussianReal_eq_integral_smul hv.ne',
      gaussianPDFReal_def, ← full, ← integral_const_mul]
    congr 1
    funext x
    simp only [smul_eq_mul, sub_zero, f, b, a]
    rw [div_eq_mul_inv, one_div]
    ring
  have moment : ∀ k : ℕ,
      (∫ x, x ^ (2 * (k + 1)) ∂μ) = (2 * (k : ℝ) + 1) * a * ∫ x, x ^ (2 * k) ∂μ := by
    intro k
    rw [repr, repr, half, half]
    rw [Nat.cast_add, Nat.cast_one]
    let s : ℝ := (2 * (k : ℝ) + 1) / 2
    have hs : 0 < s := by dsimp [s]; positivity
    have he : (2 * ((k : ℝ) + 1) + 1) / 2 = s + 1 := by dsimp [s]; ring
    have he' : -(2 * ((k : ℝ) + 1) + 1) / 2 = -s - 1 := by dsimp [s]; ring
    have he'' : -(2 * (k : ℝ) + 1) / 2 = -s := by dsimp [s]; ring
    rw [he, he', he'', Real.Gamma_add_one hs.ne', Real.rpow_sub_one hb.ne']
    have hi : b⁻¹ = 2 * a := by simp [b]
    rw [div_eq_mul_inv (b ^ (-s)), hi]
    dsimp [s]
    ring
  have m0 : (∫ x : ℝ, x ^ (2 * 0 : ℕ) ∂μ) = 1 := by
    simp [μ]
  have m2 : (∫ x, x ^ (2 : ℕ) ∂μ) = a := by
    simpa [m0] using moment 0
  have m4 : (∫ x, x ^ (4 : ℕ) ∂μ) = 3 * a ^ 2 := by
    have h := moment 1
    norm_num at h
    rw [m2] at h
    rw [h]
    ring
  have m6 : (∫ x, x ^ (6 : ℕ) ∂μ) = 15 * a ^ 3 := by
    have h := moment 2
    norm_num at h
    rw [m4] at h
    rw [h]
    ring
  have m8 : (∫ x, x ^ (8 : ℕ) ∂μ) = 105 * a ^ 4 := by
    have h := moment 3
    norm_num at h
    rw [m6] at h
    rw [h]
    ring
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have ic (c : ℝ) : (∫ _ : ℝ, c ∂μ) = c := by simp
  have i2 (c : ℝ) : Integrable (fun x : ℝ => c * x ^ 2) μ := (ipow 2).const_mul c
  constructor
  · rw [integral_sub (ipow 2) (integrable_const a), m2, ic, sub_self]
  constructor
  · have poly : (fun x : ℝ => (x ^ 2 - a) ^ 2) =
        fun x => x ^ 4 - (2 * a) * x ^ 2 + a ^ 2 := by
      funext x
      ring
    have hadd := integral_add ((ipow 4).sub (i2 (2 * a))) (integrable_const (a ^ 2))
    have hsub := integral_sub (ipow 4) (i2 (2 * a))
    simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [poly, hadd, hsub, integral_const_mul, m4, m2, ic]
    ring
  · have poly : (fun x : ℝ => (x ^ 2 - a) ^ 4) =
        fun x => x ^ 8 - (4 * a) * x ^ 6 + (6 * a ^ 2) * x ^ 4 - (4 * a ^ 3) * x ^ 2 + a ^ 4 := by
      funext x
      ring
    have i6 := (ipow 6).const_mul (4 * a)
    have i4 := (ipow 4).const_mul (6 * a ^ 2)
    have j1 := (ipow 8).sub i6
    have j2 := j1.add i4
    have j3 := j2.sub (i2 (4 * a ^ 3))
    have h1 := integral_sub (ipow 8) i6
    have h2 := integral_add j1 i4
    have h3 := integral_sub j2 (i2 (4 * a ^ 3))
    have h4 := integral_add j3 (integrable_const (a ^ 4))
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
    rw [poly, h4, h3, h2, h1]
    simp only [integral_const_mul, m8, m6, m4, m2, ic]
    ring
  /- @proof-region region.target-node.session.597436197cfa4b2e end -/

end

end Statlib.Imported

