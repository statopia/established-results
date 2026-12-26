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
theorem gaussian_soft_threshold_null_risk_50f7390d : ∀ (a : ℝ) (ha : 0 ≤ a),
    (∫ w : ℝ, (Real.sign w * max (|w| - a) 0) ^ 2 ∂(gaussianReal 0 1)) =
      2 * ((1 + a ^ 2) * lassoPhi (-a) - a * lassoPhiDensity a) := by
  /- @proof-region region.target-node.session.b14a44c8d5d286d3 begin -/
  intro a ha
  let p : ℝ → ℝ := lassoPhiDensity
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hp (x : ℝ) : p x = C * Real.exp (-(1 / 2) * x ^ 2) := by
    unfold p lassoPhiDensity gaussianPDFReal C
    push_cast
    norm_num <;> ring_nf <;> simp
  have heven (x : ℝ) : p (-x) = p x := by
    rw [hp, hp]
    congr 2
    ring
  have hi (n : ℕ) : IntegrableOn (fun x : ℝ => x ^ n * p x) (Set.Ioi a) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ))
      (by norm_num) (s := (n : ℝ)) (by
        have hn : (0 : ℝ) ≤ n := by positivity
        linarith)
    have hC : IntegrableOn (fun x : ℝ => C * (x ^ (n : ℝ) *
        Real.exp (-(1 / 2) * x ^ 2))) (Set.Ioi 0) := h.const_mul C
    refine (hC.mono_set ?_).congr ?_
    · exact fun x hx => lt_of_le_of_lt ha hx
    · filter_upwards with x
      rw [hp, Real.rpow_natCast]
      ring
  have hd (x : ℝ) : HasDerivAt p (-x * p x) x := by
    exact Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal x
  have hquad : Tendsto (fun x : ℝ => (1 / 2) * x ^ 2) atTop atTop :=
    tendsto_const_mul_pow_atTop (by norm_num) (by norm_num)
  have ht : Tendsto p atTop (nhds 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hquad).const_mul C
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards with x
    simp only [hp, Function.comp_def, neg_mul]
  have htx : Tendsto (fun x => x * p x) atTop (nhds 0) := by
    have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hquad
    have h₂ := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * C)
    have h₃ := h₂.mul h₁
    simp only [mul_zero] at h₃
    refine h₃.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' : x ≠ 0 := by linarith
    simp only [Function.comp_def, pow_one, hp]
    field_simp
    <;> ring
  have hm₀ : (∫ x in Set.Ioi a, p x) = lassoPhi (-a) := by
    calc
      (∫ x in Set.Ioi a, p x) = ∫ x in Set.Iic (-a), p (-x) := by
        simpa using (integral_comp_neg_Iic (-a) p).symm
      _ = ∫ x in Set.Iic (-a), p x := by simp only [heven]
      _ = lassoPhi (-a) := by
        rw [lassoPhi, cdf_eq_real]
        change _ = ((gaussianReal 0 1) (Set.Iic (-a))).toReal
        rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
        · rfl
        · exact setIntegral_nonneg measurableSet_Iic (fun x _ => by
            change 0 ≤ p x
            rw [hp]
            dsimp [C]
            positivity)
  have hi₀ : IntegrableOn p (Set.Ioi a) := by simpa using hi 0
  have hm₁ : (∫ x in Set.Ioi a, x * p x) = p a := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a)
      (f := fun x => -p x) (f' := fun x => x * p x) (m := 0)
      (fun x _ => by simpa using (hd x).neg)
      (by simpa using hi 1) (by simpa using ht.neg)
    simpa using h
  have hm₂ : (∫ x in Set.Ioi a, x ^ 2 * p x) = lassoPhi (-a) + a * p a := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a)
      (f := fun x => x * p x) (f' := fun x => p x - x ^ 2 * p x) (m := 0)
      (fun x _ => by convert (hasDerivAt_id x).mul (hd x) using 1 <;> simp only [id_eq] <;> ring)
      (by simpa only [Pi.sub_apply] using hi₀.sub (hi 2)) htx
    have hs : (∫ x in Set.Ioi a, p x - x ^ 2 * p x) =
        (∫ x in Set.Ioi a, p x) - (∫ x in Set.Ioi a, x ^ 2 * p x) :=
      integral_sub hi₀ (hi 2)
    rw [hs, hm₀] at h
    linarith
  have hi₁ : IntegrableOn (fun x => x * p x) (Set.Ioi a) := by simpa using hi 1
  have hil : IntegrableOn (fun x => (2 * a) * (x * p x)) (Set.Ioi a) := hi₁.const_mul _
  have hic : IntegrableOn (fun x => a ^ 2 * p x) (Set.Ioi a) := hi₀.const_mul _
  have his : IntegrableOn (fun x => x ^ 2 * p x - (2 * a) * (x * p x)) (Set.Ioi a) := by
    simpa only [Pi.sub_apply] using (hi 2).sub hil
  let g : ℝ → ℝ := fun x => (x - a) ^ 2 * p x
  have hg (x : ℝ) : g x = (x ^ 2 * p x - (2 * a) * (x * p x)) + a ^ 2 * p x := by
    dsimp [g]
    ring
  have hig : IntegrableOn g (Set.Ioi a) := by
    have hg' : g = (fun x => x ^ 2 * p x - (2 * a) * (x * p x)) +
        (fun x => a ^ 2 * p x) := funext hg
    rw [hg']
    exact his.add hic
  let k := (Set.Ioi a).indicator g
  have hk : Integrable k volume := hig.integrable_indicator measurableSet_Ioi
  have hk₀ : (∫ x, k x) = ∫ x in Set.Ioi a, g x := integral_indicator measurableSet_Ioi
  have hr : (∫ w : ℝ, (Real.sign w * max (|w| - a) 0) ^ 2 ∂(gaussianReal 0 1)) =
      2 * (∫ x in Set.Ioi a, g x) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hpw (x : ℝ) : gaussianPDFReal 0 1 x • (Real.sign x * max (|x| - a) 0) ^ 2 =
        k x + k (-x) := by
      change p x * (Real.sign x * max (|x| - a) 0) ^ 2 = _
      by_cases h₁ : a < x
      · have h₂ : ¬ a < -x := by linarith
        have hx : 0 < x := lt_of_le_of_lt ha h₁
        simp [k, g, h₁, h₂, Real.sign_of_pos hx, abs_of_pos hx,
          max_eq_left (sub_nonneg.mpr h₁.le), mul_comm]
      · by_cases h₂ : a < -x
        · have hx : x < 0 := by linarith
          simp [k, g, h₁, h₂, Real.sign_of_neg hx, abs_of_neg hx, heven,
            max_eq_left (sub_nonneg.mpr h₂.le), mul_comm]
          left
          ring
        · have hx : |x| ≤ a := abs_le.mpr ⟨by linarith, le_of_not_gt h₁⟩
          simp [k, h₁, h₂, max_eq_right (sub_nonpos.mpr hx)]
    simp only [hpw]
    rw [integral_add hk hk.comp_neg, integral_neg_eq_self k volume, hk₀]
    ring
  rw [hr]
  have hsplit : (∫ x in Set.Ioi a, g x) =
      (∫ x in Set.Ioi a, x ^ 2 * p x - (2 * a) * (x * p x)) +
        (∫ x in Set.Ioi a, a ^ 2 * p x) := by
    simp only [hg]
    exact integral_add his hic
  have hsub : (∫ x in Set.Ioi a, x ^ 2 * p x - (2 * a) * (x * p x)) =
      (∫ x in Set.Ioi a, x ^ 2 * p x) - (∫ x in Set.Ioi a, (2 * a) * (x * p x)) :=
    integral_sub (hi 2) hil
  rw [hsplit, hsub, integral_const_mul, integral_const_mul, hm₀, hm₁, hm₂]
  change _ = 2 * ((1 + a ^ 2) * lassoPhi (-a) - a * p a)
  ring
  /- @proof-region region.target-node.session.b14a44c8d5d286d3 end -/

end

end Statlib.Imported

