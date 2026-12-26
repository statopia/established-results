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
theorem standard_gaussian_pospart_sq_integral_0ba6ccf2 : ∀ (y : ℝ),
    Integrable (fun w : ℝ => (max (w - y) 0) ^ 2) (gaussianReal 0 1) ∧
      (∫ w : ℝ, (max (w - y) 0) ^ 2 ∂(gaussianReal 0 1)) =
        (1 + y ^ 2) * lassoPhi (-y) - y * lassoPhiDensity y := by
  /- @proof-region region.target-node.session.23868754f101d738 begin -/
  intro y
  have hymeas : Continuous (fun w : ℝ => (max (w - y) 0) ^ 2) := by fun_prop
  have hsq : Integrable (fun w : ℝ => w ^ 2) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp
      (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal 2 1 (by simp))
  have hbound : Integrable (fun w : ℝ => 2 * w ^ 2 + 2 * y ^ 2) (gaussianReal 0 1) :=
    (hsq.const_mul 2).add (integrable_const _)
  refine ⟨hbound.mono' hymeas.aestronglyMeasurable (Filter.Eventually.of_forall ?_), ?_⟩
  · intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hw : w - y ≤ 0
    · rw [max_eq_right hw]
      nlinarith [sq_nonneg w, sq_nonneg y]
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hw))]
      nlinarith [sq_nonneg (w + y)]
  · let φ : ℝ → ℝ := gaussianPDFReal 0 1
    have hv : (1 : ℝ≥0) ≠ 0 := by simp
    have hpdf (x : ℝ) : (gaussianPDF 0 1 x).toReal = φ x := by
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    have hweight {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
        Integrable (fun x => f x * φ x) volume := by
      rw [gaussianReal_of_var_ne_zero 0 hv] at hf
      have hfinite : ∀ᵐ x : ℝ ∂volume, gaussianPDF 0 1 x < ⊤ :=
        Filter.Eventually.of_forall (by intro x; simp [gaussianPDF_def])
      simpa only [hpdf] using
        (integrable_withDensity_iff (measurable_gaussianPDF 0 1) hfinite).mp hf
    have hφ : Integrable φ volume := integrable_gaussianPDFReal 0 1
    have h1 : Integrable (fun x : ℝ => x * φ x) volume := by
      apply hweight
      exact memLp_one_iff_integrable.mp
        (by simpa only [pow_one] using
          (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal 1 1
            (by simp) : MemLp (fun x : ℝ => x ^ 1) 1 (gaussianReal 0 1)))
    have h2 : Integrable (fun x : ℝ => x ^ 2 * φ x) volume := hweight hsq
    have hd (x : ℝ) : HasDerivAt φ (-x * φ x) x :=
      Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal x
    have hform (x : ℝ) : φ x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
      simp [φ, gaussianPDFReal_def, neg_div]
    have ht : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (max 2 b)] with x hx
      have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
      have hxb : b ≤ x := le_trans (le_max_right _ _) hx
      nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (show 0 ≤ x by linarith)]
    have hlimφ : Tendsto φ atTop (nhds 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp ht
      have he : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) atTop (nhds 0) := by
        simpa only [Function.comp_def, pow_zero, one_mul] using h
      rw [show φ = (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) from
        funext hform]
      simpa only [mul_zero] using he.const_mul (√(2 * Real.pi))⁻¹
    have hlimx : Tendsto (fun x => x * φ x) atTop (nhds 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
      have he : Tendsto (fun x : ℝ => (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)))
          atTop (nhds 0) := by
        simpa only [Function.comp_def, pow_one] using h
      have hupper : Tendsto (fun x : ℝ => (√(2 * Real.pi))⁻¹ *
          ((x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)))) atTop (nhds 0) := by
        simpa only [mul_zero] using he.const_mul (√(2 * Real.pi))⁻¹
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
        tendsto_const_nhds hupper
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        exact mul_nonneg (by linarith) (gaussianPDFReal_nonneg _ _ _)
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        rw [hform]
        have hxx : x ≤ x ^ 2 / 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by linarith)]
        calc
          x * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
              ≤ (x ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) :=
                mul_le_mul_of_nonneg_right hxx (by positivity)
          _ = _ := by ring
    have hm1 : (∫ x in Set.Ioi y, x * φ x) = φ y := by
      have hlim : Tendsto (fun x => -φ x) atTop (nhds 0) := by
        simpa only [neg_zero] using hlimφ.neg
      have hder (x : ℝ) : HasDerivAt (fun t => -φ t) (x * φ x) x := by
        convert (hd x).neg using 1 <;> ring
      simpa only [sub_neg_eq_add, zero_add] using
        (integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hder x) h1.integrableOn hlim)
    have hm2 : (∫ x in Set.Ioi y, x ^ 2 * φ x) = y * φ y + ∫ x in Set.Ioi y, φ x := by
      have hlim : Tendsto (fun x => -(x * φ x)) atTop (nhds 0) := by
        simpa only [neg_zero] using hlimx.neg
      have hder (x : ℝ) : HasDerivAt (fun t => -(t * φ t)) (x ^ 2 * φ x - φ x) x := by
        have hp : HasDerivAt (fun t => t * φ t) (1 * φ x + x * (-x * φ x)) x :=
          (hasDerivAt_id x).mul (hd x)
        convert hp.neg using 1 <;> ring
      have heq := integral_Ioi_of_hasDerivAt_of_tendsto' (a := y) (fun x _ => hder x)
        ((h2.sub hφ).integrableOn) hlim
      rw [integral_sub h2.integrableOn hφ.integrableOn] at heq
      linarith
    have hm0 : (∫ x in Set.Ioi y, φ x) = lassoPhi (-y) := by
      have hreflect : Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal 0 1 := by
        simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
      have hneg : Measurable (fun x : ℝ => -x) := by fun_prop
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (-y) = Set.Ici y := by
        ext x
        change -x ≤ -y ↔ y ≤ x
        constructor <;> intro h <;> linarith
      have heq : gaussianReal 0 1 (Set.Iic (-y)) = gaussianReal 0 1 (Set.Ici y) := by
        rw [← hpre, ← Measure.map_apply hneg (by measurability : MeasurableSet (Set.Iic (-y))),
          hreflect]
      letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal hv
      have hdiff : Set.Ici y \ {y} = Set.Ioi y := by
        ext x
        change (y ≤ x ∧ x ≠ y) ↔ y < x
        constructor
        · rintro ⟨hle, hne⟩
          exact lt_of_le_of_ne hle (Ne.symm hne)
        · intro hlt
          exact ⟨le_of_lt hlt, ne_of_gt hlt⟩
      have hnull : gaussianReal 0 1 ({y} : Set ℝ) = 0 := by simp
      have htail : gaussianReal 0 1 (Set.Ioi y) = gaussianReal 0 1 (Set.Ici y) := by
        rw [← hdiff, measure_diff_null hnull]
      have hms : MeasurableSet (Set.Ioi y) := by measurability
      have hfun : (fun x : ℝ => φ x • Set.indicator (Set.Ioi y) (fun _ : ℝ => (1 : ℝ)) x) =
          Set.indicator (Set.Ioi y) φ := by
        funext x
        by_cases hx : x ∈ Set.Ioi y <;> simp [hx, smul_eq_mul]
      calc
        (∫ x in Set.Ioi y, φ x) = ∫ x : ℝ, Set.indicator (Set.Ioi y) φ x :=
          (integral_indicator hms).symm
        _ = ∫ x : ℝ, Set.indicator (Set.Ioi y) (fun _ : ℝ => (1 : ℝ)) x ∂(gaussianReal 0 1) := by
          rw [integral_gaussianReal_eq_integral_smul hv, ← hfun]
        _ = lassoPhi (-y) := by
          rw [integral_indicator hms, integral_const, lassoPhi, cdf_eq_real]
          simp only [smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply_univ, heq, htail]
    have hms : MeasurableSet (Set.Ioi y) := by measurability
    have hcut : (fun x : ℝ => φ x • (max (x - y) 0) ^ 2) =
        Set.indicator (Set.Ioi y) (fun x : ℝ => (x - y) ^ 2 * φ x) := by
      funext x
      by_cases hx : y < x
      · have hm : x ∈ Set.Ioi y := hx
        simp [hm, max_eq_left (sub_nonneg.mpr (le_of_lt hx)), smul_eq_mul, mul_comm]
      · have hm : x ∉ Set.Ioi y := hx
        simp [hm, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), smul_eq_mul]
    have hexpand : (fun x : ℝ => (x - y) ^ 2 * φ x) =
        (fun x : ℝ => (x ^ 2 * φ x - (2 * y) * (x * φ x)) + y ^ 2 * φ x) := by
      funext x
      ring
    have hlin : Integrable (fun x : ℝ => (2 * y) * (x * φ x)) volume := h1.const_mul _
    have hc : Integrable (fun x : ℝ => y ^ 2 * φ x) volume := hφ.const_mul _
    rw [integral_gaussianReal_eq_integral_smul hv]
    change (∫ x : ℝ, φ x • (max (x - y) 0) ^ 2) = _
    have hs : IntegrableOn (fun x : ℝ => x ^ 2 * φ x - (2 * y) * (x * φ x))
        (Set.Ioi y) volume := (h2.sub hlin).integrableOn
    have ha := integral_add hs (hc.integrableOn (s := Set.Ioi y))
    have hb := integral_sub (h2.integrableOn (s := Set.Ioi y)) hlin.integrableOn
    rw [hcut, integral_indicator hms, hexpand, ha, hb,
      integral_const_mul, integral_const_mul, hm2, hm1, hm0]
    change y * φ y + lassoPhi (-y) - 2 * y * φ y + y ^ 2 * lassoPhi (-y) =
      (1 + y ^ 2) * lassoPhi (-y) - y * φ y
    ring
  /- @proof-region region.target-node.session.23868754f101d738 end -/

end

end Statlib.Imported

