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
theorem gaussian_clip_cross_moment_87dc5d59 : ∀ (b c : ℝ) (hc : 0 < c),
    (∫ w : ℝ, w * min c (max (-c) (w + b)) ∂(gaussianReal 0 1)) =
      (gaussianReal 0 1).real {w : ℝ | |w + b| ≤ c} := by
  /- @proof-region region.target-node.session.6af9b473b016411a begin -/
  intro b c hc
  let a := -c - b
  let d := c - b
  let p := gaussianPDFReal 0 1
  let C := fun x : ℝ => min c (max (-c) (x + b))
  have had : a ≤ d := by dsimp [a, d]; linarith
  have hdp (x : ℝ) : HasDerivAt p (-x * p x) x :=
    Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal x
  have hcp : Continuous p := continuous_iff_continuousAt.mpr fun x => (hdp x).continuousAt
  have hleft (x : ℝ) (hx : x ≤ a) : C x = -c := by
    have hh : x + b ≤ -c := by dsimp [a] at hx; linarith
    simp [C, max_eq_left hh, min_eq_right (by linarith : -c ≤ c)]
  have hmid (x : ℝ) (hx : x ∈ Set.Icc a d) : C x = x + b := by
    have hl := hx.1
    have hr := hx.2
    dsimp [a] at hl
    dsimp [d] at hr
    simp [C, max_eq_right (by linarith : -c ≤ x + b),
      min_eq_right (by linarith : x + b ≤ c)]
  have hright (x : ℝ) (hx : d ≤ x) : C x = c := by
    have hh : c ≤ x + b := by dsimp [d] at hx; linarith
    simp [C, min_eq_left (hh.trans (le_max_right _ _))]
  have hevent : {w : ℝ | |w + b| ≤ c} = Set.Icc a d := by
    ext x
    change (|x + b| ≤ c) ↔ (a ≤ x ∧ x ≤ d)
    rw [abs_le]
    dsimp [a, d]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hgauss : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  have hp : Integrable p := integrable_gaussianPDFReal 0 1
  have hC : Continuous C := continuous_const.min (continuous_const.max
    (continuous_id.add continuous_const))
  have hCbound (x : ℝ) : |C x| ≤ c := by
    apply abs_le.mpr
    exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have hweighted : Integrable (fun x => x * C x) (gaussianReal 0 1) := by
    apply (hgauss.norm.mul_const c).mono'
      (continuous_id.mul hC).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCbound x) (abs_nonneg x)
  have hPDF : gaussianPDF 0 1 = fun x => ENNReal.ofReal (p x) := rfl
  have hMeasure : gaussianReal 0 1 = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, hPDF]
  have hpn (x : ℝ) : 0 ≤ p x := gaussianPDFReal_nonneg 0 1 x
  have hm : Measurable (fun x => ENNReal.ofReal (p x)) := hcp.measurable.ennreal_ofReal
  have hf : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (p x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hchange (f : ℝ → ℝ) :
      (∫ x, f x ∂(gaussianReal 0 1)) = ∫ x, p x * f x := by
    rw [hMeasure, integral_withDensity_eq_integral_toReal_smul hm hf]
    simp only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul]
  have hint (f : ℝ → ℝ) (hi : Integrable f (gaussianReal 0 1)) :
      Integrable (fun x => p x * f x) := by
    rw [hMeasure] at hi
    simpa only [ENNReal.toReal_ofReal (hpn _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hm hf).mp hi
  have hxp : Integrable (fun x => -x * p x) := by
    simpa only [neg_mul, mul_comm] using (hint _ hgauss).neg
  let F := fun x => p x * (x * C x)
  have hF : Integrable F := hint _ hweighted
  have hreal : (gaussianReal 0 1).real (Set.Icc a d) = ∫ x in Set.Icc a d, p x := by
    rw [← integral_indicator_one (μ := gaussianReal 0 1) measurableSet_Icc, hchange]
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ Set.Icc a d <;> simp [hx]
  have hpform (x : ℝ) : p x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    simp [p, gaussianPDFReal]
  have hplim (l : Filter ℝ) (h : Tendsto (fun x : ℝ => -(x ^ 2) / 2) l atBot) :
      Tendsto p l (nhds 0) := by
    have heq : p = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := funext hpform
    rw [heq]
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (√(2 * Real.pi))⁻¹)).mul (Real.tendsto_exp_atBot.comp h)
  have hptop : Tendsto p atTop (nhds 0) := by
    apply hplim atTop
    refine tendsto_atBot.2 fun r => ?_
    filter_upwards [eventually_ge_atTop (max 2 (-r))] with x hx
    have hx₂ := (le_max_left (2 : ℝ) (-r)).trans hx
    have hxr := (le_max_right (2 : ℝ) (-r)).trans hx
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 2 by linarith)]
  have hpbot : Tendsto p atBot (nhds 0) := by
    apply hplim atBot
    refine tendsto_atBot.2 fun r => ?_
    filter_upwards [eventually_le_atBot (min (-2) r)] with x hx
    have hx₂ := hx.trans (min_le_left (-2 : ℝ) r)
    have hxr := hx.trans (min_le_right (-2 : ℝ) r)
    nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ -x - 2 by linarith)]
  have hlint : (∫ x in Set.Iic a, -x * p x) = p a := by
    simpa only [sub_zero] using
      (integral_Iic_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => hdp x) hxp.integrableOn hpbot)
  have hrint : (∫ x in Set.Ioi d, -x * p x) = -p d := by
    simpa only [zero_sub] using
      (integral_Ioi_of_hasDerivAt_of_tendsto' (a := d) (fun x _ => hdp x) hxp.integrableOn hptop)
  have hFL : (∫ x in Set.Iic a, F x) = c * p a := by
    calc
      (∫ x in Set.Iic a, F x) = ∫ x in Set.Iic a, c * (-x * p x) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        dsimp [F]
        rw [hleft x hx]
        ring
      _ = c * p a := by rw [integral_const_mul, hlint]
  have hFR : (∫ x in Set.Ioi d, F x) = c * p d := by
    calc
      (∫ x in Set.Ioi d, F x) = ∫ x in Set.Ioi d, -c * (-x * p x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp [F]
        rw [hright x (le_of_lt hx)]
        ring
      _ = c * p d := by rw [integral_const_mul, hrint]; ring
  let L := fun x : ℝ => p x * (x * (x + b))
  have hLc : Continuous L := hcp.mul (continuous_id.mul (continuous_id.add continuous_const))
  have hderiv (x : ℝ) : HasDerivAt (fun y => -((y + b) * p y)) (L x - p x) x := by
    convert (((hasDerivAt_id x).add_const b).mul (hdp x)).neg using 1
    dsimp [L]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := d) (fun x _ => hderiv x) ((hLc.sub hcp).intervalIntegrable a d)
  rw [intervalIntegral.integral_sub (hLc.intervalIntegrable a d) (hcp.intervalIntegrable a d),
    intervalIntegral.integral_of_le had, intervalIntegral.integral_of_le had] at hFTC
  have hFM : (∫ x in Set.Ioc a d, F x) = ∫ x in Set.Ioc a d, L x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [F, L, hmid x (Set.Ioc_subset_Icc_self hx)]
  have hsplit : (∫ x, F x) = (∫ x in Set.Iic a, F x) + (∫ x in Set.Ioc a d, F x) +
      (∫ x in Set.Ioi d, F x) := by
    have h₁ := integral_add_compl (s := Set.Iic d) measurableSet_Iic hF
    rw [Set.compl_Iic] at h₁
    have h₂ := setIntegral_union (Set.Iic_disjoint_Ioc (le_refl a) (c := d))
      measurableSet_Ioc (hF.integrableOn (s := Set.Iic a)) (hF.integrableOn (s := Set.Ioc a d))
    rw [Set.Iic_union_Ioc_eq_Iic had] at h₂
    rw [← h₁, h₂]
  rw [hevent, hreal, integral_Icc_eq_integral_Ioc, hchange]
  change (∫ x, F x) = ∫ x in Set.Ioc a d, p x
  rw [hsplit, hFL, hFM, hFR]
  have ha : a + b = -c := by dsimp [a]; ring
  have hd : d + b = c := by dsimp [d]; ring
  rw [ha, hd] at hFTC
  linarith
  /- @proof-region region.target-node.session.6af9b473b016411a end -/

end

end Statlib.Imported

