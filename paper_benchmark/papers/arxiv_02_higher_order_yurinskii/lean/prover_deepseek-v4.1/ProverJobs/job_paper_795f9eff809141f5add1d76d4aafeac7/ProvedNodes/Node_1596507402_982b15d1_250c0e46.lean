import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_158533728_476bf3b6_55641fe6
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_303780206_9c3b1c73_25cdbb95
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_477765046_98fa8f9d_8e5e2329

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem gaussian_smoothing_derivative_identity_982b15d1 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η σ : ℝ) (hη : 0 < η) (hσ : 0 < σ),
    ContDiff ℝ ⊤ (smoothF A p η σ) ∧
    (∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      Integrable
        (fun z : Fin d → ℝ =>
          smoothG A p η (x + σ • z) * multiHermite α z)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ∧
      multiPartialDeriv α (smoothF A p η σ) x =
        (σ ^ multiOrder α)⁻¹ *
          ∫ z, smoothG A p η (x + σ • z) * multiHermite α z
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
  /- @proof-region region.target-node.session.16a092433ce57bbf begin -/
  intro d hd A hA p hp η σ hη hσ
  have hg := smooth_g_support_bounds_9c3b1c73 d hd A p hp η hη
  have hg_meas : Measurable (smoothG A p η) := hg.2.2.1
  have hg_bounds : ∀ y : Fin d → ℝ, 0 ≤ smoothG A p η y ∧ smoothG A p η y ≤ 1 :=
    hg.2.2.2.1
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  have hη0 : η ≠ 0 := ne_of_gt hη
  have hσ2pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hsqrt2pi_pos : 0 < √(2 * Real.pi) := by positivity
  have hstd : Statlib.StatFoundation.RandomVariable.Gaussian.standardReal =
      gaussianReal 0 1 := rfl
  have hpi : Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d =
      Measure.pi (fun _ : Fin d =>
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal) := rfl
  haveI hprob : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability_productIntegrationByParts d
  have haff_meas : ∀ x : Fin d → ℝ, Measurable (fun z : Fin d → ℝ => x + σ • z) := by
    intro x
    exact measurable_const.add (measurable_const.smul measurable_id)
  have hcomp_meas : ∀ x : Fin d → ℝ, Measurable (fun z : Fin d → ℝ => smoothG A p η (x + σ • z)) := by
    intro x
    exact hg_meas.comp (haff_meas x)
  have hbound_g : ∀ x z : Fin d → ℝ, ‖smoothG A p η (x + σ • z)‖ ≤ 1 := by
    intro x z
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_bounds _).1]
    exact (hg_bounds _).2
  have hconv := multivariate_gaussian_kernel_convolution_98fa8f9d d hd σ hσ (smoothG A p η) hg_meas
    ⟨1, by norm_num, fun u => by
      rw [abs_of_nonneg (hg_bounds u).1]
      exact (hg_bounds u).2⟩
  rcases hconv with ⟨hconv_contDiff, hconv_int, hconv_int_deriv, hconv_deriv⟩
  let conv : (Fin d → ℝ) → ℝ := fun y =>
    ∫ u : Fin d → ℝ, smoothG A p η u * ∏ j : Fin d,
      ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((y j - u j) ^ 2 / (2 * σ ^ 2))))
      ∂(volume : Measure (Fin d → ℝ))
  have hconv_contDiff' : ContDiff ℝ ⊤ conv := hconv_contDiff
  have hbase : ∀ x : Fin d → ℝ,
      Integrable (fun z : Fin d → ℝ => smoothG A p η (x + σ • z))
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ∧
      Integrable (fun u : Fin d → ℝ =>
        smoothG A p η u * ∏ j : Fin d,
          (σ * Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((x j - u j) ^ 2 / (2 * σ ^ 2)))) volume ∧
      (∫ z : Fin d → ℝ, smoothG A p η (x + σ • z)
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
        = ∫ u : Fin d → ℝ,
            smoothG A p η u * ∏ j : Fin d,
              (σ * Real.sqrt (2 * Real.pi))⁻¹ *
                Real.exp (-((x j - u j) ^ 2 / (2 * σ ^ 2))) ∂volume) := by
    intro x
    exact standard_pi_affine_gaussian_convolution_476bf3b6 d hd σ hσ
      (smoothG A p η) hg_meas 1 (by norm_num) (fun u => by
        rw [abs_of_nonneg (hg_bounds u).1]
        exact (hg_bounds u).2) x
  have hsmooth_eq_conv : smoothF A p η σ = conv := by
    funext x
    exact (hbase x).2.2
  have hH_int_eval : ∀ n : ℕ,
      Integrable (fun t : ℝ => Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n t)
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := by
    intro n
    have hm := Statlib.StatFoundation.RandomVariable.Gaussian.memLp_hermite_eval_mul n 0
    have hm' : MemLp (fun t : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n t) 2
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := by
      simpa [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval] using hm
    exact hm'.integrable (by norm_num)
  have hHermite_rec : ∀ (n : ℕ) (t : ℝ),
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (n + 2) t =
        t * Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (n + 1) t -
          ((n + 1 : ℕ) : ℝ) *
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n t := by
    intro n t
    have hs := congrArg (Polynomial.aeval t)
      (Polynomial.hermite_succ (n + 1))
    have hd := Statlib.StatFoundation.RandomVariable.Gaussian.hermite_derivative n
    simp only [map_sub, map_mul] at hs
    rw [hd] at hs
    simpa [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval, map_natCast,
      Nat.cast_add, Nat.cast_one] using hs
  have hHermite_neg : ∀ (n : ℕ) (t : ℝ),
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n (-t) =
        (-1 : ℝ) ^ n * Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t
      match n with
      | 0 =>
        simp [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval,
          Polynomial.hermite_zero]
      | 1 =>
        simp [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval,
          Polynomial.hermite_one]
      | k + 2 =>
        rw [hHermite_rec k (-t), hHermite_rec k t,
          ih (k + 1) (by omega) t, ih k (by omega) t]
        have hp1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
          rw [pow_add]
          ring
        have hp2 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
          rw [pow_add]
          ring
        rw [hp1, hp2]
        ring
  constructor
  · rw [hsmooth_eq_conv]
    exact hconv_contDiff'
  · intro α x
    have hmulti_int : Integrable (multiHermite α)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      have hprod := MeasureTheory.Integrable.fintype_prod
        (f := fun j : Fin d => fun t : ℝ =>
          Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) t)
        (μ := fun _ : Fin d => Statlib.StatFoundation.RandomVariable.Gaussian.standardReal)
        (fun j => hH_int_eval (α j))
      rw [hpi]
      simpa [multiHermite] using hprod
    have htarget_int : Integrable
        (fun z : Fin d → ℝ => smoothG A p η (x + σ • z) * multiHermite α z)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      have hmul := hmulti_int.mul_bdd (hcomp_meas x).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z => hbound_g x z))
      simpa [mul_comm] using hmul
    have hMulti_neg : ∀ z : Fin d → ℝ,
        multiHermite α (-z) = (-1 : ℝ) ^ multiOrder α * multiHermite α z := by
      intro z
      simp only [multiHermite, Pi.neg_apply]
      simp_rw [hHermite_neg]
      rw [Finset.prod_mul_distrib]
      have hpow : (∏ j : Fin d, (-1 : ℝ) ^ α j) =
          (-1 : ℝ) ^ (∑ j : Fin d, α j) := by
        rw [Finset.prod_pow_eq_pow_sum]
      rw [hpow, multiOrder]
    let trunc : ℕ → ℝ → ℝ := fun N y => if |y| ≤ (N : ℝ) then y else 0
    have htrunc_meas : ∀ N : ℕ, Measurable (trunc N) := by
      intro N
      exact Measurable.ite (measurableSet_le measurable_abs measurable_const)
        measurable_id measurable_const
    have htrunc_le_abs : ∀ (N : ℕ) (y : ℝ), |trunc N y| ≤ |y| := by
      intro N y
      by_cases h : |y| ≤ (N : ℝ)
      · simp [trunc, h]
      · simp [trunc, h]
    have htrunc_le : ∀ (N : ℕ) (y : ℝ), |trunc N y| ≤ (N : ℝ) := by
      intro N y
      by_cases h : |y| ≤ (N : ℝ)
      · simpa [trunc, h] using h
      · simp [trunc, h, Nat.cast_nonneg N]
    have htrunc_tendsto : ∀ y : ℝ,
        Filter.Tendsto (fun N : ℕ => trunc N y) Filter.atTop (nhds y) := by
      intro y
      obtain ⟨M, hM⟩ := exists_nat_ge |y|
      have hev : ∀ᶠ N : ℕ in Filter.atTop, trunc N y = y := by
        filter_upwards [Filter.eventually_ge_atTop M] with N hN
        have hyle : |y| ≤ (N : ℝ) := le_trans hM (by exact_mod_cast hN)
        simp [trunc, hyle]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hHerm_cont : ∀ n : ℕ,
        Continuous (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval n) := by
      intro n
      exact continuous_iff_continuousAt.2 (fun t =>
        (Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_hermite_eval n t).differentiableAt.continuousAt)
    have hMulti_cont : Continuous (multiHermite α) := by
      unfold multiHermite
      exact continuous_finset_prod _ (fun j _ =>
        (hHerm_cont (α j)).comp (continuous_apply j))
    have hcoord : ∀ (z : Fin d → ℝ) (j : Fin d),
        (x j - (x + σ • z) j) / σ = -z j := by
      intro z j
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hσ0]
    have harg_cont : Continuous (fun u : Fin d → ℝ =>
        fun j : Fin d => (x j - u j) / σ) := by
      refine continuous_pi (fun j => ?_)
      have hsub : Continuous (fun u : Fin d → ℝ => x j - u j) :=
        continuous_const.sub (continuous_apply j)
      exact hsub.div_const σ
    have hH_aff_meas : Measurable (fun u : Fin d → ℝ =>
        multiHermite α (fun j : Fin d => (x j - u j) / σ)) :=
      (hMulti_cont.comp harg_cont).measurable
    let hN : ℕ → (Fin d → ℝ) → ℝ := fun N u =>
      smoothG A p η u * trunc N (multiHermite α (fun j : Fin d => (x j - u j) / σ))
    have hN_meas : ∀ N : ℕ, Measurable (hN N) := by
      intro N
      exact hg_meas.mul ((htrunc_meas N).comp hH_aff_meas)
    have hN_bound : ∀ (N : ℕ) (u : Fin d → ℝ), |hN N u| ≤ (N : ℝ) := by
      intro N u
      simp only [hN]
      rw [abs_mul, abs_of_nonneg (hg_bounds u).1]
      calc smoothG A p η u * |trunc N (multiHermite α fun j => (x j - u j) / σ)|
          ≤ 1 * (N : ℝ) := by
            exact mul_le_mul (hg_bounds u).2
              (htrunc_le N (multiHermite α fun j => (x j - u j) / σ))
              (abs_nonneg _) zero_le_one
        _ = (N : ℝ) := one_mul _
    let K : (Fin d → ℝ) → ℝ := fun u =>
      ∏ j : Fin d, ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((x j - u j) ^ 2 / (2 * σ ^ 2))))
    have hN_base : ∀ N : ℕ,
        Integrable (fun z : Fin d → ℝ => hN N (x + σ • z))
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ∧
        Integrable (fun u : Fin d → ℝ => hN N u * K u) volume ∧
        (∫ z : Fin d → ℝ, hN N (x + σ • z)
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
          = ∫ u : Fin d → ℝ, hN N u * K u ∂volume) := by
      intro N
      exact standard_pi_affine_gaussian_convolution_476bf3b6 d hd σ hσ
        (hN N) (hN_meas N) (N : ℝ) (Nat.cast_nonneg N) (hN_bound N) x
    let Sseq : ℕ → (Fin d → ℝ) → ℝ := fun N z => hN N (x + σ • z)
    let Slim : (Fin d → ℝ) → ℝ := fun z =>
      smoothG A p η (x + σ • z) * multiHermite α (-z)
    let Bstd : (Fin d → ℝ) → ℝ := fun z => |multiHermite α z|
    have hSseq_eq : ∀ (N : ℕ) (z : Fin d → ℝ),
        Sseq N z = smoothG A p η (x + σ • z) *
          trunc N (multiHermite α (-z)) := by
      intro N z
      have harg : (fun j : Fin d => (x j - (x + σ • z) j) / σ) = -z :=
        funext (hcoord z)
      dsimp only [Sseq, hN]
      rw [harg]
    have hS_bound : ∀ (N : ℕ) (z : Fin d → ℝ), ‖Sseq N z‖ ≤ Bstd z := by
      intro N z
      rw [Real.norm_eq_abs, hSseq_eq]
      calc |smoothG A p η (x + σ • z) * trunc N (multiHermite α (-z))|
          = |smoothG A p η (x + σ • z)| * |trunc N (multiHermite α (-z))| :=
            abs_mul _ _
        _ ≤ 1 * |multiHermite α (-z)| := by
            exact mul_le_mul
              (by rw [abs_of_nonneg (hg_bounds _).1]; exact (hg_bounds _).2)
              (htrunc_le_abs N _) (abs_nonneg _) zero_le_one
        _ = Bstd z := by
            simp [Bstd, hMulti_neg z, abs_mul]
    have hS_lim : ∀ᵐ z : Fin d → ℝ
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d),
        Filter.Tendsto (fun N : ℕ => Sseq N z) Filter.atTop (nhds (Slim z)) := by
      filter_upwards with z
      rw [show (fun N : ℕ => Sseq N z) =
          fun N : ℕ => smoothG A p η (x + σ • z) *
            trunc N (multiHermite α (-z)) from funext (fun N => hSseq_eq N z)]
      exact (htrunc_tendsto (multiHermite α (-z))).const_mul
        (smoothG A p η (x + σ • z))
    have hS_tendsto := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
      (F := Sseq) (f := Slim) Bstd
      (fun N => (hN_base N).1.aestronglyMeasurable)
      hmulti_int.abs
      (fun N => Filter.Eventually.of_forall (hS_bound N))
      hS_lim
    let Tseq : ℕ → (Fin d → ℝ) → ℝ := fun N u => hN N u * K u
    let Tlim : (Fin d → ℝ) → ℝ := fun u =>
      smoothG A p η u * (multiHermite α (fun j : Fin d => (x j - u j) / σ) * K u)
    let Bvol : (Fin d → ℝ) → ℝ := fun u =>
      |smoothG A p η u * (multiHermite α (fun j : Fin d => (x j - u j) / σ) * K u)|
    have hBvol_int : Integrable Bvol volume := by
      simpa [Bvol, K] using (hconv_int_deriv α x).abs
    have hT_bound : ∀ (N : ℕ) (u : Fin d → ℝ), ‖Tseq N u‖ ≤ Bvol u := by
      intro N u
      rw [Real.norm_eq_abs]
      calc |Tseq N u|
          = (|smoothG A p η u| * |trunc N (multiHermite α (fun j : Fin d => (x j - u j) / σ))|) * |K u| := by
            simp [Tseq, hN, abs_mul]
        _ ≤ (|smoothG A p η u| *
              |multiHermite α (fun j : Fin d => (x j - u j) / σ)|) * |K u| := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (htrunc_le_abs N (multiHermite α (fun j : Fin d => (x j - u j) / σ)))
                (abs_nonneg _))
              (abs_nonneg _)
        _ = Bvol u := by
            simp [Bvol, abs_mul]
            ring
    have hT_lim : ∀ᵐ u : Fin d → ℝ ∂(volume : Measure (Fin d → ℝ)),
        Filter.Tendsto (fun N : ℕ => Tseq N u) Filter.atTop (nhds (Tlim u)) := by
      filter_upwards with u
      have hH := htrunc_tendsto (multiHermite α (fun j : Fin d => (x j - u j) / σ))
      have h1 := hH.mul_const (smoothG A p η u * K u)
      simpa [Tseq, hN, Tlim, mul_assoc, mul_left_comm, mul_comm] using h1
    have hT_tendsto := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := (volume : Measure (Fin d → ℝ))) (F := Tseq) (f := Tlim) Bvol
      (fun N => (hN_base N).2.1.aestronglyMeasurable)
      hBvol_int
      (fun N => Filter.Eventually.of_forall (hT_bound N))
      hT_lim
    have hSame : (fun N : ℕ =>
          ∫ z : Fin d → ℝ, Sseq N z
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) =
        fun N : ℕ => ∫ u : Fin d → ℝ, Tseq N u ∂volume := by
      funext N
      exact (hN_base N).2.2
    have hS_via_T : Filter.Tendsto
        (fun N : ℕ => ∫ u : Fin d → ℝ, Tseq N u ∂volume) Filter.atTop
        (nhds (∫ z : Fin d → ℝ, Slim z
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d))) := by
      simpa [hSame] using hS_tendsto
    have hlim_eq : (∫ z : Fin d → ℝ, Slim z
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) =
        ∫ u : Fin d → ℝ, Tlim u ∂volume :=
      tendsto_nhds_unique hS_via_T hT_tendsto
    have hSlim_int_eq : (∫ z : Fin d → ℝ, Slim z
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) =
        (-1 : ℝ) ^ multiOrder α *
          ∫ z : Fin d → ℝ, smoothG A p η (x + σ • z) * multiHermite α z
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      calc (∫ z : Fin d → ℝ, Slim z
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d))
          = ∫ z : Fin d → ℝ, (-1 : ℝ) ^ multiOrder α *
              (smoothG A p η (x + σ • z) * multiHermite α z)
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
              refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
              simp [Slim, hMulti_neg z, mul_assoc, mul_left_comm, mul_comm]
        _ = (-1 : ℝ) ^ multiOrder α *
              ∫ z : Fin d → ℝ, smoothG A p η (x + σ • z) * multiHermite α z
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
              exact MeasureTheory.integral_const_mul _ _
    have hV_eq : (∫ u : Fin d → ℝ, Tlim u ∂volume) =
        (-1 : ℝ) ^ multiOrder α *
          ∫ z : Fin d → ℝ, smoothG A p η (x + σ • z) * multiHermite α z
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      rw [← hlim_eq, hSlim_int_eq]
    have hsign_sq : ((-1 : ℝ) ^ multiOrder α) * ((-1 : ℝ) ^ multiOrder α) = 1 := by
      rw [← pow_add]
      have h2 : multiOrder α + multiOrder α = 2 * multiOrder α := by omega
      rw [h2, pow_mul]
      norm_num
    constructor
    · exact htarget_int
    · rw [hsmooth_eq_conv]
      rw [hconv_deriv α x]
      calc (-1 : ℝ) ^ multiOrder α * (σ ^ multiOrder α)⁻¹ *
            ∫ u : Fin d → ℝ, smoothG A p η u *
              (multiHermite α (fun j : Fin d => (x j - u j) / σ) * K u) ∂volume
          = (-1 : ℝ) ^ multiOrder α * (σ ^ multiOrder α)⁻¹ *
              ((-1 : ℝ) ^ multiOrder α *
                ∫ z : Fin d → ℝ, smoothG A p η (x + σ • z) * multiHermite α z
                  ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
              rw [show (∫ u : Fin d → ℝ, smoothG A p η u *
                  (multiHermite α (fun j : Fin d => (x j - u j) / σ) * K u) ∂volume) =
                  ∫ u : Fin d → ℝ, Tlim u ∂volume from rfl]
              rw [hV_eq]
        _ = (σ ^ multiOrder α)⁻¹ *
              ∫ z : Fin d → ℝ, smoothG A p η (x + σ • z) * multiHermite α z
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
              calc (-1 : ℝ) ^ multiOrder α * (σ ^ multiOrder α)⁻¹ *
                    ((-1 : ℝ) ^ multiOrder α *
                      ∫ z : Fin d → ℝ, smoothG A p η (x + σ • z) * multiHermite α z
                        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d))
                  = (((-1 : ℝ) ^ multiOrder α) * ((-1 : ℝ) ^ multiOrder α)) *
                      ((σ ^ multiOrder α)⁻¹ *
                        ∫ z : Fin d → ℝ, smoothG A p η (x + σ • z) * multiHermite α z
                          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
                    ring
                _ = (σ ^ multiOrder α)⁻¹ *
                      ∫ z : Fin d → ℝ, smoothG A p η (x + σ • z) * multiHermite α z
                        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
                    rw [hsign_sq, one_mul]
  /- @proof-region region.target-node.session.16a092433ce57bbf end -/

end Statlib.Imported

