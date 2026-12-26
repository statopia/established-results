import Lean
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Vocabulary
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Base

import Statlib.StatFoundation.RandomVariable.Gaussian.LogSobolev

namespace PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_773232376_e46b03aa : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (hd : 1 ≤ d)
    (Z : Ω → EuclideanSpace ℝ (Fin d))
    (hZ : IdentDistrib Z (fun x : EuclideanSpace ℝ (Fin d) => x) μ
      (Measure.map (⇑(PiLp.uniformEquiv 2 (fun _ : Fin d => ℝ)).symm)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : NNReal) (hL : 0 < L)
    (hh : LipschitzWith L h) (t : ℝ) (ht : 0 ≤ t),
    μ.real {ω : Ω | (∫ x, h (Z x) ∂μ) + (L : ℝ) * t < h (Z ω)} ≤
      Real.exp (-(t ^ (2 : ℕ)) / 2) := by
  /- @proof-region region.external.cd61f8ada6cca14964b4365168f7bfdd begin -/
  intro Ω _ μ _ d hd Z hZ h L hL hh t ht
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simpa using (measureReal_le_one (μ := μ) (s := {ω | (∫ x, h (Z x) ∂μ) < h (Z ω)}))
  let E := EuclideanSpace ℝ (Fin d)
  let e := (PiLp.uniformEquiv 2 (fun _ : Fin d => ℝ)).symm
  let γ : Measure E := Measure.map e (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
  have he : Measurable (e : (Fin d → ℝ) → E) := e.continuous.measurable
  have hm : (∫ x, h (Z x) ∂μ) = ∫ x, h x ∂γ := by
    exact (hZ.comp hh.continuous.measurable).integral_eq
  rw [hm]
  have hs : MeasurableSet {x : E | (∫ y, h y ∂γ) + (L : ℝ) * t < h x} :=
    measurableSet_lt measurable_const hh.continuous.measurable
  have hp := hZ.measure_mem_eq hs
  change μ {ω | (∫ y, h y ∂γ) + (L : ℝ) * t < h (Z ω)} =
    γ {x | (∫ y, h y ∂γ) + (L : ℝ) * t < h x} at hp
  rw [measureReal_def, hp, ← measureReal_def]
  have hγ : γ Set.univ = 1 := by
    have hu := hZ.measure_mem_eq (MeasurableSet.univ : MeasurableSet (Set.univ : Set E))
    simpa using hu.symm
  letI : IsProbabilityMeasure γ := ⟨hγ⟩
  have hn (x : Fin d → ℝ) : ‖(e x : E)‖ ≤ (d : ℝ) * ‖x‖ := by
    rw [PiLp.norm_eq_of_L2]
    change √(∑ i : Fin d, ‖x i‖ ^ 2) ≤ (d : ℝ) * ‖x‖
    have hb : (∑ i : Fin d, ‖x i‖ ^ 2) ≤ (d : ℝ) * ‖x‖ ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have hi := norm_le_pi_norm x i
          nlinarith [norm_nonneg (x i), norm_nonneg x]
        _ = _ := by simp
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd'' : (d : ℝ) ≤ (d : ℝ)^2 := by nlinarith
    have hq : (∑ i : Fin d, ‖x i‖ ^ 2) ≤ ((d : ℝ) * ‖x‖)^2 := by
      calc
        _ ≤ (d : ℝ) * ‖x‖ ^ 2 := hb
        _ ≤ (d : ℝ)^2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hd'' (sq_nonneg _)
        _ = _ := by ring
    have hr : 0 ≤ (∑ i : Fin d, ‖x i‖ ^ 2) := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hf := Real.sq_sqrt hr
    have hg := Real.sqrt_nonneg (∑ i : Fin d, ‖x i‖ ^ 2)
    have hk : 0 ≤ (d : ℝ) * ‖x‖ := by positivity
    nlinarith
  have hlin (x : E) : ‖h x‖ ≤ ‖h 0‖ + (L : ℝ) * ‖x‖ := by
    calc
      ‖h x‖ = ‖(h x - h 0) + h 0‖ := by ring_nf
      _ ≤ ‖h x - h 0‖ + ‖h 0‖ := norm_add_le _ _
      _ ≤ _ := by simpa [add_comm] using add_le_add_right (hh.norm_sub_le x 0) ‖h 0‖
  have hc : Continuous h := hh.continuous
  have henv (a : ℝ) (ha : 0 ≤ a) : Integrable (fun x => Real.exp (a * ‖h x‖)) γ := by
    have hce : Continuous (fun x => Real.exp (a * ‖h x‖)) := by fun_prop
    apply (integrable_map_measure hce.aestronglyMeasurable he.aemeasurable).2
    have hi := (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg
      d (a * (L : ℝ) * d) (by positivity)).const_mul (Real.exp (a * ‖h 0‖))
    refine hi.mono (hce.comp e.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    change ‖Real.exp (a * ‖h (e x)‖)‖ ≤ ‖Real.exp (a * ‖h 0‖) * Real.exp (a * (L : ℝ) * d * ‖x‖)‖
    rw [← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ a * (‖h 0‖ + (L : ℝ) * ‖(e x : E)‖) := mul_le_mul_of_nonneg_left (hlin _) ha
      _ ≤ a * (‖h 0‖ + (L : ℝ) * ((d : ℝ) * ‖x‖)) := by gcongr; exact hn x
      _ = _ := by ring
  have hexp (s : ℝ) : Integrable (fun x => Real.exp (s * h x)) γ := by
    have hce : Continuous (fun x => Real.exp (s * h x)) := by fun_prop
    refine (henv |s| (abs_nonneg _)).mono hce.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    rw [← abs_mul]
    exact le_abs_self _
  let M (s : ℝ) := ∫ x, Real.exp (s * h x) ∂γ
  have hdM (s : ℝ) : HasDerivAt M (∫ x, h x * Real.exp (s * h x) ∂γ) s := by
    have hce (u : ℝ) : Continuous (fun x => h x * Real.exp (u * h x)) := by fun_prop
    have hb (x : E) (u : ℝ) (hu : u ∈ Metric.ball s 1) :
        ‖h x * Real.exp (u * h x)‖ ≤ Real.exp ((|s| + 2) * ‖h x‖) := by
      have hu' : |u - s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hu
      have hu'' : |u| ≤ |s| + 1 := by
        calc
          |u| = |(u - s) + s| := by ring_nf
          _ ≤ |u - s| + |s| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hl : u * h x ≤ (|s| + 1) * ‖h x‖ := by
        calc
          _ ≤ |u * h x| := le_abs_self _
          _ = |u| * ‖h x‖ := by rw [abs_mul, Real.norm_eq_abs]
          _ ≤ _ := mul_le_mul_of_nonneg_right hu'' (norm_nonneg _)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp ‖h x‖ * Real.exp ((|s| + 1) * ‖h x‖) :=
          mul_le_mul (by linarith [Real.add_one_le_exp ‖h x‖]) (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hd (x : E) (u : ℝ) : HasDerivAt (fun v => Real.exp (v * h x)) (h x * Real.exp (u * h x)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).mul_const (h x)).exp
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1))
      (Filter.Eventually.of_forall fun u => (hexp u).aestronglyMeasurable) (hexp s)
      (hce s).aestronglyMeasurable (Filter.Eventually.of_forall hb) (henv (|s| + 2) (by positivity))
      (Filter.Eventually.of_forall fun x u _ => hd x u)).2
  have hMpos (s : ℝ) : 0 < M s := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (s * h x)).le) (hexp s)).2
    have hsu : Function.support (fun x => Real.exp (s * h x)) = Set.univ := by
      ext x
      simp [Function.support, (Real.exp_pos _).ne']
    rw [hsu, hγ]
    norm_num
  have hMzero : M 0 = 1 := by
    simp [M, integral_const, measureReal_def, hγ]
  let F (s : ℝ) := Real.log (M s)
  let D (s : ℝ) := (∫ x, h x * Real.exp (s * h x) ∂γ) / M s
  have hdF (s : ℝ) : HasDerivAt F (D s) s := (hdM s).log (hMpos s).ne'
  have hFzero : F 0 = 0 := by simp [F, hMzero]
  have hDzero : D 0 = ∫ x, h x ∂γ := by simp [D, hMzero]
  have hLS (s : ℝ) (hs : 0 < s) : s * D s - F s ≤ s ^ 2 * (L : ℝ) ^ 2 / 2 := by
    let K : NNReal := ⟨s, hs.le⟩ * L
    let g (x : E) := s * h x
    have hK : (K : ℝ) = s * (L : ℝ) := NNReal.coe_mul _ _
    have hg : LipschitzWith K g := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm, hK]
      change ‖s * h x - s * h y‖ ≤ _
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg hs.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh.norm_sub_le x y) hs.le
    have hlog := Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussian_logSobolev_exp_lipschitz g K hg
    change (∫ x, g x * Real.exp (g x) ∂γ) - M s * F s ≤
      1 / 2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 * Real.exp (g x) ∂γ at hlog
    have hder : (∫ x, ‖fderiv ℝ g x‖ ^ 2 * Real.exp (g x) ∂γ) ≤ (s * (L : ℝ)) ^ 2 * M s := by
      calc
        _ ≤ ∫ x, (s * (L : ℝ)) ^ 2 * Real.exp (s * h x) ∂γ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            ((hexp s).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
          have hb : ‖fderiv ℝ g x‖ ≤ s * (L : ℝ) := hK ▸ norm_fderiv_le_of_lipschitz ℝ hg
          exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ g x)]) (Real.exp_pos _).le
        _ = _ := integral_const_mul _ _
    have hrew : (∫ x, g x * Real.exp (g x) ∂γ) = s * ∫ x, h x * Real.exp (s * h x) ∂γ := by
      simpa only [g, mul_assoc] using (integral_const_mul (μ := γ) s (fun x => h x * Real.exp (s * h x)))
    rw [hrew] at hlog
    have hbound := hlog.trans (mul_le_mul_of_nonneg_left hder (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have hmul : D s * M s = ∫ x, h x * Real.exp (s * h x) ∂γ := by
      dsimp only [D]
      exact div_mul_cancel₀ _ (hMpos s).ne'
    have hbound' : (s * D s - F s) * M s ≤ (s ^ 2 * (L : ℝ) ^ 2 / 2) * M s := by
      calc
        _ = s * (D s * M s) - M s * F s := by ring
        _ ≤ _ := by rw [hmul]; nlinarith only [hbound]
    by_contra! hh'
    exact (not_lt_of_ge hbound') (mul_lt_mul_of_pos_right hh' (hMpos s))
  let C : ℝ := (L : ℝ)^2 / 2
  let Q (s : ℝ) := F s / s - C * s
  have hdQ (s : ℝ) (hs : 0 < s) : HasDerivAt Q ((D s * s - F s) / s^2 - C) s := by
    simpa only [id, mul_one] using
      (((hdF s).div (hasDerivAt_id s) hs.ne').sub ((hasDerivAt_id s).const_mul C))
  have hanti : AntitoneOn Q (Set.Ioi (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun s hs => (hdQ s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun s hs => (hdQ s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro s hs
      have hs' : 0 < s := hs
      rw [(hdQ s hs').deriv, sub_nonpos, div_le_iff₀ (by positivity : 0 < s^2)]
      dsimp [C]
      nlinarith only [hLS s hs']
  have hQlim : Filter.Tendsto Q (nhdsWithin 0 (Set.Ioi 0)) (nhds (D 0)) := by
    have hlim : Filter.Tendsto (fun s => F s / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (D 0)) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := by
        intro x hx
        simpa using (Set.mem_Ioi.mp hx).ne'
      have heq : slope F 0 = (fun s => F s / s) := by
        funext s
        rw [slope_def_field, hFzero, sub_zero, sub_zero]
      rw [← heq]
      exact (hdF 0).tendsto_slope.mono_left (nhdsWithin_mono 0 hsub)
    have hlin : ContinuousAt (fun s : ℝ => C * s) 0 := by fun_prop
    simpa only [Q, mul_zero, sub_zero] using hlim.sub (hlin.tendsto.mono_left nhdsWithin_le_nhds)
  let a : ℝ := ∫ x, h x ∂γ
  have hmgf (s : ℝ) (hs : 0 < s) : M s ≤ Real.exp (s * a + C * s^2) := by
    have hq : Q s ≤ D 0 := by
      apply ge_of_tendsto hQlim
      filter_upwards [Ioo_mem_nhdsGT hs] with u hu
      exact hanti hu.1 hs hu.2.le
    have hf : F s / s ≤ D 0 + C * s := by
      dsimp only [Q] at hq
      linarith
    have hf' := (div_le_iff₀ hs).1 hf
    rw [hDzero] at hf'
    apply (Real.log_le_iff_le_exp (hMpos s)).1
    change F s ≤ s * a + C * s^2
    dsimp only [a]
    nlinarith only [hf']
  have hL' : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  let s : ℝ := t / (L : ℝ)
  have hspos : 0 < s := div_pos ht' hL'
  have hsL : s * (L : ℝ) = t := div_mul_cancel₀ _ hL'.ne'
  calc
    γ.real {x | a + (L : ℝ) * t < h x} ≤ γ.real {x | a + (L : ℝ) * t ≤ h x} :=
      measureReal_mono (by
        intro x hx
        change a + (L : ℝ) * t < h x at hx
        change a + (L : ℝ) * t ≤ h x
        exact hx.le)
    _ ≤ Real.exp (-s * (a + (L : ℝ) * t)) * M s :=
      measure_ge_le_exp_mul_mgf (a + (L : ℝ) * t) hspos.le (hexp s)
    _ ≤ Real.exp (-s * (a + (L : ℝ) * t)) * Real.exp (s * a + C * s^2) :=
      mul_le_mul_of_nonneg_left (hmgf s hspos) (Real.exp_pos _).le
    _ = Real.exp (-(t^2) / 2) := by
      rw [← Real.exp_add]
      congr 1
      calc
        _ = -(s * (L : ℝ)) * t + (s * (L : ℝ))^2 / 2 := by dsimp only [C]; ring
        _ = _ := by rw [hsL]; ring
  /- @proof-region region.external.cd61f8ada6cca14964b4365168f7bfdd end -/

end Statlib.Imported

