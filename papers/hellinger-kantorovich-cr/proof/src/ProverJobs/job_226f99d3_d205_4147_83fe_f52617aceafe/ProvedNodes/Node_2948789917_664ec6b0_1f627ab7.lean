import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_2303378080_414f70e9_5f915deb

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe
open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem absolutely_continuous_integral_of_ae_has_deriv_664ec6b0 : ∀ (F L : ℝ → ℝ)
    (hF : AbsolutelyContinuousOnInterval F 0 1)
    (hL : Integrable L (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hderiv : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivWithinAt F (L r) (Set.Icc (0 : ℝ) 1) r),
    ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → F t - F 0 = ∫ r in (0 : ℝ)..t, L r := by
  /- @proof-region region.target-node.session.8671e24221d9843a begin -/
  intro F L hF hL hderiv t ht
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · subst t
    simp
  · classical
    let I := Set.Icc (0 : ℝ) 1
    let l : ℝ → ℝ := I.indicator L
    have hl : Integrable l volume := (integrable_indicator_iff measurableSet_Icc).2 hL
    have hleq : Set.EqOn l L I := by
      intro x hx
      exact Set.indicator_of_mem hx _
    let P : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, l r
    have hP : AbsolutelyContinuousOnInterval P 0 1 := by
      apply IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      · exact hl.intervalIntegrable
      · rw [Set.uIcc_of_le h01]
        exact ⟨le_rfl, h01⟩
    have hPrim : ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt P (l x) x := by
      have hav := IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure ℝ)
        hl.locallyIntegrable 1
      filter_upwards [hav] with x hx
      let w : ℝ → ℝ := fun y => (x + y) / 2
      let d : ℝ → ℝ := fun y => |y - x| / 2
      have hne : ∀ᶠ y : ℝ in nhdsWithin x ({x}ᶜ), y ≠ x := by
        simpa using (self_mem_nhdsWithin (a := x) (s := ({x}ᶜ : Set ℝ)))
      have hd : Filter.Tendsto d (nhdsWithin x {x}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hc : Continuous d := by unfold d; fun_prop
          have hdx : d x = 0 := by simp [d]
          rw [← hdx]
          exact hc.continuousAt.continuousWithinAt
        · filter_upwards [hne] with y hy
          change 0 < |y - x| / 2
          exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hy)) (by norm_num)
      have hb : ∀ y, Metric.closedBall (w y) (d y) = Set.Icc (min x y) (max x y) := by
        intro y
        rw [Real.closedBall_eq_Icc]
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy, max_eq_right hxy]
          have hd' : d y = (y - x) / 2 := by simp [d, abs_of_nonneg (sub_nonneg.mpr hxy)]
          rw [hd']
          have h1 : w y - (y - x) / 2 = x := by dsimp [w]; ring
          have h2 : w y + (y - x) / 2 = y := by dsimp [w]; ring
          rw [h1, h2]
        · rw [min_eq_right hyx, max_eq_left hyx]
          have hd' : d y = -(y - x) / 2 := by simp [d, abs_of_nonpos (sub_nonpos.mpr hyx)]
          rw [hd']
          have h1 : w y - (-(y - x) / 2) = y := by dsimp [w]; ring
          have h2 : w y + (-(y - x) / 2) = x := by dsimp [w]; ring
          rw [h1, h2]
      have hm : ∀ᶠ y in nhdsWithin x ({x}ᶜ), x ∈ Metric.closedBall (w y) (1 * d y) := by
        apply Filter.Eventually.of_forall
        intro y
        rw [one_mul, hb]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      have hlim := hx w d hd hm
      rw [hasDerivAt_iff_tendsto_slope]
      apply hlim.congr'
      filter_upwards [hne] with y hy
      rw [hb, setAverage_eq, slope_def_field]
      have hstep : P y - P x = ∫ r in x..y, l r := by
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hl.intervalIntegrable (a := (0 : ℝ)) (b := x))
          (hl.intervalIntegrable (a := x) (b := y))
        change P x + (∫ r in x..y, l r) = P y at h
        linarith
      rw [hstep, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le hxy, smul_eq_mul, div_eq_inv_mul]
      · rw [min_eq_right hyx, max_eq_left hyx, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_symm y x, intervalIntegral.integral_of_le hyx, smul_eq_mul]
        have hneg : y - x = -(x - y) := by ring
        rw [hneg, neg_div_neg_eq, div_eq_inv_mul]
    have hPrimI : ∀ᵐ x ∂(volume.restrict I), HasDerivWithinAt P (L x) I x := by
      have hRest : ∀ᵐ x ∂(volume.restrict I), HasDerivAt P (l x) x := by
        exact Measure.ae_le_iff_absolutelyContinuous.mpr (by exact Measure.restrict_le_self.absolutelyContinuous) hPrim
      filter_upwards [hRest, ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Icc)] with x hx hxI
      simpa only [hleq hxI] using hx.hasDerivWithinAt (s := I)
    have hzero : ∀ᵐ x ∂(volume.restrict I), HasDerivWithinAt (fun y => F y - P y) 0 I x := by
      filter_upwards [hderiv, hPrimI] with x hx hPx
      simpa only [sub_self] using hx.sub hPx
    have heq := eq_of_absolutely_continuous_ae_deriv_zero_414f70e9
      (fun x => F x - P x) (hF.fun_sub hP) hzero t ht
    have hP0 : P 0 = 0 := by simp [P]
    have hPt : P t = ∫ r in (0 : ℝ)..t, L r := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ht.1]
      intro x hx
      exact hleq ⟨hx.1, hx.2.trans ht.2⟩
    change F t - P t = F 0 - P 0 at heq
    rw [hP0, hPt] at heq
    linarith
  /- @proof-region region.target-node.session.8671e24221d9843a end -/

end

end Statlib.Imported

