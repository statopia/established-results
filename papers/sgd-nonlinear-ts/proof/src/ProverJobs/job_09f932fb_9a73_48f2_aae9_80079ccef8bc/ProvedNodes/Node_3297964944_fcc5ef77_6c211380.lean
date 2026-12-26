import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem averaged_scalar_remainder_fcc5ef77 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (p delta : ℝ) (hp : 2 ≤ p) (hdelta : 0 < delta)
    (R : Omega → ℝ) (hRMeas : Measurable R)
    (hRNonneg : ∀ᵐ w ∂P, 0 ≤ R w)
    (hRMoment : Integrable (fun w : Omega => R w ^ p) P)
    (B : ℝ) (hB : (∫ w, R w ^ p ∂P) ^ (1 / p) ≤ B),
    (∫ w, (delta + R w) ^ p - delta ^ p - p * delta ^ (p - 1) * R w ∂P) ≤
      (delta + B) ^ p - delta ^ p - p * delta ^ (p - 1) * B := by
  /- @proof-region region.target-node.session.41945c5a631da34e begin -/
  intro Omega _ P _ p delta hp hdelta R hRMeas hRNonneg hRMoment B hB
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p - 1 := by linarith
  have hq0 : 0 ≤ p - 1 := by linarith
  let F : ℝ → ℝ := fun r => (delta + r) ^ p - delta ^ p - p * delta ^ (p - 1) * r
  have hPow : ∀ a x s : ℝ, 1 ≤ s → HasDerivAt (fun r : ℝ => (a + r) ^ s)
      (s * (a + x) ^ (s - 1)) x := by
    intro a x s hs
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_rpow_const (x := a + x) (p := s) (Or.inr hs)).comp x
        ((hasDerivAt_id x).const_add a)
  have hFcont : Continuous F := by
    exact (((Real.continuous_rpow_const hp0.le).comp
      (continuous_const.add continuous_id)).sub continuous_const).sub
      (continuous_const.mul continuous_id)
  have hFderiv (x : ℝ) : HasDerivAt F
      (p * (delta + x) ^ (p - 1) - p * delta ^ (p - 1)) x := by
    simpa only [F, mul_one, id_eq] using
      ((hPow delta x p (by linarith)).add_const (-(delta ^ p))).sub
        ((hasDerivAt_id x).const_mul (p * delta ^ (p - 1)))
  have hF0 : F 0 = 0 := by simp [F]
  have hFmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (𝕜 := ℝ) 0)
      hFcont.continuousOn (fun x _ => (hFderiv x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    change 0 < x at hx
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdelta.le (by linarith) hq0) hp0.le
  have hGmono : MonotoneOn (fun t : ℝ => (1 + t) ^ (p - 1) - t ^ (p - 1))
      (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (𝕜 := ℝ) 0)
      (f' := fun x => (p - 1) * (1 + x) ^ (p - 1 - 1) - (p - 1) * x ^ (p - 1 - 1))
      (((Real.continuous_rpow_const hq0).comp (continuous_const.add continuous_id)).sub
        (Real.continuous_rpow_const hq0)).continuousOn ?_ ?_
    · intro x _
      exact ((hPow 1 x (p - 1) hq).sub
        (Real.hasDerivAt_rpow_const (x := x) (p := p - 1) (Or.inr hq))).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      change 0 < x at hx
      apply sub_nonneg.mpr
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx.le (by linarith) (by linarith)) hq0
  let G : ℝ → ℝ := fun t => (1 + t) ^ (p - 1) - t ^ (p - 1)
  have hScale (x : ℝ) (hx : 0 < x) :
      (delta + x) ^ (p - 1) - delta ^ (p - 1) = x ^ (p - 1) * G (delta / x) := by
    have hdiv : 0 ≤ delta / x := div_nonneg hdelta.le hx.le
    have he : x * (delta / x) = delta := by field_simp
    have he' : x * (1 + delta / x) = delta + x := by rw [mul_add, mul_one, he, add_comm]
    unfold G
    rw [mul_sub, ← Real.mul_rpow hx.le (by linarith : 0 ≤ 1 + delta / x),
      ← Real.mul_rpow hx.le hdiv, he, he']
  have hUpper (b : ℝ) (hb : 0 < b) : ∃ c : ℝ, 0 ≤ c ∧
      ∀ r : ℝ, 0 ≤ r → F r ≤ F b + c * (r ^ p - b ^ p) := by
    let c := G (delta / b)
    have hdivb : 0 ≤ delta / b := div_nonneg hdelta.le hb.le
    have hc : 0 ≤ c := by
      exact sub_nonneg.mpr (Real.rpow_le_rpow hdivb (by linarith) hq0)
    refine ⟨c, hc, ?_⟩
    let H : ℝ → ℝ := fun r => F r - c * r ^ p
    have hHcont : Continuous H := hFcont.sub (continuous_const.mul (Real.continuous_rpow_const hp0.le))
    have hHderiv (x : ℝ) (hx : 0 < x) :
        HasDerivAt H (p * x ^ (p - 1) * (G (delta / x) - c)) x := by
      have heq : p * (delta + x) ^ (p - 1) - p * delta ^ (p - 1) - c * (p * x ^ (p - 1)) =
          p * x ^ (p - 1) * (G (delta / x) - c) := calc
        _ = p * ((delta + x) ^ (p - 1) - delta ^ (p - 1)) - c * (p * x ^ (p - 1)) := by ring
        _ = _ := by rw [hScale x hx]; ring
      rw [← heq]
      exact (hFderiv x).sub ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul c)
    have hHmono : MonotoneOn H (Set.Icc 0 b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (𝕜 := ℝ) 0 b)
        (f' := fun x => p * x ^ (p - 1) * (G (delta / x) - c)) hHcont.continuousOn ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hHderiv x hx.1).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        apply mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hx.1.le _))
        apply sub_nonneg.mpr
        exact hGmono hdivb (div_nonneg hdelta.le hx.1.le)
          (div_le_div_of_nonneg_left hdelta.le hx.1 hx.2.le)
    have hHanti : AntitoneOn H (Set.Ici b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (𝕜 := ℝ) b)
        (f' := fun x => p * x ^ (p - 1) * (G (delta / x) - c)) hHcont.continuousOn ?_ ?_
      · intro x hx
        rw [interior_Ici] at hx
        exact (hHderiv x (hb.trans hx)).hasDerivWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 := hb.trans hx
        apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp0.le (Real.rpow_nonneg hx0.le _))
        apply sub_nonpos.mpr
        exact hGmono (div_nonneg hdelta.le hx0.le) hdivb
          (div_le_div_of_nonneg_left hdelta.le hb hx.le)
    intro r hr
    have hle : H r ≤ H b := by
      rcases le_total r b with hrb | hbr
      · exact hHmono ⟨hr, hrb⟩ ⟨hb.le, le_rfl⟩ hrb
      · exact hHanti (show b ∈ Set.Ici b from (le_rfl : b ≤ b)) hbr hbr
    change F r - c * r ^ p ≤ F b - c * b ^ p at hle
    linarith
  change (∫ w, F (R w) ∂P) ≤ F B
  let m : ℝ := ∫ w, R w ^ p ∂P
  have hRpow : (0 : Omega → ℝ) ≤ᶠ[ae P] (fun w => R w ^ p) := by
    filter_upwards [hRNonneg] with w hw
    exact Real.rpow_nonneg hw _
  have hm : 0 ≤ m := integral_nonneg_of_ae hRpow
  have hB0 : 0 ≤ B := (Real.rpow_nonneg hm _).trans hB
  have hroot (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / p : ℝ)) ^ p = x := by
    rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hmB : m ≤ B ^ p := by
    calc
      m = (m ^ (1 / p : ℝ)) ^ p := (hroot m hm).symm
      _ ≤ B ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hm _) hB hp0.le
  by_cases hb : 0 < B
  · obtain ⟨c, hc, hbound⟩ := hUpper B hb
    let C : ℝ := F B - c * B ^ p
    have hI : Integrable (fun w => C + c * R w ^ p) P :=
      (integrable_const C).add (hRMoment.const_mul c)
    have hle : ∀ᵐ w ∂P, F (R w) ≤ C + c * R w ^ p := by
      filter_upwards [hRNonneg] with w hw
      calc
        F (R w) ≤ F B + c * (R w ^ p - B ^ p) := hbound (R w) hw
        _ = C + c * R w ^ p := by dsimp [C]; ring
    have hFI : Integrable (fun w => F (R w)) P := by
      refine hI.mono' (hFcont.measurable.comp hRMeas).aestronglyMeasurable ?_
      filter_upwards [hRNonneg, hle] with w hw hle'
      have hFw : 0 ≤ F (R w) := by
        rw [← hF0]
        exact hFmono (show 0 ∈ Set.Ici (0 : ℝ) from (le_rfl : (0 : ℝ) ≤ 0)) hw hw
      rwa [Real.norm_eq_abs, abs_of_nonneg hFw]
    calc
      (∫ w, F (R w) ∂P) ≤ ∫ w, C + c * R w ^ p ∂P := integral_mono_ae hFI hI hle
      _ = C + c * m := by
        rw [integral_add (integrable_const C) (hRMoment.const_mul c), integral_const,
          measureReal_univ_eq_one, one_smul, integral_const_mul]
      _ ≤ F B := by
        have hh := mul_le_mul_of_nonneg_left hmB hc
        dsimp [C]
        linarith
  · have hBZ : B = 0 := le_antisymm (le_of_not_gt hb) hB0
    have hmZ : m = 0 := by
      rw [hBZ, Real.zero_rpow hp0.ne'] at hmB
      exact le_antisymm hmB hm
    have hpowZ := (integral_eq_zero_iff_of_nonneg_ae hRpow hRMoment).mp hmZ
    have hFZ : (fun w => F (R w)) =ᶠ[ae P] (0 : Omega → ℝ) := by
      filter_upwards [hRNonneg, hpowZ] with w hw hwz
      change R w ^ p = 0 at hwz
      have hw' : R w = 0 := by
        apply le_antisymm _ hw
        by_contra! hpos
        exact (Real.rpow_pos_of_pos hpos p).ne' hwz
      change F (R w) = 0
      rw [hw', hF0]
    rw [integral_congr_ae hFZ, hBZ, hF0]
    simp
  /- @proof-region region.target-node.session.41945c5a631da34e end -/

end Statlib.Imported

