import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem lipschitz_interval_deriv_integral_eq_sub_4811bcd2 : ∀ (a b : ℝ) (hab : a ≤ b)
    (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      |f s - f t| ≤ C * |s - t|),
    Integrable (deriv f) (volume.restrict (Set.Icc a b)) ∧
      ∫ x in a..b, deriv f x = f b - f a := by
  /- @proof-region region.target-node.session.3ea1a447b23744e4 begin -/
  intro a b hab f C hC hLip
  have hLipIcc : LipschitzOnWith C.toNNReal f (Set.Icc a b) := by
    refine LipschitzOnWith.of_dist_le' (K := C) ?_
    intro s hs t ht
    simpa [Real.dist_eq] using hLip s hs t ht
  have hAC : AbsolutelyContinuousOnInterval f a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa [Set.uIcc_of_le hab] using hLipIcc
  have hInt : IntervalIntegrable (deriv f) volume a b := hAC.intervalIntegrable_deriv
  have hIntOn : IntegrableOn (deriv f) (Set.Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hInt
  have hCont : ContinuousOn f (Set.Icc a b) := by
    simpa [Set.uIcc_of_le hab] using hAC.continuousOn
  obtain ⟨F, hFLip, hF_eqon⟩ := hLipIcc.extend_real
  have hF_eq : ∀ x ∈ Set.Icc a b, F x = f x := fun x hx => (hF_eqon hx).symm
  have hF_cont : Continuous F := hFLip.continuous
  have hEq : ∫ x in a..b, deriv f x = f b - f a := by
    let I : Set ℝ := Set.Ioc a b
    let g : ℝ → ℝ := I.indicator (fun _ => (1 : ℝ))
    have hI_meas : MeasurableSet I := measurableSet_Ioc
    have hg_int : Integrable g volume := by
      rw [show g = I.indicator (fun _ : ℝ => (1 : ℝ)) from rfl]
      rw [MeasureTheory.integrable_indicator_iff hI_meas]
      exact MeasureTheory.integrableOn_const (by simp [I]) (by simp)
    have hRad := hFLip.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul
      (μ := volume) (g := g) hg_int (1 : ℝ)
    let H : ℝ → ℝ := fun u => ∫ x in a..u, F x
    have hHderiv : ∀ u : ℝ, HasDerivAt H (F u) u := by
      intro u
      have hsm : StronglyMeasurableAtFilter F (nhds u) volume :=
        ContinuousAt.stronglyMeasurableAtFilter isOpen_univ
          (fun x _ => hF_cont.continuousAt) u trivial
      exact intervalIntegral.integral_hasDerivAt_right
        (hF_cont.intervalIntegrable a u) hsm hF_cont.continuousAt
    have hEndpoint0 :
        Tendsto (fun t : ℝ =>
          t⁻¹ • (H (b + t) - H b) - t⁻¹ • (H (a + t) - H a))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (F b - F a)) :=
      (hHderiv b).tendsto_slope_zero_right.sub (hHderiv a).tendsto_slope_zero_right
    have hquot_eq : ∀ t : ℝ,
        (∫ x, (t⁻¹ • (F (x + t • (1 : ℝ)) - F x)) * g x ∂volume)
          = t⁻¹ • (H (b + t) - H b) - t⁻¹ • (H (a + t) - H a) := by
      intro t
      have hgd : (fun x : ℝ => (t⁻¹ • (F (x + t • (1 : ℝ)) - F x)) * g x)
          = I.indicator (fun x : ℝ => t⁻¹ • (F (x + t) - F x)) := by
        funext x
        by_cases hx : x ∈ I <;> simp [g, hx]
      rw [hgd, MeasureTheory.integral_indicator hI_meas]
      change (∫ x in Set.Ioc a b, t⁻¹ • (F (x + t) - F x)) = _
      rw [← intervalIntegral.integral_of_le hab]
      rw [intervalIntegral.integral_smul]
      have hIntF : IntervalIntegrable (fun x : ℝ => F (x + t)) volume a b :=
        (hF_cont.comp (continuous_id.add continuous_const)).intervalIntegrable a b
      have hIntF0 : IntervalIntegrable F volume a b := hF_cont.intervalIntegrable a b
      rw [intervalIntegral.integral_sub hIntF hIntF0]
      rw [intervalIntegral.integral_comp_add_right F t]
      rw [← intervalIntegral.integral_interval_sub_left
        (hF_cont.intervalIntegrable a (b + t))
        (hF_cont.intervalIntegrable a (a + t))]
      change t⁻¹ • (H (b + t) - H (a + t) - H b) =
        t⁻¹ • (H (b + t) - H b) - t⁻¹ • (H (a + t) - H a)
      have hHa : H a = 0 := by simp [H]
      rw [hHa]
      simp only [sub_zero, smul_eq_mul]
      ring
    have hEndpoint : Tendsto
        (fun t : ℝ => ∫ x, (t⁻¹ • (F (x + t • (1 : ℝ)) - F x)) * g x ∂volume)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (F b - F a)) :=
      hEndpoint0.congr' (Eventually.of_forall fun t => (hquot_eq t).symm)
    have hIntLine : (∫ x, lineDeriv ℝ F x (1 : ℝ) * g x ∂volume) = F b - F a :=
      tendsto_nhds_unique hRad hEndpoint
    have hAIoo : Set.Ioo a b =ᶠ[ae volume] Set.Ioc a b :=
      MeasureTheory.Ioo_ae_eq_Ioc
    have hAE : ∀ᵐ x : ℝ ∂volume,
        x ∈ Set.uIoc a b → lineDeriv ℝ F x (1 : ℝ) = deriv f x := by
      filter_upwards [hFLip.ae_differentiableAt, hAIoo] with x hDiff hIoo hx
      have hxIoc : x ∈ Set.Ioc a b := by
        simpa [Set.uIoc_of_le hab] using hx
      have hxIoo : x ∈ Set.Ioo a b := hIoo.mpr hxIoc
      have hLine : lineDeriv ℝ F x (1 : ℝ) = deriv F x := by
        have hd : HasDerivAt F (deriv F x) x := hDiff.hasDerivAt
        have ht := hd.tendsto_slope_zero
        have hline : HasLineDerivAt ℝ F (deriv F x) x (1 : ℝ) := by
          rw [hasLineDerivAt_iff_tendsto_slope_zero]
          simpa using ht
        exact hline.lineDeriv
      have hNear : F =ᶠ[nhds x] f := by
        filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
        exact hF_eq y ⟨hy.1.le, hy.2.le⟩
      rw [hLine, hNear.deriv_eq]
    have hIntegralEq :
        (∫ x in a..b, lineDeriv ℝ F x (1 : ℝ)) = ∫ x in a..b, deriv f x := by
      exact intervalIntegral.integral_congr_ae hAE
    have hLineEq : (∫ x in a..b, lineDeriv ℝ F x (1 : ℝ)) = f b - f a := by
      have hgd : (fun x : ℝ => lineDeriv ℝ F x (1 : ℝ) * g x)
          = I.indicator (fun x : ℝ => lineDeriv ℝ F x (1 : ℝ)) := by
        funext x
        by_cases hx : x ∈ I <;> simp [g, hx]
      have h := hIntLine
      rw [hgd, MeasureTheory.integral_indicator hI_meas] at h
      change (∫ x in Set.Ioc a b, lineDeriv ℝ F x (1 : ℝ)) = F b - F a at h
      rw [← intervalIntegral.integral_of_le hab] at h
      simpa [hF_eq a ⟨le_rfl, hab⟩, hF_eq b ⟨hab, le_rfl⟩] using h
    rw [← hIntegralEq, hLineEq]
  exact ⟨hIntOn, hEq⟩
  /- @proof-region region.target-node.session.3ea1a447b23744e4 end -/

end Statlib.Imported

