import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L1Space.Integrable
open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem statopia_math_node_2894582587_ef7c9b12 : ∀ {S : Type*} [MeasurableSpace S] (nu : Measure S)
    (gSeq : ℕ → S → ℝ) (g h : S → ℝ)
    (hMeasurable : ∀ k : ℕ, Measurable (gSeq k))
    (hConverges : ∀ᵐ x ∂nu, Tendsto (fun k : ℕ => gSeq k x) atTop (𝓝 (g x)))
    (hNonnegative : ∀ x : S, 0 ≤ h x)
    (hIntegrable : Integrable h nu)
    (hDominates : ∀ k : ℕ, ∀ᵐ x ∂nu, |gSeq k x| ≤ h x),
    Integrable g nu ∧
      Tendsto (fun k : ℕ => ∫ x, gSeq k x ∂nu) atTop (𝓝 (∫ x, g x ∂nu)) := by
  /- @proof-region region.external.42310a82c35eb75ed2edc5468002f5b2 begin -/
  intro S m nu gSeq g h hMeasurable hConverges _hNonnegative hIntegrable hDominates
  have hSeq : ∀ k, AEStronglyMeasurable (gSeq k) nu :=
    fun k => (hMeasurable k).aestronglyMeasurable
  have hBound : ∀ k, ∀ᵐ x ∂nu, ‖gSeq k x‖ ≤ h x := by
    simpa only [Real.norm_eq_abs] using hDominates
  have hAll : ∀ᵐ x ∂nu, ∀ k, ‖gSeq k x‖ ≤ h x := ae_all_iff.mpr hBound
  have hLimitBound : ∀ᵐ x ∂nu, ‖g x‖ ≤ h x := by
    filter_upwards [hConverges, hAll] with x hx hxb
    exact le_of_tendsto hx.norm (Eventually.of_forall hxb)
  exact ⟨hIntegrable.mono' (aestronglyMeasurable_of_tendsto_ae atTop hSeq hConverges)
      hLimitBound,
    tendsto_integral_of_dominated_convergence h hSeq hIntegrable hBound hConverges⟩
  /- @proof-region region.external.42310a82c35eb75ed2edc5468002f5b2 end -/

end Statlib.Imported
