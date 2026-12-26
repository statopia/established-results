import Lean
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Vocabulary
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Base

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.Basic

namespace PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9
open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported

open MeasureTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3324547149_1a15bbf9 : ∀ {m : ℕ} (hm : 1 ≤ m)
    (g : HKSpace m → ℝ) (hg_lip : ∃ L : NNReal, LipschitzWith L g)
    (hg_compact : HasCompactSupport g)
    (eta : HKSpace m → ℝ) (heta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_compact : HasCompactSupport eta)
    (heta_nonneg : ∀ x : HKSpace m, 0 ≤ eta x)
    (heta_support : tsupport eta ⊆ Metric.ball (0 : HKSpace m) 1)
    (heta_mass : (∫ x : HKSpace m, eta x ∂volume) = 1),
    ∀ j : Fin m,
      let e : HKSpace m := EuclideanSpace.single j 1
      let dg : HKSpace m → ℝ := fun y => EuclideanSpace.equiv (Fin m) ℝ (hkGradient g y) j
      LocallyIntegrable dg (volume : Measure (HKSpace m)) ∧
      (∀ phi : HKSpace m → ℝ, ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
        (∫ y : HKSpace m, dg y * phi y ∂volume) =
          -(∫ y : HKSpace m, g y * fderiv ℝ phi y e ∂volume)) ∧
      ∀ eps : ℝ, 0 < eps →
        let eta_eps : HKSpace m → ℝ := fun y => (eps ^ m)⁻¹ * eta (eps⁻¹ • y)
        let mul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
        let g_eps : HKSpace m → ℝ := convolution g eta_eps mul volume
        ∀ x : HKSpace m, HasLineDerivAt ℝ g_eps (convolution dg eta_eps mul volume x) x e := by
  /- @proof-region region.external.a0ec1644c9c1d0b86d4a87707bb6e3e4 begin -/
  intro m hm g hg_lip hg_compact eta heta_smooth heta_compact heta_nonneg heta_support heta_mass j
  let e : HKSpace m := EuclideanSpace.single j 1
  change LocallyIntegrable (fun y => fderiv ℝ g y e) volume ∧
    (∀ phi : HKSpace m → ℝ, ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      (∫ y, fderiv ℝ g y e * phi y ∂volume) =
        -(∫ y, g y * fderiv ℝ phi y e ∂volume)) ∧ _
  obtain ⟨L, hL⟩ := hg_lip
  have hgc : Continuous g := hL.continuous
  have hgm : Measurable (fun y => fderiv ℝ g y e) := by
    fun_prop
  have hgb (y : HKSpace m) : ‖fderiv ℝ g y e‖ ≤ (L : ℝ) * ‖e‖ := by
    calc
      ‖fderiv ℝ g y e‖ ≤ ‖fderiv ℝ g y‖ * ‖e‖ := (fderiv ℝ g y).le_opNorm e
      _ ≤ (L : ℝ) * ‖e‖ := mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _)
  have hweak : ∀ phi : HKSpace m → ℝ, ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      (∫ y, fderiv ℝ g y e * phi y ∂volume) =
        -(∫ y, g y * fderiv ℝ phi y e ∂volume) := by
    intro phi hps hpc
    let μ : Measure (HKSpace m) := volume
    let l : Filter ℝ := nhdsWithin 0 ({0}ᶜ : Set ℝ)
    let Q (f w : HKSpace m → ℝ) (v : HKSpace m) (t : ℝ) (y : HKSpace m) : ℝ :=
      ((f (y + t • v) - f y) / t) * w y
    have hlim (f w : HKSpace m → ℝ) (v : HKSpace m) (K : NNReal)
        (hf : LipschitzWith K f) (hw : Continuous w) (hwc : HasCompactSupport w) :
        Filter.Tendsto (fun t => ∫ y, Q f w v t y ∂μ) l
          (nhds (∫ y, fderiv ℝ f y v * w y ∂μ)) := by
      have hfc := hf.continuous
      have hi : Integrable (fun y => ((K : ℝ) * ‖v‖) * ‖w y‖) μ := by
        have hw' : Integrable w μ := hw.integrable_of_hasCompactSupport hwc
        exact hw'.norm.const_mul _
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
      · apply Filter.Eventually.of_forall
        intro t
        have hc : Continuous (Q f w v t) := by
          unfold Q
          fun_prop
        exact hc.aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro t
        apply Filter.Eventually.of_forall
        intro y
        have hd := hf.dist_le_mul (y + t • v) y
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at hd
        change ‖((f (y + t • v) - f y) / t) * w y‖ ≤ _
        rw [norm_mul, norm_div]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        by_cases ht : t = 0
        · simp [ht]
          positivity
        · apply (div_le_iff₀ (norm_pos_iff.mpr ht)).2
          convert hd using 1 <;> ring
      · filter_upwards [hf.ae_differentiableAt (μ := μ)] with y hy
        have hline : HasDerivAt (fun t : ℝ => f (y + t • v)) (fderiv ℝ f y v) 0 :=
          hy.hasFDerivAt.hasLineDerivAt v
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hline).mul_const (w y)
        simpa [Q, l, slope_def_field] using hslope
    have hform (f w : HKSpace m → ℝ) (v : HKSpace m) (t : ℝ)
        (hf : Continuous f) (hw : Continuous w) (hwc : HasCompactSupport w) :
        (∫ y, Q f w v t y ∂μ) =
          ((∫ y, f (y + t • v) * w y ∂μ) - ∫ y, f y * w y ∂μ) * t⁻¹ := by
      have hi₁ : Integrable (fun y => f (y + t • v) * w y) μ := by
        apply Continuous.integrable_of_hasCompactSupport
        · fun_prop
        · exact hwc.mul_left
      have hi₂ : Integrable (fun y => f y * w y) μ :=
        (hf.mul hw).integrable_of_hasCompactSupport hwc.mul_left
      calc
        (∫ y, Q f w v t y ∂μ) =
            ∫ y, (f (y + t • v) * w y - f y * w y) * t⁻¹ ∂μ := by
          congr 1
          funext y
          dsimp [Q]
          ring
        _ = _ := by rw [integral_mul_const, integral_sub hi₁ hi₂]
    have hshift (t : ℝ) : (∫ y, g (y + t • e) * phi y ∂μ) =
        ∫ y, phi (y + t • (-e)) * g y ∂μ := by
      have hs := integral_add_right_eq_self (μ := μ)
        (fun y => phi (y + t • (-e)) * g y) (t • e)
      simpa [smul_neg, add_assoc, mul_comm] using hs
    have hQ : (fun t => ∫ y, Q g phi e t y ∂μ) =
        (fun t => ∫ y, Q phi g (-e) t y ∂μ) := by
      funext t
      rw [hform g phi e t hgc hps.continuous hpc,
        hform phi g (-e) t hps.continuous hgc hg_compact, hshift]
      simp only [mul_comm (g _) (phi _)]
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hpc hps (by simp)
    have hleft := hlim g phi e L hL hps.continuous hpc
    have hright := hlim phi g (-e) K hK hgc hg_compact
    rw [hQ] at hleft
    have hresult := tendsto_nhds_unique hleft hright
    simpa only [μ, map_neg, neg_mul, integral_neg, mul_comm] using hresult.trans
      (show (∫ y, fderiv ℝ phi y (-e) * g y ∂μ) =
        -(∫ y, fderiv ℝ phi y e * g y ∂μ) by
        simp only [map_neg, neg_mul, integral_neg])
  refine ⟨?_, hweak, ?_⟩
  · rw [locallyIntegrable_iff]
    intro s hs
    letI : IsFiniteMeasure ((volume : Measure (HKSpace m)).restrict s) :=
      ⟨by simpa using hs.measure_lt_top (μ := (volume : Measure (HKSpace m)))⟩
    exact (integrable_const ((L : ℝ) * ‖e‖)).mono' hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall hgb)
  · intro eps heps
    dsimp only
    let k : HKSpace m → ℝ := fun y => (eps ^ m)⁻¹ * eta (eps⁻¹ • y)
    let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    intro x
    change HasLineDerivAt ℝ (convolution g k M volume)
      (convolution (fun y => fderiv ℝ g y e) k M volume x) x e
    have hks : ContDiff ℝ (⊤ : ℕ∞) k := by
      unfold k
      fun_prop
    have hkc : HasCompactSupport k :=
      (heta_compact.comp_smul (inv_ne_zero heps.ne')).mul_left
    have h := (hkc.hasFDerivAt_convolution_right M
      (hgc.locallyIntegrable (μ := volume)) (hks.of_le (by simp)) x).hasLineDerivAt e
    have heq : (convolution g (fderiv ℝ k) (ContinuousLinearMap.precompR (HKSpace m) M)
        volume x) e = convolution (fun y => fderiv ℝ g y e) k M volume x := by
      rw [convolution_precompR_apply M (hgc.locallyIntegrable (μ := volume))
        (hkc.fderiv ℝ) (hks.continuous_fderiv (by simp))]
      let phi : HKSpace m → ℝ := fun y => k (x - y)
      have hps : ContDiff ℝ (⊤ : ℕ∞) phi := by
        unfold phi
        fun_prop
      have hpc : HasCompactSupport phi := by
        change IsCompact (tsupport phi)
        apply ((Homeomorph.subLeft x).isCompact_preimage.mpr hkc).of_isClosed_subset
          (by change IsClosed (closure _); exact isClosed_closure)
        apply closure_minimal _ (isClosed_closure.preimage (Homeomorph.subLeft x).continuous)
        intro y hy
        exact subset_closure hy
      have hpd (y : HKSpace m) : fderiv ℝ phi y e = -(fderiv ℝ k (x - y) e) := by
        have h₁ := ((hks.differentiable (by simp)) (x - y)).hasFDerivAt
        have h₂ := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
        have h₃ := (h₁.comp y h₂).fderiv
        change fderiv ℝ phi y = _ at h₃
        rw [h₃]
        simp
      have hw := hweak phi hps hpc
      change (∫ y, fderiv ℝ g y e * k (x - y) ∂volume) = _ at hw
      simp only [hpd, mul_neg, integral_neg, neg_neg] at hw
      simpa only [convolution, M, ContinuousLinearMap.mul_apply'] using hw.symm
    exact heq ▸ h
  /- @proof-region region.external.a0ec1644c9c1d0b86d4a87707bb6e3e4 end -/

end

end Statlib.Imported

