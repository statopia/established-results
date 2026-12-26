import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Vocabulary
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ProvedNodes.Node_3000388346_0f0f8d56_1729e353
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ProvedNodes.Node_719294368_1d6af315_f43a6208
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa


open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported
open Filter Topology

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
theorem hk_mollify_compact_lipschitz_13e370c7 : ∀ {m : ℕ}
    (mu : Measure (HKSpace m)) [IsFiniteMeasure mu]
    (hmu : mu.AbsolutelyContinuous volume)
    (u : HKSpace m → ℝ)
    (huLip : ∃ L : NNReal, LipschitzWith L u)
    (huCompact : HasCompactSupport u),
    ∃ v : ℝ → HKSpace m → ℝ,
      (∀ t : ℝ, 0 < t →
        ContDiff ℝ (⊤ : ℕ∞) (v t) ∧ HasCompactSupport (v t) ∧
        eLpNorm (fun x => v t x - u x) 2 mu < ∞ ∧
        eLpNorm (fun x => hkGradient (v t) x - hkGradient u x) 2 mu < ∞) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => v t x - u x) 2 mu)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => hkGradient (v t) x - hkGradient u x) 2 mu)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
  /- @proof-region region.target-node.session.f1a01d55b7080dc1 begin -/
  classical
  intro m mu _ hmu u huLip huCompact
  rcases huLip with ⟨L, hL⟩
  have huc : Continuous u := hL.continuous
  let b : ContDiffBump (0 : HKSpace m) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let eta : HKSpace m → ℝ := b.normed volume
  have hetaSmooth : ContDiff ℝ (⊤ : ℕ∞) eta := b.contDiff_normed
  have hetaCompact : HasCompactSupport eta := b.hasCompactSupport_normed
  have hetaNonneg : ∀ y, 0 ≤ eta y := fun y => b.nonneg_normed y
  have hetaMass : (∫ y, eta y ∂volume) = 1 := b.integral_normed
  have hetaSupport : tsupport eta ⊆ Metric.ball (0 : HKSpace m) 1 := by
    change closure (Function.support eta) ⊆ _
    rw [show Function.support eta = Metric.ball (0 : HKSpace m) (1 / 2) from b.support_normed_eq]
    apply Set.Subset.trans (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
    intro x hx
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by norm_num))
  let k : ℝ → HKSpace m → ℝ := fun t y => (t ^ m)⁻¹ * eta (t⁻¹ • y)
  let v : ℝ → HKSpace m → ℝ := fun t x => ∫ y, u (x - y) * k t y ∂volume
  have hkSmooth (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (k t) := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y : HKSpace m => t⁻¹ • y) :=
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : HKSpace m => t⁻¹)).smul
        (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (id : HKSpace m → HKSpace m))
    exact contDiff_const.mul (hetaSmooth.comp hs)
  have hkCompact (t : ℝ) (ht : 0 < t) : HasCompactSupport (k t) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hetaCompact.comp_smul (inv_ne_zero ht.ne')).isCompact
    intro y hy
    apply subset_closure
    intro he
    apply hy
    change (t ^ m)⁻¹ * eta (t⁻¹ • y) = 0
    rw [show eta (t⁻¹ • y) = 0 from he, mul_zero]
  have hvConv (t : ℝ) : v t = MeasureTheory.convolution (k t) u
      (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x
    rw [MeasureTheory.convolution_lsmul]
    simp only [v, smul_eq_mul, mul_comm]
  have hvSmooth (t : ℝ) (ht : 0 < t) : ContDiff ℝ (⊤ : ℕ∞) (v t) := by
    rw [hvConv]
    exact (hkCompact t ht).contDiff_convolution_left _ (hkSmooth t)
      (huc.integrable_of_hasCompactSupport huCompact).locallyIntegrable
  have hvCompact (t : ℝ) (ht : 0 < t) : HasCompactSupport (v t) := by
    rw [hvConv]
    exact (hkCompact t ht).convolution _ huCompact
  have hvGrad : ∀ᵐ x ∂mu, Tendsto (fun t : ℝ => hkGradient (v t) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (hkGradient u x)) := by
    by_cases hm : 1 ≤ m
    · exact hmu.ae_le (hk_mollification_gradient_tendsto_ae_1d6af315 m hm u huCompact L hL
        eta hetaSmooth hetaCompact hetaNonneg hetaSupport hetaMass
        (fun t ht => (hvSmooth t ht).differentiable (by simp)))
    · have hm' : m = 0 := by omega
      subst m
      have he (t : ℝ) (x : HKSpace 0) : hkGradient (v t) x = hkGradient u x :=
        Subsingleton.elim _ _
      exact Filter.Eventually.of_forall (fun x => by simp only [he]; exact tendsto_const_nhds)
  have hkNonneg (t : ℝ) (ht : 0 < t) (y : HKSpace m) : 0 ≤ k t y := by
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _)) (hetaNonneg _)
  have hkMass (t : ℝ) (ht : 0 < t) : (∫ y, k t y ∂volume) = 1 := by
    change (∫ y, (t ^ m)⁻¹ * eta (t⁻¹ • y) ∂volume) = 1
    rw [integral_const_mul, Measure.integral_comp_smul, finrank_euclideanSpace,
      Fintype.card_fin, hetaMass, inv_pow, inv_inv, abs_of_pos (pow_pos ht _),
      smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]
  have hkRadius (t : ℝ) (ht : 0 < t) (y : HKSpace m) (hy : k t y ≠ 0) : ‖y‖ ≤ t := by
    have he : eta (t⁻¹ • y) ≠ 0 := by
      intro h
      exact hy (show (t ^ m)⁻¹ * eta (t⁻¹ • y) = 0 by rw [h, mul_zero])
    have hb := Metric.mem_ball.mp (hetaSupport (subset_closure he))
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hb
    have hh : t * (t⁻¹ * ‖y‖) < t * 1 := mul_lt_mul_of_pos_left hb ht
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_one] at hh
    exact hh.le
  have hkInt (t : ℝ) (ht : 0 < t) : Integrable (k t) volume :=
    (hkSmooth t).continuous.integrable_of_hasCompactSupport (hkCompact t ht)
  have hprod (t : ℝ) (ht : 0 < t) (f : HKSpace m → ℝ) (hf : Continuous f) :
      Integrable (fun y => f y * k t y) volume := by
    apply (hf.mul (hkSmooth t).continuous).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hkCompact t ht).isCompact
    intro y hy
    apply subset_closure
    intro hk
    exact hy (show f y * k t y = 0 by rw [show k t y = 0 from hk, mul_zero])
  have hIntDiff (t : ℝ) (ht : 0 < t) (f g : HKSpace m → ℝ)
      (hf : Continuous f) (hg : Continuous g) (C : ℝ)
      (hC : ∀ y, k t y ≠ 0 → ‖f y - g y‖ ≤ C) :
      ‖(∫ y, f y * k t y ∂volume) - (∫ y, g y * k t y ∂volume)‖ ≤ C := by
    rw [← integral_sub (hprod t ht f hf) (hprod t ht g hg)]
    calc
      _ ≤ ∫ y, C * k t y ∂volume := by
        apply norm_integral_le_of_norm_le ((hkInt t ht).const_mul C)
        filter_upwards [] with y
        rw [← sub_mul, norm_mul, Real.norm_eq_abs (k t y), abs_of_nonneg (hkNonneg t ht y)]
        by_cases hy : k t y = 0
        · simp [hy]
        · exact mul_le_mul_of_nonneg_right (hC y hy) (hkNonneg t ht y)
      _ = C := by rw [integral_const_mul, hkMass t ht, mul_one]
  have hvLip (t : ℝ) (ht : 0 < t) : LipschitzWith L (v t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_eq_norm]
    apply hIntDiff t ht _ _ (huc.comp (continuous_const.sub continuous_id))
      (huc.comp (continuous_const.sub continuous_id))
    intro y _
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hL.dist_le_mul (x - y) (z - y)
  have hvError (t : ℝ) (ht : 0 < t) (x : HKSpace m) : ‖v t x - u x‖ ≤ (L : ℝ) * t := by
    have he : (∫ y, u x * k t y ∂volume) = u x := by
      rw [integral_const_mul, hkMass t ht, mul_one]
    change ‖(∫ y, u (x - y) * k t y ∂volume) - u x‖ ≤ _
    rw [← he]
    apply hIntDiff t ht _ _ (huc.comp (continuous_const.sub continuous_id)) continuous_const
    intro y hy
    have hxy := hL.dist_le_mul (x - y) x
    rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_left (hkRadius t ht y hy) L.coe_nonneg)
  have hGradMeas (f : HKSpace m → ℝ) : Measurable (hkGradient f) := by
    change Measurable (fun x => (MeasurableEquiv.toLp 2 (Fin m → ℝ))
      (fun j => fderiv ℝ f x (EuclideanSpace.single j 1)))
    apply (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
    apply measurable_pi_lambda
    intro j
    exact (ContinuousLinearMap.measurable_apply (EuclideanSpace.single j (1 : ℝ))).comp
      (measurable_fderiv ℝ f)
  let B : ℝ := Real.sqrt ((m : ℝ) * (L : ℝ)^2)
  have hGradBound (f : HKSpace m → ℝ) (hf : LipschitzWith L f) (x : HKSpace m) :
      ‖hkGradient f x‖ ≤ B := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _j : Fin m, (L : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro j _
        have hj : ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖ ≤ (L : ℝ) := by
          calc
            _ ≤ ‖fderiv ℝ f x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
              (fderiv ℝ f x).le_opNorm _
            _ = ‖fderiv ℝ f x‖ := by rw [EuclideanSpace.norm_single, norm_one, mul_one]
            _ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hf
        change ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖ ^ 2 ≤ (L : ℝ) ^ 2
        gcongr
      _ = _ := by simp
  have hGradError (t : ℝ) (ht : 0 < t) (x : HKSpace m) :
      ‖hkGradient (v t) x - hkGradient u x‖ ≤ B + B :=
    (norm_sub_le _ _).trans (add_le_add (hGradBound _ (hvLip t ht) x) (hGradBound _ hL x))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hvalPoint (x : HKSpace m) : Tendsto (fun t : ℝ => v t x - u x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' (hpos.mono (fun t ht => hvError t ht x))
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Tendsto (fun t : ℝ => (L : ℝ) * t) (𝓝 0) (𝓝 ((L : ℝ) * 0)) :=
      (continuous_const.mul continuous_id : Continuous (fun t : ℝ => (L : ℝ) * t)).continuousAt
    simpa only [mul_zero] using hc
  have hvalFin (t : ℝ) (ht : 0 < t) : eLpNorm (fun x => v t x - u x) 2 mu < ∞ :=
    (MemLp.of_bound ((hvSmooth t ht).continuous.sub huc).aestronglyMeasurable
      ((L : ℝ) * t) (Eventually.of_forall (hvError t ht))).eLpNorm_lt_top
  have hgradFin (t : ℝ) (ht : 0 < t) :
      eLpNorm (fun x => hkGradient (v t) x - hkGradient u x) 2 mu < ∞ :=
    (MemLp.of_bound ((hGradMeas (v t)).sub (hGradMeas u)).aestronglyMeasurable
      (B + B) (Eventually.of_forall (hGradError t ht))).eLpNorm_lt_top
  have hLpLimit {F : Type} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
      (w : ℝ → HKSpace m → F) (C : ℝ)
      (hwMeas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Measurable (w t))
      (hwBound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x, ‖w t x‖ ≤ C)
      (hwConv : ∀ᵐ x ∂mu, Tendsto (fun t => w t x) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
      Tendsto (fun t => eLpNorm (w t) 2 mu) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let q : ℝ := (2 : ℝ≥0∞).toReal
    have hq : 0 < q := by norm_num [q]
    have hp : 0 < 1 / q := one_div_pos.mpr hq
    let powNorm : F → ℝ≥0∞ := fun z => ‖z‖ₑ ^ q
    have hpowNorm : Continuous powNorm := ENNReal.continuous_rpow_const.comp continuous_enorm
    have hpowZero : powNorm 0 = 0 := by
      simp [powNorm, ENNReal.zero_rpow_of_pos hq]
    have hbound : (∫⁻ _x : HKSpace m, ENNReal.ofReal C ^ q ∂mu) ≠ ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)
    have hlin : Tendsto (fun t => ∫⁻ x, powNorm (w t x) ∂mu) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hh : Tendsto (fun t => ∫⁻ x, powNorm (w t x) ∂mu) (𝓝[>] (0 : ℝ))
          (𝓝 (∫⁻ _x : HKSpace m, (0 : ℝ≥0∞) ∂mu)) := by
        apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal C ^ q)
        · exact hwMeas.mono (fun _ ht => hpowNorm.measurable.comp ht)
        · refine hwBound.mono (fun t ht => Eventually.of_forall (fun x => ?_))
          change ‖w t x‖ₑ ^ q ≤ ENNReal.ofReal C ^ q
          rw [← ofReal_norm]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (ht x)) hq.le
        · exact hbound
        · filter_upwards [hwConv] with x hx
          have hhx : Tendsto (fun t => powNorm (w t x)) (𝓝[>] (0 : ℝ)) (𝓝 (powNorm 0)) :=
            hpowNorm.continuousAt.tendsto.comp hx
          simpa only [hpowZero] using hhx
      simpa using hh
    have houter : Tendsto (fun a : ℝ≥0∞ => a ^ (1 / q)) (𝓝 0) (𝓝 0) := by
      have hh : Tendsto (fun a : ℝ≥0∞ => a ^ (1 / q)) (𝓝 0) (𝓝 (0 ^ (1 / q))) :=
        ENNReal.continuous_rpow_const.continuousAt
      simpa only [ENNReal.zero_rpow_of_pos hp] using hh
    simp only [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    exact houter.comp hlin
  refine ⟨v, fun t ht => ⟨hvSmooth t ht, hvCompact t ht, hvalFin t ht, hgradFin t ht⟩, ?_, ?_⟩
  · refine hLpLimit (fun t x => v t x - u x) (L : ℝ) ?_ ?_ ?_
    · exact hpos.mono (fun t ht => ((hvSmooth t ht).continuous.sub huc).measurable)
    · have hone : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [hpos, hone] with t ht ht'
      intro x
      calc
        ‖v t x - u x‖ ≤ (L : ℝ) * t := hvError t ht x
        _ ≤ (L : ℝ) * 1 := mul_le_mul_of_nonneg_left ht'.le L.coe_nonneg
        _ = (L : ℝ) := mul_one _
    · exact Eventually.of_forall hvalPoint
  · refine hLpLimit (fun t x => hkGradient (v t) x - hkGradient u x) (B + B) ?_ ?_ ?_
    · exact Eventually.of_forall (fun t => (hGradMeas (v t)).sub (hGradMeas u))
    · exact hpos.mono hGradError
    · filter_upwards [hvGrad] with x hx
      simpa only [sub_self] using hx.sub_const (hkGradient u x)
  /- @proof-region region.target-node.session.f1a01d55b7080dc1 end -/

end

end Statlib.Imported

