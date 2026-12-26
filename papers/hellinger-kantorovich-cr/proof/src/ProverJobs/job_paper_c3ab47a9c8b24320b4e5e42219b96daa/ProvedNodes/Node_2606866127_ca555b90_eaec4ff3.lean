import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Vocabulary
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ProvedNodes.Node_3000388346_0f0f8d56_1729e353

namespace PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa

open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported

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
theorem hk_arctan_gradient_truncation_ca555b90 : ∀ {m : ℕ}
    (mu : Measure (HKSpace m)) [IsFiniteMeasure mu]
    (hmu : mu.AbsolutelyContinuous (volume : Measure (HKSpace m)))
    (u : HKSpace m → ℝ) (hu : LocallyLipschitz u)
    (hgrad : MemLp (hkGradient u) 2 mu),
    let uM : ℝ → HKSpace m → ℝ := fun M x => M * Real.arctan (u x / M)
    (∀ M : ℝ, 0 < M →
      LocallyLipschitz (uM M) ∧ MemLp (uM M) 2 mu ∧
        MemLp (hkGradient (uM M)) 2 mu) ∧
    Filter.Tendsto
      (fun M : ℝ => eLpNorm (fun x : HKSpace m => hkGradient (uM M) x - hkGradient u x) 2 mu)
      Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  /- @proof-region region.target-node.session.e796e50cdae510c0 begin -/
  intro m mu _ hmu u hu hgrad
  let T : ℝ → ℝ → ℝ := fun M s => M * Real.arctan (s / M)
  let a : ℝ → ℝ → ℝ := fun M s => 1 / (1 + (s / M)^2)
  have ha (M s : ℝ) : 0 ≤ a M s ∧ a M s ≤ 1 := by
    have hd : 0 < 1 + (s / M)^2 := by positivity
    exact ⟨by dsimp [a]; positivity, (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg (s / M)])⟩
  have hT (M : ℝ) (hM : 0 < M) (s : ℝ) : HasDerivAt (T M) (a M s) s := by
    have hinner : HasDerivAt (fun t : ℝ => t / M) (1 / M) s := by
      simpa using (hasDerivAt_id s).div_const M
    have hc := ((Real.hasDerivAt_arctan (s / M)).comp s hinner).const_mul M
    convert hc using 1
    dsimp [a]
    field_simp [ne_of_gt hM]
  have hvalue (M : ℝ) (hM : 0 < M) : MemLp (fun x => T M (u x)) 2 mu := by
    have hc : Continuous (T M) := continuous_iff_continuousAt.mpr fun s => (hT M hM s).continuousAt
    refine MemLp.of_bound (hc.comp hu.continuous).aestronglyMeasurable (M * (Real.pi / 2)) ?_
    filter_upwards with x
    change ‖M * Real.arctan (u x / M)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) hM.le
  have hlip (M : ℝ) (hM : 0 < M) : LocallyLipschitz (fun x => T M (u x)) := by
    have h : LipschitzWith 1 (T M) := by
      apply lipschitzWith_of_nnnorm_deriv_le (fun s => (hT M hM s).differentiableAt)
      intro s
      rw [(hT M hM s).deriv]
      change ‖a M s‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (ha M s).1]
      exact (ha M s).2
    exact h.locallyLipschitz.comp hu
  have hdiff : ∀ᵐ x ∂mu, DifferentiableAt ℝ u x := by
    apply hmu.ae_le
    have hball (n : ℕ) : ∀ᵐ x ∂(volume : Measure (HKSpace m)),
        x ∈ Metric.ball 0 (n : ℝ) → DifferentiableAt ℝ u x := by
      have hc : IsCompact (Metric.closedBall (0 : HKSpace m) (n : ℝ)) := by
        exact ProperSpace.isCompact_closedBall _ _
      obtain ⟨K, hK⟩ := hu.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
      have hb : LipschitzOnWith K u (Metric.ball 0 (n : ℝ)) := hK.mono Metric.ball_subset_closedBall
      have hd := hb.ae_differentiableWithinAt (μ := (volume : Measure (HKSpace m))) Metric.isOpen_ball.measurableSet
      filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hd] with x hx hmem
      exact (hx hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
    filter_upwards [ae_all_iff.2 hball] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : HKSpace m))
    exact hx n hn
  have hchain (M : ℝ) (hM : 0 < M) :
      hkGradient (fun x => T M (u x)) =ᵐ[mu] fun x => a M (u x) • hkGradient u x := by
    filter_upwards [hdiff] with x hx
    have hd := ((hT M hM (u x)).comp_hasFDerivAt x hx.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => T M (u y)) x = _ at hd
    unfold hkGradient
    rw [hd, ← ContinuousLinearEquiv.map_smul]
    rfl
  have hac (M : ℝ) : Continuous (fun x => a M (u x)) := by
    have hd : Continuous (fun x => u x / M) := hu.continuous.div_const M
    exact continuous_const.div (continuous_const.add (hd.pow 2)) (fun x => by positivity)
  have hG (M : ℝ) (hM : 0 < M) : MemLp (hkGradient (fun x => T M (u x))) 2 mu := by
    apply hgrad.mono
    · exact (hac M).aestronglyMeasurable.smul hgrad.aestronglyMeasurable |>.congr (hchain M hM).symm
    · filter_upwards [hchain M hM] with x hx
      rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha M (u x)).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha M (u x)).2
  change (∀ M : ℝ, 0 < M → LocallyLipschitz (fun x => T M (u x)) ∧
    MemLp (fun x => T M (u x)) 2 mu ∧ MemLp (hkGradient (fun x => T M (u x))) 2 mu) ∧
    Filter.Tendsto (fun M : ℝ => eLpNorm (fun x =>
      hkGradient (fun y => T M (u y)) x - hkGradient u x) 2 mu) Filter.atTop (nhds 0)
  refine ⟨fun M hM => ⟨hlip M hM, hvalue M hM, hG M hM⟩, ?_⟩
  let g := hgrad.aestronglyMeasurable.mk (hkGradient u)
  have hg : Measurable g := hgrad.aestronglyMeasurable.measurable_mk
  have hge : hkGradient u =ᵐ[mu] g := hgrad.aestronglyMeasurable.ae_eq_mk
  let D : ℝ → HKSpace m → HKSpace m := fun M x => (a M (u x) - 1) • g x
  have hDe (M : ℝ) (hM : 0 < M) : D M =ᵐ[mu]
      (fun x => hkGradient (fun y => T M (u y)) x - hkGradient u x) := by
    filter_upwards [hge, hchain M hM] with x hx hy
    simp [D, hy, hx, sub_smul]
  have hnorm (f : HKSpace m → HKSpace m) : eLpNorm f 2 mu =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂mu) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num
  have hfin : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂mu) ≠ ⊤ := by
    have h := hgrad.eLpNorm_lt_top
    rw [eLpNorm_congr_ae hge, hnorm] at h
    intro he
    rw [he, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact (lt_irrefl _) h
  have halim (s : ℝ) : Filter.Tendsto (fun M : ℝ => a M s) Filter.atTop (nhds 1) := by
    have hd : Filter.Tendsto (fun M : ℝ => s / M) Filter.atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul s
    have hc : Continuous (fun t : ℝ => 1 / (1 + t^2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => by positivity)
    have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.comp hd
    simpa [a, Function.comp_def] using hh
  have hpow (r : ℝ) : Continuous (fun t : ℝ≥0∞ => t ^ r) := ENNReal.continuous_rpow_const
  have hI : Filter.Tendsto (fun M : ℝ => ∫⁻ x, ‖D M x‖ₑ ^ (2 : ℝ) ∂mu)
      Filter.atTop (nhds 0) := by
    rw [← lintegral_zero (μ := mu)]
    apply tendsto_lintegral_filter_of_dominated_convergence (fun x => ‖g x‖ₑ ^ (2 : ℝ))
    · exact Filter.Eventually.of_forall fun M => (hpow 2).measurable.comp
        (((hac M).measurable.sub measurable_const).smul hg).enorm
    · refine Filter.Eventually.of_forall fun M => Filter.Eventually.of_forall fun x => ?_
      apply ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr ?_) (by norm_num)
      have hh := ha M (u x)
      have habs : |a M (u x) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
      change ‖(a M (u x) - 1) • g x‖ ≤ ‖g x‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) habs
    · exact hfin
    · refine Filter.Eventually.of_forall fun x => ?_
      have ht : Filter.Tendsto (fun M : ℝ => D M x) Filter.atTop (nhds 0) := by
        simpa [D] using ((halim (u x)).sub_const 1).smul
          (tendsto_const_nhds (x := g x))
      have hh := ((hpow 2).comp continuous_enorm).continuousAt (x := (0 : HKSpace m))
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using hh.tendsto.comp ht
  have hL : Filter.Tendsto (fun M : ℝ => eLpNorm (D M) 2 mu) Filter.atTop (nhds 0) := by
    simp only [hnorm]
    have hh := (hpow (1 / 2)).continuousAt (x := (0 : ℝ≥0∞))
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hh.tendsto.comp hI
  refine hL.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
  exact eLpNorm_congr_ae (hDe M hM)
  /- @proof-region region.target-node.session.e796e50cdae510c0 end -/

end

end Statlib.Imported

