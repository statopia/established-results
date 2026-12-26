import ModelBase

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000
namespace SGD

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {ν : ProbabilityMeasure A} {loss : E × A → ℝ} {grad : E × A → E}
variable {star : E} {p μ L : ℝ}
variable (H : Assumptions ν loss grad star p μ L)
include H

-- Derive m(theta*) = 0 by integrating the gradient along line segments.
theorem mean_at_minimum : meanGradient ν grad star = 0 := by
  have hL : 0 < L := H.L_pos
  let m := meanGradient ν grad star
  by_contra hm
  have hm' : 0 < ‖m‖ := norm_pos_iff.mpr hm
  let v : E := (-(1/(2*L))) • m
  have hv : ‖v‖ = ‖m‖/(2*L) := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (show 0 < 1/(2*L) by positivity)]
    ring
  let T : Measure ℝ := volume.restrict (Ioc 0 1)
  have hT : IsFiniteMeasure T := by dsimp [T]; infer_instance
  let K : ℝ × A → ℝ := fun w => ⟪grad (star+w.1 • v,w.2),v⟫
  have hK : Measurable K := by
    dsimp [K]
    exact (H.grad_measurable.comp ((measurable_const.add (measurable_fst.smul measurable_const)).prodMk measurable_snd)).inner measurable_const
  have hKint (t : ℝ) : Integrable (fun z => K (t,z)) (ν : Measure A) :=
    (innerSL ℝ v).integrable_comp (grad_integrable H (star+t • v)) |>.congr
      (Filter.Eventually.of_forall fun z => real_inner_comm _ v)
  have hKprod : Integrable K (T.prod (ν : Measure A)) := by
    apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hKint, ?_⟩
    let C := ‖v‖*(L*‖v‖ + lp (ν : Measure A) p (fun z => grad (star,z)))
    apply (integrable_const C).mono'
    · exact (hK.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : t ∈ Ioc (0:ℝ) 1 := ht
      have hh : (∫ z, ‖K (t,z)‖ ∂(ν : Measure A)) ≤ ‖v‖ * (∫ z, ‖grad (star+t•v,z)‖ ∂(ν : Measure A)) := by
        rw [← integral_const_mul]
        apply integral_mono (hKint t).norm ((grad_integrable H _).norm.const_mul _)
        intro z
        dsimp [K]
        rw [mul_comm ‖v‖]
        exact abs_real_inner_le_norm _ _
      have hnorm := grad_lp_bound H (star+t•v)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht'.1] at hnorm
      have hc := lp_exponent_mono (ν := (ν : Measure A)) (f := fun z => grad (star+t•v,z)) zero_lt_one
        H.p_gt_one.le (grad_inLp H _)
      have hc' : (∫ z, ‖grad (star+t•v,z)‖ ∂(ν : Measure A)) ≤
          lp (ν : Measure A) p (fun z => grad (star+t•v,z)) := by
        simpa [lp, moment] using hc
      change |∫ z, ‖K (t,z)‖ ∂(ν : Measure A)| ≤ C
      rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      apply hh.trans
      unfold C
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
      apply hc'.trans
      apply hnorm.trans
      have htl := mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg v)
      have htl' := mul_le_mul_of_nonneg_left (show t*‖v‖ ≤ ‖v‖ by simpa using htl) hL.le
      linarith
  have hpath (z : A) : (∫ t, K (t,z) ∂T) = loss (star+v,z) - loss (star,z) := by
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ => loss (star+u•v,z)) (K (t,z)) t := by
      have h := (H.gradient (star+t•v) z).comp t
        ((hasDerivAt_const t star).add ((hasDerivAt_id t).smul_const v)).hasFDerivAt
      simpa [K] using h.hasDerivAt
    have hcont : Continuous (fun t : ℝ => K (t,z)) :=
      ((H.gradient_continuous z).comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 1) (fun t _ => hd t) (hcont.intervalIntegrable 0 1)
    simpa [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), T] using hh
  have he : (∫ t, ∫ z, K (t,z) ∂(ν : Measure A) ∂T) =
      (∫ z, loss (star+v,z) ∂(ν : Measure A)) - ∫ z, loss (star,z) ∂(ν : Measure A) := by
    rw [integral_integral_swap hKprod]
    simp_rw [hpath]
    exact integral_sub (H.loss_integrable _) (H.loss_integrable _)
  have hnegative : ∀ᵐ t ∂T, (∫ z, K (t,z) ∂(ν : Measure A)) ≤ -(‖m‖^2/(4*L)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Ioc (0:ℝ) 1 := ht
    change (∫ z, ⟪grad (star+t•v,z),v⟫ ∂(ν : Measure A)) ≤ _
    simp_rw [real_inner_comm v _]
    rw [integral_inner (grad_integrable H _)]
    change ⟪v, meanGradient ν grad (star+t•v)⟫ ≤ _
    have hd := mean_lipschitz H (star+t•v) star
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht'.1] at hd
    change ‖meanGradient ν grad (star+t•v)-m‖ ≤ L*(t*‖v‖) at hd
    have hh := real_inner_le_norm v (meanGradient ν grad (star+t•v)-m)
    rw [inner_sub_right] at hh
    have hvm : ⟪v,m⟫ = -(‖m‖^2/(2*L)) := by
      simp [v, inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    rw [hvm] at hh
    have hh' := mul_le_mul_of_nonneg_left hd (norm_nonneg v)
    rw [hv] at hh hh'
    have hpos : 0 < 2*L := by positivity
    have htbound := ht'.2
    have htbound' := mul_le_mul_of_nonneg_right htbound (sq_nonneg ‖m‖)
    field_simp at hh hh' ⊢
    nlinarith [H.L_pos, htbound']
  have hbound := integral_mono_ae hKprod.integral_prod_left (integrable_const _) hnegative
  rw [he, integral_const] at hbound
  have hT1 : T.real univ = 1 := by simp [T, Measure.real, Real.volume_Ioc]
  rw [hT1, one_smul] at hbound
  have hmin := H.minimum (star+v)
  have hh : 0 < ‖m‖^2/(4*L) := by positivity
  linarith

end SGD
