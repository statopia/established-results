import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem theta_s_first_order_mean_grad_zero_3d5b195f : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (g : Vec d → 𝒳 → ℝ) (G : Vec d → 𝒳 → Vec d) (θs : Vec d)
    (hG_meas : Measurable (fun q : Vec d × 𝒳 => G q.1 q.2))
    (hg_diff : ∀ x : 𝒳, ContDiff ℝ 1 (fun θ : Vec d => g θ x))
    (hg_grad : ∀ (x : 𝒳) (θ v : Vec d),
      fderiv ℝ (fun θ : Vec d => g θ x) θ v = inner ℝ (G θ x) v)
    (hg_int : ∀ θ : Vec d, Integrable (fun x : 𝒳 => g θ x) ν)
    (hG_int : ∀ θ : Vec d, Integrable (fun x : 𝒳 => G θ x) ν)
    (hθs_min : ∀ θ : Vec d,
      ∫ x : 𝒳, g θs x ∂ν ≤ ∫ x : 𝒳, g θ x ∂ν)
    (p : ℝ) (hp : 1 < p)
    (hp_moment : eLpNorm (fun x : 𝒳 => G θs x) (ENNReal.ofReal p) ν < ⊤)
    (L : ℝ) (hL_pos : 0 < L)
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => G θ x - G θ' x) (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (L * ‖θ - θ'‖)),
    ∫ x : 𝒳, G θs x ∂ν = (0 : Vec d) := by
  /- @proof-region region.target-node.session.36516f10759312be begin -/
  intro d hd 𝒳 _ ν _ g G θs hG_meas hg_diff hg_grad hg_int hG_int hθs_min
    p hp hp_moment L hL_pos hL_lip
  let m : Vec d := ∫ x : 𝒳, G θs x ∂ν
  have h_orth : ∀ v : Vec d, inner ℝ m v = 0 := by
    intro v
    have hG_meas_fix : ∀ θ : Vec d, AEStronglyMeasurable (fun x : 𝒳 => G θ x) ν := by
      intro θ
      have hmeasθ : Measurable (fun x : 𝒳 => (θ, x)) :=
        measurable_const.prodMk measurable_id
      have hcomp : Measurable (fun x : 𝒳 => G θ x) := hG_meas.comp hmeasθ
      exact hcomp.aestronglyMeasurable
    have hinner_m : inner ℝ m v = ∫ x : 𝒳, inner ℝ (G θs x) v ∂ν := by
      let L : Vec d →L[ℝ] ℝ := innerSL ℝ v
      have hL := ContinuousLinearMap.integral_comp_comm (μ := ν) L (hG_int θs)
      have hL' : (∫ x : 𝒳, inner ℝ v (G θs x) ∂ν) = inner ℝ v m := by
        simpa [L, m] using hL
      have hsym : inner ℝ m v = inner ℝ v m := real_inner_comm _ _
      rw [hsym, ← hL']
      apply integral_congr_ae
      filter_upwards with x
      exact real_inner_comm _ _
    have hL1_bound : ∀ θ : Vec d,
        ∫ x : 𝒳, ‖G θ x - G θs x‖ ∂ν ≤ L * ‖θ - θs‖ := by
      intro θ
      let C : ℝ := L * ‖θ - θs‖
      have hC : 0 ≤ C := mul_nonneg hL_pos.le (norm_nonneg _)
      have hdiff_int : Integrable (fun x : 𝒳 => G θ x - G θs x) ν :=
        (hG_int θ).sub (hG_int θs)
      have hdiff_meas : AEStronglyMeasurable (fun x : 𝒳 => G θ x - G θs x) ν :=
        (hG_meas_fix θ).sub (hG_meas_fix θs)
      have h_exp_le :
          eLpNorm (fun x : 𝒳 => G θ x - G θs x) 1 ν
            ≤ eLpNorm (fun x : 𝒳 => G θ x - G θs x) (ENNReal.ofReal p) ν := by
        apply MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hp.le
        · exact hdiff_meas
      have h_le_C :
          eLpNorm (fun x : 𝒳 => G θ x - G θs x) 1 ν
            ≤ ENNReal.ofReal C :=
        le_trans h_exp_le (hL_lip θ θs)
      have h_eq :
          eLpNorm (fun x : 𝒳 => G θ x - G θs x) 1 ν
            = ENNReal.ofReal (∫ x : 𝒳, ‖G θ x - G θs x‖ ∂ν) := by
        rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm]
        exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hdiff_int).symm
      have h_of_le :
          ENNReal.ofReal (∫ x : 𝒳, ‖G θ x - G θs x‖ ∂ν) ≤ ENNReal.ofReal C := by
        rwa [h_eq] at h_le_C
      exact (ENNReal.ofReal_le_ofReal_iff hC).mp h_of_le
    have hinner_cont_a : ∀ (t : ℝ) (x : 𝒳), Continuous
        (fun a : ℝ => inner ℝ (G (θs + (a * t) • v) x) v) := by
      intro t x
      have hcd := (hg_diff x).continuous_fderiv_apply (by simp)
      have hcd' : Continuous
          (fun θ : Vec d => (fderiv ℝ (fun θ : Vec d => g θ x) θ) v) :=
        hcd.comp (continuous_id.prodMk continuous_const)
      have hcd'' : Continuous (fun θ : Vec d => inner ℝ (G θ x) v) := by
        convert hcd' using 1
        ext θ
        exact (hg_grad x θ v).symm
      have htheta_cont : Continuous (fun a : ℝ => θs + (a * t) • v) := by
        continuity
      exact hcd''.comp htheta_cont
    have h_ftc : ∀ (t : ℝ), t ≠ 0 → ∀ x : 𝒳,
        (g (θs + t • v) x - g θs x) / t =
          ∫ a in (0 : ℝ)..1, inner ℝ (G (θs + (a * t) • v) x) v := by
      intro t ht x
      have hderiv_cont := hinner_cont_a t x
      have hderiv_at : ∀ a : ℝ,
          HasDerivAt (fun a : ℝ => g (θs + (a * t) • v) x)
            (t * inner ℝ (G (θs + (a * t) • v) x) v) a := by
        intro a
        have hgd : DifferentiableAt ℝ (fun θ : Vec d => g θ x)
            (θs + (a * t) • v) :=
          (hg_diff x).differentiable (by simp) _
        have hlin : HasDerivAt (fun a : ℝ => θs + (a * t) • v) (t • v) a := by
          have hlin0 : HasDerivAt (fun a : ℝ => a • (t • v)) (t • v) a := by
            simpa using (hasDerivAt_id a).smul_const (t • v)
          have hlin1 : HasDerivAt (fun a : ℝ => θs + a • (t • v)) (t • v) a :=
            hlin0.const_add θs
          simpa [smul_smul] using hlin1
        have hcomp := hgd.hasFDerivAt.comp_hasDerivAt a hlin
        have hrewrite :
            (fderiv ℝ (fun θ : Vec d => g θ x) (θs + (a * t) • v)) (t • v)
              = t * inner ℝ (G (θs + (a * t) • v) x) v := by
          rw [ContinuousLinearMap.map_smul, hg_grad x _ v, smul_eq_mul]
        simpa [Function.comp_def, hrewrite] using hcomp
      have hint_deriv : IntervalIntegrable
          (fun a : ℝ => t * inner ℝ (G (θs + (a * t) • v) x) v)
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul hderiv_cont).intervalIntegrable 0 1
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun a : ℝ => g (θs + (a * t) • v) x)
        (f' := fun a : ℝ => t * inner ℝ (G (θs + (a * t) • v) x) v)
        (fun a _ => hderiv_at a) hint_deriv
      have hFTC' : t * (∫ a in (0 : ℝ)..1,
          inner ℝ (G (θs + (a * t) • v) x) v) =
          g (θs + t • v) x - g θs x := by
        rw [← intervalIntegral.integral_const_mul]
        simpa using hFTC
      rw [div_eq_iff ht]
      simpa [mul_comm] using hFTC'.symm
    have hK_int : Integrable (fun x : 𝒳 => inner ℝ (G θs x) v) ν := by
      let L : Vec d →L[ℝ] ℝ := innerSL ℝ v
      have h := L.integrable_comp (hG_int θs)
      convert h using 1
      ext x
      exact (real_inner_comm (G θs x) v).symm
    have hH_int : ∀ (t : ℝ), t ≠ 0 → Integrable
        (fun x : 𝒳 => ∫ a in (0 : ℝ)..1,
          inner ℝ (G (θs + (a * t) • v) x) v) ν := by
      intro t ht
      have hQint : Integrable
          (fun x : 𝒳 => (g (θs + t • v) x - g θs x) / t) ν :=
        ((hg_int (θs + t • v)).sub (hg_int θs)).div_const t
      exact hQint.congr (Filter.Eventually.of_forall fun x => h_ftc t ht x)
    have hq_eq : ∀ (t : ℝ), t ≠ 0 →
        (((∫ x : 𝒳, g (θs + t • v) x ∂ν) - (∫ x : 𝒳, g θs x ∂ν)) / t)
          = ∫ x : 𝒳,
              (∫ a in (0 : ℝ)..1,
                inner ℝ (G (θs + (a * t) • v) x) v) ∂ν := by
      intro t ht
      have hdiv :
          (∫ x : 𝒳, (g (θs + t • v) x - g θs x) / t ∂ν)
            = (∫ x : 𝒳, g (θs + t • v) x - g θs x ∂ν) / t := by
        have h := MeasureTheory.integral_const_mul (μ := ν) t⁻¹
          (fun x : 𝒳 => g (θs + t • v) x - g θs x)
        simpa [div_eq_mul_inv, mul_comm] using h
      calc
        (((∫ x : 𝒳, g (θs + t • v) x ∂ν) - (∫ x : 𝒳, g θs x ∂ν)) / t)
            = (∫ x : 𝒳, g (θs + t • v) x - g θs x ∂ν) / t := by
              rw [MeasureTheory.integral_sub (hg_int _) (hg_int θs)]
        _ = ∫ x : 𝒳, (g (θs + t • v) x - g θs x) / t ∂ν := hdiv.symm
        _ = ∫ x : 𝒳,
              (∫ a in (0 : ℝ)..1,
                inner ℝ (G (θs + (a * t) • v) x) v) ∂ν := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with x
              exact h_ftc t ht x
    have hq_sub : ∀ (t : ℝ), t ≠ 0 →
        ((((∫ x : 𝒳, g (θs + t • v) x ∂ν) - (∫ x : 𝒳, g θs x ∂ν)) / t)
            - inner ℝ m v)
          = ∫ x : 𝒳,
              ((∫ a in (0 : ℝ)..1,
                  inner ℝ (G (θs + (a * t) • v) x) v)
                - inner ℝ (G θs x) v) ∂ν := by
      intro t ht
      rw [hinner_m, hq_eq t ht]
      rw [← MeasureTheory.integral_sub (hH_int t ht) hK_int]
    have hpt : ∀ (t : ℝ) (x : 𝒳),
        ((∫ a in (0 : ℝ)..1, inner ℝ (G (θs + (a * t) • v) x) v)
            - inner ℝ (G θs x) v)
          = ∫ a in (0 : ℝ)..1,
              inner ℝ (G (θs + (a * t) • v) x - G θs x) v := by
      intro t x
      have hcont := hinner_cont_a t x
      have hsub := intervalIntegral.integral_sub
        (hcont.intervalIntegrable (0 : ℝ) 1)
        (intervalIntegral.intervalIntegrable_const (μ := MeasureTheory.volume)
          (a := (0 : ℝ)) (b := 1) (c := inner ℝ (G θs x) v))
      have hconst :
          (∫ a in (0 : ℝ)..1, inner ℝ (G θs x) v) = inner ℝ (G θs x) v := by
        simp
      calc
        ((∫ a in (0 : ℝ)..1, inner ℝ (G (θs + (a * t) • v) x) v)
            - inner ℝ (G θs x) v)
            = (∫ a in (0 : ℝ)..1, inner ℝ (G (θs + (a * t) • v) x) v)
                - (∫ a in (0 : ℝ)..1, inner ℝ (G θs x) v) := by rw [hconst]
        _ = ∫ a in (0 : ℝ)..1,
              (inner ℝ (G (θs + (a * t) • v) x) v
                - inner ℝ (G θs x) v) := hsub.symm
        _ = ∫ a in (0 : ℝ)..1,
              inner ℝ (G (θs + (a * t) • v) x - G θs x) v := by
              apply intervalIntegral.integral_congr
              intro a _
              exact (inner_sub_left _ _ _).symm
    have hq_sub_inner : ∀ (t : ℝ), t ≠ 0 →
        ((((∫ x : 𝒳, g (θs + t • v) x ∂ν) - (∫ x : 𝒳, g θs x ∂ν)) / t)
            - inner ℝ m v)
          = ∫ x : 𝒳,
              (∫ a in (0 : ℝ)..1,
                inner ℝ (G (θs + (a * t) • v) x - G θs x) v) ∂ν := by
      intro t ht
      rw [hq_sub t ht]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      exact hpt t x
    have h_bound : ∀ (t : ℝ), t ≠ 0 →
        ‖(((∫ x : 𝒳, g (θs + t • v) x ∂ν) - (∫ x : 𝒳, g θs x ∂ν)) / t)
            - inner ℝ m v‖
          ≤ L * |t| * ‖v‖ ^ 2 := by
      intro t ht
      let μs : Measure ℝ := MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)
      let F : ℝ → 𝒳 → ℝ := fun s x =>
        inner ℝ (G (θs + (s * t) • v) x - G θs x) v
      have hθ_cont : Continuous (fun s : ℝ => θs + (s * t) • v) := by
        continuity
      have hθ_param : Measurable (fun p : ℝ × 𝒳 => θs + (p.1 * t) • v) :=
        hθ_cont.measurable.comp measurable_fst
      have hG_param : Measurable (fun p : ℝ × 𝒳 =>
          G (θs + (p.1 * t) • v) p.2) :=
        hG_meas.comp (hθ_param.prodMk measurable_snd)
      have hG0_param : Measurable (fun p : ℝ × 𝒳 => G θs p.2) :=
        hG_meas.comp (measurable_const.prodMk measurable_snd)
      have hDiff_param : Measurable (fun p : ℝ × 𝒳 =>
          G (θs + (p.1 * t) • v) p.2 - G θs p.2) :=
        hG_param.sub hG0_param
      have hInner_cont : Continuous (fun z : Vec d => inner ℝ z v) := by
        have hInner_cont0 : Continuous (fun z : Vec d => inner ℝ v z) :=
          (innerSL ℝ v).continuous
        convert hInner_cont0 using 1
        ext z
        exact (real_inner_comm z v).symm
      have hF_meas_meas : Measurable (fun p : ℝ × 𝒳 => F p.1 p.2) :=
        hInner_cont.measurable.comp hDiff_param
      have hlin_x_bound : ∀ s : ℝ,
          ∫⁻ x : 𝒳, ‖F s x‖ₑ ∂ν
            ≤ ENNReal.ofReal (‖v‖ * (L * ‖(s * t) • v‖)) := by
        intro s
        let θ : Vec d := θs + (s * t) • v
        have hdiff_int : Integrable (fun x : 𝒳 => G θ x - G θs x) ν :=
          (hG_int θ).sub (hG_int θs)
        have hmono :
            (∫⁻ x : 𝒳, ‖F s x‖ₑ ∂ν)
              ≤ ∫⁻ x : 𝒳,
                  ENNReal.ofReal (‖v‖ * ‖G θ x - G θs x‖) ∂ν := by
          apply MeasureTheory.lintegral_mono
          intro x
          calc
            ‖F s x‖ₑ = ENNReal.ofReal |F s x| := Real.enorm_eq_ofReal_abs _
            _ ≤ ENNReal.ofReal (‖G θ x - G θs x‖ * ‖v‖) := by
                apply ENNReal.ofReal_le_ofReal
                have hni := norm_inner_le_norm (𝕜 := ℝ) (G θ x - G θs x) v
                simpa [F, θ, Real.norm_eq_abs] using hni
            _ = ENNReal.ofReal (‖v‖ * ‖G θ x - G θs x‖) := by
                rw [mul_comm]
        have hfun :
            (fun x : 𝒳 => ENNReal.ofReal (‖v‖ * ‖G θ x - G θs x‖))
              = fun x : 𝒳 => ENNReal.ofReal ‖v‖ * ‖G θ x - G θs x‖ₑ := by
          funext x
          rw [ENNReal.ofReal_mul (norm_nonneg v), ofReal_norm_eq_enorm,
            ofReal_norm_eq_enorm]
        calc
          (∫⁻ x : 𝒳, ‖F s x‖ₑ ∂ν)
              ≤ ∫⁻ x : 𝒳, ENNReal.ofReal (‖v‖ * ‖G θ x - G θs x‖) ∂ν := hmono
          _ = ∫⁻ x : 𝒳,
                ENNReal.ofReal ‖v‖ * ‖G θ x - G θs x‖ₑ ∂ν := by rw [hfun]
          _ = ENNReal.ofReal ‖v‖ *
                ∫⁻ x : 𝒳, ‖G θ x - G θs x‖ₑ ∂ν := by
              rw [MeasureTheory.lintegral_const_mul']
              simp
          _ = ENNReal.ofReal ‖v‖ *
                ENNReal.ofReal (∫ x : 𝒳, ‖G θ x - G θs x‖ ∂ν) := by
              rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hdiff_int]
          _ ≤ ENNReal.ofReal ‖v‖ *
                ENNReal.ofReal (L * ‖θ - θs‖) := by
              exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hL1_bound θ)) _
          _ = ENNReal.ofReal (‖v‖ * (L * ‖θ - θs‖)) := by
              rw [← ENNReal.ofReal_mul (norm_nonneg v)]
          _ = ENNReal.ofReal (‖v‖ * (L * ‖(s * t) • v‖)) := by
              have hθsub : θ - θs = (s * t) • v := by simp [θ]
              rw [hθsub]
      have hF_enorm_meas : Measurable (fun p : ℝ × 𝒳 => ‖F p.1 p.2‖ₑ) := by
        have habs : Measurable (fun p : ℝ × 𝒳 => |F p.1 p.2|) :=
          continuous_abs.measurable.comp hF_meas_meas
        have hof : Measurable (fun p : ℝ × 𝒳 => ENNReal.ofReal |F p.1 p.2|) :=
          ENNReal.measurable_ofReal.comp habs
        simpa [Real.enorm_eq_ofReal_abs] using hof
      have hF_prod_lt_top :
          ∫⁻ p : ℝ × 𝒳, ‖Function.uncurry F p‖ₑ ∂(μs.prod ν) < ⊤ := by
        rw [MeasureTheory.lintegral_prod
          (fun p : ℝ × 𝒳 => ‖Function.uncurry F p‖ₑ)
          hF_enorm_meas.aemeasurable]
        calc
          (∫⁻ s : ℝ, (∫⁻ x : 𝒳, ‖F s x‖ₑ ∂ν) ∂μs)
              ≤ ∫⁻ s : ℝ,
                  ENNReal.ofReal (‖v‖ * (L * ‖(s * t) • v‖)) ∂μs := by
              apply MeasureTheory.lintegral_mono
              intro s
              exact hlin_x_bound s
          _ ≤ ∫⁻ s : ℝ,
                ENNReal.ofReal (‖v‖ * (L * |t| * ‖v‖)) ∂μs := by
              apply MeasureTheory.lintegral_mono_ae
              filter_upwards [MeasureTheory.ae_restrict_mem
                (measurableSet_uIoc : MeasurableSet (Set.uIoc (0 : ℝ) 1))]
                with s hs
              have hs' : 0 < s ∧ s ≤ 1 := by
                simpa [Set.uIoc] using hs
              have hnorm_smul : ‖(s * t) • v‖ ≤ |t| * ‖v‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs'.1]
                simpa [mul_assoc] using mul_le_mul_of_nonneg_right hs'.2
                  (mul_nonneg (abs_nonneg t) (norm_nonneg v))
              have h1 : L * ‖(s * t) • v‖ ≤ L * (|t| * ‖v‖) :=
                mul_le_mul_of_nonneg_left hnorm_smul hL_pos.le
              have h1' : L * ‖(s * t) • v‖ ≤ L * |t| * ‖v‖ := by
                simpa [mul_assoc] using h1
              have hmain : ‖v‖ * (L * ‖(s * t) • v‖)
                  ≤ ‖v‖ * (L * |t| * ‖v‖) :=
                mul_le_mul_of_nonneg_left h1' (norm_nonneg v)
              exact ENNReal.ofReal_le_ofReal hmain
          _ = ENNReal.ofReal (‖v‖ * (L * |t| * ‖v‖)) := by
              rw [MeasureTheory.lintegral_const]
              simp [μs]
          _ < ⊤ := ENNReal.ofReal_lt_top
      have hF_prod_int : Integrable (Function.uncurry F) (μs.prod ν) := by
        refine ⟨?_, ?_⟩
        · simpa [Function.uncurry] using hF_meas_meas.aestronglyMeasurable
        · exact hF_prod_lt_top
      have hF_s_int : ∀ s : ℝ, Integrable (fun x : 𝒳 => F s x) ν := by
        intro s
        let θ : Vec d := θs + (s * t) • v
        have hdiff_int : Integrable (fun x : 𝒳 => G θ x - G θs x) ν :=
          (hG_int θ).sub (hG_int θs)
        let Lv : Vec d →L[ℝ] ℝ := innerSL ℝ v
        have hL := Lv.integrable_comp hdiff_int
        convert hL using 1
        ext x
        exact (real_inner_comm (G θ x - G θs x) v).symm
      have hreal_x_bound : ∀ s : ℝ,
          ∫ x : 𝒳, ‖F s x‖ ∂ν ≤ ‖v‖ * (L * ‖(s * t) • v‖) := by
        intro s
        let C : ℝ := ‖v‖ * (L * ‖(s * t) • v‖)
        have hC : 0 ≤ C :=
          mul_nonneg (norm_nonneg v) (mul_nonneg hL_pos.le (norm_nonneg _))
        have hle :
            ENNReal.ofReal (∫ x : 𝒳, ‖F s x‖ ∂ν) ≤ ENNReal.ofReal C := by
          rw [MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hF_s_int s)]
          exact hlin_x_bound s
        exact (ENNReal.ofReal_le_ofReal_iff hC).mp hle
      have hnorm_prod_int : Integrable
          (fun p : ℝ × 𝒳 => ‖Function.uncurry F p‖) (μs.prod ν) :=
        hF_prod_int.norm
      have hg_int : Integrable
          (fun s : ℝ => ∫ x : 𝒳, ‖F s x‖ ∂ν) μs := by
        have hp := (MeasureTheory.integrable_prod_iff
          hnorm_prod_int.aestronglyMeasurable).mp hnorm_prod_int
        simpa [Function.uncurry] using hp.2
      have hg_interval : IntervalIntegrable
          (fun s : ℝ => ∫ x : 𝒳, ‖F s x‖ ∂ν) MeasureTheory.volume 0 1 := by
        apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        simpa [μs, Set.uIoc] using hg_int
      have hswap := MeasureTheory.intervalIntegral_integral_swap
        (a := (0 : ℝ)) (b := 1) (f := F) (μ := ν) hF_prod_int
      have hprod_eq :
          ((((∫ x : 𝒳, g (θs + t • v) x ∂ν) - (∫ x : 𝒳, g θs x ∂ν)) / t)
              - inner ℝ m v)
            = ∫ p : ℝ × 𝒳, Function.uncurry F p ∂(μs.prod ν) := by
        rw [hq_sub_inner t ht]
        rw [← hswap]
        rw [intervalIntegral.integral_of_le zero_le_one]
        simpa [μs, Set.uIoc, Function.uncurry] using
          (MeasureTheory.integral_integral (f := F) hF_prod_int)
      have hnorm_bound :
          ‖(((∫ x : 𝒳, g (θs + t • v) x ∂ν) - (∫ x : 𝒳, g θs x ∂ν)) / t)
              - inner ℝ m v‖
            ≤ L * |t| * ‖v‖ ^ 2 := by
        rw [hprod_eq]
        calc
          ‖∫ p : ℝ × 𝒳, Function.uncurry F p ∂(μs.prod ν)‖
              ≤ ∫ p : ℝ × 𝒳, ‖Function.uncurry F p‖ ∂(μs.prod ν) :=
                MeasureTheory.norm_integral_le_integral_norm
                  (fun p : ℝ × 𝒳 => Function.uncurry F p)
          _ = ∫ s in (0 : ℝ)..1, ∫ x : 𝒳, ‖F s x‖ ∂ν := by
                rw [intervalIntegral.integral_of_le zero_le_one]
                simpa [μs, Set.uIoc, Function.uncurry] using
                  (MeasureTheory.integral_prod
                    (fun p : ℝ × 𝒳 => ‖Function.uncurry F p‖)
                    hnorm_prod_int)
          _ ≤ ∫ s in (0 : ℝ)..1, (L * |t| * ‖v‖ ^ 2) := by
                apply intervalIntegral.integral_mono_on zero_le_one hg_interval
                · exact intervalIntegral.intervalIntegrable_const
                · intro s hs
                  have hs0 : 0 ≤ s := hs.1
                  have hs1 : s ≤ 1 := hs.2
                  have habs_s : |s| ≤ 1 := by
                    rw [abs_of_nonneg hs0]
                    exact hs1
                  have hnorm_smul : ‖(s * t) • v‖ ≤ |t| * ‖v‖ := by
                    rw [norm_smul, Real.norm_eq_abs, abs_mul]
                    have hA : 0 ≤ |t| * ‖v‖ :=
                      mul_nonneg (abs_nonneg t) (norm_nonneg v)
                    simpa [mul_assoc] using
                      mul_le_mul_of_nonneg_right habs_s hA
                  calc
                    (∫ x : 𝒳, ‖F s x‖ ∂ν)
                        ≤ ‖v‖ * (L * ‖(s * t) • v‖) := hreal_x_bound s
                    _ ≤ ‖v‖ * (L * (|t| * ‖v‖)) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hnorm_smul hL_pos.le)
                          (norm_nonneg v)
                    _ = L * |t| * ‖v‖ ^ 2 := by ring
          _ = L * |t| * ‖v‖ ^ 2 := by simp
      exact hnorm_bound
    let A : ℝ := inner ℝ m v
    let C : ℝ := L * ‖v‖ ^ 2
    have hC_nonneg : 0 ≤ C := mul_nonneg hL_pos.le (sq_nonneg _)
    have hA_nonneg : 0 ≤ A := by
      by_contra h
      have hA_neg : A < 0 := lt_of_not_ge h
      let t : ℝ := (-A) / (2 * (C + 1))
      have ht_pos : 0 < t := by
        dsimp [t]
        apply div_pos
        · linarith
        · linarith [hC_nonneg]
      have hCt_lt : C * t < -A := by
        dsimp [t]
        have hden : (2 * (C + 1)) ≠ 0 := by positivity
        field_simp [hden]
        nlinarith [hC_nonneg, hA_neg]
      have hQ_nonneg :
          0 ≤ (((∫ x : 𝒳, g (θs + t • v) x ∂ν)
              - (∫ x : 𝒳, g θs x ∂ν)) / t) :=
        div_nonneg (by linarith [hθs_min (θs + t • v)]) ht_pos.le
      have hb := h_bound t (ne_of_gt ht_pos)
      have hR : L * |t| * ‖v‖ ^ 2 = C * t := by
        dsimp [C]
        rw [abs_of_pos ht_pos]
        ring
      have hb' :
          ‖(((∫ x : 𝒳, g (θs + t • v) x ∂ν)
              - (∫ x : 𝒳, g θs x ∂ν)) / t) - A‖ ≤ C * t := by
        simpa [A, hR] using hb
      have hQA :
          ((((∫ x : 𝒳, g (θs + t • v) x ∂ν)
              - (∫ x : 𝒳, g θs x ∂ν)) / t) - A) ≤ C * t :=
        le_trans (by rw [Real.norm_eq_abs]; exact le_abs_self _) hb'
      have hAge : -C * t ≤ A := by linarith
      linarith [hCt_lt]
    have hA_nonpos : A ≤ 0 := by
      by_contra h
      have hA_pos : 0 < A := not_le.mp h
      let t : ℝ := -(A / (2 * (C + 1)))
      have ht_neg : t < 0 := by
        dsimp [t]
        have hpos : 0 < A / (2 * (C + 1)) := by
          apply div_pos hA_pos
          linarith [hC_nonneg]
        linarith
      have hCt_lt : C * (-t) < A := by
        dsimp [t]
        have hden : (2 * (C + 1)) ≠ 0 := by positivity
        field_simp [hden]
        nlinarith [hC_nonneg, hA_pos]
      have hQ_nonpos :
          (((∫ x : 𝒳, g (θs + t • v) x ∂ν)
              - (∫ x : 𝒳, g θs x ∂ν)) / t) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos
          (by linarith [hθs_min (θs + t • v)]) ht_neg.le
      have hb := h_bound t (ne_of_lt ht_neg)
      have hR : L * |t| * ‖v‖ ^ 2 = C * (-t) := by
        dsimp [C]
        rw [abs_of_neg ht_neg]
        ring
      have hb' :
          ‖(((∫ x : 𝒳, g (θs + t • v) x ∂ν)
              - (∫ x : 𝒳, g θs x ∂ν)) / t) - A‖ ≤ C * (-t) := by
        simpa [A, hR] using hb
      have hAQ :
          A - ((((∫ x : 𝒳, g (θs + t • v) x ∂ν)
              - (∫ x : 𝒳, g θs x ∂ν)) / t)) ≤ C * (-t) := by
        calc
          A - ((((∫ x : 𝒳, g (θs + t • v) x ∂ν)
              - (∫ x : 𝒳, g θs x ∂ν)) / t))
              ≤ ‖A - ((((∫ x : 𝒳, g (θs + t • v) x ∂ν)
                  - (∫ x : 𝒳, g θs x ∂ν)) / t))‖ :=
                (by rw [Real.norm_eq_abs]; exact le_abs_self _)
          _ = ‖((((∫ x : 𝒳, g (θs + t • v) x ∂ν)
                  - (∫ x : 𝒳, g θs x ∂ν)) / t) - A)‖ := by
                rw [show A - ((((∫ x : 𝒳, g (θs + t • v) x ∂ν)
                    - (∫ x : 𝒳, g θs x ∂ν)) / t))
                  = -(((((∫ x : 𝒳, g (θs + t • v) x ∂ν)
                    - (∫ x : 𝒳, g θs x ∂ν)) / t) - A)) by ring,
                  norm_neg]
          _ ≤ C * (-t) := hb'
      have hAle :
          A ≤ C * (-t) := by
        linarith [hQ_nonpos, hAQ]
      linarith [hCt_lt]
    simpa [A] using le_antisymm hA_nonpos hA_nonneg
  have hm : m = 0 := by
    have h := h_orth m
    exact inner_self_eq_zero.mp h
  simpa [m] using hm
  /- @proof-region region.target-node.session.36516f10759312be end -/

end Statlib.Imported

