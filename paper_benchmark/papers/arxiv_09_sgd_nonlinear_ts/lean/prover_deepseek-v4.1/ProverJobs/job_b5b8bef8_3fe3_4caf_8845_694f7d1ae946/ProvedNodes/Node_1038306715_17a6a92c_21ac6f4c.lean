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
theorem theta_s_first_order_17a6a92c : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (g : Vec d → 𝒳 → ℝ) (H : Vec d → 𝒳 → Vec d) (θs : Vec d)
    (hg_diff : ∀ x, ContDiff ℝ 1 (fun θ => g θ x))
    (hg_grad : ∀ x θ v, fderiv ℝ (fun θ => g θ x) θ v = inner ℝ (H θ x) v)
    (hH_meas : Measurable (fun q : Vec d × 𝒳 => H q.1 q.2))
    (hg_int : ∀ θ, Integrable (fun x => g θ x) ν)
    (hH_int : ∀ θ, Integrable (fun x => H θ x) ν)
    (hθs_min : ∀ θ : Vec d, ∫ x, g θs x ∂ν ≤ ∫ x, g θ x ∂ν)
    (p : ℝ) (hp : 1 < p)
    (hp_moment : eLpNorm (fun x => H θs x) (ENNReal.ofReal p) ν < ⊤)
    (L : ℝ) (hL_pos : 0 < L)
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x => H θ x - H θ' x) (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (L * ‖θ - θ'‖)),
    meanGrad ν H θs = 0 := by
  /- @proof-region region.target-node.session.8a46cf877b8e0373 begin -/
  intro d hd 𝒳 _ ν _ g H θs hg_diff hg_grad hH_meas hg_int hH_int hθs_min p hp hp_moment L hL_pos hL_lip
  let m : Vec d → Vec d := fun θ => ∫ x, H θ x ∂ν
  have h_lip_l1 : ∀ θ θ' : Vec d,
      ∫ x, ‖H θ x - H θ' x‖ ∂ν ≤ L * ‖θ - θ'‖ := by
    intro θ θ'
    have hdiff_int : Integrable (fun x => H θ x - H θ' x) ν :=
      (hH_int θ).sub (hH_int θ')
    have hdiff_norm_int : Integrable (fun x => ‖H θ x - H θ' x‖) ν :=
      hdiff_int.norm
    have hdiff_ae : AEStronglyMeasurable (fun x => H θ x - H θ' x) ν :=
      hdiff_int.aestronglyMeasurable
    have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hp)
    have h1 : eLpNorm (fun x => H θ x - H θ' x) 1 ν
        ≤ eLpNorm (fun x => H θ x - H θ' x) (ENNReal.ofReal p) ν :=
      MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hp1 hdiff_ae
    have h3 : eLpNorm (fun x => H θ x - H θ' x) 1 ν
        ≤ ENNReal.ofReal (L * ‖θ - θ'‖) := h1.trans (hL_lip θ θ')
    have h_enorm : eLpNorm (fun x => H θ x - H θ' x) 1 ν
        = ∫⁻ x, ENNReal.ofReal ‖H θ x - H θ' x‖ ∂ν := by
      rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm]
      congr 1
      ext x
      exact (ofReal_norm (H θ x - H θ' x)).symm
    have h_ofReal_int : ENNReal.ofReal (∫ x, ‖H θ x - H θ' x‖ ∂ν)
        = ∫⁻ x, ENNReal.ofReal ‖H θ x - H θ' x‖ ∂ν :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdiff_norm_int
        (Filter.Eventually.of_forall fun x => norm_nonneg _)
    have h4 : ENNReal.ofReal (∫ x, ‖H θ x - H θ' x‖ ∂ν)
        ≤ ENNReal.ofReal (L * ‖θ - θ'‖) := by
      rw [h_ofReal_int, ← h_enorm]
      exact h3
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (le_of_lt hL_pos) (norm_nonneg _))).mp h4
  have hm_lip : ∀ θ θ' : Vec d, ‖m θ - m θ'‖ ≤ L * ‖θ - θ'‖ := by
    intro θ θ'
    have hm_sub : m θ - m θ' = ∫ x, H θ x - H θ' x ∂ν := by
      simp only [m]
      rw [MeasureTheory.integral_sub (hH_int θ) (hH_int θ')]
    calc
      ‖m θ - m θ'‖ = ‖∫ x, H θ x - H θ' x ∂ν‖ := by rw [hm_sub]
      _ ≤ ∫ x, ‖H θ x - H θ' x‖ ∂ν :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ L * ‖θ - θ'‖ := h_lip_l1 θ θ'
  have hm_cont : Continuous m := by
    rw [continuous_iff_continuousAt]
    intro θ
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), ?_⟩
    intro θ' hθ'
    calc
      dist (m θ') (m θ) = ‖m θ' - m θ‖ := dist_eq_norm _ _
      _ ≤ L * ‖θ' - θ‖ := hm_lip θ' θ
      _ = L * dist θ' θ := by rw [dist_eq_norm]
      _ < L * (ε / (L + 1)) := mul_lt_mul_of_pos_left hθ' hL_pos
      _ < ε := by
        have hpos : 0 < ε / (L + 1) := div_pos hε (by linarith)
        have hlt : L * (ε / (L + 1)) < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) hpos
        calc
          L * (ε / (L + 1)) < (L + 1) * (ε / (L + 1)) := hlt
          _ = ε := by field_simp
  have h_seg : ∀ (v : Vec d) (t : ℝ) (x : 𝒳),
      g (θs + t • v) x - g θs x
        = t * ∫ s in (0 : ℝ)..1, inner ℝ (H (θs + s • (t • v)) x) v := by
    intro v t x
    let f : ℝ → ℝ := fun s => g (θs + s • (t • v)) x
    let f' : ℝ → ℝ := fun s => t * inner ℝ (H (θs + s • (t • v)) x) v
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' s) s := by
      intro s hs
      have hg_at : DifferentiableAt ℝ (fun θ => g θ x) (θs + s • (t • v)) :=
        ((hg_diff x).differentiable (by simp)) (θs + s • (t • v))
      have hF := hg_at.hasFDerivAt
      have hsmul : HasDerivAt (fun s : ℝ => s • (t • v)) (t • v) s := by
        simpa using (hasDerivAt_id s).smul_const (t • v)
      have hA : HasDerivAt (fun s : ℝ => θs + s • (t • v)) (t • v) s := by
        simpa only [Pi.add_apply, zero_add] using
          (hasDerivAt_const s θs).add hsmul
      have hcomp := hF.comp_hasDerivAt s hA
      have hval : (fderiv ℝ (fun θ => g θ x) (θs + s • (t • v))) (t • v)
          = f' s := by
        rw [hg_grad, real_inner_smul_right]
      simpa [f, Function.comp_apply, hval] using hcomp
    have hcont : Continuous f' := by
      have hcont_fd : Continuous fun p : Vec d × Vec d =>
          (fderiv ℝ (fun θ => g θ x) p.1) p.2 :=
        (hg_diff x).continuous_fderiv_apply (by simp)
      have hpair : Continuous fun s : ℝ => (θs + s • (t • v), t • v) := by
        exact (continuous_const.add (continuous_id.smul continuous_const)).prodMk
          continuous_const
      have h1 : Continuous fun s : ℝ =>
          (fderiv ℝ (fun θ => g θ x) (θs + s • (t • v))) (t • v) :=
        hcont_fd.comp hpair
      have hfun : (fun s : ℝ =>
          (fderiv ℝ (fun θ => g θ x) (θs + s • (t • v))) (t • v)) = f' := by
        funext s
        simp [f', hg_grad, real_inner_smul_right]
      rw [hfun] at h1
      exact h1
    have hInt : IntervalIntegrable f' volume 0 1 := hcont.intervalIntegrable 0 1
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt
    simpa [f, f', intervalIntegral.integral_const_mul] using hfund.symm
  have h_inner_zero : ∀ v : Vec d, inner ℝ (m θs) v = 0 := by
    intro v
    have h_inner_int : ∀ θ : Vec d,
        Integrable (fun x => inner ℝ (H θ x) v) ν := by
      intro θ
      have h := (innerSL ℝ v).integrable_comp (hH_int θ)
      simpa [innerSL_apply, real_inner_comm] using h
    have h_inner_integral : ∀ θ : Vec d,
        ∫ x, inner ℝ (H θ x) v ∂ν = inner ℝ (m θ) v := by
      intro θ
      have h := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) (hH_int θ)
      simpa [innerSL_apply, real_inner_comm] using h
    have hswap : ∀ t : ℝ,
        ∫ x, (∫ s in (0 : ℝ)..1,
            inner ℝ (H (θs + s • (t • v)) x) v) ∂ν
          = ∫ s in (0 : ℝ)..1,
              inner ℝ (m (θs + s • (t • v))) v := by
      intro t
      let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
      let G : ℝ → 𝒳 → ℝ := fun s x =>
        inner ℝ (H (θs + s • (t • v)) x) v
      have hmeas_coord : Measurable fun z : ℝ × 𝒳 =>
          (θs + z.1 • (t • v), z.2) := by
        have hfirst : Measurable fun z : ℝ × 𝒳 => θs + z.1 • (t • v) :=
          (continuous_const.add (continuous_id.smul continuous_const)).measurable.comp
            measurable_fst
        exact hfirst.prodMk measurable_snd
      have hmeas_Gpair : Measurable (Function.uncurry G) := by
        have hHcomp : Measurable fun z : ℝ × 𝒳 =>
            H (θs + z.1 • (t • v)) z.2 := hH_meas.comp hmeas_coord
        have hcont_in : Continuous fun w : Vec d => inner ℝ w v :=
          continuous_id.inner continuous_const
        exact hcont_in.measurable.comp hHcomp
      have hmeas_norm : Measurable fun z : ℝ × 𝒳 =>
          ‖Function.uncurry G z‖ₑ := by
        have hcont_enorm : Continuous fun r : ℝ => ‖r‖ₑ := continuous_enorm
        exact hcont_enorm.measurable.comp hmeas_Gpair
      let A : ℝ := ∫ x, ‖H θs x‖ ∂ν
      let C : ℝ := ‖v‖ * (A + L * |t| * ‖v‖)
      have hbound_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          ∫⁻ x, ‖G s x‖ₑ ∂ν ≤ ENNReal.ofReal C := by
        intro s hs
        let θ : Vec d := θs + s • (t • v)
        have hθint : Integrable (fun x => inner ℝ (H θ x) v) ν :=
          h_inner_int θ
        have hθnorm_int : Integrable (fun x => ‖H θ x‖) ν :=
          (hH_int θ).norm
        have hinner_norm_int : Integrable (fun x => ‖inner ℝ (H θ x) v‖) ν :=
          hθint.norm
        have hle_ae : ∀ᵐ x ∂ν,
            ‖inner ℝ (H θ x) v‖ ≤ ‖v‖ * ‖H θ x‖ := by
          filter_upwards with x
          calc
            ‖inner ℝ (H θ x) v‖ ≤ ‖H θ x‖ * ‖v‖ :=
              norm_inner_le_norm _ _
            _ = ‖v‖ * ‖H θ x‖ := mul_comm _ _
        have hprod_int : Integrable (fun x => ‖v‖ * ‖H θ x‖) ν :=
          hθnorm_int.const_mul ‖v‖
        have hint_le : ∫ x, ‖inner ℝ (H θ x) v‖ ∂ν
            ≤ ‖v‖ * ∫ x, ‖H θ x‖ ∂ν := by
          calc
            ∫ x, ‖inner ℝ (H θ x) v‖ ∂ν
                ≤ ∫ x, ‖v‖ * ‖H θ x‖ ∂ν :=
                  MeasureTheory.integral_mono_ae hinner_norm_int hprod_int hle_ae
            _ = ‖v‖ * ∫ x, ‖H θ x‖ ∂ν :=
              MeasureTheory.integral_const_mul ‖v‖ _
        have htri_ae : ∀ᵐ x ∂ν,
            ‖H θ x‖ ≤ ‖H θs x‖ + ‖H θ x - H θs x‖ := by
          filter_upwards with x
          simpa using norm_add_le (H θs x) (H θ x - H θs x)
        have hdiffnorm_int : Integrable
            (fun x => ‖H θ x - H θs x‖) ν :=
          ((hH_int θ).sub (hH_int θs)).norm
        have hHθsnorm_int : Integrable (fun x => ‖H θs x‖) ν :=
          (hH_int θs).norm
        have hsum_int : Integrable
            (fun x => ‖H θs x‖ + ‖H θ x - H θs x‖) ν :=
          hHθsnorm_int.add hdiffnorm_int
        have htri_int : ∫ x, ‖H θ x‖ ∂ν
            ≤ (∫ x, ‖H θs x‖ ∂ν) + ∫ x, ‖H θ x - H θs x‖ ∂ν := by
          calc
            ∫ x, ‖H θ x‖ ∂ν
                ≤ ∫ x, (‖H θs x‖ + ‖H θ x - H θs x‖) ∂ν :=
                  MeasureTheory.integral_mono_ae hθnorm_int hsum_int htri_ae
            _ = (∫ x, ‖H θs x‖ ∂ν) + ∫ x, ‖H θ x - H θs x‖ ∂ν :=
              MeasureTheory.integral_add hHθsnorm_int hdiffnorm_int
        have hθdiff : θ - θs = s • (t • v) := by
          simp [θ]
        have hθdiff_norm : ‖θ - θs‖ ≤ |t| * ‖v‖ := by
          simp only [hθdiff, norm_smul, Real.norm_eq_abs]
          have hsabs : |s| ≤ 1 := by
            rw [abs_of_pos hs.1]
            exact hs.2
          have htv_nonneg : 0 ≤ |t| * ‖v‖ :=
            mul_nonneg (abs_nonneg t) (norm_nonneg v)
          calc
            |s| * (|t| * ‖v‖) ≤ 1 * (|t| * ‖v‖) :=
              mul_le_mul_of_nonneg_right hsabs htv_nonneg
            _ = |t| * ‖v‖ := one_mul _
        have hHθ_bound : ∫ x, ‖H θ x‖ ∂ν ≤ A + L * |t| * ‖v‖ := by
          calc
            ∫ x, ‖H θ x‖ ∂ν
                ≤ A + ∫ x, ‖H θ x - H θs x‖ ∂ν := by
                  simpa [A] using htri_int
            _ ≤ A + L * ‖θ - θs‖ := by
              linarith [h_lip_l1 θ θs]
            _ ≤ A + L * (|t| * ‖v‖) := by
              have h := mul_le_mul_of_nonneg_left hθdiff_norm (le_of_lt hL_pos)
              linarith
            _ = A + L * |t| * ‖v‖ := by ring
        have habs_le : ∫ x, ‖inner ℝ (H θ x) v‖ ∂ν ≤ C := by
          calc
            ∫ x, ‖inner ℝ (H θ x) v‖ ∂ν
                ≤ ‖v‖ * ∫ x, ‖H θ x‖ ∂ν := hint_le
            _ ≤ ‖v‖ * (A + L * |t| * ‖v‖) :=
              mul_le_mul_of_nonneg_left hHθ_bound (norm_nonneg v)
            _ = C := rfl
        have h_ofReal_norm : ENNReal.ofReal
              (∫ x, ‖inner ℝ (H θ x) v‖ ∂ν)
            = ∫⁻ x, ‖G s x‖ₑ ∂ν := by
          rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hinner_norm_int
            (Filter.Eventually.of_forall fun x => norm_nonneg _)]
          congr 1
          ext x
          exact ofReal_norm (inner ℝ (H θ x) v)
        rw [← h_ofReal_norm]
        exact ENNReal.ofReal_le_ofReal habs_le
      have hprod_fin : ∫⁻ z : ℝ × 𝒳,
            ‖Function.uncurry G z‖ₑ ∂(μ.prod ν) < ⊤ := by
        calc
          ∫⁻ z : ℝ × 𝒳, ‖Function.uncurry G z‖ₑ ∂(μ.prod ν)
              = ∫⁻ s, ∫⁻ x, ‖G s x‖ₑ ∂ν ∂μ :=
                MeasureTheory.lintegral_prod
                  (fun z : ℝ × 𝒳 => ‖Function.uncurry G z‖ₑ)
                  hmeas_norm.aemeasurable
          _ ≤ ∫⁻ s, ENNReal.ofReal C ∂μ := by
                refine MeasureTheory.lintegral_mono_ae ?_
                filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc]
                  with s hs
                exact hbound_s s hs
          _ = ENNReal.ofReal C * μ Set.univ :=
                MeasureTheory.lintegral_const _
          _ < ⊤ := by
                have hμ : μ Set.univ = 1 := by
                  simp [μ, Real.volume_Ioc]
                rw [hμ, mul_one]
                exact ENNReal.ofReal_lt_top
      have hG_int : Integrable (Function.uncurry G) (μ.prod ν) :=
        ⟨hmeas_Gpair.aestronglyMeasurable, hprod_fin⟩
      have hswap_meas := MeasureTheory.integral_integral_swap hG_int
      calc
        ∫ x, (∫ s in (0 : ℝ)..1, G s x) ∂ν
            = ∫ x, (∫ s, G s x ∂μ) ∂ν := by
                simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
                rfl
        _ = ∫ s, (∫ x, G s x ∂ν) ∂μ := hswap_meas.symm
        _ = ∫ s in (0 : ℝ)..1, (∫ x, G s x ∂ν) := by
              rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
        _ = ∫ s in (0 : ℝ)..1,
              inner ℝ (m (θs + s • (t • v))) v := by
              change (∫ s in (0 : ℝ)..1,
                  (∫ x, inner ℝ (H (θs + s • (t • v)) x) v ∂ν))
                = ∫ s in (0 : ℝ)..1,
                  inner ℝ (m (θs + s • (t • v))) v
              simp_rw [h_inner_integral]
    have hquot : ∀ t : ℝ,
        (∫ x, g (θs + t • v) x ∂ν) - ∫ x, g θs x ∂ν
          = t * ∫ s in (0 : ℝ)..1,
              inner ℝ (m (θs + s • (t • v))) v := by
      intro t
      calc
        (∫ x, g (θs + t • v) x ∂ν) - ∫ x, g θs x ∂ν
            = ∫ x, (g (θs + t • v) x - g θs x) ∂ν := by
                rw [MeasureTheory.integral_sub (hg_int _) (hg_int θs)]
        _ = ∫ x, t * (∫ s in (0 : ℝ)..1,
              inner ℝ (H (θs + s • (t • v)) x) v) ∂ν := by
                simp_rw [h_seg v t]
        _ = t * ∫ x, (∫ s in (0 : ℝ)..1,
              inner ℝ (H (θs + s • (t • v)) x) v) ∂ν :=
                MeasureTheory.integral_const_mul t _
        _ = t * ∫ s in (0 : ℝ)..1,
              inner ℝ (m (θs + s • (t • v))) v := by
                rw [hswap t]
    let K : ℝ := L * ‖v‖ ^ 2
    have hK_nonneg : 0 ≤ K := by
      dsimp [K]
      positivity
    have hQ_bound : ∀ t : ℝ,
        |(∫ s in (0 : ℝ)..1,
            inner ℝ (m (θs + s • (t • v))) v) - inner ℝ (m θs) v|
          ≤ K * |t| := by
      intro t
      have hcont_m : Continuous fun s : ℝ => m (θs + s • (t • v)) :=
        hm_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hcont1 : Continuous fun s : ℝ =>
          inner ℝ (m (θs + s • (t • v))) v :=
        (continuous_id.inner continuous_const).comp hcont_m
      have hint1 : IntervalIntegrable
          (fun s : ℝ => inner ℝ (m (θs + s • (t • v))) v) volume 0 1 :=
        hcont1.intervalIntegrable 0 1
      have hint0 : IntervalIntegrable
          (fun _ : ℝ => inner ℝ (m θs) v) volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      have hint_const : (∫ s in (0 : ℝ)..1, inner ℝ (m θs) v)
          = inner ℝ (m θs) v := by
        simp
      have hsub_int :
          (∫ s in (0 : ℝ)..1,
              inner ℝ (m (θs + s • (t • v))) v) - inner ℝ (m θs) v
            = ∫ s in (0 : ℝ)..1,
                (inner ℝ (m (θs + s • (t • v))) v
                  - inner ℝ (m θs) v) := by
        have htmp := (intervalIntegral.integral_sub hint1 hint0).symm
        simpa [hint_const] using htmp
      rw [hsub_int]
      have hpoint : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
          ‖inner ℝ (m (θs + s • (t • v))) v - inner ℝ (m θs) v‖
            ≤ K * |t| := by
        intro s hs
        have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa using hs
        have htheta_norm :
            ‖(θs + s • (t • v)) - θs‖ ≤ |t| * ‖v‖ := by
          have hd : (θs + s • (t • v)) - θs = s • (t • v) := by
            abel
          rw [hd]
          simp only [norm_smul, Real.norm_eq_abs]
          have hsabs : |s| ≤ 1 := by
            rw [abs_of_pos hs'.1]
            exact hs'.2
          have htv_nonneg : 0 ≤ |t| * ‖v‖ :=
            mul_nonneg (abs_nonneg t) (norm_nonneg v)
          calc
            |s| * (|t| * ‖v‖) ≤ 1 * (|t| * ‖v‖) :=
              mul_le_mul_of_nonneg_right hsabs htv_nonneg
            _ = |t| * ‖v‖ := one_mul _
        calc
          ‖inner ℝ (m (θs + s • (t • v))) v - inner ℝ (m θs) v‖
              = ‖inner ℝ (m (θs + s • (t • v)) - m θs) v‖ := by
                  rw [← inner_sub_left]
          _ ≤ ‖m (θs + s • (t • v)) - m θs‖ * ‖v‖ :=
                norm_inner_le_norm _ _
          _ ≤ (L * ‖(θs + s • (t • v)) - θs‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (hm_lip _ _) (norm_nonneg v)
          _ ≤ (L * (|t| * ‖v‖)) * ‖v‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left htheta_norm (le_of_lt hL_pos))
                  (norm_nonneg v)
          _ = K * |t| := by
                dsimp [K]
                ring
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s : ℝ =>
          inner ℝ (m (θs + s • (t • v))) v - inner ℝ (m θs) v)
        (a := (0 : ℝ)) (b := 1) (C := K * |t|) hpoint
      have hnorm' : ‖∫ s in (0 : ℝ)..1,
          (inner ℝ (m (θs + s • (t • v))) v
            - inner ℝ (m θs) v)‖ ≤ K * |t| := by
        simpa using hnorm
      simpa [Real.norm_eq_abs] using hnorm'
    let I : ℝ := inner ℝ (m θs) v
    let J : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1,
      inner ℝ (m (θs + s • (t • v))) v
    have hmin_pos : ∀ t : ℝ, 0 < t → 0 ≤ J t := by
      intro t ht
      have hdiff : 0 ≤ (∫ x, g (θs + t • v) x ∂ν) - ∫ x, g θs x ∂ν :=
        sub_nonneg.mpr (hθs_min (θs + t • v))
      rw [hquot t] at hdiff
      dsimp [J]
      by_contra hneg
      push_neg at hneg
      have hprod_neg : t * (∫ s in (0 : ℝ)..1,
          inner ℝ (m (θs + s • (t • v))) v) < 0 :=
        mul_neg_of_pos_of_neg ht hneg
      linarith
    have hmin_neg : ∀ t : ℝ, t < 0 → J t ≤ 0 := by
      intro t ht
      have hdiff : 0 ≤ (∫ x, g (θs + t • v) x ∂ν) - ∫ x, g θs x ∂ν :=
        sub_nonneg.mpr (hθs_min (θs + t • v))
      rw [hquot t] at hdiff
      dsimp [J]
      by_contra hposneg
      push_neg at hposneg
      have hprod_neg : t * (∫ s in (0 : ℝ)..1,
          inner ℝ (m (θs + s • (t • v))) v) < 0 :=
        mul_neg_of_neg_of_pos ht hposneg
      linarith
    have hI_not_pos : ¬ 0 < I := by
      intro hIpos
      have hK1 : 0 < K + 1 := by linarith
      let ε : ℝ := I / (2 * (K + 1))
      have hden : 0 < 2 * (K + 1) := by positivity
      have hεpos : 0 < ε := div_pos hIpos hden
      have hKε_lt : K * ε < I := by
        have hval : K * ε = (K * I) / (2 * (K + 1)) := by
          dsimp [ε]
          ring
        rw [hval]
        exact (div_lt_iff₀ hden).mpr (by
          have hKI_nonneg : 0 ≤ K * I :=
            mul_nonneg hK_nonneg (le_of_lt hIpos)
          nlinarith)
      let t : ℝ := -ε
      have ht : t < 0 := by dsimp [t]; linarith
      have hJnonpos : J t ≤ 0 := hmin_neg t ht
      have hQ := hQ_bound t
      change |J t - I| ≤ K * |t| at hQ
      have habs_le : |J t - I| ≤ K * ε := by
        have hQ' : |J (-ε) - I| ≤ K * |ε| := by simpa [t] using hQ
        simpa [abs_of_pos hεpos] using hQ'
      have habs_lt : |J t - I| < I := lt_of_le_of_lt habs_le hKε_lt
      have hJpos : 0 < J t := by
        have h := (abs_lt.mp habs_lt).1
        linarith
      linarith
    have hI_not_neg : ¬ I < 0 := by
      intro hIneg
      have hK1 : 0 < K + 1 := by linarith
      let ε : ℝ := (-I) / (2 * (K + 1))
      have hden : 0 < 2 * (K + 1) := by positivity
      have hnegIpos : 0 < -I := by linarith
      have hεpos : 0 < ε := div_pos hnegIpos hden
      have hKε_lt : K * ε < -I := by
        have hval : K * ε = (K * (-I)) / (2 * (K + 1)) := by
          dsimp [ε]
          ring
        rw [hval]
        exact (div_lt_iff₀ hden).mpr (by
          have hKI_nonneg : 0 ≤ K * (-I) :=
            mul_nonneg hK_nonneg (le_of_lt hnegIpos)
          nlinarith)
      let t : ℝ := ε
      have ht : 0 < t := hεpos
      have hJnonneg : 0 ≤ J t := hmin_pos t ht
      have hQ := hQ_bound t
      change |J t - I| ≤ K * |t| at hQ
      have habs_le : |J t - I| ≤ K * ε := by
        simpa [t, abs_of_pos hεpos] using hQ
      have habs_lt : |J t - I| < -I := lt_of_le_of_lt habs_le hKε_lt
      have hJneg : J t < 0 := by
        have h := (abs_lt.mp habs_lt).2
        linarith
      linarith
    have hI0 : I = 0 :=
      le_antisymm (le_of_not_gt hI_not_pos) (le_of_not_gt hI_not_neg)
    simpa [I] using hI0
  have hm_zero : m θs = 0 :=
    inner_self_eq_zero.mp (h_inner_zero (m θs))
  simpa [m, meanGrad] using hm_zero
  /- @proof-region region.target-node.session.8a46cf877b8e0373 end -/

end Statlib.Imported

