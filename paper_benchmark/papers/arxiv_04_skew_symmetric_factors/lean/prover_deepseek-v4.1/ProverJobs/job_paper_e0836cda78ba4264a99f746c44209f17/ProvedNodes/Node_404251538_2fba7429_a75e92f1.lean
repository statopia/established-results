import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem analytic_on_upper_half_plane_stieltjes_integral_2fba7429 : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    AnalyticOn ℂ
      (fun z : ℂ => ∫ t : ℝ, (((t : ℂ) - z)⁻¹) ∂μ)
      {z : ℂ | 0 < z.im} := by
  /- @proof-region region.target-node.session.32bf1076d40a574d begin -/
  intro μ _
  have hopen : IsOpen {z : ℂ | 0 < z.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  rw [Complex.analyticOn_iff_differentiableOn hopen]
  intro z₀ hz₀
  have hz₀im : 0 < z₀.im := hz₀
  let f : ℂ → ℂ := fun z => ∫ t : ℝ, (((t : ℂ) - z)⁻¹) ∂μ
  change DifferentiableWithinAt ℂ f {z : ℂ | 0 < z.im} z₀
  let F : ℂ → ℝ → ℂ := fun z t =>
    (z - z₀)⁻¹ * (((t : ℂ) - z)⁻¹ - (((t : ℂ) - z₀)⁻¹))
  have hball_im : ∀ z ∈ Metric.ball z₀ (z₀.im / 2), z₀.im / 2 < z.im := by
    intro z hz
    have hn : ‖z - z₀‖ < z₀.im / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa using Complex.abs_im_le_norm (z - z₀)
    have hlt : |z.im - z₀.im| < z₀.im / 2 := lt_of_le_of_lt him hn
    have hgt : -(z₀.im / 2) < z.im - z₀.im := (abs_lt.mp hlt).1
    linarith
  have hden_lower : ∀ z ∈ Metric.ball z₀ (z₀.im / 2), ∀ t : ℝ,
      z₀.im / 2 ≤ ‖(t : ℂ) - z‖ := by
    intro z hz t
    have hzim := hball_im z hz
    have hzpos : 0 < z.im := by linarith [half_pos hz₀im]
    have hle : |((t : ℂ) - z).im| ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
    have him : ((t : ℂ) - z).im = -z.im := by simp
    rw [him, abs_neg, abs_of_pos hzpos] at hle
    linarith
  have hden_lower₀ : ∀ t : ℝ, z₀.im ≤ ‖(t : ℂ) - z₀‖ := by
    intro t
    have hle : |((t : ℂ) - z₀).im| ≤ ‖(t : ℂ) - z₀‖ := Complex.abs_im_le_norm _
    have him : ((t : ℂ) - z₀).im = -z₀.im := by simp
    simpa [him, abs_neg, abs_of_pos hz₀im] using hle
  have hbase_int : ∀ z ∈ Metric.ball z₀ (z₀.im / 2),
      Integrable (fun t : ℝ => (((t : ℂ) - z)⁻¹)) μ := by
    intro z hz
    refine MeasureTheory.Integrable.of_bound ?_ (2 / z₀.im) ?_
    · have hcont : Continuous (fun t : ℝ => (((t : ℂ) - z)⁻¹)) := by
        apply Continuous.inv₀
        · continuity
        · intro t ht
          have hzpos : 0 < z.im := by
            linarith [hball_im z hz, half_pos hz₀im]
          have hzero : ((t : ℂ) - z).im = 0 := by simp [ht]
          simp at hzero
          linarith
      exact hcont.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_inv]
      have hle := hden_lower z hz t
      have h0 : 0 < z₀.im / 2 := half_pos hz₀im
      have hdenpos : 0 < ‖(t : ℂ) - z‖ := lt_of_lt_of_le h0 hle
      have hinv : ‖(t : ℂ) - z‖⁻¹ ≤ (z₀.im / 2)⁻¹ := by
        field_simp [hdenpos.ne', h0.ne']
        linarith
      have h_eq : (z₀.im / 2)⁻¹ = 2 / z₀.im := by field_simp
      simpa [h_eq] using hinv
  have hint_eq : ∀ z ∈ Metric.ball z₀ (z₀.im / 2), z ≠ z₀ →
      slope f z₀ z = ∫ t : ℝ, F z t ∂μ := by
    intro z hzb hzne
    have hzint := hbase_int z hzb
    have hz0int := hbase_int z₀ (Metric.mem_ball_self (half_pos hz₀im))
    dsimp [slope, f, F]
    rw [← MeasureTheory.integral_sub hzint hz0int]
    change (z - z₀)⁻¹ • (∫ a : ℝ, (↑a - z)⁻¹ - (↑a - z₀)⁻¹ ∂μ) =
      ∫ t : ℝ, (z - z₀)⁻¹ * ((↑t - z)⁻¹ - (↑t - z₀)⁻¹) ∂μ
    rw [← MeasureTheory.integral_smul]
    congr 1
  have hF_eq : ∀ z : ℂ, 0 < z.im → z ≠ z₀ → ∀ t : ℝ,
      F z t = (((t : ℂ) - z) * ((t : ℂ) - z₀))⁻¹ := by
    intro z hzpos hzne t
    have h1 : (t : ℂ) - z ≠ 0 := by
      intro h
      have him : ((t : ℂ) - z).im = 0 := by simp [h]
      simp at him
      linarith
    have h2 : (t : ℂ) - z₀ ≠ 0 := by
      intro h
      have him : ((t : ℂ) - z₀).im = 0 := by simp [h]
      simp at him
      linarith
    have h3 : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    dsimp [F]
    field_simp [h1, h2, h3]
    ring
  have hinv_half : ∀ {x : ℝ}, z₀.im / 2 ≤ x → x⁻¹ ≤ 2 / z₀.im := by
    intro x hx
    have h0 : 0 < z₀.im / 2 := half_pos hz₀im
    have hxpos : 0 < x := lt_of_lt_of_le h0 hx
    field_simp [hxpos.ne', hz₀im.ne']
    linarith
  have hinv_full : ∀ {x : ℝ}, z₀.im ≤ x → x⁻¹ ≤ 1 / z₀.im := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hz₀im hx
    field_simp [hxpos.ne', hz₀im.ne']
    linarith
  have hball_ev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∈ Metric.ball z₀ (z₀.im / 2) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (half_pos hz₀im))
  have hne_ev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ≠ z₀ := by
    simpa using (self_mem_nhdsWithin (a := z₀) (s := {z₀}ᶜ))
  have hmeas : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, AEStronglyMeasurable (F z) μ := by
    filter_upwards [hball_ev] with z hzb
    have hcont : Continuous (fun t : ℝ => F z t) := by
      dsimp [F]
      apply Continuous.mul continuous_const
      apply Continuous.sub
      · apply Continuous.inv₀
        · continuity
        · intro t ht
          have hzpos : 0 < z.im := by
            linarith [hball_im z hzb, half_pos hz₀im]
          have him : ((t : ℂ) - z).im = 0 := by simp [ht]
          simp at him
          linarith
      · apply Continuous.inv₀
        · continuity
        · intro t ht
          have him : ((t : ℂ) - z₀).im = 0 := by simp [ht]
          simp at him
          linarith
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ,
      ∀ᵐ t : ℝ ∂μ, ‖F z t‖ ≤ 2 / z₀.im ^ 2 := by
    filter_upwards [hball_ev, hne_ev] with z hzb hzne
    have hzpos : 0 < z.im := by
      linarith [hball_im z hzb, half_pos hz₀im]
    filter_upwards with t
    rw [hF_eq z hzpos hzne t, norm_inv, norm_mul, mul_inv]
    have ha_inv : ‖(t : ℂ) - z‖⁻¹ ≤ 2 / z₀.im := hinv_half (hden_lower z hzb t)
    have hb_inv : ‖(t : ℂ) - z₀‖⁻¹ ≤ 1 / z₀.im := hinv_full (hden_lower₀ t)
    have hprod : ‖(t : ℂ) - z‖⁻¹ * ‖(t : ℂ) - z₀‖⁻¹ ≤
        (2 / z₀.im) * (1 / z₀.im) := by
      gcongr
    calc
      ‖(t : ℂ) - z‖⁻¹ * ‖(t : ℂ) - z₀‖⁻¹ ≤ (2 / z₀.im) * (1 / z₀.im) := hprod
      _ = 2 / z₀.im ^ 2 := by ring
  have hdct : Tendsto (fun z : ℂ => ∫ t : ℝ, F z t ∂μ)
      (nhdsWithin z₀ {z₀}ᶜ)
      (nhds (∫ t : ℝ, (((t : ℂ) - z₀) * ((t : ℂ) - z₀))⁻¹ ∂μ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := nhdsWithin z₀ {z₀}ᶜ) (F := F)
      (f := fun t : ℝ => (((t : ℂ) - z₀) * ((t : ℂ) - z₀))⁻¹)
      (bound := fun _ : ℝ => 2 / z₀.im ^ 2) hmeas hbound ?_ ?_
    · exact MeasureTheory.integrable_const _
    · filter_upwards with t
      have htne : (t : ℂ) - z₀ ≠ 0 := by
        intro h
        have him : ((t : ℂ) - z₀).im = 0 := by simp [h]
        simp at him
        linarith
      have hcont : ContinuousAt
          (fun z : ℂ => (((t : ℂ) - z) * ((t : ℂ) - z₀))⁻¹) z₀ := by
        apply ContinuousAt.inv₀
        · exact (continuousAt_const.sub continuousAt_id).mul continuousAt_const
        · exact mul_ne_zero htne htne
      have htend : Tendsto
          (fun z : ℂ => (((t : ℂ) - z) * ((t : ℂ) - z₀))⁻¹)
          (nhdsWithin z₀ {z₀}ᶜ)
          (nhds ((((t : ℂ) - z₀) * ((t : ℂ) - z₀))⁻¹)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have heq :
          (fun z : ℂ => (((t : ℂ) - z) * ((t : ℂ) - z₀))⁻¹) =ᶠ[nhdsWithin z₀ {z₀}ᶜ]
          (fun z : ℂ => F z t) := by
        filter_upwards [hball_ev, hne_ev] with z hzb hzne
        have hzpos : 0 < z.im := by
          linarith [hball_im z hzb, half_pos hz₀im]
        exact (hF_eq z hzpos hzne t).symm
      exact htend.congr' heq
  have hlim : Tendsto (slope f z₀) (nhdsWithin z₀ {z₀}ᶜ)
      (nhds (∫ t : ℝ, (((t : ℂ) - z₀) * ((t : ℂ) - z₀))⁻¹ ∂μ)) := by
    refine hdct.congr' ?_
    have hball : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∈ Metric.ball z₀ (z₀.im / 2) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (half_pos hz₀im))
    have hne : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ≠ z₀ := by
      simpa using (self_mem_nhdsWithin (a := z₀) (s := {z₀}ᶜ))
    filter_upwards [hball, hne] with z hzb hzn
    exact (hint_eq z hzb hzn).symm
  have hder : HasDerivAt f
      (∫ t : ℝ, (((t : ℂ) - z₀) * ((t : ℂ) - z₀))⁻¹ ∂μ) z₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    exact hlim
  exact hder.differentiableAt.differentiableWithinAt
  /- @proof-region region.target-node.session.32bf1076d40a574d end -/

end Statlib.Imported

