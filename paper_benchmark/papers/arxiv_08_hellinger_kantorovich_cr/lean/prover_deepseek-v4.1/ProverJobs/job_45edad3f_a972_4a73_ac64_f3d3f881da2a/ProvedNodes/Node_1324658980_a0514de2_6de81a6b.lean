import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1497961945_09022fe5_f649d8bf
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1816356564_784cddc4_0ca53cf7
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2541570399_95780615_897a561e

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
theorem product_weak_equation_to_locally_lipschitz_a0514de2 : ∀ {d n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace d))
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (μ t))
    (ψ ψtilde : ℝ → DataSpace d → ℝ)
    (hreg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (ψtilde t) ∧ ψ t =ᵐ[μ t] ψtilde t)
    (h1 : ∃ g : ℝ → ℝ,
      AEMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧
      Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∫⁻ x : DataSpace d,
          ENNReal.ofReal
            (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x)
          ∂(μ t)) ≤ ENNReal.ofReal (g t))
    (h2 : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval
          (fun t : ℝ => ∫ x : DataSpace d, f x ∂(μ t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ x : DataSpace d, f x ∂(μ s))
          ((1 - lam) * (∫ x : DataSpace d,
              gradInner f (ψtilde t) x ∂(μ t)) +
           lam * (∫ x : DataSpace d,
              f x * ψ t x ∂(μ t))) t)
    (F : (Fin n → DataSpace d) → ℝ)
    (hF_lip : LocallyLipschitz F)
    (hF_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable F (Measure.pi (fun _ : Fin n => μ t)))
    (hF2_meas : AEMeasurable
      (fun t : ℝ => ∫⁻ z : Fin n → DataSpace d,
        ENNReal.ofReal ((F z) ^ 2)
        ∂(Measure.pi (fun _ : Fin n => μ t)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hF2_int : (∫⁻ t : ℝ,
        (∫⁻ z : Fin n → DataSpace d,
          ENNReal.ofReal ((F z) ^ 2)
          ∂(Measure.pi (fun _ : Fin n => μ t)))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤)
    (hgrad_meas : AEMeasurable
      (fun t : ℝ => ∫⁻ z : Fin n → DataSpace d,
        ENNReal.ofReal
          (∑ i : Fin n, ∑ a : Fin d,
            (pderiv (fun y : DataSpace d =>
                F (Function.update z i y)) (z i) a) ^ 2)
        ∂(Measure.pi (fun _ : Fin n => μ t)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgrad_int : (∫⁻ t : ℝ,
        (∫⁻ z : Fin n → DataSpace d,
          ENNReal.ofReal
            (∑ i : Fin n, ∑ a : Fin d,
              (pderiv (fun y : DataSpace d =>
                  F (Function.update z i y)) (z i) a) ^ 2)
          ∂(Measure.pi (fun _ : Fin n => μ t)))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤),
    AbsolutelyContinuousOnInterval
        (fun t : ℝ => ∫ z : Fin n → DataSpace d, F z
          ∂(Measure.pi (fun _ : Fin n => μ t))) 0 1 ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasDerivAt
        (fun s : ℝ => ∫ z : Fin n → DataSpace d, F z
          ∂(Measure.pi (fun _ : Fin n => μ s)))
        ((1 - lam) *
            (∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d =>
                    F (Function.update z i y)) (ψtilde t) (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t))) +
          lam *
            (∫ z : Fin n → DataSpace d,
              F z * (∑ i : Fin n, ψ t (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t)))) t := by
  /- @proof-region region.target-node.session.6ad8ddc0faf1f68e begin -/
  intro d n hn lam hlam0 hlam1 μ hμ ψ ψtilde hreg h1 h2 F hF_lip hF_int hF2_meas hF2_int hgrad_meas hgrad_int
  obtain ⟨g, hg_meas, hg_nonneg, hg_int, hg_bound⟩ := h1
  have h_energy : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (fun x : DataSpace d =>
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t) ∧
      (∫ x : DataSpace d,
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) ≤ g t := by
    filter_upwards [hreg, hg_bound, MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hregt hbound ht
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    have hpd_meas : ∀ a : Fin d, Measurable (fun x : DataSpace d => pderiv (ψtilde t) x a) := by
      intro a
      exact measurable_fderiv_apply_const ℝ (ψtilde t) (Pi.single a (1 : ℝ))
    have hmeasGrad : AEMeasurable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) := by
      unfold gradSq
      refine (Finset.measurable_sum Finset.univ ?_).aemeasurable
      intro a _
      simpa [sq] using (hpd_meas a).mul (hpd_meas a)
    have hcont : Continuous (ψtilde t) := hregt.1.continuous
    have hmeasSq : AEMeasurable (fun x : DataSpace d => (ψtilde t x) ^ 2) (μ t) := by
      have hm : Measurable (ψtilde t) := hcont.measurable
      simpa [pow_two] using (hm.mul hm).aemeasurable
    have hmeas_h : AEMeasurable (fun x : DataSpace d =>
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t) := by
      have h1 : AEMeasurable (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) :=
        hmeasSq.const_mul lam
      have h2 : AEMeasurable (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) :=
        hmeasGrad.const_mul (1 - lam)
      exact h1.add h2
    have hnonneg : ∀ x : DataSpace d, 0 ≤
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x := by
      intro x
      have hgs : 0 ≤ gradSq (ψtilde t) x := by
        unfold gradSq
        exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
      have h1' : 0 ≤ lam * (ψtilde t x) ^ 2 := mul_nonneg hlam0 (sq_nonneg _)
      have h2' : 0 ≤ (1 - lam) * gradSq (ψtilde t) x := mul_nonneg (by linarith) hgs
      linarith
    have hstrong : AEStronglyMeasurable (fun x : DataSpace d =>
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t) :=
      hmeas_h.aestronglyMeasurable
    have hfin : ∫⁻ x : DataSpace d, ENNReal.ofReal
        (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t) < ⊤ :=
      lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
    have hHasFinite : HasFiniteIntegral (fun x : DataSpace d =>
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t) := by
      rw [hasFiniteIntegral_iff_norm]
      refine lt_of_eq_of_lt ?_ hfin
      congr 1
      funext x
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
    have hInt : Integrable (fun x : DataSpace d =>
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t) :=
      ⟨hstrong, hHasFinite⟩
    refine ⟨hInt, ?_⟩
    have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall hnonneg)
    have hle : ENNReal.ofReal (∫ x : DataSpace d,
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) ≤ ENNReal.ofReal (g t) := by
      rw [hEq]
      exact hbound
    exact (ENNReal.ofReal_le_ofReal_iff (hg_nonneg t ht)).mp hle
  have hsmooth : ∀ G : (Fin n → DataSpace d) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → HasCompactSupport G →
      AbsolutelyContinuousOnInterval
          (fun t : ℝ => ∫ z : Fin n → DataSpace d, G z
            ∂(Measure.pi (fun _ : Fin n => μ t))) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        HasDerivAt
          (fun s : ℝ => ∫ z : Fin n → DataSpace d, G z
            ∂(Measure.pi (fun _ : Fin n => μ s)))
          ((1 - lam) *
              (∫ z : Fin n → DataSpace d,
                (∑ i : Fin n,
                  gradInner (fun y : DataSpace d =>
                      G (Function.update z i y)) (ψtilde t) (z i))
                ∂(Measure.pi (fun _ : Fin n => μ t))) +
            lam *
              (∫ z : Fin n → DataSpace d,
                G z * (∑ i : Fin n, ψ t (z i))
                ∂(Measure.pi (fun _ : Fin n => μ t)))) t := by
    intro G hGdiff hGsupp
    exact product_weak_equation_smooth_compact_support_09022fe5 d n hn lam hlam0 hlam1 μ hμ ψ ψtilde hreg g hg_nonneg hg_meas hg_int h_energy h2 G ⟨hGdiff, hGsupp⟩
  let bump0 : ContDiffBump (0 : Fin n → DataSpace d) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let ψ0 : (Fin n → DataSpace d) → ℝ :=
    bump0.normed (volume : Measure (Fin n → DataSpace d))
  have hψ0_cont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ0 := bump0.contDiff_normed
  have hψ0_supp : HasCompactSupport ψ0 := bump0.hasCompactSupport_normed
  have hψ0_int : ∫ x : Fin n → DataSpace d, ψ0 x ∂(volume : Measure (Fin n → DataSpace d)) = 1 :=
    bump0.integral_normed
  have hψ0_support : Function.support ψ0 = Metric.ball (0 : Fin n → DataSpace d) 2 := by
    simpa using (ContDiffBump.support_normed_eq bump0 (μ := (volume : Measure (Fin n → DataSpace d))))
  let φ : ℕ → (Fin n → DataSpace d) → ℝ := fun k x =>
    (((k : ℝ) + 1) ^ Module.finrank ℝ (Fin n → DataSpace d)) * ψ0 (((k : ℝ) + 1) • x)
  have hφ_cont : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ k) := by
    intro k
    have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : Fin n → DataSpace d => ((k : ℝ) + 1) • x) :=
      (((k : ℝ) + 1) • ContinuousLinearMap.id ℝ (Fin n → DataSpace d)).contDiff
    have hcomp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : Fin n → DataSpace d => ψ0 (((k : ℝ) + 1) • x)) := hψ0_cont.comp hlin
    have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun _ : Fin n → DataSpace d => ((k : ℝ) + 1) ^ Module.finrank ℝ (Fin n → DataSpace d)) :=
      contDiff_const
    simpa [φ] using hc.mul hcomp
  have hφ_nonneg : ∀ k x, 0 ≤ φ k x := by
    intro k x
    have hψ : 0 ≤ ψ0 (((k : ℝ) + 1) • x) := by
      simpa [ψ0] using ContDiffBump.nonneg_normed bump0 (μ := (volume : Measure (Fin n → DataSpace d))) (((k : ℝ) + 1) • x)
    exact mul_nonneg (by positivity) hψ
  have hφ_int : ∀ k, ∫ x : Fin n → DataSpace d, φ k x ∂(volume : Measure (Fin n → DataSpace d)) = 1 := by
    intro k
    have hRpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hm_ne : ((k : ℝ) + 1) ^ Module.finrank ℝ (Fin n → DataSpace d) ≠ 0 := by positivity
    have hφ_eq : φ k = fun x : Fin n → DataSpace d =>
        (((k : ℝ) + 1) ^ Module.finrank ℝ (Fin n → DataSpace d)) * ψ0 (((k : ℝ) + 1) • x) := rfl
    rw [hφ_eq]
    rw [MeasureTheory.integral_const_mul]
    have hcomp := MeasureTheory.Measure.integral_comp_smul
      (volume : Measure (Fin n → DataSpace d)) ψ0 ((k : ℝ) + 1)
    rw [hcomp, hψ0_int]
    rw [smul_eq_mul, mul_one]
    have habs : |((((k : ℝ) + 1) ^ Module.finrank ℝ (Fin n → DataSpace d))⁻¹)| =
        (((k : ℝ) + 1) ^ Module.finrank ℝ (Fin n → DataSpace d))⁻¹ :=
      abs_of_pos (inv_pos.mpr (pow_pos hRpos _))
    rw [habs]
    exact mul_inv_cancel₀ hm_ne
  have hφ_support : ∀ k, Function.support (φ k) ⊆
      Metric.closedBall (0 : Fin n → DataSpace d) (2 / ((k : ℝ) + 1)) := by
    intro k x hx
    have hRpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hψ_ne : ψ0 (((k : ℝ) + 1) • x) ≠ 0 := by
      intro h0
      apply hx
      simp [φ, h0]
    have hmem : ((k : ℝ) + 1) • x ∈ Metric.ball (0 : Fin n → DataSpace d) 2 := by
      rw [← hψ0_support]
      exact hψ_ne
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hmem' : ‖((k : ℝ) + 1) • x‖ < 2 := by simpa using hmem
    have hnormsmul : ‖((k : ℝ) + 1) • x‖ = ((k : ℝ) + 1) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hRpos)]
    rw [hnormsmul] at hmem'
    have hnormx : ‖x‖ ≤ 2 / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ hRpos]
      nlinarith [hmem']
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa using hnormx
  have hφ_supp : ∀ k, HasCompactSupport (φ k) := by
    intro k
    unfold HasCompactSupport
    change IsCompact (closure (Function.support (φ k)))
    exact (isCompact_closedBall (0 : Fin n → DataSpace d) (2 / ((k : ℝ) + 1))).of_isClosed_subset
      isClosed_closure (closure_minimal (hφ_support k) Metric.isClosed_closedBall)
  have ae_diff_of_ll : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
      (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ),
      LocallyLipschitz f → ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := by
    intro E _ _ _ _ _ μ _ f hf
    have hmain : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E) (n : ℝ) →
        DifferentiableAt ℝ f x := by
      intro n
      let s : Set E := Metric.closedBall (0 : E) (n : ℝ)
      have hs_meas : MeasurableSet s := measurableSet_closedBall
      have hcompact : IsCompact s := isCompact_closedBall _ _
      have hlloc : LocallyLipschitzOn s f := hf.locallyLipschitzOn
      obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact hlloc
      have hwithin : ∀ᵐ x ∂μ.restrict s, DifferentiableWithinAt ℝ f s x :=
        LipschitzOnWith.ae_differentiableWithinAt hK hs_meas
      have hwithin' : ∀ᵐ x ∂μ, x ∈ s → DifferentiableWithinAt ℝ f s x :=
        (MeasureTheory.ae_restrict_iff' hs_meas).mp hwithin
      filter_upwards [hwithin'] with x hx
      intro hxball
      have hxopen : Metric.ball (0 : E) (n : ℝ) ∈ nhds x :=
        Metric.isOpen_ball.mem_nhds hxball
      have hmem : s ∈ nhds x :=
        Filter.mem_of_superset hxopen Metric.ball_subset_closedBall
      have hxs : x ∈ s := Metric.ball_subset_closedBall hxball
      exact (hx hxs).differentiableAt hmem
    have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ Metric.ball (0 : E) (n : ℝ) →
        DifferentiableAt ℝ f x := by
      rw [MeasureTheory.ae_all_iff]
      exact hmain
    filter_upwards [hall] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    apply hx n
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using hn
  have hpsi_bounds : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (lam ≠ 0 → (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) ≤ g t / lam) ∧
      (lam ≠ 1 → (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) ≤ g t / (1 - lam)) ∧
      (lam ≠ 0 → (∫ x : DataSpace d, (ψ t x) ^ 2 ∂(μ t)) ≤ g t / lam) := by
    filter_upwards [h_energy, hreg, MeasureTheory.ae_restrict_mem measurableSet_Icc]
      with t hen hregt ht
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    have hInt := hen.1
    have hleG := hen.2
    have hcont : Continuous (ψtilde t) := hregt.1.continuous
    have hmeasSq : AEMeasurable (fun x : DataSpace d => (ψtilde t x) ^ 2) (μ t) := by
      have hm : Measurable (ψtilde t) := hcont.measurable
      simpa [pow_two] using (hm.mul hm).aemeasurable
    have hA_meas : AEMeasurable (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) :=
      hmeasSq.const_mul lam
    have hpd_meas : ∀ a : Fin d, Measurable (fun x : DataSpace d => pderiv (ψtilde t) x a) := by
      intro a
      exact measurable_fderiv_apply_const ℝ (ψtilde t) (Pi.single a (1 : ℝ))
    have hGrad_meas : AEMeasurable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) := by
      unfold gradSq
      refine (Finset.measurable_sum Finset.univ ?_).aemeasurable
      intro a _
      simpa [sq] using (hpd_meas a).mul (hpd_meas a)
    have hB_meas : AEMeasurable (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) :=
      hGrad_meas.const_mul (1 - lam)
    have hA_nonneg : ∀ x : DataSpace d, 0 ≤ lam * (ψtilde t x) ^ 2 :=
      fun x => mul_nonneg hlam0 (sq_nonneg _)
    have hgs_nonneg : ∀ x : DataSpace d, 0 ≤ gradSq (ψtilde t) x := by
      intro x
      unfold gradSq
      exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
    have hB_nonneg : ∀ x : DataSpace d, 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
      fun x => mul_nonneg (by linarith) (hgs_nonneg x)
    have hsum_nonneg : ∀ x : DataSpace d, 0 ≤
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x :=
      fun x => add_nonneg (hA_nonneg x) (hB_nonneg x)
    have hA_int : Integrable (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) := by
      refine MeasureTheory.Integrable.mono hInt hA_meas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hA_nonneg x),
        Real.norm_eq_abs, abs_of_nonneg (hsum_nonneg x)]
      linarith [hB_nonneg x]
    have hB_int : Integrable (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) := by
      refine MeasureTheory.Integrable.mono hInt hB_meas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hB_nonneg x),
        Real.norm_eq_abs, abs_of_nonneg (hsum_nonneg x)]
      linarith [hA_nonneg x]
    have hsplit : (∫ x : DataSpace d,
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) =
        (∫ x : DataSpace d, lam * (ψtilde t x) ^ 2 ∂(μ t)) +
        (∫ x : DataSpace d, (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) :=
      MeasureTheory.integral_add hA_int hB_int
    rw [hsplit] at hleG
    have hintA_nonneg : 0 ≤ ∫ x : DataSpace d, lam * (ψtilde t x) ^ 2 ∂(μ t) :=
      MeasureTheory.integral_nonneg hA_nonneg
    have hintB_nonneg : 0 ≤ ∫ x : DataSpace d, (1 - lam) * gradSq (ψtilde t) x ∂(μ t) :=
      MeasureTheory.integral_nonneg hB_nonneg
    have hfirst : lam ≠ 0 →
        (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) ≤ g t / lam := by
      intro hlam_ne
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_ne)
      have hAle : (∫ x : DataSpace d, lam * (ψtilde t x) ^ 2 ∂(μ t)) ≤ g t := by
        linarith
      have hmul : (∫ x : DataSpace d, lam * (ψtilde t x) ^ 2 ∂(μ t)) =
          lam * (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) :=
        MeasureTheory.integral_const_mul lam (fun x : DataSpace d => (ψtilde t x) ^ 2)
      rw [hmul] at hAle
      rw [le_div_iff₀ hlam_pos]
      simpa [mul_comm] using hAle
    have hsecond : lam ≠ 1 →
        (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) ≤ g t / (1 - lam) := by
      intro hlam_ne
      have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_ne
      have hcoef_pos : 0 < 1 - lam := by linarith
      have hBle : (∫ x : DataSpace d, (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) ≤ g t := by
        linarith
      have hmul : (∫ x : DataSpace d, (1 - lam) * gradSq (ψtilde t) x ∂(μ t)) =
          (1 - lam) * (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) :=
        MeasureTheory.integral_const_mul (1 - lam) (fun x : DataSpace d => gradSq (ψtilde t) x)
      rw [hmul] at hBle
      rw [le_div_iff₀ hcoef_pos]
      simpa [mul_comm] using hBle
    have hcongr : (∫ x : DataSpace d, (ψ t x) ^ 2 ∂(μ t)) =
        (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) := by
      apply MeasureTheory.integral_congr_ae
      exact hregt.2.mono (fun x hx => by simp [hx])
    exact ⟨hfirst, hsecond, fun hlam_ne => by rw [hcongr]; exact hfirst hlam_ne⟩
  let cut : ℕ → (Fin n → DataSpace d) → ℝ := fun k x =>
    (bump0 : (Fin n → DataSpace d) → ℝ) ((((k : ℝ) + 1)⁻¹) • x)
  have hcut_cont : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cut k) := by
    intro k
    have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : Fin n → DataSpace d => (((k : ℝ) + 1)⁻¹) • x) :=
      ((((k : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ (Fin n → DataSpace d)).contDiff
    simpa [cut] using bump0.contDiff.comp hlin
  let bumps : ℕ → ContDiffBump (0 : Fin n → DataSpace d) := fun k =>
    { rIn := 1 / ((k : ℝ) + 1)
      rOut := 2 / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        simpa using div_lt_div_of_pos_right (show (1 : ℝ) < 2 by norm_num) hden }
  let Kker : ℕ → (Fin n → DataSpace d) → ℝ := fun k =>
    (bumps k).normed (volume : Measure (Fin n → DataSpace d))
  have hcut_nonneg : ∀ k x, 0 ≤ cut k x := by
    intro k x
    simpa [cut] using ContDiffBump.nonneg bump0 (x := ((((k : ℝ) + 1)⁻¹) • x))
  have hcut_le_one : ∀ k x, cut k x ≤ 1 := by
    intro k x
    simpa [cut] using ContDiffBump.le_one bump0 (x := ((((k : ℝ) + 1)⁻¹) • x))
  have hcut_supp : ∀ k, HasCompactSupport (cut k) := by
    intro k
    have hc : (((k : ℝ) + 1)⁻¹) ≠ 0 := by positivity
    simpa [cut] using bump0.hasCompactSupport.comp_smul (c := (((k : ℝ) + 1)⁻¹)) hc
  have hcut_eventually_one : ∀ x : Fin n → DataSpace d,
      ∀ᶠ k in Filter.atTop, cut k x = 1 := by
    intro x
    obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hRpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hK' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnorm_lt : ‖x‖ < (k : ℝ) + 1 := by linarith
    have hmem : ((((k : ℝ) + 1)⁻¹) • x) ∈
        Metric.closedBall (0 : Fin n → DataSpace d) (1 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hnorm_le : ‖((((k : ℝ) + 1)⁻¹) • x)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹)]
        rw [inv_mul_le_iff₀ hRpos]
        linarith
      simpa [dist_eq_norm] using hnorm_le
    have h1 := ContDiffBump.one_of_mem_closedBall bump0 hmem
    simpa [cut] using h1
  have hcut_tendsto_one : ∀ x : Fin n → DataSpace d,
      Filter.Tendsto (fun k : ℕ => cut k x) Filter.atTop (nhds 1) := by
    intro x
    exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm (hcut_eventually_one x)) tendsto_const_nhds
  have hcut_lip : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (k : ℕ) (x v : Fin n → DataSpace d),
      ‖v‖ ≤ 1 → ‖fderiv ℝ (cut k) x v‖ ≤ Cb / ((k : ℝ) + 1) := by
    obtain ⟨C, hC⟩ := (bump0.contDiff (n := ⊤)).lipschitzWith_of_hasCompactSupport bump0.hasCompactSupport (by simp)
    refine ⟨(C : ℝ), C.coe_nonneg, ?_⟩
    intro k x v hv
    have hRpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlip : ∀ y : Fin n → DataSpace d,
        ‖cut k y - cut k x‖ ≤ ((C : ℝ) / ((k : ℝ) + 1)) * ‖y - x‖ := by
      intro y
      have h1 : ‖(bump0 : (Fin n → DataSpace d) → ℝ) ((((k : ℝ) + 1)⁻¹) • y) -
          bump0 ((((k : ℝ) + 1)⁻¹) • x)‖ ≤
          (C : ℝ) * ‖((((k : ℝ) + 1)⁻¹) • y) - ((((k : ℝ) + 1)⁻¹) • x)‖ := by
        have := hC.dist_le_mul ((((k : ℝ) + 1)⁻¹) • y) ((((k : ℝ) + 1)⁻¹) • x)
        simpa [Real.dist_eq] using this
      have hsub : ((((k : ℝ) + 1)⁻¹) • y) - ((((k : ℝ) + 1)⁻¹) • x) =
          (((k : ℝ) + 1)⁻¹) • (y - x) := by rw [smul_sub]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹)] at h1
      have hcalc : (C : ℝ) * (((k : ℝ) + 1)⁻¹ * ‖y - x‖) =
          ((C : ℝ) / ((k : ℝ) + 1)) * ‖y - x‖ := by
        field_simp [hRpos.ne']
      change ‖(bump0 : (Fin n → DataSpace d) → ℝ) ((((k : ℝ) + 1)⁻¹) • y) -
          bump0 ((((k : ℝ) + 1)⁻¹) • x)‖ ≤ _
      linarith
    have hderiv_bound : ‖fderiv ℝ (cut k) x‖ ≤ (C : ℝ) / ((k : ℝ) + 1) := by
      refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
      filter_upwards with y
      simpa [norm_sub_rev] using hlip y
    have hop : ‖fderiv ℝ (cut k) x v‖ ≤ ‖fderiv ℝ (cut k) x‖ * ‖v‖ :=
      (fderiv ℝ (cut k) x).le_opNorm v
    have hnorm_nonneg : 0 ≤ (C : ℝ) / ((k : ℝ) + 1) := by positivity
    calc
      ‖fderiv ℝ (cut k) x v‖ ≤ ‖fderiv ℝ (cut k) x‖ * ‖v‖ := hop
      _ ≤ ((C : ℝ) / ((k : ℝ) + 1)) * 1 := by
        exact mul_le_mul hderiv_bound hv (norm_nonneg v) hnorm_nonneg
      _ = (C : ℝ) / ((k : ℝ) + 1) := mul_one _
  have hK_cont : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Kker k) := by
    intro k
    exact (bumps k).contDiff_normed
  have hK_supp : ∀ k, HasCompactSupport (Kker k) := by
    intro k
    exact (bumps k).hasCompactSupport_normed
  have hK_int : ∀ k, ∫ x : Fin n → DataSpace d, Kker k x ∂(volume : Measure (Fin n → DataSpace d)) = 1 := by
    intro k
    exact (bumps k).integral_normed
  have hK_nonneg : ∀ k x, 0 ≤ Kker k x := by
    intro k x
    simpa [Kker] using (bumps k).nonneg_normed (μ := (volume : Measure (Fin n → DataSpace d))) x
  let FR : ℕ → (Fin n → DataSpace d) → ℝ := fun r z => cut r z * F z
  have hFR_cont : ∀ r, Continuous (FR r) := by
    intro r
    exact (hcut_cont r).continuous.mul hF_lip.continuous
  have hFR_supp : ∀ r, HasCompactSupport (FR r) := by
    intro r
    have hc : IsCompact (tsupport (cut r)) := hcut_supp r
    change IsCompact (tsupport (FR r))
    have hsub : Function.support (FR r) ⊆ Function.support (cut r) := by
      intro z hz h0
      apply hz
      simp [FR, h0]
    have hsub' : tsupport (FR r) ⊆ tsupport (cut r) := closure_mono hsub
    exact hc.of_isClosed_subset (isClosed_tsupport (FR r)) hsub'
  have hFR_locint : ∀ r, LocallyIntegrable (FR r)
      (volume : Measure (Fin n → DataSpace d)) := by
    intro r
    exact (hFR_cont r).locallyIntegrable
  let G : ℕ → ℕ → (Fin n → DataSpace d) → ℝ := fun r k =>
    MeasureTheory.convolution (Kker k) (FR r)
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (volume : Measure (Fin n → DataSpace d))
  have hG_smooth : ∀ r k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G r k) := by
    intro r k
    have h := (hK_supp k).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (n := ⊤) (hK_cont k) (hFR_locint r)
    simpa [G] using h
  have hG_supp : ∀ r k, HasCompactSupport (G r k) := by
    intro r k
    have h : HasCompactSupport (MeasureTheory.convolution (Kker k) (FR r)
        (ContinuousLinearMap.lsmul ℝ ℝ)
        (volume : Measure (Fin n → DataSpace d))) :=
      (hK_supp k).convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hFR_supp r)
    simpa [G] using h
  have h_bumps_rOut : Filter.Tendsto (fun k : ℕ => (bumps k).rOut)
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    simpa [bumps, div_eq_mul_inv, mul_comm] using h1
  have h_bumps_ratio : ∀ᶠ k in Filter.atTop,
      (bumps k).rOut ≤ 2 * (bumps k).rIn := by
    filter_upwards with k
    simp [bumps, div_eq_mul_inv]
  have hG_tendsto_value : ∀ (r : ℕ) (z : Fin n → DataSpace d),
      Filter.Tendsto (fun k : ℕ => G r k z) Filter.atTop (nhds (FR r z)) := by
    intro r z
    have h := ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := (volume : Measure (Fin n → DataSpace d))) (φ := bumps)
      h_bumps_rOut (hFR_cont r) z
    simpa [G, Kker] using h
  have hK_integrable : ∀ k, Integrable (Kker k)
      (volume : Measure (Fin n → DataSpace d)) := by
    intro k
    exact (hK_cont k).continuous.integrable_of_hasCompactSupport (hK_supp k)
  have hFR_bound : ∀ r, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |FR r z| ≤ M := by
    intro r
    obtain ⟨C, hC⟩ := (hFR_supp r).exists_bound_of_continuous (hFR_cont r)
    refine ⟨C, ?_, ?_⟩
    · exact le_trans (norm_nonneg (FR r 0)) (hC 0)
    · intro z
      simpa [Real.norm_eq_abs] using hC z
  have hFR_lip_on_ball : ∀ (r : ℕ) (x : Fin n → DataSpace d) (ρ : ℝ), 0 ≤ ρ →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ Metric.closedBall x ρ,
        ∀ z ∈ Metric.closedBall x ρ, |FR r y - FR r z| ≤ L * ‖y - z‖ := by
    intro r x ρ hρ
    have hball : IsCompact (Metric.closedBall x ρ) := isCompact_closedBall x ρ
    obtain ⟨KF, hKF⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      hball hF_lip.locallyLipschitzOn
    obtain ⟨Ccut, hCcut⟩ := (hcut_cont r).lipschitzWith_of_hasCompactSupport
      (hcut_supp r) (by simp)
    let M : ℝ := |F x| + (KF : ℝ) * ρ
    let L : ℝ := (KF : ℝ) + M * (Ccut : ℝ)
    have hM0 : 0 ≤ M := by
      dsimp [M]
      exact add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) hρ)
    have hL0 : 0 ≤ L := by
      dsimp [L]
      exact add_nonneg (by positivity) (mul_nonneg hM0 (by positivity))
    refine ⟨L, hL0, ?_⟩
    intro y hy z hz
    have hxball : x ∈ Metric.closedBall x ρ := by
      rw [Metric.mem_closedBall, dist_self]
      exact hρ
    have hF_lip_yz : |F y - F z| ≤ (KF : ℝ) * ‖y - z‖ := by
      have h := hKF.norm_sub_le hy hz
      simpa [Real.norm_eq_abs] using h
    have hcut_lip_yz : |cut r y - cut r z| ≤ (Ccut : ℝ) * ‖y - z‖ := by
      have h := hCcut.dist_le_mul y z
      simpa [Real.dist_eq, dist_eq_norm] using h
    have hFz_le : |F z| ≤ M := by
      have hFzx : |F z - F x| ≤ (KF : ℝ) * ‖z - x‖ := by
        have h := hKF.norm_sub_le hz hxball
        simpa [Real.norm_eq_abs] using h
      have hzx : ‖z - x‖ ≤ ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        exact hz
      have hstep : (KF : ℝ) * ‖z - x‖ ≤ (KF : ℝ) * ρ :=
        mul_le_mul_of_nonneg_left hzx (by positivity)
      have hz_bound : |F z - F x| ≤ (KF : ℝ) * ρ := le_trans hFzx hstep
      calc
        |F z| = |(F z - F x) + F x| := by ring_nf
        _ ≤ |F z - F x| + |F x| := abs_add_le _ _
        _ ≤ M := by
          dsimp [M]
          linarith
    have hycut0 : 0 ≤ cut r y := hcut_nonneg r y
    have hycut1 : cut r y ≤ 1 := hcut_le_one r y
    have hycut_abs : |cut r y| ≤ 1 := abs_le.mpr ⟨by linarith, hycut1⟩
    have htri : |FR r y - FR r z| ≤
        |cut r y| * |F y - F z| + |cut r y - cut r z| * |F z| := by
      have hEq : FR r y - FR r z =
          cut r y * (F y - F z) + (cut r y - cut r z) * F z := by
        dsimp [FR]
        ring
      rw [hEq]
      have h1 := abs_add_le (cut r y * (F y - F z)) ((cut r y - cut r z) * F z)
      rw [abs_mul, abs_mul] at h1
      exact h1
    have hterm1 : |cut r y| * |F y - F z| ≤ (KF : ℝ) * ‖y - z‖ := by
      calc
        |cut r y| * |F y - F z| ≤ 1 * ((KF : ℝ) * ‖y - z‖) :=
          mul_le_mul hycut_abs hF_lip_yz (abs_nonneg _) (by positivity)
        _ = (KF : ℝ) * ‖y - z‖ := one_mul _
    have hterm2 : |cut r y - cut r z| * |F z| ≤ M * (Ccut : ℝ) * ‖y - z‖ := by
      have hmul := mul_le_mul hcut_lip_yz hFz_le (abs_nonneg _)
        (mul_nonneg (by positivity) (norm_nonneg (y - z)))
      have hEq : ((Ccut : ℝ) * ‖y - z‖) * M = M * (Ccut : ℝ) * ‖y - z‖ := by ring
      exact le_trans hmul (le_of_eq hEq)
    calc
      |FR r y - FR r z| ≤ |cut r y| * |F y - F z| +
          |cut r y - cut r z| * |F z| := htri
      _ ≤ (KF : ℝ) * ‖y - z‖ + M * (Ccut : ℝ) * ‖y - z‖ :=
        add_le_add hterm1 hterm2
      _ = L * ‖y - z‖ := by
        dsimp [L]
        ring
  have hFR_lip_global : ∀ r : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : Fin n → DataSpace d, |FR r x - FR r y| ≤ L * ‖x - y‖ := by
    intro r
    obtain ⟨M, hM0, hM⟩ := hFR_bound r
    obtain ⟨R0, hR0sub⟩ := (hcut_supp r).isBounded.subset_closedBall
      (0 : Fin n → DataSpace d)
    let R : ℝ := max R0 0
    have hRsub : tsupport (cut r) ⊆ Metric.closedBall (0 : Fin n → DataSpace d) R := by
      intro z hz
      exact Metric.closedBall_subset_closedBall (le_max_left R0 0) (hR0sub hz)
    have hzero_cut : ∀ z, z ∉ Metric.closedBall (0 : Fin n → DataSpace d) R → cut r z = 0 := by
      intro z hz
      by_contra hc
      exact hz (hRsub (subset_tsupport (cut r) hc))
    have hzero_FR : ∀ z, z ∉ Metric.closedBall (0 : Fin n → DataSpace d) R → FR r z = 0 := by
      intro z hz
      simp [FR, hzero_cut z hz]
    have hR1 : 0 ≤ R + 1 := by linarith [le_max_right R0 0]
    obtain ⟨L0, hL00, hL0⟩ := hFR_lip_on_ball r (0 : Fin n → DataSpace d) (R + 1) hR1
    let L : ℝ := max L0 M
    have hLnonneg : 0 ≤ L := le_trans hL00 (le_max_left _ _)
    refine ⟨L, hLnonneg, ?_⟩
    intro x y
    have hnorm_of_mem : ∀ (u : Fin n → DataSpace d) (a : ℝ),
        u ∈ Metric.closedBall (0 : Fin n → DataSpace d) a → ‖u‖ ≤ a := by
      intro u a hu
      simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hu)
    have hout_bound : ∀ a b : Fin n → DataSpace d,
        a ∉ Metric.closedBall (0 : Fin n → DataSpace d) (R + 1) →
        |FR r a - FR r b| ≤ L * ‖a - b‖ := by
      intro a b ha
      have haR : a ∉ Metric.closedBall (0 : Fin n → DataSpace d) R := by
        intro hmem
        exact ha (Metric.closedBall_subset_closedBall (by linarith) hmem)
      have hFRa : FR r a = 0 := hzero_FR a haR
      by_cases hbR : b ∈ Metric.closedBall (0 : Fin n → DataSpace d) R
      · have hbnorm : ‖b‖ ≤ R := hnorm_of_mem b R hbR
        have hanorm_gt : R + 1 < ‖a‖ := by
          have hnot : ¬ ‖a‖ ≤ R + 1 := by
            intro hle
            exact ha (by
              rw [Metric.mem_closedBall]
              simpa [dist_eq_norm] using hle)
          linarith
        have hdist : 1 < ‖a - b‖ := by
          have htri := norm_add_le (a - b) b
          have heq : (a - b) + b = a := by abel
          rw [heq] at htri
          linarith
        rw [hFRa, zero_sub, abs_neg]
        calc
          |FR r b| ≤ M := hM b
          _ ≤ M * ‖a - b‖ := by
            have h1 : 1 ≤ ‖a - b‖ := le_of_lt hdist
            have hm := mul_le_mul_of_nonneg_left h1 hM0
            simpa using hm
          _ ≤ L * ‖a - b‖ :=
            mul_le_mul_of_nonneg_right (le_max_right L0 M) (norm_nonneg _)
      · have hFRb : FR r b = 0 := hzero_FR b hbR
        rw [hFRa, hFRb, sub_zero, abs_zero]
        exact mul_nonneg hLnonneg (norm_nonneg _)
    by_cases hx1 : x ∈ Metric.closedBall (0 : Fin n → DataSpace d) (R + 1)
    · by_cases hy1 : y ∈ Metric.closedBall (0 : Fin n → DataSpace d) (R + 1)
      · have hloc := hL0 x hx1 y hy1
        exact le_trans hloc
          (mul_le_mul_of_nonneg_right (le_max_left L0 M) (norm_nonneg _))
      · have hrev := hout_bound y x hy1
        simpa [abs_sub_comm, norm_sub_rev] using hrev
    · exact hout_bound x y hx1
  have hK_mul_integrable : ∀ (k : ℕ) (g : (Fin n → DataSpace d) → ℝ),
      Continuous g → Integrable (fun t : Fin n → DataSpace d => Kker k t * g t)
        (volume : Measure (Fin n → DataSpace d)) := by
    intro k g hg
    have hcont : Continuous (fun t : Fin n → DataSpace d => Kker k t * g t) :=
      (hK_cont k).continuous.mul hg
    have hsupp : HasCompactSupport (fun t : Fin n → DataSpace d => Kker k t * g t) := by
      have hc : IsCompact (tsupport (Kker k)) := hK_supp k
      change IsCompact (tsupport (fun t : Fin n → DataSpace d => Kker k t * g t))
      have hsub : Function.support (fun t : Fin n → DataSpace d => Kker k t * g t) ⊆
          Function.support (Kker k) := by
        intro t ht h0
        apply ht
        simp [h0]
      have hsub' : tsupport (fun t : Fin n → DataSpace d => Kker k t * g t) ⊆
          tsupport (Kker k) := closure_mono hsub
      exact hc.of_isClosed_subset
        (isClosed_tsupport (fun t : Fin n → DataSpace d => Kker k t * g t)) hsub'
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hcut_diff : ∀ (r : ℕ) (z : Fin n → DataSpace d),
      DifferentiableAt ℝ (cut r) z := by
    intro r z
    exact ((hcut_cont r).differentiable (by simp)) z
  have hF_ae_diff : ∀ᵐ z ∂(volume : Measure (Fin n → DataSpace d)),
      DifferentiableAt ℝ F z :=
    ae_diff_of_ll (volume : Measure (Fin n → DataSpace d)) F hF_lip
  have hFR_ae_diff : ∀ r, ∀ᵐ z ∂(volume : Measure (Fin n → DataSpace d)),
      DifferentiableAt ℝ (FR r) z := by
    intro r
    filter_upwards [hF_ae_diff] with z hz
    have hc : DifferentiableAt ℝ (cut r) z := hcut_diff r z
    simpa [FR] using hc.mul hz
  have hK_bounded : ∀ k, ∃ S : ℝ, 0 ≤ S ∧ tsupport (Kker k) ⊆
      Metric.closedBall (0 : Fin n → DataSpace d) S := by
    intro k
    obtain ⟨S, hS⟩ := (hK_supp k).isBounded.subset_closedBall (0 : Fin n → DataSpace d)
    refine ⟨max S 0, le_max_right _ _, hS.trans ?_⟩
    exact Metric.closedBall_subset_closedBall (le_max_left S 0)
  have hconv_fderiv_eq : ∀ (r k : ℕ) (v x : Fin n → DataSpace d),
      fderiv ℝ (G r k) x v = MeasureTheory.convolution (Kker k)
        (fun y : Fin n → DataSpace d => fderiv ℝ (FR r) y v)
        (ContinuousLinearMap.lsmul ℝ ℝ)
        (volume : Measure (Fin n → DataSpace d)) x := by
    intro r k v x
    obtain ⟨S, hS0, hS⟩ := hK_bounded k
    let ρ : ℝ := S + ‖v‖ + 1
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
    obtain ⟨L, hL0, hL⟩ := hFR_lip_on_ball r x ρ hρ0
    have hshift_ae : ∀ᵐ t ∂(volume : Measure (Fin n → DataSpace d)),
        DifferentiableAt ℝ (FR r) (x - t) := by
      have hmp := MeasureTheory.Measure.measurePreserving_sub_left
        (volume : Measure (Fin n → DataSpace d)) x
      filter_upwards [hmp.quasiMeasurePreserving.ae (hFR_ae_diff r)] with t ht
      exact ht
    let Q : ℝ → (Fin n → DataSpace d) → ℝ := fun h t =>
      Kker k t * ((FR r (x + h • v - t) - FR r (x - t)) / h)
    let Qlim : (Fin n → DataSpace d) → ℝ := fun t =>
      Kker k t * fderiv ℝ (FR r) (x - t) v
    let Bnd : (Fin n → DataSpace d) → ℝ := fun t =>
      ‖Kker k t‖ * (L * ‖v‖)
    have hBnd_int : Integrable Bnd (volume : Measure (Fin n → DataSpace d)) := by
      have h := (hK_integrable k).norm.mul_const (L * ‖v‖)
      simpa [Bnd] using h
    have hQ_supp_bound : ∀ h : ℝ, |h| ≤ 1 → |h| ≠ 0 → ∀ t : Fin n → DataSpace d,
        ‖Q h t‖ ≤ Bnd t := by
      intro h hh1 hh0 t
      by_cases ht : t ∈ tsupport (Kker k)
      · have htS : ‖t‖ ≤ S := by
          have hmem := hS ht
          rw [Metric.mem_closedBall, dist_eq_norm] at hmem
          simpa using hmem
        have hy_mem : x + h • v - t ∈ Metric.closedBall x ρ := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : x + h • v - t - x = h • v - t := by abel
          rw [hsub]
          have hnorm : ‖h • v - t‖ ≤ ‖h • v‖ + ‖t‖ := norm_sub_le _ _
          have hhv : ‖h • v‖ = |h| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          have hdh : |h| * ‖v‖ ≤ ‖v‖ := by
            have := mul_le_of_le_one_left (norm_nonneg v) hh1
            simpa using this
          have : ‖h • v - t‖ ≤ ‖v‖ + S := by
            calc ‖h • v - t‖ ≤ ‖h • v‖ + ‖t‖ := hnorm
              _ = |h| * ‖v‖ + ‖t‖ := by rw [hhv]
              _ ≤ ‖v‖ + S := add_le_add hdh htS
          have hp : ‖v‖ + S ≤ ρ := by
            dsimp [ρ]
            linarith [norm_nonneg v, hS0]
          linarith
        have hz_mem : x - t ∈ Metric.closedBall x ρ := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : x - t - x = -t := by abel
          rw [hsub, norm_neg]
          have : S ≤ ρ := by dsimp [ρ]; linarith [norm_nonneg v]
          exact le_trans htS this
        have hLip := hL (x + h • v - t) hy_mem (x - t) hz_mem
        have hdiff_eq : (x + h • v - t) - (x - t) = h • v := by abel
        have hquot : |(FR r (x + h • v - t) - FR r (x - t)) / h| ≤ L * ‖v‖ := by
          have hhpos : 0 < |h| :=
            lt_of_le_of_ne (abs_nonneg h) (Ne.symm hh0)
          have hstep : |FR r (x + h • v - t) - FR r (x - t)| ≤ L * (|h| * ‖v‖) := by
            rw [hdiff_eq, norm_smul, Real.norm_eq_abs] at hLip
            exact hLip
          rw [abs_div, div_le_iff₀ hhpos]
          calc
            |FR r (x + h • v - t) - FR r (x - t)| ≤ L * (|h| * ‖v‖) := hstep
            _ = (L * ‖v‖) * |h| := by ring
        have hQeq : |Q h t| = ‖Kker k t‖ * |(FR r (x + h • v - t) - FR r (x - t)) / h| := by
          dsimp [Q]
          rw [abs_mul]
        rw [Real.norm_eq_abs, hQeq]
        exact mul_le_mul_of_nonneg_left hquot (norm_nonneg _)
      · have hKzero : Kker k t = 0 := by
          by_contra hnz
          exact ht (subset_tsupport (Kker k) hnz)
        dsimp [Q]
        simp [hKzero, Bnd]
    have hQ_meas : ∀ h : ℝ, AEStronglyMeasurable (Q h)
        (volume : Measure (Fin n → DataSpace d)) := by
      intro h
      have h1 : Continuous (fun t : Fin n → DataSpace d => FR r (x + h • v - t)) := by
        exact (hFR_cont r).comp (continuous_const.sub continuous_id)
      have h2 : Continuous (fun t : Fin n → DataSpace d => FR r (x - t)) := by
        exact (hFR_cont r).comp (continuous_const.sub continuous_id)
      have h3 : Continuous (fun t : Fin n → DataSpace d =>
          (FR r (x + h • v - t) - FR r (x - t)) / h) := by
        exact (h1.sub h2).div_const h
      have h4 : Continuous (fun t : Fin n → DataSpace d =>
          Kker k t * ((FR r (x + h • v - t) - FR r (x - t)) / h)) :=
        (hK_cont k).continuous.mul h3
      simpa [Q] using h4.aestronglyMeasurable
    have hQ_pointwise : ∀ᵐ t ∂(volume : Measure (Fin n → DataSpace d)),
        Filter.Tendsto (fun h : ℝ => Q h t) (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ)
          (nhds (Qlim t)) := by
      filter_upwards [hshift_ae] with t ht
      have hline : HasDerivAt (fun s : ℝ => (x - t) + s • v) v 0 := by
        have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) 0 := hasDerivAt_id 0
        have hsm : HasDerivAt (fun s : ℝ => s • v) v 0 := by
          simpa using hid.smul_const v
        simpa using hsm.const_add (x - t)
      have hcomp : HasDerivAt (fun s : ℝ => FR r (x + s • v - t))
          (fderiv ℝ (FR r) (x - t) v) 0 := by
        have hF_at : HasFDerivAt (FR r) (fderiv ℝ (FR r) (x - t))
            ((x - t) + (0 : ℝ) • v) := by
          simpa using ht.hasFDerivAt
        have h := hF_at.comp_hasDerivAt 0 hline
        have hfun : (fun s : ℝ => (x - t) + s • v) =
            (fun s : ℝ => x + s • v - t) := by
          funext s
          simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
        rw [hfun] at h
        exact h
      have hquot_tendsto : Filter.Tendsto
          (fun h : ℝ => (FR r (x + h • v - t) - FR r (x - t)) / h)
          (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) (nhds (fderiv ℝ (FR r) (x - t) v)) := by
        have h := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp)
        simpa [smul_eq_mul, div_eq_inv_mul] using h
      have hKconst : Filter.Tendsto (fun _ : ℝ => Kker k t)
          (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) (nhds (Kker k t)) := tendsto_const_nhds
      have hmul := hKconst.mul hquot_tendsto
      simpa [Q, Qlim, mul_comm, mul_left_comm, mul_assoc] using hmul
    have hQlim_meas : AEStronglyMeasurable Qlim
        (volume : Measure (Fin n → DataSpace d)) := by
      have hfderiv_meas : Measurable (fun y : Fin n → DataSpace d =>
          fderiv ℝ (FR r) y v) := by
        exact measurable_fderiv_apply_const ℝ (FR r) v
      have hcomp_meas : Measurable (fun t : Fin n → DataSpace d =>
          fderiv ℝ (FR r) (x - t) v) := by
        exact hfderiv_meas.comp (measurable_const.sub measurable_id)
      exact ((hK_cont k).continuous.measurable.mul hcomp_meas).aestronglyMeasurable
    have hIntegral_tendsto : Filter.Tendsto (fun h : ℝ => ∫ t : Fin n → DataSpace d,
        Q h t ∂(volume : Measure (Fin n → DataSpace d)))
        (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) (nhds (∫ t : Fin n → DataSpace d, Qlim t ∂volume)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence Bnd ?_ ?_ hBnd_int hQ_pointwise
      · filter_upwards with h
        exact hQ_meas h
      · have hballmem : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) :=
          Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (show (0 : ℝ) < 1 by norm_num))
        filter_upwards [nhdsWithin_le_nhds hballmem, self_mem_nhdsWithin] with h hball hmem
        have habs_lt : |h| < 1 := by
          rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hball
          simpa using hball
        have hne : h ≠ 0 := by simpa using hmem
        have hneabs : |h| ≠ 0 := by
          intro hz
          exact hne (abs_eq_zero.mp hz)
        filter_upwards with t
        exact hQ_supp_bound h (le_of_lt habs_lt) hneabs t
    have hquot_int : ∀ h : ℝ, h ≠ 0 →
        (G r k (x + h • v) - G r k x) / h =
        ∫ t : Fin n → DataSpace d, Q h t ∂(volume : Measure (Fin n → DataSpace d)) := by
      intro h hh
      have hG1 : G r k (x + h • v) = ∫ t : Fin n → DataSpace d,
          Kker k t * FR r (x + h • v - t) ∂volume := by
        simp [G, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hG0 : G r k x = ∫ t : Fin n → DataSpace d,
          Kker k t * FR r (x - t) ∂volume := by
        simp [G, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hcont1 : Continuous (fun t : Fin n → DataSpace d => FR r (x + h • v - t)) := by
        exact (hFR_cont r).comp (continuous_const.sub continuous_id)
      have hcont0 : Continuous (fun t : Fin n → DataSpace d => FR r (x - t)) := by
        exact (hFR_cont r).comp (continuous_const.sub continuous_id)
      have hInt1 : Integrable (fun t : Fin n → DataSpace d =>
          Kker k t * FR r (x + h • v - t)) volume := hK_mul_integrable k _ hcont1
      have hInt0 : Integrable (fun t : Fin n → DataSpace d =>
          Kker k t * FR r (x - t)) volume := hK_mul_integrable k _ hcont0
      rw [hG1, hG0, ← MeasureTheory.integral_sub hInt1 hInt0]
      rw [← MeasureTheory.integral_div h]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with t
      dsimp [Q]
      ring
    have hG_deriv : HasDerivAt (fun s : ℝ => G r k (x + s • v))
        (fderiv ℝ (G r k) x v) 0 := by
      have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) 0 := hasDerivAt_id 0
        have hsm : HasDerivAt (fun s : ℝ => s • v) v 0 := by
          simpa using hid.smul_const v
        simpa using hsm.const_add x
      have hGdiff : DifferentiableAt ℝ (G r k) x :=
        ((hG_smooth r k).differentiable (by simp)) x
      have hG_at : HasFDerivAt (G r k) (fderiv ℝ (G r k) x)
          (x + (0 : ℝ) • v) := by
        simpa using hGdiff.hasFDerivAt
      have h := hG_at.comp_hasDerivAt 0 hline
      simpa using h
    have hquot_tendsto_G : Filter.Tendsto
        (fun h : ℝ => (G r k (x + h • v) - G r k x) / h)
        (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) (nhds (fderiv ℝ (G r k) x v)) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.mp hG_deriv)
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    have hIntegral_eq_tendsto : Filter.Tendsto
        (fun h : ℝ => (G r k (x + h • v) - G r k x) / h)
        (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) (nhds (∫ t : Fin n → DataSpace d, Qlim t ∂volume)) := by
      refine hIntegral_tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hmem
      have hne : h ≠ 0 := by simpa using hmem
      exact (hquot_int h hne).symm
    have huniq : fderiv ℝ (G r k) x v =
        ∫ t : Fin n → DataSpace d, Qlim t ∂(volume : Measure (Fin n → DataSpace d)) :=
      tendsto_nhds_unique hquot_tendsto_G hIntegral_eq_tendsto
    have hconv_def : MeasureTheory.convolution (Kker k)
        (fun y : Fin n → DataSpace d => fderiv ℝ (FR r) y v)
        (ContinuousLinearMap.lsmul ℝ ℝ)
        (volume : Measure (Fin n → DataSpace d)) x =
        ∫ t : Fin n → DataSpace d, Qlim t ∂(volume : Measure (Fin n → DataSpace d)) := by
      simp [Qlim, MeasureTheory.convolution_def,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [hconv_def]
    exact huniq
  have hFR_fderiv_bound : ∀ r : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ x : Fin n → DataSpace d, ‖fderiv ℝ (FR r) x‖ ≤ L := by
    intro r
    obtain ⟨L, hL0, hL⟩ := hFR_lip_global r
    refine ⟨L, hL0, ?_⟩
    intro x
    refine norm_fderiv_le_of_lip' ℝ hL0 ?_
    filter_upwards with y
    simpa [Real.norm_eq_abs] using hL y x
  have hG_fderiv_bound : ∀ r : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ k : ℕ, ∀ x : Fin n → DataSpace d, ‖fderiv ℝ (G r k) x‖ ≤ L := by
    intro r
    obtain ⟨L, hL0, hFRbd⟩ := hFR_fderiv_bound r
    refine ⟨L, hL0, ?_⟩
    intro k x
    refine ContinuousLinearMap.opNorm_le_bound _ hL0 ?_
    intro v
    let C : ℝ := L * ‖v‖
    have hC0 : 0 ≤ C := mul_nonneg hL0 (norm_nonneg v)
    have hInt_bd : Integrable (fun t : Fin n → DataSpace d => Kker k t * C)
        (volume : Measure (Fin n → DataSpace d)) := (hK_integrable k).mul_const C
    have hmeas : Measurable (fun t : Fin n → DataSpace d =>
        Kker k t * fderiv ℝ (FR r) (x - t) v) := by
      have hmeas_d : Measurable (fun y : Fin n → DataSpace d =>
          fderiv ℝ (FR r) y v) :=
        measurable_fderiv_apply_const ℝ (FR r) v
      exact (hK_cont k).continuous.measurable.mul
        (hmeas_d.comp (measurable_const.sub measurable_id))
    have hInt : Integrable (fun t : Fin n → DataSpace d =>
        Kker k t * fderiv ℝ (FR r) (x - t) v)
        (volume : Measure (Fin n → DataSpace d)) := by
      refine hInt_bd.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg k t)]
      have hfd : ‖fderiv ℝ (FR r) (x - t) v‖ ≤ C := by
        calc
          ‖fderiv ℝ (FR r) (x - t) v‖ ≤ ‖fderiv ℝ (FR r) (x - t)‖ * ‖v‖ :=
            (fderiv ℝ (FR r) (x - t)).le_opNorm v
          _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (hFRbd (x - t)) (norm_nonneg v)
      have hfd_abs : |fderiv ℝ (FR r) (x - t) v| ≤ C := by
        simpa [Real.norm_eq_abs] using hfd
      exact mul_le_mul_of_nonneg_left hfd_abs (hK_nonneg k t)
    have hpoint : ∀ t : Fin n → DataSpace d,
        ‖Kker k t * fderiv ℝ (FR r) (x - t) v‖ ≤ Kker k t * C := by
      intro t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg k t)]
      have hfd_abs : |fderiv ℝ (FR r) (x - t) v| ≤ C := by
        have hfd : ‖fderiv ℝ (FR r) (x - t) v‖ ≤ C := by
          calc
            ‖fderiv ℝ (FR r) (x - t) v‖ ≤ ‖fderiv ℝ (FR r) (x - t)‖ * ‖v‖ :=
              (fderiv ℝ (FR r) (x - t)).le_opNorm v
            _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (hFRbd (x - t)) (norm_nonneg v)
        simpa [Real.norm_eq_abs] using hfd
      exact mul_le_mul_of_nonneg_left hfd_abs (hK_nonneg k t)
    calc
      ‖(fderiv ℝ (G r k) x) v‖
          = |∫ t : Fin n → DataSpace d,
              Kker k t * fderiv ℝ (FR r) (x - t) v ∂volume| := by
            rw [hconv_fderiv_eq r k v x]
            simp [MeasureTheory.convolution_def,
              ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs]
      _ ≤ ∫ t : Fin n → DataSpace d,
            ‖Kker k t * fderiv ℝ (FR r) (x - t) v‖ ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t : Fin n → DataSpace d, Kker k t * C ∂volume := by
          exact MeasureTheory.integral_mono hInt.norm hInt_bd hpoint
      _ = C := by
          rw [MeasureTheory.integral_mul_const, hK_int k, one_mul]
  have hFR_fderiv_locint : ∀ (r : ℕ) (v : Fin n → DataSpace d),
      LocallyIntegrable (fun y : Fin n → DataSpace d => fderiv ℝ (FR r) y v)
        (volume : Measure (Fin n → DataSpace d)) := by
    intro r v
    obtain ⟨L, hL0, hL⟩ := hFR_fderiv_bound r
    let C : ℝ := L * ‖v‖
    have hmeas_d : Measurable (fun y : Fin n → DataSpace d =>
        fderiv ℝ (FR r) y v) :=
      measurable_fderiv_apply_const ℝ (FR r) v
    intro x
    refine ⟨Metric.closedBall x 1,
      Metric.closedBall_mem_nhds x (by norm_num), ?_⟩
    have hfin : (volume : Measure (Fin n → DataSpace d))
        (Metric.closedBall x 1) < ⊤ :=
      (isCompact_closedBall x (1 : ℝ)).measure_lt_top
    haveI : IsFiniteMeasure
        ((volume : Measure (Fin n → DataSpace d)).restrict
          (Metric.closedBall x 1)) :=
      ⟨by simpa using hfin⟩
    refine MeasureTheory.Integrable.of_bound hmeas_d.aestronglyMeasurable C ?_
    filter_upwards with y
    calc
      ‖fderiv ℝ (FR r) y v‖ ≤ ‖fderiv ℝ (FR r) y‖ * ‖v‖ :=
        (fderiv ℝ (FR r) y).le_opNorm v
      _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (hL y) (norm_nonneg v)
  have hG_fderiv_tendsto_ae : ∀ (r : ℕ) (v : Fin n → DataSpace d),
      ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
        Filter.Tendsto (fun k : ℕ => fderiv ℝ (G r k) x v)
          Filter.atTop (nhds (fderiv ℝ (FR r) x v)) := by
    intro r v
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure (Fin n → DataSpace d))) (φ := bumps)
      (l := Filter.atTop) (K := (2 : ℝ)) h_bumps_rOut
      (Filter.Eventually.of_forall (fun k => by
        simp [bumps, div_eq_mul_inv])) (hFR_fderiv_locint r v)
    filter_upwards [h] with x hx
    have hx' : Filter.Tendsto (fun k : ℕ =>
        MeasureTheory.convolution (Kker k) (fun y : Fin n → DataSpace d =>
          fderiv ℝ (FR r) y v) (ContinuousLinearMap.lsmul ℝ ℝ)
          (volume : Measure (Fin n → DataSpace d)) x)
        Filter.atTop (nhds (fderiv ℝ (FR r) x v)) := by
      simpa [Kker, bumps] using hx
    refine Filter.Tendsto.congr' ?_ hx'
    filter_upwards with k
    exact (hconv_fderiv_eq r k v x).symm
  have hG_abs_bound : ∀ (r : ℕ) {M : ℝ}, (∀ z, |FR r z| ≤ M) →
      ∀ k z, |G r k z| ≤ M := by
    intro r M hM k z
    have hzcont : Continuous (fun t : Fin n → DataSpace d => FR r (z - t)) := by
      exact (hFR_cont r).comp (continuous_const.sub continuous_id)
    have hInt : Integrable (fun t : Fin n → DataSpace d => Kker k t * FR r (z - t))
        (volume : Measure (Fin n → DataSpace d)) := hK_mul_integrable k _ hzcont
    have hInt_norm : Integrable (fun t : Fin n → DataSpace d =>
        ‖Kker k t * FR r (z - t)‖) (volume : Measure (Fin n → DataSpace d)) := hInt.norm
    have hInt_bd : Integrable (fun t : Fin n → DataSpace d => Kker k t * M)
        (volume : Measure (Fin n → DataSpace d)) := (hK_integrable k).mul_const M
    have hbound_int : ∫ t : Fin n → DataSpace d, ‖Kker k t * FR r (z - t)‖ ∂volume
        ≤ ∫ t : Fin n → DataSpace d, Kker k t * M ∂volume := by
      refine MeasureTheory.integral_mono hInt_norm hInt_bd ?_
      intro t
      change ‖Kker k t * FR r (z - t)‖ ≤ Kker k t * M
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg k t)]
      exact mul_le_mul_of_nonneg_left (hM (z - t)) (hK_nonneg k t)
    have hInt_eq : ∫ t : Fin n → DataSpace d, Kker k t * M ∂volume = M := by
      rw [MeasureTheory.integral_mul_const, hK_int k]
      ring
    calc
      |G r k z| = |∫ t : Fin n → DataSpace d, Kker k t * FR r (z - t) ∂volume| := by
        simp [G, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      _ ≤ ∫ t : Fin n → DataSpace d, ‖Kker k t * FR r (z - t)‖ ∂volume :=
        abs_integral_le_integral_abs
      _ ≤ ∫ t : Fin n → DataSpace d, Kker k t * M ∂volume := hbound_int
      _ = M := hInt_eq
  have h_value_tendsto : ∀ (r : ℕ) (t0 : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1),
      Filter.Tendsto (fun k : ℕ => ∫ z : Fin n → DataSpace d,
          (G r k z - FR r z) ^ 2 ∂(Measure.pi (fun _ : Fin n => μ t0)))
        Filter.atTop (nhds 0) := by
    intro r t0 ht0
    haveI : IsProbabilityMeasure (μ t0) := (hμ t0 ht0).1
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ t0)) := by infer_instance
    obtain ⟨M, hM0, hM⟩ := hFR_bound r
    have hbound : Integrable (fun _ : Fin n → DataSpace d => (2 * M) ^ 2)
        (Measure.pi (fun _ : Fin n => μ t0)) := integrable_const _
    have hlim : Filter.Tendsto (fun k : ℕ => ∫ z : Fin n → DataSpace d,
        (G r k z - FR r z) ^ 2 ∂(Measure.pi (fun _ : Fin n => μ t0)))
        Filter.atTop (nhds (∫ _ : Fin n → DataSpace d, (0 : ℝ)
          ∂(Measure.pi (fun _ : Fin n => μ t0)))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : Fin n → DataSpace d => (2 * M) ^ 2) ?_ hbound ?_ ?_
      · intro k
        have hcont : Continuous (fun z : Fin n → DataSpace d => (G r k z - FR r z) ^ 2) :=
          (((hG_smooth r k).continuous.sub (hFR_cont r)).pow 2)
        exact hcont.aestronglyMeasurable
      · intro k
        filter_upwards with z
        have hGle : |G r k z| ≤ M := hG_abs_bound r hM k z
        have hFRle : |FR r z| ≤ M := hM z
        have hdiff : |G r k z - FR r z| ≤ 2 * M := by
          calc
            |G r k z - FR r z| ≤ |G r k z| + |FR r z| := abs_sub _ _
            _ ≤ 2 * M := by linarith
        have hdiff_nonneg : 0 ≤ |G r k z - FR r z| := abs_nonneg _
        have hsq : |(G r k z - FR r z) ^ 2| ≤ (2 * M) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), sq]
          have hmul := mul_le_mul hdiff hdiff hdiff_nonneg (le_trans hdiff_nonneg hdiff)
          simpa [sq] using hmul
        simpa [Real.norm_eq_abs] using hsq
      · filter_upwards with z
        have hdiff : Filter.Tendsto (fun k : ℕ => G r k z - FR r z)
            Filter.atTop (nhds 0) := by
          have hconst : Filter.Tendsto (fun _ : ℕ => FR r z) Filter.atTop (nhds (FR r z)) :=
            tendsto_const_nhds
          simpa using (hG_tendsto_value r z).sub hconst
        simpa [sq] using hdiff.mul hdiff
    simpa using hlim
  have h_value_int_tendsto : ∀ (r : ℕ) (t0 : ℝ) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1),
      Filter.Tendsto (fun k : ℕ => ∫ z : Fin n → DataSpace d,
          G r k z ∂(Measure.pi (fun _ : Fin n => μ t0)))
        Filter.atTop (nhds (∫ z : Fin n → DataSpace d,
          FR r z ∂(Measure.pi (fun _ : Fin n => μ t0)))) := by
    intro r t0 ht0
    haveI : IsProbabilityMeasure (μ t0) := (hμ t0 ht0).1
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ t0)) := by infer_instance
    obtain ⟨M, hM0, hM⟩ := hFR_bound r
    have hbound : Integrable (fun _ : Fin n → DataSpace d => 2 * M)
        (Measure.pi (fun _ : Fin n => μ t0)) := integrable_const _
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : Fin n → DataSpace d => 2 * M) ?_ hbound ?_ ?_
    · intro k
      exact (hG_smooth r k).continuous.aestronglyMeasurable
    · intro k
      filter_upwards with z
      have hGle : |G r k z| ≤ M := hG_abs_bound r hM k z
      have hFRle : |FR r z| ≤ M := hM z
      have hdiff : ‖G r k z‖ ≤ 2 * M := by
        rw [Real.norm_eq_abs]
        calc
          |G r k z| ≤ |G r k z| + |FR r z| := by linarith [abs_nonneg (FR r z)]
          _ ≤ 2 * M := by linarith
      exact hdiff
    · filter_upwards with z
      exact hG_tendsto_value r z
  have hPiAC : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (Measure.pi (fun _ : Fin n => μ t)) ≪
        (Measure.pi (fun _ : Fin n => (volume : Measure (DataSpace d)))) := by
    intro t ht
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    have hμac : μ t ≪ (volume : Measure (DataSpace d)) := (hμ t ht).2.1
    have hgen : ∀ m : ℕ, (Measure.pi (fun _ : Fin m => μ t)) ≪
        (Measure.pi (fun _ : Fin m => (volume : Measure (DataSpace d)))) := by
      intro m
      induction m with
      | zero =>
          unfold MeasureTheory.Measure.AbsolutelyContinuous
          intro s hzero
          by_cases hne : s.Nonempty
          · obtain ⟨y, hy⟩ := hne
            have hsU : s = Set.univ := by
              apply Set.eq_univ_of_forall
              intro x
              have hxy : x = y := Subsingleton.elim _ _
              simpa [hxy] using hy
            subst hsU
            have hmeas : Measure.pi (fun _ : Fin 0 => (volume : Measure (DataSpace d)))
                Set.univ = 1 := by
              rw [MeasureTheory.Measure.pi_univ]
              simp
            rw [hmeas] at hzero
            norm_num at hzero
          · have hsE : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            simp [hsE]
      | succ m ih =>
          let e := MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (m + 1) => DataSpace d) (0 : Fin (m + 1))
          have hmpμ := MeasureTheory.measurePreserving_piFinSuccAbove
            (fun _ : Fin (m + 1) => μ t) (0 : Fin (m + 1))
          have hmpv := MeasureTheory.measurePreserving_piFinSuccAbove
            (fun _ : Fin (m + 1) => (volume : Measure (DataSpace d))) (0 : Fin (m + 1))
          have hprod : (μ t).prod (Measure.pi (fun _ : Fin m => μ t)) ≪
              (volume : Measure (DataSpace d)).prod
                (Measure.pi (fun _ : Fin m => (volume : Measure (DataSpace d)))) :=
            MeasureTheory.Measure.AbsolutelyContinuous.prod hμac ih
          have hmapAC : Measure.map e (Measure.pi (fun _ : Fin (m + 1) => μ t)) ≪
              Measure.map e (Measure.pi (fun _ : Fin (m + 1) => (volume : Measure (DataSpace d)))) := by
            rw [hmpμ.map_eq, hmpv.map_eq]
            exact hprod
          have hback := hmapAC.map (MeasurableEquiv.measurable e.symm)
          have hL : Measure.map e.symm (Measure.map e
              (Measure.pi (fun _ : Fin (m + 1) => μ t))) =
              Measure.pi (fun _ : Fin (m + 1) => μ t) := by
            rw [Measure.map_map (MeasurableEquiv.measurable e.symm) e.measurable]
            simp
          have hR : Measure.map e.symm (Measure.map e
              (Measure.pi (fun _ : Fin (m + 1) => (volume : Measure (DataSpace d))))) =
              Measure.pi (fun _ : Fin (m + 1) => (volume : Measure (DataSpace d))) := by
            rw [Measure.map_map (MeasurableEquiv.measurable e.symm) e.measurable]
            simp
          simpa [hL, hR] using hback
    exact hgen n
  have hsection_pderiv_eq : ∀ (H : (Fin n → DataSpace d) → ℝ)
      (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      DifferentiableAt ℝ H z →
      pderiv (fun y : DataSpace d => H (Function.update z i y)) (z i) a =
        fderiv ℝ H z (Function.update (0 : Fin n → DataSpace d) i (Pi.single a 1)) := by
    intro H z i a hH
    let M : DataSpace d →L[ℝ] (Fin n → DataSpace d) :=
      ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d)))
    have hupd : HasFDerivAt (fun y : DataSpace d => Function.update z i y) M (z i) := by
      simpa [M] using hasFDerivAt_update (𝕜 := ℝ) z (i := i) (y := z i)
    have hH' : HasFDerivAt H (fderiv ℝ H z) (Function.update z i (z i)) := by
      simpa using hH.hasFDerivAt
    have hcomp : HasFDerivAt (fun y : DataSpace d => H (Function.update z i y))
        ((fderiv ℝ H z).comp M) (z i) :=
      hH'.comp (z i) hupd
    have hM_apply : ∀ v : DataSpace d,
        M v = Function.update (0 : Fin n → DataSpace d) i v := by
      intro v
      ext j
      by_cases hj : j = i
      · subst hj
        simp [M, Function.update]
      · simp [M, Function.update, hj]
    unfold pderiv
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hM_apply]
  have h_prod_sum_integral : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (f : DataSpace d → ℝ), Integrable f (μ t) →
      Integrable (fun z : Fin n → DataSpace d => ∑ i : Fin n, f (z i))
          (Measure.pi (fun _ : Fin n => μ t)) ∧
      (∫ z : Fin n → DataSpace d, (∑ i : Fin n, f (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t))) =
        (n : ℝ) * (∫ x : DataSpace d, f x ∂(μ t)) := by
    intro t ht f hf
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    let ν := Measure.pi (fun _ : Fin n => μ t)
    have hI : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun z : Fin n → DataSpace d => f (z i)) ν := by
      intro i _
      exact MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin n => μ t) (i := i) (f := f) hf
    have hsum : Integrable (fun z : Fin n → DataSpace d =>
        ∑ i ∈ (Finset.univ : Finset (Fin n)), f (z i)) ν :=
      MeasureTheory.integrable_finset_sum _ hI
    constructor
    · simpa [ν] using hsum
    · have hIntSum : (∫ z : Fin n → DataSpace d,
          ∑ i ∈ (Finset.univ : Finset (Fin n)), f (z i) ∂ν) =
          ∑ i ∈ (Finset.univ : Finset (Fin n)),
            ∫ z : Fin n → DataSpace d, f (z i) ∂ν :=
        MeasureTheory.integral_finset_sum _ hI
      have heach : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (∫ z : Fin n → DataSpace d, f (z i) ∂ν) =
            ∫ x : DataSpace d, f x ∂(μ t) := by
        intro i _
        exact MeasureTheory.integral_comp_eval
          (μ := fun _ : Fin n => μ t) (i := i) (f := f) hf.aestronglyMeasurable
      have hsumint : (∑ i ∈ (Finset.univ : Finset (Fin n)),
            ∫ z : Fin n → DataSpace d, f (z i) ∂ν) =
          ∑ _i : Fin n, ∫ x : DataSpace d, f x ∂(μ t) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact heach i hi
      rw [show (∫ z : Fin n → DataSpace d, ∑ i : Fin n, f (z i) ∂ν) =
          ∫ z : Fin n → DataSpace d,
            ∑ i ∈ (Finset.univ : Finset (Fin n)), f (z i) ∂ν by simp]
      rw [hIntSum, hsumint]
      simp
  have h_grad_nonneg : ∀ (t : ℝ) (x : DataSpace d),
      0 ≤ gradSq (ψtilde t) x := by
    intro t x
    unfold gradSq
    exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have h_score_prod : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      lam ≠ 0 →
      Integrable (fun x : DataSpace d => (ψ t x) ^ 2) (μ t) ∧
      Integrable (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, (ψ t (z i)) ^ 2)
        (Measure.pi (fun _ : Fin n => μ t)) ∧
      (∫ z : Fin n → DataSpace d,
          (∑ i : Fin n, (ψ t (z i)) ^ 2)
          ∂(Measure.pi (fun _ : Fin n => μ t))) =
        (n : ℝ) * (∫ x : DataSpace d, (ψ t x) ^ 2 ∂(μ t)) := by
    filter_upwards [h_energy, hreg,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hEnergy hRegt ht
    intro hlam_ne
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_ne)
    have hcont : Continuous (ψtilde t) := hRegt.1.continuous
    have hterm_meas : AEStronglyMeasurable
        (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) :=
      (hcont.pow 2).aestronglyMeasurable.const_mul lam
    have hterm_bound : ∀ x : DataSpace d,
        ‖lam * (ψtilde t x) ^ 2‖ ≤
          lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x := by
      intro x
      rw [Real.norm_eq_abs]
      have h1 : 0 ≤ lam * (ψtilde t x) ^ 2 := mul_nonneg hlam0 (sq_nonneg _)
      rw [abs_of_nonneg h1]
      have h2 : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
        mul_nonneg (by linarith) (h_grad_nonneg t x)
      linarith
    have hterm_int : Integrable
        (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) :=
      hEnergy.1.mono' hterm_meas (Filter.Eventually.of_forall hterm_bound)
    have hsqtilde : Integrable (fun x : DataSpace d => (ψtilde t x) ^ 2) (μ t) := by
      have h := hterm_int.const_mul (lam⁻¹)
      refine h.congr ?_
      filter_upwards with x
      field_simp [hlam_ne]
    have hscoreμ : Integrable (fun x : DataSpace d => (ψ t x) ^ 2) (μ t) := by
      refine hsqtilde.congr ?_
      filter_upwards [hRegt.2] with x hx
      simp [hx]
    obtain ⟨hprodI, hprodEq⟩ :=
      h_prod_sum_integral t ht (fun x : DataSpace d => (ψ t x) ^ 2) hscoreμ
    exact ⟨hscoreμ, hprodI, hprodEq⟩
  have h_gradpsi_prod : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      lam ≠ 1 →
      Integrable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) ∧
      Integrable (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, gradSq (ψtilde t) (z i))
        (Measure.pi (fun _ : Fin n => μ t)) ∧
      (∫ z : Fin n → DataSpace d,
          (∑ i : Fin n, gradSq (ψtilde t) (z i))
          ∂(Measure.pi (fun _ : Fin n => μ t))) =
        (n : ℝ) * (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := by
    filter_upwards [h_energy,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hEnergy ht
    intro hlam_ne
    have hmeas : Measurable (fun x : DataSpace d => gradSq (ψtilde t) x) := by
      unfold gradSq
      refine Finset.measurable_sum Finset.univ ?_
      intro a ha
      have hpd := measurable_fderiv_apply_const ℝ (ψtilde t) (Pi.single a 1)
      simpa [pow_two] using hpd.mul hpd
    have hterm_meas : AEStronglyMeasurable
        (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) :=
      (hmeas.const_mul (1 - lam)).aestronglyMeasurable
    have hterm_bound : ∀ x : DataSpace d,
        ‖(1 - lam) * gradSq (ψtilde t) x‖ ≤
          lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x := by
      intro x
      rw [Real.norm_eq_abs]
      have hc : 0 ≤ 1 - lam := by linarith
      have h2 : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
        mul_nonneg hc (h_grad_nonneg t x)
      rw [abs_of_nonneg h2]
      have h1 : 0 ≤ lam * (ψtilde t x) ^ 2 := mul_nonneg hlam0 (sq_nonneg _)
      linarith
    have hterm_int : Integrable
        (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) :=
      hEnergy.1.mono' hterm_meas (Filter.Eventually.of_forall hterm_bound)
    have hgradμ : Integrable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) := by
      have h := hterm_int.const_mul ((1 - lam)⁻¹)
      have hc : (1 - lam) ≠ 0 := by
        intro hzero
        apply hlam_ne
        linarith
      refine h.congr ?_
      filter_upwards with x
      field_simp [hc]
    obtain ⟨hprodI, hprodEq⟩ :=
      h_prod_sum_integral t ht (fun x : DataSpace d => gradSq (ψtilde t) x) hgradμ
    exact ⟨hgradμ, hprodI, hprodEq⟩
  have h_dir_grad_tendsto : ∀ (r : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (v : Fin n → DataSpace d),
      Filter.Tendsto (fun k : ℕ =>
        ∫ z : Fin n → DataSpace d,
          (fderiv ℝ (G r k) z v - fderiv ℝ (FR r) z v) ^ 2
          ∂(Measure.pi (fun _ : Fin n => μ t)))
        Filter.atTop (nhds 0) := by
    intro r t ht v
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    let ν := Measure.pi (fun _ : Fin n => μ t)
    haveI : IsProbabilityMeasure ν := by infer_instance
    obtain ⟨L1, hL10, hFR⟩ := hFR_fderiv_bound r
    obtain ⟨L2, hL20, hG⟩ := hG_fderiv_bound r
    let L : ℝ := max L1 L2
    have hL0 : 0 ≤ L := le_trans hL10 (le_max_left _ _)
    let C : ℝ := (2 * (L * ‖v‖)) ^ 2
    have hbound : Integrable (fun _ : Fin n → DataSpace d => C) ν :=
      integrable_const C
    have hlim : Filter.Tendsto (fun k : ℕ =>
        ∫ z : Fin n → DataSpace d,
          (fderiv ℝ (G r k) z v - fderiv ℝ (FR r) z v) ^ 2 ∂ν)
        Filter.atTop (nhds (∫ _ : Fin n → DataSpace d, (0 : ℝ) ∂ν)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : Fin n → DataSpace d => C) ?_ hbound ?_ ?_
      · intro k
        have hGm := measurable_fderiv_apply_const ℝ (G r k) v
        have hFRm := measurable_fderiv_apply_const ℝ (FR r) v
        have hsub : Measurable (fun z : Fin n → DataSpace d =>
            fderiv ℝ (G r k) z v - fderiv ℝ (FR r) z v) :=
          hGm.sub hFRm
        simpa [pow_two] using (hsub.mul hsub).aestronglyMeasurable
      · intro k
        filter_upwards with z
        have hGle : ‖fderiv ℝ (G r k) z v‖ ≤ L * ‖v‖ := by
          calc
            ‖fderiv ℝ (G r k) z v‖ ≤ ‖fderiv ℝ (G r k) z‖ * ‖v‖ :=
              (fderiv ℝ (G r k) z).le_opNorm v
            _ ≤ L2 * ‖v‖ :=
              mul_le_mul_of_nonneg_right (hG k z) (norm_nonneg v)
            _ ≤ L * ‖v‖ :=
              mul_le_mul_of_nonneg_right (le_max_right L1 L2) (norm_nonneg v)
        have hFRle : ‖fderiv ℝ (FR r) z v‖ ≤ L * ‖v‖ := by
          calc
            ‖fderiv ℝ (FR r) z v‖ ≤ ‖fderiv ℝ (FR r) z‖ * ‖v‖ :=
              (fderiv ℝ (FR r) z).le_opNorm v
            _ ≤ L1 * ‖v‖ :=
              mul_le_mul_of_nonneg_right (hFR z) (norm_nonneg v)
            _ ≤ L * ‖v‖ :=
              mul_le_mul_of_nonneg_right (le_max_left L1 L2) (norm_nonneg v)
        have hLv0 : 0 ≤ L * ‖v‖ := mul_nonneg hL0 (norm_nonneg v)
        have hdiff : |fderiv ℝ (G r k) z v - fderiv ℝ (FR r) z v| ≤
            2 * (L * ‖v‖) := by
          have h1 := abs_sub (fderiv ℝ (G r k) z v) (fderiv ℝ (FR r) z v)
          have h2 : ‖fderiv ℝ (G r k) z v‖ =
              |fderiv ℝ (G r k) z v| := Real.norm_eq_abs _
          have h3 : ‖fderiv ℝ (FR r) z v‖ =
              |fderiv ℝ (FR r) z v| := Real.norm_eq_abs _
          rw [h2] at hGle
          rw [h3] at hFRle
          linarith
        have hdiff_nonneg : 0 ≤ |fderiv ℝ (G r k) z v - fderiv ℝ (FR r) z v| :=
          abs_nonneg _
        have hsq : |(fderiv ℝ (G r k) z v - fderiv ℝ (FR r) z v) ^ 2| ≤
            (2 * (L * ‖v‖)) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), sq]
          have hmul := mul_le_mul hdiff hdiff hdiff_nonneg
            (le_trans hdiff_nonneg hdiff)
          simpa [sq] using hmul
        simpa [C, Real.norm_eq_abs] using hsq
      · have haev_vol : ∀ᵐ z ∂(volume : Measure (Fin n → DataSpace d)),
            Filter.Tendsto (fun k : ℕ => fderiv ℝ (G r k) z v)
              Filter.atTop (nhds (fderiv ℝ (FR r) z v)) :=
          hG_fderiv_tendsto_ae r v
        have haeν : ∀ᵐ z ∂ν,
            Filter.Tendsto (fun k : ℕ => fderiv ℝ (G r k) z v)
              Filter.atTop (nhds (fderiv ℝ (FR r) z v)) :=
          ((MeasureTheory.Measure.ae_le_iff_absolutelyContinuous).2
            (hPiAC t ht)) haev_vol
        filter_upwards [haeν] with z hz
        have hsub : Filter.Tendsto
            (fun k : ℕ => fderiv ℝ (G r k) z v - fderiv ℝ (FR r) z v)
            Filter.atTop (nhds 0) := by
          have hconst : Filter.Tendsto
              (fun _ : ℕ => fderiv ℝ (FR r) z v)
              Filter.atTop (nhds (fderiv ℝ (FR r) z v)) :=
            tendsto_const_nhds
          have h := hz.sub hconst
          simpa using h
        have hmul := hsub.mul hsub
        simpa [pow_two] using hmul
    simpa using hlim
  let psec : ((Fin n → DataSpace d) → ℝ) →
      (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
    fun H z i a =>
      pderiv (fun y : DataSpace d => H (Function.update z i y)) (z i) a
  let vcoord : Fin n → Fin d → (Fin n → DataSpace d) :=
    fun i a => Function.update (0 : Fin n → DataSpace d) i (Pi.single a 1)
  have h_tendsto_finset_sum : ∀ {ι : Type} (s : Finset ι)
      (f : ι → ℕ → ℝ) (l : ι → ℝ),
      (∀ i ∈ s, Filter.Tendsto (fun k : ℕ => f i k) Filter.atTop (nhds (l i))) →
      Filter.Tendsto (fun k : ℕ => ∑ i ∈ s, f i k) Filter.atTop
        (nhds (∑ i ∈ s, l i)) := by
    intro ι s f l hf
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa using (tendsto_const_nhds : Filter.Tendsto
          (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (0 : ℝ)))
    | insert a s ha ih =>
        have haT : Filter.Tendsto (fun k : ℕ => f a k)
            Filter.atTop (nhds (l a)) :=
          hf a (Finset.mem_insert_self a s)
        have hsT : Filter.Tendsto (fun k : ℕ => ∑ i ∈ s, f i k)
            Filter.atTop (nhds (∑ i ∈ s, l i)) :=
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        have hadd := haT.add hsT
        simpa [Finset.sum_insert ha] using hadd
  let R : ((Fin n → DataSpace d) → ℝ) → ℝ → ℝ := fun H t =>
    (1 - lam) * (∫ z : Fin n → DataSpace d,
      (∑ i : Fin n, gradInner (fun y : DataSpace d =>
        H (Function.update z i y)) (ψtilde t) (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t))) +
    lam * (∫ z : Fin n → DataSpace d,
      H z * (∑ i : Fin n, ψ t (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t)))
  have hR_smooth_meas : ∀ r k : ℕ,
      AEMeasurable (fun t : ℝ => R (G r k) t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro r k
    have hs := hsmooth (G r k) (hG_smooth r k) (hG_supp r k)
    have hderiv_meas : AEMeasurable
        (deriv (fun t : ℝ => ∫ z : Fin n → DataSpace d, G r k z
          ∂(Measure.pi (fun _ : Fin n => μ t))))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      aemeasurable_deriv _ _
    refine hderiv_meas.congr ?_
    filter_upwards [hs.2] with t ht
    exact ht.deriv
  have h_score_pair_tendsto : ∀ r : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        lam ≠ 0 →
        Filter.Tendsto (fun k : ℕ =>
          ∫ z : Fin n → DataSpace d,
            G r k z * (∑ i : Fin n, ψ t (z i))
            ∂(Measure.pi (fun _ : Fin n => μ t)))
          Filter.atTop (nhds
            (∫ z : Fin n → DataSpace d,
              FR r z * (∑ i : Fin n, ψ t (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t)))) := by
    intro r
    filter_upwards [h_score_prod, hreg,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hscore hRegt ht
    intro hlam_ne
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    let ν := Measure.pi (fun _ : Fin n => μ t)
    haveI : IsProbabilityMeasure ν := by infer_instance
    obtain ⟨M, hM0, hM⟩ := hFR_bound r
    have hcoord : (fun z : Fin n → DataSpace d => fun i => ψ t (z i)) =ᵐ[ν]
        (fun z : Fin n → DataSpace d => fun i => ψtilde t (z i)) :=
      MeasureTheory.Measure.ae_eq_pi
        (μ := fun _ : Fin n => μ t) (f := fun _ => ψ t)
        (f' := fun _ => ψtilde t) (fun _ => hRegt.2)
    have hS_eq : (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψ t (z i)) =ᵐ[ν]
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψtilde t (z i)) := by
      filter_upwards [hcoord] with z hz
      simpa using congrArg (fun u : Fin n → ℝ => ∑ i : Fin n, u i) hz
    have hpsi_cont : Continuous (ψtilde t) := hRegt.1.continuous
    have hStilde_meas : Measurable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψtilde t (z i)) := by
      exact Finset.measurable_sum Finset.univ (fun i _ =>
        hpsi_cont.measurable.comp (measurable_pi_apply i))
    have hS_strong : AEStronglyMeasurable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψ t (z i)) ν := by
      refine hStilde_meas.aestronglyMeasurable.congr ?_
      exact hS_eq.symm
    let B : (Fin n → DataSpace d) → ℝ := fun z =>
      (n : ℝ) / 2 * M ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin n, (ψ t (z i)) ^ 2
    have hscore' := hscore hlam_ne
    have hBI : Integrable B ν := by
      have hconst : Integrable (fun _ : Fin n → DataSpace d =>
          (n : ℝ) / 2 * M ^ 2) ν := integrable_const _
      have hsum : Integrable (fun z : Fin n → DataSpace d =>
          (1 / 2 : ℝ) * ∑ i : Fin n, (ψ t (z i)) ^ 2) ν :=
        hscore'.2.1.const_mul (1 / 2 : ℝ)
      simpa [B] using hconst.add hsum
    have hlim : Filter.Tendsto (fun k : ℕ =>
        ∫ z : Fin n → DataSpace d,
          G r k z * (∑ i : Fin n, ψ t (z i)) ∂ν)
        Filter.atTop (nhds
          (∫ z : Fin n → DataSpace d,
            FR r z * (∑ i : Fin n, ψ t (z i)) ∂ν)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence B ?_ hBI ?_ ?_
      · intro k
        exact (hG_smooth r k).continuous.aestronglyMeasurable.mul hS_strong
      · intro k
        filter_upwards with z
        have hGle : |G r k z| ≤ M := hG_abs_bound r hM k z
        have hG2 : (G r k z) ^ 2 ≤ M ^ 2 := by
          have hsq := sq_le_sq' (neg_abs_le (G r k z)) (le_abs_self (G r k z))
          nlinarith [abs_le.mp hGle |>.1, abs_le.mp hGle |>.2, abs_nonneg (G r k z), hM0]
        have hSabs : |∑ i : Fin n, ψ t (z i)| ≤
            ∑ i : Fin n, |ψ t (z i)| :=
          Finset.abs_sum_le_sum_abs _ _
        calc
          ‖G r k z * (∑ i : Fin n, ψ t (z i))‖
              = |G r k z| * |∑ i : Fin n, ψ t (z i)| := by
                rw [Real.norm_eq_abs, abs_mul]
          _ ≤ |G r k z| * ∑ i : Fin n, |ψ t (z i)| :=
                mul_le_mul_of_nonneg_left hSabs (abs_nonneg _)
          _ = ∑ i : Fin n, |G r k z| * |ψ t (z i)| := by
                rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin n,
                ((G r k z) ^ 2 + (ψ t (z i)) ^ 2) / 2 := by
                refine Finset.sum_le_sum ?_
                intro i hi
                have hnonneg : 0 ≤ (|G r k z| - |ψ t (z i)|) ^ 2 := sq_nonneg _
                have hprod : |G r k z| * |ψ t (z i)| =
                    |G r k z * ψ t (z i)| := (abs_mul _ _).symm
                rw [hprod]
                have hsqabsG : |G r k z| ^ 2 = (G r k z) ^ 2 := by
                  rw [sq_abs]
                have hsqabsP : |ψ t (z i)| ^ 2 = (ψ t (z i)) ^ 2 := by
                  rw [sq_abs]
                nlinarith
          _ = (n : ℝ) * (G r k z) ^ 2 / 2 +
                (1 / 2 : ℝ) * ∑ i : Fin n, (ψ t (z i)) ^ 2 := by
                have hsplit : (∑ i : Fin n,
                    ((G r k z) ^ 2 + (ψ t (z i)) ^ 2) / 2) =
                    (∑ i : Fin n, (G r k z) ^ 2 / 2) +
                    (∑ i : Fin n, (ψ t (z i)) ^ 2 / 2) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  ring
                rw [hsplit]
                have hsum1 : (∑ i : Fin n, (G r k z) ^ 2 / 2) =
                    (n : ℝ) * (G r k z) ^ 2 / 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                  simp [nsmul_eq_mul]
                  ring
                have hsum2 : (∑ i : Fin n, (ψ t (z i)) ^ 2 / 2) =
                    (1 / 2 : ℝ) * ∑ i : Fin n, (ψ t (z i)) ^ 2 := by
                  calc
                    (∑ i : Fin n, (ψ t (z i)) ^ 2 / 2)
                        = ∑ i : Fin n, (1 / 2 : ℝ) * (ψ t (z i)) ^ 2 := by
                          refine Finset.sum_congr rfl ?_
                          intro i hi
                          ring
                    _ = (1 / 2 : ℝ) * ∑ i : Fin n, (ψ t (z i)) ^ 2 := by
                          rw [Finset.mul_sum]
                rw [hsum1, hsum2]
          _ ≤ (n : ℝ) / 2 * M ^ 2 +
                (1 / 2 : ℝ) * ∑ i : Fin n, (ψ t (z i)) ^ 2 := by
                have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                have hterm : (n : ℝ) * (G r k z) ^ 2 / 2 ≤
                    (n : ℝ) / 2 * M ^ 2 := by
                  calc
                    (n : ℝ) * (G r k z) ^ 2 / 2 =
                        (n : ℝ) * ((G r k z) ^ 2 / 2) := by ring
                    _ ≤ (n : ℝ) * (M ^ 2 / 2) :=
                        mul_le_mul_of_nonneg_left
                          (div_le_div_of_nonneg_right hG2 (by norm_num : (0:ℝ) ≤ 2)) hn0
                    _ = (n : ℝ) / 2 * M ^ 2 := by ring
                linarith
      · filter_upwards with z
        have hconst : Filter.Tendsto
            (fun _ : ℕ => ∑ i : Fin n, ψ t (z i))
            Filter.atTop (nhds (∑ i : Fin n, ψ t (z i))) :=
          tendsto_const_nhds
        exact (hG_tendsto_value r z).mul hconst
    simpa [ν] using hlim
  have h_grad_pair_tendsto : ∀ r : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        lam ≠ 1 →
        Filter.Tendsto (fun k : ℕ =>
          ∫ z : Fin n → DataSpace d,
            (∑ i : Fin n,
              gradInner (fun y : DataSpace d =>
                G r k (Function.update z i y)) (ψtilde t) (z i))
            ∂(Measure.pi (fun _ : Fin n => μ t)))
          Filter.atTop (nhds
            (∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d =>
                  FR r (Function.update z i y)) (ψtilde t) (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t)))) := by
    intro r
    filter_upwards [h_gradpsi_prod, hpsi_bounds, hreg,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hgradpsi hpb hRegt ht
    intro hlam_ne1
    haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
    let ν := Measure.pi (fun _ : Fin n => μ t)
    haveI : IsProbabilityMeasure ν := by infer_instance
    have hgradprodI := (hgradpsi hlam_ne1).2.1
    have hψgrad_bound := (hpb.2.1) hlam_ne1
    obtain ⟨L, hL0, hGbd⟩ := hG_fderiv_bound r
    let gradP : (Fin n → DataSpace d) → Fin n × Fin d → ℝ :=
      fun z p => pderiv (ψtilde t) (z p.1) p.2
    let pairH : ((Fin n → DataSpace d) → ℝ) →
        (Fin n → DataSpace d) → ℝ :=
      fun H z => ∑ p : Fin n × Fin d,
        psec H z p.1 p.2 * gradP z p
    have hgradP_meas : ∀ p : Fin n × Fin d,
        Measurable (fun z : Fin n → DataSpace d => gradP z p) := by
      intro p
      exact (measurable_fderiv_apply_const ℝ (ψtilde t) (Pi.single p.2 1)).comp
        (measurable_pi_apply p.1)
    have hpairG_meas : ∀ k : ℕ,
        AEStronglyMeasurable (fun z : Fin n → DataSpace d =>
          pairH (G r k) z) ν := by
      intro k
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin d)),
          Measurable (fun z : Fin n → DataSpace d =>
            psec (G r k) z p.1 p.2 * gradP z p) := by
        intro p _
        have hpd : Measurable (fun z : Fin n → DataSpace d =>
            psec (G r k) z p.1 p.2) := by
          have hmeas : Measurable (fun z : Fin n → DataSpace d =>
              fderiv ℝ (G r k) z (vcoord p.1 p.2)) :=
            measurable_fderiv_apply_const ℝ (G r k) (vcoord p.1 p.2)
          have hfun : (fun z : Fin n → DataSpace d =>
              psec (G r k) z p.1 p.2) =
              (fun z : Fin n → DataSpace d =>
                fderiv ℝ (G r k) z (vcoord p.1 p.2)) := by
            funext z
            exact hsection_pderiv_eq (G r k) z p.1 p.2
              (((hG_smooth r k).differentiable (by simp)) z)
          rw [hfun]
          exact hmeas
        exact hpd.mul (hgradP_meas p)
      have hsum : Measurable (fun z : Fin n → DataSpace d =>
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin d)),
            psec (G r k) z p.1 p.2 * gradP z p) :=
        Finset.measurable_sum _ hterm
      simpa [pairH] using hsum.aestronglyMeasurable
    have hFRdiffν : ∀ᵐ z ∂ν, DifferentiableAt ℝ (FR r) z :=
      ((MeasureTheory.Measure.ae_le_iff_absolutelyContinuous).2
        (hPiAC t ht)) (hFR_ae_diff r)
    have hpconv : ∀ p : Fin n × Fin d,
        ∀ᵐ z ∂ν, Filter.Tendsto
          (fun k : ℕ => psec (G r k) z p.1 p.2)
          Filter.atTop (nhds (psec (FR r) z p.1 p.2)) := by
      intro p
      have hconv_vol : ∀ᵐ z ∂(volume : Measure (Fin n → DataSpace d)),
          Filter.Tendsto (fun k : ℕ =>
            fderiv ℝ (G r k) z (vcoord p.1 p.2))
            Filter.atTop (nhds (fderiv ℝ (FR r) z (vcoord p.1 p.2))) :=
        hG_fderiv_tendsto_ae r (vcoord p.1 p.2)
      have hconvν : ∀ᵐ z ∂ν,
          Filter.Tendsto (fun k : ℕ =>
            fderiv ℝ (G r k) z (vcoord p.1 p.2))
            Filter.atTop (nhds (fderiv ℝ (FR r) z (vcoord p.1 p.2))) :=
        ((MeasureTheory.Measure.ae_le_iff_absolutelyContinuous).2
          (hPiAC t ht)) hconv_vol
      filter_upwards [hconvν, hFRdiffν] with z hconv hdiff
      have hseq : (fun k : ℕ => psec (G r k) z p.1 p.2) =
          (fun k : ℕ => fderiv ℝ (G r k) z (vcoord p.1 p.2)) := by
        funext k
        exact hsection_pderiv_eq (G r k) z p.1 p.2
          (((hG_smooth r k).differentiable (by simp)) z)
      have hlim : psec (FR r) z p.1 p.2 =
          fderiv ℝ (FR r) z (vcoord p.1 p.2) :=
        hsection_pderiv_eq (FR r) z p.1 p.2 hdiff
      rw [hseq, hlim]
      exact hconv
    have hallconv : ∀ᵐ z ∂ν, ∀ p : Fin n × Fin d,
        Filter.Tendsto (fun k : ℕ => psec (G r k) z p.1 p.2)
          Filter.atTop (nhds (psec (FR r) z p.1 p.2)) :=
      (Filter.eventually_all).2 hpconv
    let Cg : ℝ := ∑ p : Fin n × Fin d,
      (L * ‖vcoord p.1 p.2‖) ^ 2
    let B : (Fin n → DataSpace d) → ℝ := fun z =>
      (Cg + ∑ i : Fin n, gradSq (ψtilde t) (z i)) / 2
    have hBI : Integrable B ν := by
      have hconst : Integrable (fun _ : Fin n → DataSpace d => Cg) ν :=
        integrable_const Cg
      simpa [B, add_div] using (hconst.add hgradprodI).div_const 2
    have hlim : Filter.Tendsto (fun k : ℕ =>
        ∫ z : Fin n → DataSpace d, pairH (G r k) z ∂ν)
        Filter.atTop (nhds
          (∫ z : Fin n → DataSpace d, pairH (FR r) z ∂ν)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence B ?_ hBI ?_ ?_
      · intro k
        exact hpairG_meas k
      · intro k
        filter_upwards with z
        have hterm_bound : ∀ p : Fin n × Fin d,
            |psec (G r k) z p.1 p.2| ≤ L * ‖vcoord p.1 p.2‖ := by
          intro p
          have hfun : psec (G r k) z p.1 p.2 =
              fderiv ℝ (G r k) z (vcoord p.1 p.2) :=
            hsection_pderiv_eq (G r k) z p.1 p.2
              (((hG_smooth r k).differentiable (by simp)) z)
          rw [hfun]
          calc
            |fderiv ℝ (G r k) z (vcoord p.1 p.2)|
                = ‖fderiv ℝ (G r k) z (vcoord p.1 p.2)‖ :=
                  (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (G r k) z‖ * ‖vcoord p.1 p.2‖ :=
                  (fderiv ℝ (G r k) z).le_opNorm _
            _ ≤ L * ‖vcoord p.1 p.2‖ :=
                  mul_le_mul_of_nonneg_right (hGbd k z) (norm_nonneg _)
        have hsum_abs : |∑ p : Fin n × Fin d,
            psec (G r k) z p.1 p.2 * gradP z p| ≤
            ∑ p : Fin n × Fin d,
              |psec (G r k) z p.1 p.2 * gradP z p| :=
          Finset.abs_sum_le_sum_abs _ _
        have hsum_bound : (∑ p : Fin n × Fin d,
              |psec (G r k) z p.1 p.2 * gradP z p|) ≤
            (∑ p : Fin n × Fin d,
                (psec (G r k) z p.1 p.2) ^ 2 +
              ∑ p : Fin n × Fin d, (gradP z p) ^ 2) / 2 := by
          calc
            (∑ p : Fin n × Fin d,
                |psec (G r k) z p.1 p.2 * gradP z p|)
                = ∑ p : Fin n × Fin d,
                    (|psec (G r k) z p.1 p.2| *
                      |gradP z p|) := by
                    refine Finset.sum_congr rfl ?_
                    intro p hp
                    rw [abs_mul]
            _ ≤ ∑ p : Fin n × Fin d,
                  ((psec (G r k) z p.1 p.2) ^ 2 +
                    (gradP z p) ^ 2) / 2 := by
                  refine Finset.sum_le_sum ?_
                  intro p hp
                  have hnonneg := sq_nonneg
                    (|psec (G r k) z p.1 p.2| - |gradP z p|)
                  have hsq1 : |psec (G r k) z p.1 p.2| ^ 2 =
                      (psec (G r k) z p.1 p.2) ^ 2 := by rw [sq_abs]
                  have hsq2 : |gradP z p| ^ 2 = (gradP z p) ^ 2 := by rw [sq_abs]
                  nlinarith
            _ = ((∑ p : Fin n × Fin d,
                    (psec (G r k) z p.1 p.2) ^ 2) +
                  (∑ p : Fin n × Fin d, (gradP z p) ^ 2)) / 2 := by
                  rw [← Finset.sum_div, Finset.sum_add_distrib]
        have hsq_bound : (∑ p : Fin n × Fin d,
            (psec (G r k) z p.1 p.2) ^ 2) ≤ Cg := by
          refine Finset.sum_le_sum ?_
          intro p hp
          have hb := hterm_bound p
          have hb0 : 0 ≤ L * ‖vcoord p.1 p.2‖ :=
            mul_nonneg hL0 (norm_nonneg _)
          have hbabs : |psec (G r k) z p.1 p.2| ≤
              |L * ‖vcoord p.1 p.2‖| := by
            rwa [abs_of_nonneg hb0]
          have hsq := (sq_le_sq).2 hbabs
          simpa [sq_abs] using hsq
        have hgradP_sum : (∑ p : Fin n × Fin d, (gradP z p) ^ 2) =
            ∑ i : Fin n, gradSq (ψtilde t) (z i) := by
          simp [gradP, gradSq, pderiv, Fintype.sum_prod_type]
        rw [Real.norm_eq_abs]
        calc
          |pairH (G r k) z| ≤ ∑ p : Fin n × Fin d,
              |psec (G r k) z p.1 p.2 * gradP z p| := hsum_abs
          _ ≤ _ := hsum_bound
          _ ≤ (Cg + ∑ i : Fin n, gradSq (ψtilde t) (z i)) / 2 := by
                have := hsq_bound
                have hgradP_sum' : (∑ p : Fin n × Fin d, (gradP z p) ^ 2) =
                    ∑ i : Fin n, gradSq (ψtilde t) (z i) := hgradP_sum
                rw [hgradP_sum']
                linarith
          _ = B z := rfl
      · filter_upwards [hallconv] with z hz
        have hsumT := h_tendsto_finset_sum
          (Finset.univ : Finset (Fin n × Fin d))
          (fun p k => psec (G r k) z p.1 p.2 * gradP z p)
          (fun p => psec (FR r) z p.1 p.2 * gradP z p)
          (by
            intro p hp
            have hc : Filter.Tendsto (fun _ : ℕ => gradP z p)
                Filter.atTop (nhds (gradP z p)) := tendsto_const_nhds
            exact (hz p).mul hc)
        simpa [pairH] using hsumT
    simpa [ν, pairH, gradP, psec, gradInner, Fintype.sum_prod_type] using hlim
  have hR_k_tendsto : ∀ r : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Filter.Tendsto (fun k : ℕ => R (G r k) t)
          Filter.atTop (nhds (R (FR r) t)) := by
    intro r
    filter_upwards [h_score_pair_tendsto r, h_grad_pair_tendsto r,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hscore hgrad ht
    by_cases hlam0 : lam = 0
    · have hA := hgrad (by simpa [hlam0])
      simpa [R, hlam0] using hA
    · by_cases hlam1 : lam = 1
      · have hB := hscore (by simpa [hlam1])
        simpa [R, hlam1] using hB
      · have hA := hgrad hlam1
        have hB := hscore hlam0
        have hcomb := (hA.const_mul (1 - lam)).add (hB.const_mul lam)
        simpa [R, add_mul] using hcomb
  have h_score_diff_bound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        lam ≠ 0 → ∀ k : ℕ,
          |(∫ z : Fin n → DataSpace d,
              G r k z * (∑ i : Fin n, ψ t (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t))) -
            (∫ z : Fin n → DataSpace d,
              FR r z * (∑ i : Fin n, ψ t (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t)))| ≤
            ((n : ℝ) * (2 * (Classical.choose (hFR_bound r))) ^ 2) +
              (∫ z : Fin n → DataSpace d,
                (∑ i : Fin n, (ψ t (z i)) ^ 2)
                ∂(Measure.pi (fun _ : Fin n => μ t))) := by
    intro r
    let M := Classical.choose (hFR_bound r)
    have hM0 : 0 ≤ M := (Classical.choose_spec (hFR_bound r)).1
    have hM : ∀ z : Fin n → DataSpace d, |FR r z| ≤ M :=
      (Classical.choose_spec (hFR_bound r)).2
    let C : ℝ := (n : ℝ) * (2 * M) ^ 2
    refine ⟨C, ?_, ?_⟩
    · dsimp [C]
      exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    · filter_upwards [h_score_prod, hreg,
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hscore hRegt ht
      intro hlam_ne k
      haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
      let ν := Measure.pi (fun _ : Fin n => μ t)
      haveI : IsProbabilityMeasure ν := by infer_instance
      have hscore' := hscore hlam_ne
      have hcoord : (fun z : Fin n → DataSpace d => fun i => ψ t (z i)) =ᵐ[ν]
          (fun z : Fin n → DataSpace d => fun i => ψtilde t (z i)) :=
        MeasureTheory.Measure.ae_eq_pi
          (μ := fun _ : Fin n => μ t) (f := fun _ => ψ t)
          (f' := fun _ => ψtilde t) (fun _ => hRegt.2)
      have hS_eq : (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψ t (z i)) =ᵐ[ν]
          (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψtilde t (z i)) := by
        filter_upwards [hcoord] with z hz
        simpa using congrArg (fun u : Fin n → ℝ => ∑ i : Fin n, u i) hz
      have hStilde_meas : Measurable
          (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψtilde t (z i)) :=
        Finset.measurable_sum Finset.univ (fun i _ =>
          hRegt.1.continuous.measurable.comp (measurable_pi_apply i))
      have hS_strong : AEStronglyMeasurable
          (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψ t (z i)) ν :=
        hStilde_meas.aestronglyMeasurable.congr hS_eq.symm
      let B : (Fin n → DataSpace d) → ℝ := fun z =>
        C + ∑ i : Fin n, (ψ t (z i)) ^ 2
      have hBI : Integrable B ν := by
        have hconst : Integrable (fun _ : Fin n → DataSpace d => C) ν :=
          integrable_const _
        simpa [B] using hconst.add hscore'.2.1
      have hpoint : ∀ (z : Fin n → DataSpace d) (A : ℝ), |A| ≤ 2 * M →
          ‖A * (∑ i : Fin n, ψ t (z i))‖ ≤
            C + ∑ i : Fin n, (ψ t (z i)) ^ 2 := by
        intro z A hA
        have hSabs : |∑ i : Fin n, ψ t (z i)| ≤
            ∑ i : Fin n, |ψ t (z i)| :=
          Finset.abs_sum_le_sum_abs _ _
        calc
          ‖A * (∑ i : Fin n, ψ t (z i))‖
              = |A| * |∑ i : Fin n, ψ t (z i)| := by
                rw [Real.norm_eq_abs, abs_mul]
          _ ≤ (2 * M) * ∑ i : Fin n, |ψ t (z i)| :=
                mul_le_mul hA hSabs (abs_nonneg _) (by linarith)
          _ = ∑ i : Fin n, (2 * M) * |ψ t (z i)| := by
                rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin n,
                ((2 * M) ^ 2 + (ψ t (z i)) ^ 2) := by
                refine Finset.sum_le_sum ?_
                intro i hi
                have hnonneg : 0 ≤ ((2 * M) - |ψ t (z i)|) ^ 2 :=
                  sq_nonneg _
                have hsq2 : |ψ t (z i)| ^ 2 = (ψ t (z i)) ^ 2 := by rw [sq_abs]
                nlinarith
          _ = C + ∑ i : Fin n, (ψ t (z i)) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin]
                simp only [nsmul_eq_mul]
                dsimp [C]
      have hU_bound : ∀ (H : (Fin n → DataSpace d) → ℝ), Continuous H →
          (∀ z, |H z| ≤ M) →
          Integrable (fun z : Fin n → DataSpace d =>
            H z * (∑ i : Fin n, ψ t (z i))) ν := by
        intro H hHcont hHbd
        refine hBI.mono' (hHcont.aestronglyMeasurable.mul hS_strong) ?_
        filter_upwards with z
        have hle : |H z| ≤ 2 * M := by linarith [hHbd z, hM0]
        have h := hpoint z (H z) hle
        simpa [B, Real.norm_eq_abs] using h
      have hUG : Integrable (fun z : Fin n → DataSpace d =>
          G r k z * (∑ i : Fin n, ψ t (z i))) ν :=
        hU_bound (G r k) (hG_smooth r k).continuous
          (fun z => hG_abs_bound r hM k z)
      have hUF : Integrable (fun z : Fin n → DataSpace d =>
          FR r z * (∑ i : Fin n, ψ t (z i))) ν :=
        hU_bound (FR r) (hFR_cont r) hM
      have hsub_int : (∫ z : Fin n → DataSpace d,
            G r k z * (∑ i : Fin n, ψ t (z i)) ∂ν) -
          (∫ z : Fin n → DataSpace d,
            FR r z * (∑ i : Fin n, ψ t (z i)) ∂ν) =
          ∫ z : Fin n → DataSpace d,
            (G r k z - FR r z) * (∑ i : Fin n, ψ t (z i)) ∂ν := by
        rw [← MeasureTheory.integral_sub hUG hUF]
        congr 1
        ext z
        ring
      have hdiff_meas : AEStronglyMeasurable
          (fun z : Fin n → DataSpace d =>
            (G r k z - FR r z) * (∑ i : Fin n, ψ t (z i))) ν :=
        (((hG_smooth r k).continuous.sub (hFR_cont r)).aestronglyMeasurable).mul hS_strong
      have hdiff_bound : ∀ z : Fin n → DataSpace d,
          ‖(G r k z - FR r z) * (∑ i : Fin n, ψ t (z i))‖ ≤
            C + ∑ i : Fin n, (ψ t (z i)) ^ 2 := by
        intro z
        have hGle : |G r k z| ≤ M := hG_abs_bound r hM k z
        have hFRle : |FR r z| ≤ M := hM z
        have hd : |G r k z - FR r z| ≤ 2 * M := by
          have h1 := abs_sub (G r k z) (FR r z)
          linarith
        have h := hpoint z (G r k z - FR r z) hd
        simpa [Real.norm_eq_abs] using h
      have hdiffI : Integrable (fun z : Fin n → DataSpace d =>
          (G r k z - FR r z) * (∑ i : Fin n, ψ t (z i))) ν :=
        hBI.mono' hdiff_meas (Filter.Eventually.of_forall hdiff_bound)
      have main : |(∫ z : Fin n → DataSpace d,
            G r k z * (∑ i : Fin n, ψ t (z i)) ∂ν) -
          (∫ z : Fin n → DataSpace d,
            FR r z * (∑ i : Fin n, ψ t (z i)) ∂ν)| ≤
          ∫ z : Fin n → DataSpace d,
            (C + ∑ i : Fin n, (ψ t (z i)) ^ 2) ∂ν := by
        rw [hsub_int]
        have h1 := abs_integral_le_integral_abs
          (f := fun z : Fin n → DataSpace d =>
            (G r k z - FR r z) * (∑ i : Fin n, ψ t (z i)))
          (μ := ν)
        refine le_trans h1 ?_
        exact MeasureTheory.integral_mono hdiffI.norm hBI
          (fun z => hdiff_bound z)
      have hint_eval : (∫ z : Fin n → DataSpace d,
            (C + ∑ i : Fin n, (ψ t (z i)) ^ 2) ∂ν) =
          C + (∫ z : Fin n → DataSpace d,
            (∑ i : Fin n, (ψ t (z i)) ^ 2) ∂ν) := by
        have hconst_int : (∫ _ : Fin n → DataSpace d, C ∂ν) = C := by simp
        rw [MeasureTheory.integral_add (integrable_const C) hscore'.2.1, hconst_int]
      rw [hint_eval] at main
      simpa [ν, C, M] using main
  have h_grad_diff_bound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        lam ≠ 1 → ∀ k : ℕ,
          |(∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d =>
                  G r k (Function.update z i y)) (ψtilde t) (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t))) -
            (∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d =>
                  FR r (Function.update z i y)) (ψtilde t) (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t)))| ≤
            C + (∫ z : Fin n → DataSpace d,
              (∑ i : Fin n, gradSq (ψtilde t) (z i))
              ∂(Measure.pi (fun _ : Fin n => μ t))) := by
    intro r
    obtain ⟨Lg, hLg0, hGbd⟩ := hG_fderiv_bound r
    obtain ⟨Lf, hLf0, hFbd⟩ := hFR_fderiv_bound r
    let L : ℝ := max Lg Lf
    have hL0 : 0 ≤ L := le_trans hLg0 (le_max_left _ _)
    let C : ℝ := ∑ p : Fin n × Fin d,
      (2 * L * ‖vcoord p.1 p.2‖) ^ 2
    refine ⟨C, ?_, ?_⟩
    · dsimp [C]
      exact Finset.sum_nonneg (fun p hp => sq_nonneg _)
    · filter_upwards [h_gradpsi_prod, hreg,
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hgradpsi hRegt ht
      intro hlam_ne k
      haveI : IsProbabilityMeasure (μ t) := (hμ t ht).1
      let ν := Measure.pi (fun _ : Fin n => μ t)
      haveI : IsProbabilityMeasure ν := by infer_instance
      have hgradprodI := (hgradpsi hlam_ne).2.1
      let gradP : (Fin n → DataSpace d) → Fin n × Fin d → ℝ :=
        fun z p => pderiv (ψtilde t) (z p.1) p.2
      let gradSum : (Fin n → DataSpace d) → ℝ := fun z =>
        ∑ p : Fin n × Fin d, (gradP z p) ^ 2
      have hgradSum_int : Integrable gradSum ν := by
        have hfun : gradSum = fun z => ∑ i : Fin n,
            gradSq (ψtilde t) (z i) := by
          funext z
          simp [gradSum, gradP, gradSq, pderiv, Fintype.sum_prod_type]
        rw [hfun]
        exact hgradprodI
      have hFRdiffν : ∀ᵐ z ∂ν, DifferentiableAt ℝ (FR r) z :=
        ((MeasureTheory.Measure.ae_le_iff_absolutelyContinuous).2
          (hPiAC t ht)) (hFR_ae_diff r)
      let pairH : ((Fin n → DataSpace d) → ℝ) →
          (Fin n → DataSpace d) → ℝ := fun H z =>
        ∑ p : Fin n × Fin d, psec H z p.1 p.2 * gradP z p
      have hgradP_meas : ∀ p : Fin n × Fin d,
          Measurable (fun z : Fin n → DataSpace d => gradP z p) := by
        intro p
        exact (measurable_fderiv_apply_const ℝ (ψtilde t) (Pi.single p.2 1)).comp
          (measurable_pi_apply p.1)
      have hpair_abs_bound : ∀ (z : Fin n → DataSpace d)
          (A : Fin n × Fin d → ℝ) (L0 : ℝ), 0 ≤ L0 →
          (∀ p, |A p| ≤ L0 * ‖vcoord p.1 p.2‖) →
          |∑ p : Fin n × Fin d, A p * gradP z p| ≤
            (∑ p : Fin n × Fin d, (L0 * ‖vcoord p.1 p.2‖) ^ 2) +
              gradSum z := by
        intro z A L0 hL00 hA
        calc
          |∑ p : Fin n × Fin d, A p * gradP z p|
              ≤ ∑ p : Fin n × Fin d, |A p * gradP z p| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p : Fin n × Fin d, |A p| * |gradP z p| := by
                refine Finset.sum_congr rfl ?_
                intro p hp
                rw [abs_mul]
          _ ≤ ∑ p : Fin n × Fin d,
                ((L0 * ‖vcoord p.1 p.2‖) ^ 2 +
                  (gradP z p) ^ 2) := by
                refine Finset.sum_le_sum ?_
                intro p hp
                have hb0 : 0 ≤ L0 * ‖vcoord p.1 p.2‖ :=
                  mul_nonneg hL00 (norm_nonneg _)
                have hAabs : |A p| ≤ |L0 * ‖vcoord p.1 p.2‖| := by
                  rw [abs_of_nonneg hb0]
                  exact hA p
                have hAp2 : (A p) ^ 2 ≤
                    (L0 * ‖vcoord p.1 p.2‖) ^ 2 := by
                  have hsq := (sq_le_sq).2 hAabs
                  simpa [sq_abs] using hsq
                have hn := sq_nonneg (|A p| - |gradP z p|)
                have hs1 : |A p| ^ 2 = (A p) ^ 2 := sq_abs _
                have hs2 : |gradP z p| ^ 2 = (gradP z p) ^ 2 := sq_abs _
                nlinarith
          _ = (∑ p : Fin n × Fin d,
                  (L0 * ‖vcoord p.1 p.2‖) ^ 2) + gradSum z := by
                rw [Finset.sum_add_distrib]
      let C1 : ℝ := ∑ p : Fin n × Fin d,
        (L * ‖vcoord p.1 p.2‖) ^ 2
      let B1 : (Fin n → DataSpace d) → ℝ := fun z =>
        C1 + gradSum z
      have hB1I : Integrable B1 ν := by
        simpa [B1] using (integrable_const (μ := ν) C1).add hgradSum_int
      have hG_pair_meas : AEStronglyMeasurable
          (fun z : Fin n → DataSpace d => pairH (G r k) z) ν := by
        have hterm : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin d)),
            Measurable (fun z : Fin n → DataSpace d =>
              psec (G r k) z p.1 p.2 * gradP z p) := by
          intro p _
          have hpd : Measurable (fun z : Fin n → DataSpace d =>
              psec (G r k) z p.1 p.2) := by
            have hmeas : Measurable (fun z : Fin n → DataSpace d =>
                fderiv ℝ (G r k) z (vcoord p.1 p.2)) :=
              measurable_fderiv_apply_const ℝ (G r k) (vcoord p.1 p.2)
            have hfun : (fun z : Fin n → DataSpace d =>
                psec (G r k) z p.1 p.2) =
                (fun z : Fin n → DataSpace d =>
                  fderiv ℝ (G r k) z (vcoord p.1 p.2)) := by
              funext z
              exact hsection_pderiv_eq (G r k) z p.1 p.2
                (((hG_smooth r k).differentiable (by simp)) z)
            rw [hfun]
            exact hmeas
          exact hpd.mul (hgradP_meas p)
        have hsum : Measurable (fun z : Fin n → DataSpace d =>
            ∑ p ∈ (Finset.univ : Finset (Fin n × Fin d)),
              psec (G r k) z p.1 p.2 * gradP z p) :=
          Finset.measurable_sum _ hterm
        simpa [pairH] using hsum.aestronglyMeasurable
      have hG_pair_I : Integrable (fun z : Fin n → DataSpace d =>
          pairH (G r k) z) ν := by
        refine hB1I.mono' hG_pair_meas ?_
        filter_upwards with z
        have hb := hpair_abs_bound z
          (fun p => psec (G r k) z p.1 p.2) L hL0 ?_
        · simpa [Real.norm_eq_abs, B1, C1] using hb
        · intro p
          change |psec (G r k) z p.1 p.2| ≤ L * ‖vcoord p.1 p.2‖
          have hfun : psec (G r k) z p.1 p.2 =
              fderiv ℝ (G r k) z (vcoord p.1 p.2) :=
            hsection_pderiv_eq (G r k) z p.1 p.2
              (((hG_smooth r k).differentiable (by simp)) z)
          rw [hfun]
          calc
            |fderiv ℝ (G r k) z (vcoord p.1 p.2)|
                = ‖fderiv ℝ (G r k) z (vcoord p.1 p.2)‖ :=
                  (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (G r k) z‖ * ‖vcoord p.1 p.2‖ :=
                  (fderiv ℝ (G r k) z).le_opNorm _
            _ ≤ L * ‖vcoord p.1 p.2‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                  exact le_trans (hGbd k z) (le_max_left _ _)
      have hF_pair_meas : AEStronglyMeasurable
          (fun z : Fin n → DataSpace d => pairH (FR r) z) ν := by
        have hterm_meas : Measurable (fun z : Fin n → DataSpace d =>
            ∑ p : Fin n × Fin d,
              fderiv ℝ (FR r) z (vcoord p.1 p.2) * gradP z p) := by
          refine Finset.measurable_sum _ ?_
          intro p hp
          exact (measurable_fderiv_apply_const ℝ (FR r) (vcoord p.1 p.2)).mul
            (hgradP_meas p)
        refine hterm_meas.aestronglyMeasurable.congr ?_
        filter_upwards [hFRdiffν] with z hz
        simp only [pairH]
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hEq : psec (FR r) z p.1 p.2 =
            fderiv ℝ (FR r) z (vcoord p.1 p.2) :=
          hsection_pderiv_eq (FR r) z p.1 p.2 hz
        rw [hEq]
      have hF_pair_I : Integrable (fun z : Fin n → DataSpace d =>
          pairH (FR r) z) ν := by
        refine hB1I.mono' hF_pair_meas ?_
        filter_upwards [hFRdiffν] with z hz
        have hb := hpair_abs_bound z
          (fun p => psec (FR r) z p.1 p.2) L hL0 ?_
        · simpa [Real.norm_eq_abs, B1, C1] using hb
        · intro p
          change |psec (FR r) z p.1 p.2| ≤ L * ‖vcoord p.1 p.2‖
          have hEq : psec (FR r) z p.1 p.2 =
              fderiv ℝ (FR r) z (vcoord p.1 p.2) :=
            hsection_pderiv_eq (FR r) z p.1 p.2 hz
          rw [hEq]
          calc
            |fderiv ℝ (FR r) z (vcoord p.1 p.2)|
                = ‖fderiv ℝ (FR r) z (vcoord p.1 p.2)‖ :=
                  (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (FR r) z‖ * ‖vcoord p.1 p.2‖ :=
                  (fderiv ℝ (FR r) z).le_opNorm _
            _ ≤ L * ‖vcoord p.1 p.2‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                  exact le_trans (hFbd z) (le_max_right _ _)
      let Bd : (Fin n → DataSpace d) → ℝ := fun z =>
        C + gradSum z
      have hBdI : Integrable Bd ν := by
        simpa [Bd] using (integrable_const (μ := ν) C).add hgradSum_int
      have hDiff_pair_meas : AEStronglyMeasurable
          (fun z : Fin n → DataSpace d =>
            pairH (G r k) z - pairH (FR r) z) ν :=
        hG_pair_meas.sub hF_pair_meas
      have hDiff_bound_ae : ∀ᵐ z ∂ν,
          ‖pairH (G r k) z - pairH (FR r) z‖ ≤ Bd z := by
        filter_upwards [hFRdiffν] with z hz
        have hdiff_eq : pairH (G r k) z - pairH (FR r) z =
            ∑ p : Fin n × Fin d,
              (psec (G r k) z p.1 p.2 - psec (FR r) z p.1 p.2) *
                gradP z p := by
          simp only [pairH, sub_mul, Finset.sum_sub_distrib]
        rw [hdiff_eq, Real.norm_eq_abs]
        have hb := hpair_abs_bound z
          (fun p => psec (G r k) z p.1 p.2 - psec (FR r) z p.1 p.2)
          (2 * L) (mul_nonneg (by norm_num) hL0) ?_
        · have hEq : (∑ p : Fin n × Fin d,
                (2 * L * ‖vcoord p.1 p.2‖) ^ 2) + gradSum z = Bd z := by
            change (∑ p : Fin n × Fin d,
                (2 * L * ‖vcoord p.1 p.2‖) ^ 2) + gradSum z =
              C + gradSum z
            have hCdef : C = (∑ p : Fin n × Fin d,
                (2 * L * ‖vcoord p.1 p.2‖) ^ 2) := rfl
            rw [hCdef]
          rw [← hEq]
          exact hb
        · intro p
          dsimp only
          have hGfun : psec (G r k) z p.1 p.2 =
              fderiv ℝ (G r k) z (vcoord p.1 p.2) :=
            hsection_pderiv_eq (G r k) z p.1 p.2
              (((hG_smooth r k).differentiable (by simp)) z)
          have hFfun : psec (FR r) z p.1 p.2 =
              fderiv ℝ (FR r) z (vcoord p.1 p.2) :=
            hsection_pderiv_eq (FR r) z p.1 p.2 hz
          rw [hGfun, hFfun]
          have hGle : ‖fderiv ℝ (G r k) z (vcoord p.1 p.2)‖ ≤
              L * ‖vcoord p.1 p.2‖ := by
            calc
              ‖fderiv ℝ (G r k) z (vcoord p.1 p.2)‖ ≤
                  ‖fderiv ℝ (G r k) z‖ * ‖vcoord p.1 p.2‖ :=
                (fderiv ℝ (G r k) z).le_opNorm _
              _ ≤ L * ‖vcoord p.1 p.2‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact le_trans (hGbd k z) (le_max_left _ _)
          have hFle : ‖fderiv ℝ (FR r) z (vcoord p.1 p.2)‖ ≤
              L * ‖vcoord p.1 p.2‖ := by
            calc
              ‖fderiv ℝ (FR r) z (vcoord p.1 p.2)‖ ≤
                  ‖fderiv ℝ (FR r) z‖ * ‖vcoord p.1 p.2‖ :=
                (fderiv ℝ (FR r) z).le_opNorm _
              _ ≤ L * ‖vcoord p.1 p.2‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact le_trans (hFbd z) (le_max_right _ _)
          have hreal : |fderiv ℝ (G r k) z (vcoord p.1 p.2) -
                fderiv ℝ (FR r) z (vcoord p.1 p.2)| ≤
              2 * (L * ‖vcoord p.1 p.2‖) := by
            have h1 := abs_sub (fderiv ℝ (G r k) z (vcoord p.1 p.2))
              (fderiv ℝ (FR r) z (vcoord p.1 p.2))
            have h2 : |fderiv ℝ (G r k) z (vcoord p.1 p.2)| ≤
                L * ‖vcoord p.1 p.2‖ := by
              rw [← Real.norm_eq_abs]
              exact hGle
            have h3 : |fderiv ℝ (FR r) z (vcoord p.1 p.2)| ≤
                L * ‖vcoord p.1 p.2‖ := by
              rw [← Real.norm_eq_abs]
              exact hFle
            linarith
          simpa only [mul_assoc] using hreal
      have hDiff_pair_I : Integrable (fun z : Fin n → DataSpace d =>
          pairH (G r k) z - pairH (FR r) z) ν :=
        hBdI.mono' hDiff_pair_meas hDiff_bound_ae
      have hmain : |(∫ z : Fin n → DataSpace d,
            pairH (G r k) z ∂ν) - (∫ z : Fin n → DataSpace d,
            pairH (FR r) z ∂ν)| ≤
          ∫ z : Fin n → DataSpace d, Bd z ∂ν := by
        rw [← MeasureTheory.integral_sub hG_pair_I hF_pair_I]
        have hmono : (∫ z : Fin n → DataSpace d,
              ‖pairH (G r k) z - pairH (FR r) z‖ ∂ν) ≤
            ∫ z : Fin n → DataSpace d, Bd z ∂ν :=
          MeasureTheory.integral_mono_ae
            (α := Fin n → DataSpace d) (E := ℝ) (μ := ν)
            (f := fun z : Fin n → DataSpace d =>
              ‖pairH (G r k) z - pairH (FR r) z‖)
            (g := Bd) hDiff_pair_I.norm hBdI hDiff_bound_ae
        exact le_trans abs_integral_le_integral_abs hmono
      have hintBd : (∫ z : Fin n → DataSpace d, Bd z ∂ν) =
          C + (∫ z : Fin n → DataSpace d, gradSum z ∂ν) := by
        dsimp [Bd]
        rw [MeasureTheory.integral_add (integrable_const C) hgradSum_int,
          MeasureTheory.integral_const]
        have hreal : ν.real Set.univ = 1 := by
          change (ν Set.univ).toReal = 1
          rw [MeasureTheory.IsProbabilityMeasure.measure_univ]
          norm_num
        rw [hreal, one_smul]
      rw [hintBd] at hmain
      have hpG : (fun z : Fin n → DataSpace d => pairH (G r k) z) =
          fun z => (∑ i : Fin n,
            gradInner (fun y : DataSpace d =>
              G r k (Function.update z i y)) (ψtilde t) (z i)) := by
        funext z
        simp only [pairH, psec, gradP, gradInner, Fintype.sum_prod_type]
      have hpF : (fun z : Fin n → DataSpace d => pairH (FR r) z) =
          fun z => (∑ i : Fin n,
            gradInner (fun y : DataSpace d =>
              FR r (Function.update z i y)) (ψtilde t) (z i)) := by
        funext z
        simp only [pairH, psec, gradP, gradInner, Fintype.sum_prod_type]
      have hsum_eq : gradSum = fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, gradSq (ψtilde t) (z i) := by
        funext z
        simp only [gradSum, gradP, gradSq, pderiv, Fintype.sum_prod_type]
      rw [hpG, hpF, hsum_eq] at hmain
      simpa only [ν] using hmain
  have hR_step_bound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ k : ℕ,
        |R (G r k) t - R (FR r) t| ≤ C + 2 * (n : ℝ) * g t := by
    intro r
    let Ks : ℝ := (n : ℝ) * (2 * Classical.choose (hFR_bound r)) ^ 2
    have hKs0 : 0 ≤ Ks := by
      dsimp [Ks]
      exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    have hCs := (Classical.choose_spec (h_score_diff_bound r)).2
    let Cg := Classical.choose (h_grad_diff_bound r)
    have hCg0 : 0 ≤ Cg := (Classical.choose_spec (h_grad_diff_bound r)).1
    have hCg := (Classical.choose_spec (h_grad_diff_bound r)).2
    have hlam_nonneg0 : 0 ≤ lam := hlam0
    have hlam_le_one0 : lam ≤ 1 := hlam1
    refine ⟨Ks + Cg, add_nonneg hKs0 hCg0, ?_⟩
    filter_upwards [hCs, hCg, h_score_prod, h_gradpsi_prod, hpsi_bounds,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with
      t hSt hGt hscore hgradpsi hpb ht
    have hgt : 0 ≤ g t := hg_nonneg t ht
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hng0 : 0 ≤ (n : ℝ) * g t := mul_nonneg hn0 hgt
    have hhalf0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let SI : ℝ := ∫ z : Fin n → DataSpace d,
      (∑ i : Fin n, (ψ t (z i)) ^ 2)
      ∂(Measure.pi (fun _ : Fin n => μ t))
    let GI : ℝ := ∫ z : Fin n → DataSpace d,
      (∑ i : Fin n, gradSq (ψtilde t) (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t))
    have hS : lam ≠ 0 → SI ≤ (n : ℝ) * (g t / lam) := by
      intro hne
      dsimp [SI]
      rw [(hscore hne).2.2]
      exact mul_le_mul_of_nonneg_left (hpb.2.2 hne) hn0
    have hG : lam ≠ 1 → GI ≤ (n : ℝ) * (g t / (1 - lam)) := by
      intro hne
      dsimp [GI]
      rw [(hgradpsi hne).2.2]
      exact mul_le_mul_of_nonneg_left (hpb.2.1 hne) hn0
    intro k
    let AG : ℝ := ∫ z : Fin n → DataSpace d,
      (∑ i : Fin n, gradInner (fun y : DataSpace d =>
        G r k (Function.update z i y)) (ψtilde t) (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t))
    let AF : ℝ := ∫ z : Fin n → DataSpace d,
      (∑ i : Fin n, gradInner (fun y : DataSpace d =>
        FR r (Function.update z i y)) (ψtilde t) (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t))
    let BG : ℝ := ∫ z : Fin n → DataSpace d,
      G r k z * (∑ i : Fin n, ψ t (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t))
    let BF : ℝ := ∫ z : Fin n → DataSpace d,
      FR r z * (∑ i : Fin n, ψ t (z i))
      ∂(Measure.pi (fun _ : Fin n => μ t))
    have hdiff : R (G r k) t - R (FR r) t =
        (1 - lam) * (AG - AF) + lam * (BG - BF) := by
      dsimp [R, AG, AF, BG, BF]
      ring
    have hWA : (1 - lam) * |AG - AF| ≤ Cg + (n : ℝ) * g t := by
      by_cases h1 : lam = 1
      · rw [h1]
        simp only [sub_self, zero_mul]
        exact add_nonneg hCg0 hng0
      · have hA := hGt h1 k
        have hc1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le_one0
        have hA1 := mul_le_mul_of_nonneg_left hA hc1
        have hGI := hG h1
        have hne : 1 - lam ≠ 0 := by
          intro hzero
          exact h1 (sub_eq_zero.mp hzero).symm
        have hm := mul_le_mul_of_nonneg_left hGI hc1
        have heq : (1 - lam) * ((n : ℝ) * (g t / (1 - lam))) =
            (n : ℝ) * g t := by
          have hnd : (n : ℝ) * (g t / (1 - lam)) =
              ((n : ℝ) * g t) / (1 - lam) := (mul_div_assoc _ _ _).symm
          rw [hnd, mul_div_cancel₀ ((n : ℝ) * g t) hne]
        rw [heq] at hm
        rw [mul_add] at hA1
        have hcoef : (1 - lam) * Cg ≤ Cg :=
          mul_le_of_le_one_left hCg0 (sub_le_self 1 hlam_nonneg0)
        exact le_trans hA1 (add_le_add hcoef hm)
    have hWB : lam * |BG - BF| ≤ Ks + (n : ℝ) * g t := by
      by_cases h0 : lam = 0
      · rw [h0]
        simp only [zero_mul]
        exact add_nonneg hKs0 hng0
      · have hB := hSt h0 k
        have hB1 := mul_le_mul_of_nonneg_left hB hlam_nonneg0
        have hSI := hS h0
        have hm := mul_le_mul_of_nonneg_left hSI hlam_nonneg0
        have heq : lam * ((n : ℝ) * (g t / lam)) = (n : ℝ) * g t := by
          have hnd : (n : ℝ) * (g t / lam) = ((n : ℝ) * g t) / lam :=
            (mul_div_assoc _ _ _).symm
          rw [hnd, mul_div_cancel₀ ((n : ℝ) * g t) h0]
        rw [heq] at hm
        rw [mul_add] at hB1
        have hcoef : lam * Ks ≤ Ks :=
          mul_le_of_le_one_left hKs0 hlam_le_one0
        exact le_trans hB1 (add_le_add hcoef hm)
    have hc1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le_one0
    have habs : |(1 - lam) * (AG - AF) + lam * (BG - BF)| ≤
        (1 - lam) * |AG - AF| + lam * |BG - BF| := by
      calc
        |(1 - lam) * (AG - AF) + lam * (BG - BF)| ≤
            |(1 - lam) * (AG - AF)| + |lam * (BG - BF)| := abs_add_le _ _
        _ = (1 - lam) * |AG - AF| + lam * |BG - BF| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hlam_nonneg0]
    have hsum := add_le_add hWA hWB
    have hsum2 : (Cg + (n : ℝ) * g t) + (Ks + (n : ℝ) * g t) =
        Ks + Cg + 2 * (n : ℝ) * g t := by ring
    rw [hdiff]
    exact le_trans habs (le_trans hsum (le_of_eq hsum2))
  have hR_FR_meas : ∀ r : ℕ,
      AEMeasurable (fun t : ℝ => R (FR r) t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro r
    have hle : volume.restrict (Set.Ioo (0 : ℝ) 1) ≤
        volume.restrict (Set.Icc (0 : ℝ) 1) :=
      Measure.restrict_mono (fun x hx => Set.Ioo_subset_Icc_self hx) le_rfl
    have hconv : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        Tendsto (fun k : ℕ => R (G r k) t) atTop (nhds (R (FR r) t)) :=
      MeasureTheory.ae_mono hle (hR_k_tendsto r)
    exact aemeasurable_of_tendsto_metrizable_ae'
      (fun k => hR_smooth_meas r k) hconv
  have hR_k_L1 : ∀ r : ℕ,
      Tendsto (fun k : ℕ =>
        ∫ t : ℝ, |R (G r k) t - R (FR r) t|
          ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)))
        atTop (nhds 0) := by
    intro r
    obtain ⟨C, hC0, hstep⟩ := hR_step_bound r
    let B : ℝ → ℝ := fun t => C + 2 * (n : ℝ) * g t
    have hle : volume.restrict (Set.Ioo (0 : ℝ) 1) ≤
        volume.restrict (Set.Icc (0 : ℝ) 1) :=
      Measure.restrict_mono (fun x hx => Set.Ioo_subset_Icc_self hx) le_rfl
    have hgIoo : Integrable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hg_int.mono_measure hle
    have hBI : Integrable B (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      dsimp [B]
      exact (integrable_const C).add (hgIoo.const_mul (2 * (n : ℝ)))
    have hlim : Tendsto (fun k : ℕ =>
        ∫ t : ℝ, |R (G r k) t - R (FR r) t|
          ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)))
        atTop (nhds (∫ t : ℝ, (0 : ℝ)
          ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence B ?_ hBI ?_ ?_
      · intro k
        exact (((hR_smooth_meas r k).sub (hR_FR_meas r)).abs).aestronglyMeasurable
      · intro k
        filter_upwards [MeasureTheory.ae_mono hle (hstep)] with t ht
        rw [Real.norm_eq_abs, abs_abs]
        exact ht k
      · filter_upwards [MeasureTheory.ae_mono hle (hR_k_tendsto r)] with t ht
        simpa only [sub_self, abs_zero] using
          (ht.sub_const (R (FR r) t)).abs
    rw [MeasureTheory.integral_zero] at hlim
    exact hlim
  have hAC_FTC : ∀ (f g : ℝ → ℝ),
      AbsolutelyContinuousOnInterval f 0 1 →
      AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) →
      Integrable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) →
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        HasDerivAt f (g t) t) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f t - f 0 = ∫ s : ℝ in (0 : ℝ)..t, g s := by
    intro f g hf hgm hgi hder t ht
    exact (ac_ftc_interval_95780615 f g hf hgm hgi hder).1 t ht
  have hRG_int : ∀ r k : ℕ,
      Integrable (R (G r k)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro r k
    have hs := hsmooth (G r k) (hG_smooth r k) (hG_supp r k)
    have hIoc : Integrable
        (deriv (fun t : ℝ => ∫ z : Fin n → DataSpace d, G r k z
          ∂(Measure.pi (fun _ : Fin n => μ t))))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by norm_num : (0 : ℝ) ≤ 1)).1 hs.1.intervalIntegrable_deriv
    have hle : volume.restrict (Set.Ioo (0 : ℝ) 1) ≤
        volume.restrict (Set.Ioc (0 : ℝ) 1) :=
      Measure.restrict_mono
        (fun x hx => show x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hx.1, le_of_lt hx.2⟩) le_rfl
    refine (hIoc.mono_measure hle).congr ?_
    filter_upwards [hs.2] with t ht
    exact ht.deriv
  have hInt_k : ∀ (r k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (∫ z : Fin n → DataSpace d, G r k z
          ∂(Measure.pi (fun _ : Fin n => μ t))) -
        (∫ z : Fin n → DataSpace d, G r k z
          ∂(Measure.pi (fun _ : Fin n => μ 0))) =
      ∫ s : ℝ in (0 : ℝ)..t, R (G r k) s := by
    intro r k t ht
    have hs := hsmooth (G r k) (hG_smooth r k) (hG_supp r k)
    exact hAC_FTC _ _ hs.1 (hR_smooth_meas r k).aestronglyMeasurable
      (hRG_int r k) hs.2 t ht
  have hRFR_int : ∀ r : ℕ,
      Integrable (R (FR r)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro r
    obtain ⟨C, hC0, hstep⟩ := hR_step_bound r
    have hle : volume.restrict (Set.Ioo (0 : ℝ) 1) ≤
        volume.restrict (Set.Icc (0 : ℝ) 1) :=
      Measure.restrict_mono (fun x hx => Set.Ioo_subset_Icc_self hx) le_rfl
    have hstep' := MeasureTheory.ae_mono hle hstep
    have hgIoo : Integrable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hg_int.mono_measure hle
    let B : ℝ → ℝ := fun t => C + 2 * (n : ℝ) * g t
    have hBI : Integrable B (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      dsimp [B]
      exact (integrable_const C).add (hgIoo.const_mul (2 * (n : ℝ)))
    have hdom : Integrable (fun t : ℝ => ‖R (G r 0) t‖ + B t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hRG_int r 0).norm.add hBI
    have hFR_strong : AEStronglyMeasurable
        (fun t : ℝ => R (FR r) t) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      obtain ⟨g0, hgm, hg_eq⟩ := hR_FR_meas r
      exact hgm.aestronglyMeasurable.congr hg_eq.symm
    refine hdom.mono' hFR_strong ?_
    filter_upwards [hstep'] with t ht
    have h0 : ‖R (G r 0) t - R (FR r) t‖ ≤ B t := by
      rw [Real.norm_eq_abs]
      exact ht 0
    have htri : R (FR r) t = R (G r 0) t - (R (G r 0) t - R (FR r) t) := by ring
    rw [htri]
    exact le_trans (norm_sub_le _ _) (add_le_add le_rfl h0)
  have hInt_r : ∀ (r : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (∫ z : Fin n → DataSpace d, FR r z
          ∂(Measure.pi (fun _ : Fin n => μ t))) -
        (∫ z : Fin n → DataSpace d, FR r z
          ∂(Measure.pi (fun _ : Fin n => μ 0))) =
      ∫ s : ℝ in (0 : ℝ)..t, R (FR r) s := by
    intro r t ht
    let Aseq : ℕ → ℝ := fun k =>
      (∫ z : Fin n → DataSpace d, G r k z
          ∂(Measure.pi (fun _ : Fin n => μ t))) -
        (∫ z : Fin n → DataSpace d, G r k z
          ∂(Measure.pi (fun _ : Fin n => μ 0)))
    let Cseq : ℕ → ℝ := fun k =>
      ∫ s : ℝ in Set.Ioo (0 : ℝ) t, R (G r k) s
    let D : ℝ := ∫ s : ℝ in Set.Ioo (0 : ℝ) t, R (FR r) s
    have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    have hkt : ∀ k : ℕ,
        Integrable (R (G r k)) (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
      intro k
      exact (hRG_int r k).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hFt : Integrable (R (FR r)) (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
      (hRFR_int r).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hCeqA : ∀ k : ℕ, Cseq k = Aseq k := by
      intro k
      dsimp [Cseq, Aseq]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1,
        ← hInt_k r k t ht]
    have hAt : Tendsto Aseq atTop
        (nhds ((∫ z : Fin n → DataSpace d, FR r z
            ∂(Measure.pi (fun _ : Fin n => μ t))) -
          (∫ z : Fin n → DataSpace d, FR r z
            ∂(Measure.pi (fun _ : Fin n => μ 0))))) :=
      (h_value_int_tendsto r t ht).sub
        (h_value_int_tendsto r 0 ⟨le_rfl, zero_le_one⟩)
    have hCbound : ∀ k : ℕ, |Cseq k - D| ≤
        ∫ s : ℝ in Set.Ioo (0 : ℝ) 1,
          |R (G r k) s - R (FR r) s| := by
      intro k
      dsimp [Cseq, D]
      rw [← MeasureTheory.integral_sub (hkt k) hFt]
      have h1 : |∫ s : ℝ in Set.Ioo (0 : ℝ) t,
            (R (G r k) s - R (FR r) s)|
          ≤ ∫ s : ℝ in Set.Ioo (0 : ℝ) t,
            |R (G r k) s - R (FR r) s| := by
        exact abs_integral_le_integral_abs
      refine le_trans h1 ?_
      refine MeasureTheory.setIntegral_mono_set
        (s := Set.Ioo (0 : ℝ) t) (t := Set.Ioo (0 : ℝ) 1)
        (f := fun s : ℝ => |R (G r k) s - R (FR r) s|)
        ?_ ?_ ?_
      · exact ((hRG_int r k).sub (hRFR_int r)).norm
      · exact Filter.Eventually.of_forall (fun s => abs_nonneg _)
      · exact Filter.Eventually.of_forall (fun s hs => hsub hs)
    have hnorm : Tendsto (fun k : ℕ => ‖Cseq k - D‖) atTop (nhds 0) := by
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) (hR_k_L1 r)
      simpa [Real.norm_eq_abs] using hCbound k
    have hC0 : Tendsto (fun k : ℕ => Cseq k - D) atTop (nhds 0) :=
      (tendsto_zero_iff_norm_tendsto_zero
        (f := fun k : ℕ => Cseq k - D)).mpr hnorm
    have hC : Tendsto Cseq atTop (nhds D) := by
      simpa using hC0.add_const D
    have hAonC : Tendsto Cseq atTop
        (nhds ((∫ z : Fin n → DataSpace d, FR r z
            ∂(Measure.pi (fun _ : Fin n => μ t))) -
          (∫ z : Fin n → DataSpace d, FR r z
            ∂(Measure.pi (fun _ : Fin n => μ 0))))) := by
      refine hAt.congr' ?_
      exact Filter.Eventually.of_forall (fun k => (hCeqA k).symm)
    have hD : D = (∫ z : Fin n → DataSpace d, FR r z
          ∂(Measure.pi (fun _ : Fin n => μ t))) -
        (∫ z : Fin n → DataSpace d, FR r z
          ∂(Measure.pi (fun _ : Fin n => μ 0))) :=
      tendsto_nhds_unique hC hAonC
    have hDint : D = ∫ s : ℝ in (0 : ℝ)..t, R (FR r) s := by
      dsimp [D]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1]
    exact hD.symm.trans hDint
  have hFR_int_tendsto : ∀ (t0 : ℝ), t0 ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun r : ℕ => ∫ z : Fin n → DataSpace d, FR r z
          ∂(Measure.pi (fun _ : Fin n => μ t0))) atTop
        (nhds (∫ z : Fin n → DataSpace d, F z
          ∂(Measure.pi (fun _ : Fin n => μ t0)))) := by
    intro t0 ht0
    haveI : IsProbabilityMeasure (μ t0) := (hμ t0 ht0).1
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ t0)) := by infer_instance
    have hbound : Integrable (fun z : Fin n → DataSpace d => ‖F z‖)
        (Measure.pi (fun _ : Fin n => μ t0)) := (hF_int t0 ht0).norm
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z : Fin n → DataSpace d => ‖F z‖) ?_ hbound ?_ ?_
    · intro r
      exact (hFR_cont r).aestronglyMeasurable
    · intro r
      filter_upwards with z
      dsimp [FR]
      rw [abs_mul, abs_of_nonneg (hcut_nonneg r z)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hcut_le_one r z)
    · filter_upwards with z
      simpa [FR] using (hcut_tendsto_one z).mul tendsto_const_nhds
  have hFR_locallip : ∀ r : ℕ, LocallyLipschitz (FR r) := by
    intro r
    obtain ⟨Lr, hLr0, hLr⟩ := hFR_lip_global r
    let K : NNReal := ⟨Lr, hLr0⟩
    have hlip : LipschitzWith K (FR r) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      dsimp [K]
      exact hLr x y
    exact hlip.locallyLipschitz
  have hR_FR_strong : ∀ r : ℕ,
      AEStronglyMeasurable (fun t : ℝ => R (FR r) t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro r
    obtain ⟨u, hu, hueq⟩ := hR_FR_meas r
    exact hu.aestronglyMeasurable.congr hueq.symm
  obtain ⟨Cb, hCb0, hCblip⟩ := hcut_lip
  let Lseq : ℕ → ℝ := fun r => Cb / ((r : ℝ) + 1)
  have hLseq0 : ∀ r : ℕ, 0 ≤ Lseq r := fun r =>
    div_nonneg hCb0 (by positivity)
  have hLseqT : Tendsto Lseq atTop (nhds 0) := by
    dsimp [Lseq]
    simpa using (tendsto_const_nhds.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 1)) atTop (nhds 0)))
  have hvnorm : ∀ (i : Fin n) (a : Fin d), ‖vcoord i a‖ ≤ 1 := by
    intro i a
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 ?_
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [vcoord, Function.update_self]
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 ?_
      intro b
      by_cases hb : b = a
      · subst hb
        simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hb]
    · simp [vcoord, Function.update_of_ne hj]
  have hFr_deriv : ∀ᵐ z ∂(Measure.pi (fun _ : Fin n => (volume : Measure (DataSpace d)))),
      (∀ i : Fin n,
        DifferentiableAt ℝ
          (fun y : DataSpace d => F (Function.update z i y)) (z i)) ∧
      (∀ (r : ℕ) (i : Fin n),
        DifferentiableAt ℝ
          (fun y : DataSpace d => FR r (Function.update z i y)) (z i)) ∧
      (∀ (i : Fin n) (a : Fin d),
        Tendsto
          (fun r : ℕ =>
            pderiv (fun y : DataSpace d => FR r (Function.update z i y)) (z i) a)
          atTop
          (nhds (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a))) ∧
      (∀ (r : ℕ) (i : Fin n) (a : Fin d),
        |pderiv (fun y : DataSpace d => FR r (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a|
        ≤ |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
            Lseq r * |F z|) := by
    filter_upwards [hF_ae_diff] with z hzF
    have hupd : ∀ i : Fin n, DifferentiableAt ℝ
        (fun y : DataSpace d => Function.update z i y) (z i) := by
      intro i
      exact (hasFDerivAt_update z (i := i) (z i)).differentiableAt
    have hFsec : ∀ i : Fin n, DifferentiableAt ℝ
        (fun y : DataSpace d => F (Function.update z i y)) (z i) := by
      intro i
      have hzF' : DifferentiableAt ℝ F (Function.update z i (z i)) := by
        convert hzF using 1
        ext j
        by_cases hj : j = i <;> simp [Function.update, hj]
      exact hzF'.comp (z i) (hupd i)
    have hFRz : ∀ r : ℕ, DifferentiableAt ℝ (FR r) z := by
      intro r
      dsimp [FR]
      exact (hcut_diff r z).mul hzF
    have hFRsec : ∀ (r : ℕ) (i : Fin n), DifferentiableAt ℝ
        (fun y : DataSpace d => FR r (Function.update z i y)) (z i) := by
      intro r i
      have hFRz' : DifferentiableAt ℝ (FR r) (Function.update z i (z i)) := by
        convert hFRz r using 1
        ext j
        by_cases hj : j = i <;> simp [Function.update, hj]
      exact hFRz'.comp (z i) (hupd i)
    refine ⟨hFsec, hFRsec, ?_, ?_⟩
    · intro i a
      have hSF : pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a =
          fderiv ℝ F z (vcoord i a) := hsection_pderiv_eq F z i a hzF
      have hSFR : ∀ r : ℕ,
          pderiv (fun y : DataSpace d => FR r (Function.update z i y)) (z i) a =
          fderiv ℝ (FR r) z (vcoord i a) := fun r =>
        hsection_pderiv_eq (FR r) z i a (hFRz r)
      have hterm : ∀ r : ℕ,
          pderiv (fun y : DataSpace d => FR r (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a =
          (cut r z - 1) * fderiv ℝ F z (vcoord i a) +
            F z * fderiv ℝ (cut r) z (vcoord i a) := by
        intro r
        rw [hSFR r, hSF]
        dsimp [FR]
        change fderiv ℝ (cut r * F) z (vcoord i a) - fderiv ℝ F z (vcoord i a) =
          (cut r z - 1) * fderiv ℝ F z (vcoord i a) +
            F z * fderiv ℝ (cut r) z (vcoord i a)
        rw [fderiv_mul (hcut_diff r z) hzF]
        simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
        ring
      have h1 : Tendsto (fun r : ℕ =>
          (cut r z - 1) * fderiv ℝ F z (vcoord i a)) atTop (nhds 0) := by
        have h := ((hcut_tendsto_one z).sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))).mul_const
          (fderiv ℝ F z (vcoord i a))
        simpa using h
      have h2 : Tendsto (fun r : ℕ =>
          F z * fderiv ℝ (cut r) z (vcoord i a)) atTop (nhds 0) := by
        have hsqueeze : Tendsto (fun r : ℕ =>
            |F z| * (Cb / ((r : ℝ) + 1))) atTop (nhds 0) := by
          simpa using (tendsto_const_nhds.mul hLseqT :
            Tendsto (fun r : ℕ => |F z| * Lseq r) atTop (nhds (|F z| * 0)))
        refine (tendsto_zero_iff_norm_tendsto_zero).mpr ?_
        refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) hsqueeze
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hCblip r z (vcoord i a) (hvnorm i a)) (abs_nonneg _)
      have hsum := h1.add h2
      rw [zero_add] at hsum
      have hdiff0 : Tendsto (fun r : ℕ =>
          pderiv (fun y : DataSpace d => FR r (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a)
          atTop (nhds 0) := by
        refine hsum.congr' ?_
        exact Filter.Eventually.of_forall (fun r => (hterm r).symm)
      have hadd := hdiff0.add_const
        (pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a)
      simpa using hadd
    · intro r i a
      have hSF : pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a =
          fderiv ℝ F z (vcoord i a) := hsection_pderiv_eq F z i a hzF
      have hSFR : pderiv (fun y : DataSpace d => FR r (Function.update z i y)) (z i) a =
          fderiv ℝ (FR r) z (vcoord i a) :=
        hsection_pderiv_eq (FR r) z i a (hFRz r)
      have hcut_le : |cut r z - 1| ≤ 1 := by
        rw [abs_of_nonpos]
        · linarith [hcut_le_one r z, hcut_nonneg r z]
        · linarith [hcut_le_one r z, hcut_nonneg r z]
      have hdiff_eq :
          pderiv (fun y : DataSpace d => FR r (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a =
          (cut r z - 1) * fderiv ℝ F z (vcoord i a) +
            F z * fderiv ℝ (cut r) z (vcoord i a) := by
        rw [hSFR, hSF]
        dsimp [FR]
        change fderiv ℝ (cut r * F) z (vcoord i a) - fderiv ℝ F z (vcoord i a) =
          (cut r z - 1) * fderiv ℝ F z (vcoord i a) +
            F z * fderiv ℝ (cut r) z (vcoord i a)
        rw [fderiv_mul (hcut_diff r z) hzF]
        simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
        ring
      rw [hdiff_eq]
      calc
        |(cut r z - 1) * fderiv ℝ F z (vcoord i a) +
            F z * fderiv ℝ (cut r) z (vcoord i a)|
            ≤ |(cut r z - 1) * fderiv ℝ F z (vcoord i a)| +
              |F z * fderiv ℝ (cut r) z (vcoord i a)| := abs_add_le _ _
        _ = |cut r z - 1| * |fderiv ℝ F z (vcoord i a)| +
              |F z| * |fderiv ℝ (cut r) z (vcoord i a)| := by
              rw [abs_mul, abs_mul]
        _ ≤ 1 * |fderiv ℝ F z (vcoord i a)| +
              |F z| * (Cb / ((r : ℝ) + 1)) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right hcut_le (abs_nonneg _))
                (mul_le_mul_of_nonneg_left
                  (hCblip r z (vcoord i a) (hvnorm i a)) (abs_nonneg _))
        _ = |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| +
              Lseq r * |F z| := by
              rw [hSF]
              dsimp [Lseq]
              ring
  have hFr_dom : ∀ (r : ℕ) (z : Fin n → DataSpace d), |FR r z| ≤ |F z| := by
    intro r z
    dsimp [FR]
    rw [abs_mul, abs_of_nonneg (hcut_nonneg r z)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hcut_le_one r z)
  have hFr_pt : ∀ z : Fin n → DataSpace d,
      Tendsto (fun r : ℕ => FR r z) atTop (nhds (F z)) := by
    intro z
    simpa [FR] using (hcut_tendsto_one z).mul tendsto_const_nhds
  have hcutoff := cutoff_pairing_l1_convergence_784cddc4
    d n (Nat.succ_le_of_lt hn) lam hlam0 hlam1 μ hμ
    (fun t : ℝ => Measure.pi (fun _ : Fin n => μ t)) (fun _ => rfl)
    ψ ψtilde g hg_nonneg hg_int
    (by filter_upwards [hreg, hg_bound] with t htreg htbound
        exact ⟨htreg.1, htreg.2, htbound⟩)
    F hF_lip hF_int hF2_meas hgrad_meas hF2_int hgrad_int
    FR hFR_locallip Lseq hLseq0 hLseqT hFr_dom hFr_pt hFr_deriv
    R (fun _ _ => rfl) hR_FR_strong
  obtain ⟨hPairInt, hRFmeas, hRFint, hDiffInt, hTend⟩ := hcutoff
  let ν : ℝ → Measure (Fin n → DataSpace d) := fun t => Measure.pi (fun _ : Fin n => μ t)
  have hRF_RF : IntegrableOn (fun t : ℝ => R F t) (Set.Ioo (0 : ℝ) 1) volume := hRFint
  have hInt_F : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ z : Fin n → DataSpace d, F z ∂(ν t)) -
        (∫ z : Fin n → DataSpace d, F z ∂(ν 0)) =
      ∫ s : ℝ in (0 : ℝ)..t, R F s := by
    intro t ht
    let Aseq : ℕ → ℝ := fun r =>
      (∫ z : Fin n → DataSpace d, FR r z ∂(ν t)) -
        (∫ z : Fin n → DataSpace d, FR r z ∂(ν 0))
    let Cseq : ℕ → ℝ := fun r =>
      ∫ s : ℝ in Set.Ioo (0 : ℝ) t, R (FR r) s
    let D : ℝ := ∫ s : ℝ in Set.Ioo (0 : ℝ) t, R F s
    have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    have hFt : Integrable (fun s : ℝ => R F s)
        (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
      hRFint.mono_set hsub
    have hDiffFull : ∀ r : ℕ, Integrable
        (fun s : ℝ => R (FR r) s - R F s)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      intro r
      exact (hRFR_int r).sub hRFint
    have hCeqA : ∀ r : ℕ, Cseq r = Aseq r := by
      intro r
      dsimp [Cseq, Aseq, ν]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1,
        ← hInt_r r t ht]
    have hAt : Tendsto Aseq atTop
        (nhds ((∫ z : Fin n → DataSpace d, F z ∂(ν t)) -
          (∫ z : Fin n → DataSpace d, F z ∂(ν 0)))) := by
      dsimp [Aseq, ν]
      exact (hFR_int_tendsto t ht).sub (hFR_int_tendsto 0 ⟨le_rfl, zero_le_one⟩)
    have hCbound : ∀ r : ℕ, |Cseq r - D| ≤
        ∫ s : ℝ in Set.Ioo (0 : ℝ) 1, |R (FR r) s - R F s| := by
      intro r
      have hd_t : Integrable (fun s : ℝ => R (FR r) s - R F s)
          (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
        hDiffFull r |>.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hRFR_t : Integrable (fun s : ℝ => R (FR r) s)
          (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
        have hs := hd_t.add hFt
        refine hs.congr ?_
        filter_upwards with s
        exact sub_add_cancel _ _
      dsimp [Cseq, D]
      rw [← MeasureTheory.integral_sub hRFR_t hFt]
      have h1 : |∫ s : ℝ in Set.Ioo (0 : ℝ) t,
            (R (FR r) s - R F s)|
          ≤ ∫ s : ℝ in Set.Ioo (0 : ℝ) t,
            |R (FR r) s - R F s| := abs_integral_le_integral_abs
      refine le_trans h1 ?_
      exact MeasureTheory.setIntegral_mono_set (hDiffInt r)
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (Filter.Eventually.of_forall (fun _ hs => hsub hs))
    have hnorm : Tendsto (fun r : ℕ => ‖Cseq r - D‖) atTop (nhds 0) := by
      refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) hTend
      simpa [Real.norm_eq_abs] using hCbound r
    have hC0 : Tendsto (fun r : ℕ => Cseq r - D) atTop (nhds 0) :=
      (tendsto_zero_iff_norm_tendsto_zero (f := fun r : ℕ => Cseq r - D)).mpr hnorm
    have hC : Tendsto Cseq atTop (nhds D) := by
      simpa using hC0.add_const D
    have hAonC : Tendsto Cseq atTop
        (nhds ((∫ z : Fin n → DataSpace d, F z ∂(ν t)) -
          (∫ z : Fin n → DataSpace d, F z ∂(ν 0)))) := by
      refine hAt.congr' ?_
      exact Filter.Eventually.of_forall (fun r => (hCeqA r).symm)
    have hD : D = (∫ z : Fin n → DataSpace d, F z ∂(ν t)) -
          (∫ z : Fin n → DataSpace d, F z ∂(ν 0)) :=
      tendsto_nhds_unique hC hAonC
    have hDint : D = ∫ s : ℝ in (0 : ℝ)..t, R F s := by
      dsimp [D]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1]
    exact hD.symm.trans hDint
  have hRF_intint : IntervalIntegrable (fun s : ℝ => R F s) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).2 hRFint
  have hAC_H : AbsolutelyContinuousOnInterval
      (fun x : ℝ => ∫ s : ℝ in (0 : ℝ)..x, R F s) 0 1 :=
    hRF_intint.absolutelyContinuousOnInterval_intervalIntegral
      (by simp [Set.uIcc])
  have hconstLip : LipschitzWith (0 : NNReal)
      (fun _ : ℝ => (∫ z : Fin n → DataSpace d, F z ∂(ν 0))) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp
  have hAC_const : AbsolutelyContinuousOnInterval
      (fun _ : ℝ => (∫ z : Fin n → DataSpace d, F z ∂(ν 0))) 0 1 :=
    LipschitzOnWith.absolutelyContinuousOnInterval hconstLip.lipschitzOnWith
  have hAC_sum := hAC_H.add hAC_const
  have hAC_M : AbsolutelyContinuousOnInterval
      (fun t : ℝ => ∫ z : Fin n → DataSpace d, F z ∂(Measure.pi (fun _ : Fin n => μ t))) 0 1 := by
    rw [absolutelyContinuousOnInterval_iff] at hAC_sum ⊢
    intro ε hε
    obtain ⟨δ, hδ, hsum⟩ := hAC_sum ε hε
    refine ⟨δ, hδ, fun E hE hlen => ?_⟩
    have hpoint : ∀ i ∈ Finset.range E.1,
        dist (∫ z : Fin n → DataSpace d, F z ∂(Measure.pi (fun _ : Fin n => μ (E.2 i).1)))
          (∫ z : Fin n → DataSpace d, F z ∂(Measure.pi (fun _ : Fin n => μ (E.2 i).2)))
        = dist ((∫ s : ℝ in (0 : ℝ)..(E.2 i).1, R F s) +
              (∫ z : Fin n → DataSpace d, F z ∂(ν 0)))
            ((∫ s : ℝ in (0 : ℝ)..(E.2 i).2, R F s) +
              (∫ z : Fin n → DataSpace d, F z ∂(ν 0))) := by
      intro i hi
      have hmem := hE.1 i hi
      have hm1 : (E.2 i).1 ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hmem.1
      have hm2 : (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hmem.2
      have h1 := hInt_F (E.2 i).1 hm1
      have h2 := hInt_F (E.2 i).2 hm2
      have h1' : (∫ z : Fin n → DataSpace d, F z
          ∂(Measure.pi (fun _ : Fin n => μ (E.2 i).1))) =
          (∫ s : ℝ in (0 : ℝ)..(E.2 i).1, R F s) +
            (∫ z : Fin n → DataSpace d, F z ∂(ν 0)) := by
        dsimp [ν] at h1
        linarith
      have h2' : (∫ z : Fin n → DataSpace d, F z
          ∂(Measure.pi (fun _ : Fin n => μ (E.2 i).2))) =
          (∫ s : ℝ in (0 : ℝ)..(E.2 i).2, R F s) +
            (∫ z : Fin n → DataSpace d, F z ∂(ν 0)) := by
        dsimp [ν] at h2
        linarith
      rw [h1', h2']
    calc
      (∑ i ∈ Finset.range E.1,
          dist (∫ z : Fin n → DataSpace d, F z
              ∂(Measure.pi (fun _ : Fin n => μ (E.2 i).1)))
            (∫ z : Fin n → DataSpace d, F z
              ∂(Measure.pi (fun _ : Fin n => μ (E.2 i).2))))
          = ∑ i ∈ Finset.range E.1,
              dist ((∫ s : ℝ in (0 : ℝ)..(E.2 i).1, R F s) +
                  (∫ z : Fin n → DataSpace d, F z ∂(ν 0)))
                ((∫ s : ℝ in (0 : ℝ)..(E.2 i).2, R F s) +
                  (∫ z : Fin n → DataSpace d, F z ∂(ν 0))) :=
            Finset.sum_congr rfl hpoint
      _ < ε := hsum E hE hlen
  refine ⟨hAC_M, ?_⟩
  have hHae := IntervalIntegrable.ae_hasDerivAt_integral hRF_intint
  filter_upwards [MeasureTheory.ae_mono Measure.restrict_le_self hHae,
    MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht htMem
  have htI : t ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Ioo_subset_Icc_self htMem
  have hHderiv : HasDerivAt (fun x : ℝ => ∫ s : ℝ in (0 : ℝ)..x, R F s)
      (R F t) t := ht htI 0 (by simp [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])
  have hev : (fun s : ℝ => ∫ z : Fin n → DataSpace d, F z
      ∂(Measure.pi (fun _ : Fin n => μ s))) =ᶠ[nhds t]
      (fun x : ℝ => (∫ s : ℝ in (0 : ℝ)..x, R F s) +
        (∫ z : Fin n → DataSpace d, F z ∂(ν 0))) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds t :=
      isOpen_Ioo.mem_nhds htMem
    filter_upwards [hmem] with x hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    dsimp [ν]
    have h := hInt_F x hxI
    linarith
  have hHc := hHderiv.add_const (∫ z : Fin n → DataSpace d, F z ∂(ν 0))
  exact hHc.congr_of_eventuallyEq hev
  /- @proof-region region.target-node.session.6ad8ddc0faf1f68e end -/

end Statlib.Imported

