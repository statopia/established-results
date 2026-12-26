import Lean
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Vocabulary
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Base
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.ProvedNodes.Node_3324547149_1a15bbf9_4c9ffbd3
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.ProvedNodes.Node_3577935253_6de0e841_aa50de22
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.ExternalNodes.Node_4e38c0b212aeaf238af1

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
theorem smooth_mollification_in_spatial_l2_cf0134a2 : ∀ (m : ℕ) (nu : Measure (HKSpace m)) (hnu_finite : IsFiniteMeasure nu)
    (hnu_ac : nu.AbsolutelyContinuous volume)
    (g : HKSpace m → ℝ) (hg_lip : ∃ L : NNReal, LipschitzWith L g)
    (hg_compact : HasCompactSupport g),
    ∃ gs : ℕ → HKSpace m → ℝ,
      (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (gs n) ∧ HasCompactSupport (gs n)) ∧
      TendstoUniformly gs g Filter.atTop ∧
      (∀ n : ℕ, MemLp (fun x : HKSpace m => hkGradient (gs n) x - hkGradient g x) 2 nu) ∧
      Filter.Tendsto
        (fun n : ℕ => eLpNorm (fun x : HKSpace m => hkGradient (gs n) x - hkGradient g x) 2 nu)
        Filter.atTop (nhds (0 : ℝ≥0∞)) := by
  /- @proof-region region.target-node.session.22d7cc028b631d7e begin -/
  classical
  intro m nu hnu_finite hnu_ac g hg_lip hg_compact
  obtain ⟨L, hL⟩ := hg_lip
  by_cases hm : 1 ≤ m
  · let b : ContDiffBump (0 : HKSpace m) :=
      ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let eta : HKSpace m → ℝ := b.normed volume
    have heta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta := b.contDiff_normed
    have heta_nonneg : ∀ y, 0 ≤ eta y := b.nonneg_normed
    have heta_mass : (∫ y, eta y ∂volume) = 1 := b.integral_normed
    have heta_compact : HasCompactSupport eta := b.hasCompactSupport_normed
    have heta_support : tsupport eta ⊆ Metric.ball (0 : HKSpace m) 1 := by
      change closure (Function.support (b.normed volume)) ⊆ _
      rw [b.support_normed_eq]
      apply Set.Subset.trans (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
      intro x hx
      have h : dist x (0 : HKSpace m) ≤ 1 / 2 := hx
      exact lt_of_le_of_lt h (by norm_num)
    let dg (j : Fin m) : HKSpace m → ℝ := fun y => EuclideanSpace.equiv (Fin m) ℝ (hkGradient g y) j
    have hdg := statopia_math_node_3324547149_1a15bbf9 hm g ⟨L, hL⟩ hg_compact eta
      heta_smooth heta_compact heta_nonneg heta_support heta_mass
    have hdg_loc (j : Fin m) : LocallyIntegrable (dg j) volume := (hdg j).1
    let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    let bn (n : ℕ) : ContDiffBump (0 : HKSpace m) :=
      ⟨ε n / 4, ε n / 2, by linarith [hε n], by linarith [hε n]⟩
    let k (n : ℕ) : HKSpace m → ℝ := (bn n).normed volume
    have hbscale (n : ℕ) (y : HKSpace m) : bn n y = b ((ε n)⁻¹ • y) := by
      simp only [ContDiffBump.toFun, sub_zero]
      change _ = _
      dsimp [bn, b]
      have hrat : (ε n / 2) / (ε n / 4) = (1 / 2 : ℝ) / (1 / 4) := by
        field_simp [(hε n).ne']
        <;> ring
      rw [hrat, smul_smul]
      congr 1
      field_simp [(hε n).ne']
      <;> ring
    have hkscale (n : ℕ) (y : HKSpace m) : k n y = (ε n ^ m)⁻¹ * eta ((ε n)⁻¹ • y) := by
      have hmass : (∫ z : HKSpace m, bn n z ∂volume) =
          ε n ^ m * ∫ z : HKSpace m, b z ∂volume := by
        simp only [hbscale]
        rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, inv_pow, inv_inv,
          abs_of_nonneg (by positivity : 0 ≤ ε n ^ m)]
        rfl
      simp only [k, eta, ContDiffBump.normed]
      rw [hmass, hbscale]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    let mul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let gs (n : ℕ) : HKSpace m → ℝ := convolution g (k n) mul volume
    have hsmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (gs n) := by
      apply (bn n).hasCompactSupport_normed.contDiff_convolution_right
      all_goals first | exact hL.continuous.locallyIntegrable | exact (bn n).contDiff_normed
    have hcompact (n : ℕ) : HasCompactSupport (gs n) :=
      hg_compact.convolution mul (bn n).hasCompactSupport_normed
    have hswap (f : HKSpace m → ℝ) (n : ℕ) (x : HKSpace m) :
        convolution f (k n) mul volume x =
          convolution (k n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
      change convolution f (k n) (ContinuousLinearMap.lsmul ℝ ℝ) volume x = _
      rw [convolution_lsmul_swap, convolution_lsmul]
      simp only [smul_eq_mul, mul_comm]
    have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      apply tendsto_inv_atTop_zero.comp
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [Filter.tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) b] with n hn
      linarith
    have hrad : Filter.Tendsto (fun n => (bn n).rOut) Filter.atTop (nhds 0) := by
      simpa using hε_lim.div_const 2
    have hrat : ∀ᶠ n in Filter.atTop, (bn n).rOut ≤ (2 : ℝ) * (bn n).rIn := by
      apply Filter.Eventually.of_forall
      intro n
      change ε n / 2 ≤ 2 * (ε n / 4)
      linarith
    have hcoord (n : ℕ) (x : HKSpace m) (j : Fin m) :
        EuclideanSpace.equiv (Fin m) ℝ (hkGradient (gs n) x) j =
          convolution (k n) (dg j) (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
      let e : HKSpace m := EuclideanSpace.single j 1
      have heq : k n = fun y => (ε n ^ m)⁻¹ * eta ((ε n)⁻¹ • y) := funext (hkscale n)
      have hline : HasLineDerivAt ℝ (gs n) (convolution (dg j) (k n) mul volume x) x e := by
        unfold gs
        rw [heq]
        exact (hdg j).2.2 (ε n) (hε n) x
      have hdif : DifferentiableAt ℝ (gs n) x := (hsmooth n).differentiable (by simp) x
      change fderiv ℝ (gs n) x e = _
      rw [← (hdif.hasFDerivAt.hasLineDerivAt e).lineDeriv, hline.lineDeriv, hswap]
    have hunif : TendstoUniformly gs g Filter.atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro δ hδ
      have ht : Filter.Tendsto (fun n => (L : ℝ) * (bn n).rOut) Filter.atTop (nhds 0) := by
        simpa using hrad.const_mul (L : ℝ)
      filter_upwards [(Metric.tendsto_nhds.1 ht) δ hδ] with n hn x
      have hh : dist (gs n x) (g x) ≤ (L : ℝ) * (bn n).rOut := by
        change dist (convolution g (k n) mul volume x) (g x) ≤ _
        rw [hswap]
        apply ContDiffBump.dist_normed_convolution_le hL.continuous.aestronglyMeasurable
        intro y hy
        exact (hL.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (le_of_lt hy) L.coe_nonneg)
      rw [dist_comm]
      exact hh.trans_lt (lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hn))
    have hdg_bound (j : Fin m) (x : HKSpace m) : ‖dg j x‖ ≤ (L : ℝ) := by
      change ‖fderiv ℝ g x (EuclideanSpace.single j 1)‖ ≤ _
      calc
        _ ≤ ‖fderiv ℝ g x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by simpa [EuclideanSpace.norm_single] using
          (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hL)
    have hgs_bound (n : ℕ) (x : HKSpace m) (j : Fin m) :
        ‖EuclideanSpace.equiv (Fin m) ℝ (hkGradient (gs n) x) j‖ ≤ (L : ℝ) := by
      rw [hcoord, convolution_lsmul]
      have hk_int : Integrable (k n) volume :=
        ((bn n).contDiff_normed (n := ⊤)).continuous.integrable_of_hasCompactSupport
          (bn n).hasCompactSupport_normed
      calc
        _ ≤ ∫ y : HKSpace m, (L : ℝ) * k n y ∂volume := by
          apply norm_integral_le_of_norm_le (hk_int.const_mul (L : ℝ))
          apply Filter.Eventually.of_forall
          intro y
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((bn n).nonneg_normed y), mul_comm]
          exact mul_le_mul_of_nonneg_right (hdg_bound j (x - y)) ((bn n).nonneg_normed y)
        _ = _ := by rw [integral_const_mul, (bn n).integral_normed, mul_one]
    let err (n : ℕ) (x : HKSpace m) := hkGradient (gs n) x - hkGradient g x
    let C : ℝ := Real.sqrt ((m : ℝ) * (2 * (L : ℝ)) ^ 2)
    have hbound (n : ℕ) (x : HKSpace m) : ‖err n x‖ ≤ C := by
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ j : Fin m, (2 * (L : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have h : ‖(err n x).ofLp j‖ ≤ 2 * (L : ℝ) := by
            change ‖EuclideanSpace.equiv (Fin m) ℝ (hkGradient (gs n) x) j - dg j x‖ ≤ _
            linarith [norm_sub_le (EuclideanSpace.equiv (Fin m) ℝ (hkGradient (gs n) x) j)
              (dg j x), hgs_bound n x j, hdg_bound j x]
          gcongr
        _ = _ := by simp
    have hae : ∀ᵐ x ∂nu, Filter.Tendsto (fun n => err n x) Filter.atTop (nhds 0) := by
      apply hnu_ac.ae_le
      have hj (j : Fin m) : ∀ᵐ x ∂(volume : Measure (HKSpace m)),
          Filter.Tendsto (fun n => EuclideanSpace.equiv (Fin m) ℝ (hkGradient (gs n) x) j)
            Filter.atTop (nhds (dg j x)) := by
        simp only [hcoord]
        exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrad hrat (hdg_loc j)
      filter_upwards [ae_all_iff.2 hj] with x hx
      have hp : Filter.Tendsto (fun n => EuclideanSpace.equiv (Fin m) ℝ (hkGradient (gs n) x))
          Filter.atTop (nhds (EuclideanSpace.equiv (Fin m) ℝ (hkGradient g x))) :=
        tendsto_pi_nhds.2 hx
      have hv : Filter.Tendsto (fun n => hkGradient (gs n) x) Filter.atTop
          (nhds (hkGradient g x)) :=
        ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).tendsto _).comp hp
      have hc : Filter.Tendsto (fun _ : ℕ => hkGradient g x) Filter.atTop
          (nhds (hkGradient g x)) := tendsto_const_nhds
      simpa only [err, sub_self] using hv.sub hc
    have hg_meas : AEStronglyMeasurable (hkGradient g) nu := by
      have hpi : AEMeasurable (fun x j => dg j x) nu :=
        aemeasurable_pi_lambda _ (fun j =>
          (AEStronglyMeasurable.mono_ac hnu_ac (hdg_loc j).aestronglyMeasurable).aemeasurable)
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp_aemeasurable
        hpi).aestronglyMeasurable
    have hgs_meas (n : ℕ) : AEStronglyMeasurable (hkGradient (gs n)) nu := by
      have hpi : Continuous (fun x (j : Fin m) =>
          fderiv ℝ (gs n) x (EuclideanSpace.single j (1 : ℝ))) :=
        continuous_pi (fun _ => ((hsmooth n).continuous_fderiv (by simp)).clm_apply continuous_const)
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp hpi).aestronglyMeasurable
    have herr_meas (n : ℕ) : AEStronglyMeasurable (err n) nu := (hgs_meas n).sub hg_meas
    refine ⟨gs, fun n => ⟨hsmooth n, hcompact n⟩, hunif,
      fun n => MemLp.of_bound (herr_meas n) C (Filter.Eventually.of_forall (hbound n)), ?_⟩
    have hcont : Continuous (fun z : HKSpace m => ‖z‖ₑ ^ (2 : ℝ)) :=
      ENNReal.continuous_rpow_const.comp continuous_enorm
    have hlim : Filter.Tendsto (fun n => ∫⁻ x, ‖err n x‖ₑ ^ (2 : ℝ) ∂nu)
        Filter.atTop (nhds 0) := by
      have hD := tendsto_lintegral_of_dominated_convergence'
        (μ := nu) (F := fun n x => ‖err n x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
        (fun _ => ENNReal.ofReal C ^ (2 : ℕ))
      simp only [lintegral_const, zero_mul] at hD
      apply hD
      · intro n
        exact hcont.measurable.comp_aemeasurable (herr_meas n).aemeasurable
      · intro n
        apply Filter.Eventually.of_forall
        intro x
        have hh := ENNReal.ofReal_le_ofReal (hbound n x)
        rw [ofReal_norm] at hh
        have hh' := pow_le_pow_left' hh 2
        change ‖err n x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal C ^ (2 : ℕ)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        exact hh'
      · finiteness
      · filter_upwards [hae] with x hx
        have hh := (hcont.tendsto 0).comp hx
        simpa using hh
    have hlim' := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto (0 : ℝ≥0∞)
    have hh := hlim'.comp hlim
    change Filter.Tendsto (fun n => eLpNorm (err n) 2 nu) Filter.atTop (nhds 0)
    simp only [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat]
    simpa using hh
  · have hm0 : m = 0 := by omega
    subst m
    have hx (x : HKSpace 0) : x = 0 := by
      ext i
      exact Fin.elim0 i
    have hg : g = fun _ => g 0 := funext (fun x => congrArg g (hx x))
    refine ⟨fun _ => g, fun _ => ⟨?_, hg_compact⟩, ?_, ?_, ?_⟩
    · rw [hg]
      exact contDiff_const
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      exact Filter.Eventually.of_forall (fun n x => by simpa only [dist_self] using hε)
    · intro n
      simpa only [sub_self] using (MemLp.zero (μ := nu) (p := 2) (ε := HKSpace 0))
    · simp only [sub_self]
      change Filter.Tendsto (fun _ : ℕ => eLpNorm (0 : HKSpace 0 → HKSpace 0) 2 nu)
        Filter.atTop (nhds 0)
      rw [eLpNorm_zero]
      exact tendsto_const_nhds
  /- @proof-region region.target-node.session.22d7cc028b631d7e end -/

end

end Statlib.Imported

