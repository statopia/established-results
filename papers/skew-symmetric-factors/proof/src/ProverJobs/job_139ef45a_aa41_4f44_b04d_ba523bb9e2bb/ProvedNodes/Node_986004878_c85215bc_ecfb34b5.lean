import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ProvedNodes.Node_3669375063_f48ee31a_2bae2053
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb


open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported
open scoped Matrix.Norms.L2Operator

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem variance_preserving_truncation_c85215bc : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : SkewSpikeNoiseIndex → Ω → ℝ)
    (hMeasurable : ∀ p : SkewSpikeNoiseIndex, Measurable (eps p))
    (hIndependent : iIndepFun eps μ)
    (hIdentical : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (eps p) (eps q) μ μ)
    (hMean : ∀ p : SkewSpikeNoiseIndex, (∫ ω, eps p ω ∂μ) = 0)
    (hVariance : ∀ p : SkewSpikeNoiseIndex, variance (eps p) μ = 1)
    (hFourth : ∀ p : SkewSpikeNoiseIndex,
      Integrable (fun ω : Ω => (eps p ω) ^ (4 : ℕ)) μ),
    ∀ p0 : SkewSpikeNoiseIndex,
      let clip (L : ℤ) (x : ℝ) : ℝ := if |x| ≤ (L : ℝ) then x else 0
      let c (L : ℤ) : ℝ := ∫ ω, clip L (eps p0 ω) ∂μ
      let s (L : ℤ) : ℝ :=
        Real.sqrt (∫ ω, (clip L (eps p0 ω) - c L) ^ (2 : ℕ) ∂μ)
      let epsTrunc (L : ℤ) (p : SkewSpikeNoiseIndex) (ω : Ω) : ℝ :=
        (clip L (eps p ω) - c L) / s L
      let tau (L : ℤ) : ℝ :=
        Real.sqrt (∫ ω, (eps p0 ω - epsTrunc L p0 ω) ^ (2 : ℕ) ∂μ)
      let W (δ : SkewSpikeNoiseIndex → Ω → ℝ) (n : ℕ) (ω : Ω) :
          Matrix (Fin n) (Fin n) ℂ :=
        ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • skewSpikeTimesI (skewSpikeNoise δ n ω)
      ∃ L0 : ℤ, 1 ≤ L0 ∧
        (∀ L : ℤ, L0 ≤ L →
          0 < s L ∧
          (∀ p : SkewSpikeNoiseIndex, Measurable (epsTrunc L p)) ∧
          iIndepFun (epsTrunc L) μ ∧
          (∀ p q : SkewSpikeNoiseIndex, IdentDistrib (epsTrunc L p) (epsTrunc L q) μ μ) ∧
          (∃ B : ℝ, ∀ (p : SkewSpikeNoiseIndex) (ω : Ω), |epsTrunc L p ω| ≤ B) ∧
          (∀ p : SkewSpikeNoiseIndex, (∫ ω, epsTrunc L p ω ∂μ) = 0) ∧
          (∀ p : SkewSpikeNoiseIndex, variance (epsTrunc L p) μ = 1)) ∧
        Tendsto tau atTop (𝓝 0) ∧
        (∀ᵐ ω ∂μ, ∀ L : ℤ, L0 ≤ L →
          Tendsto (fun n : ℕ => ‖W eps n ω - W (epsTrunc L) n ω‖)
            atTop (𝓝 (2 * tau L))) := by
  /- @proof-region region.target-node.session.52ca33281ee56874 begin -/
  classical
  intro Ω mΩ μ hμ eps hMeasurable hIndependent hIdentical hMean hVariance hFourth p0
  dsimp only
  let clip (L : ℤ) (x : ℝ) : ℝ := if |x| ≤ (L : ℝ) then x else 0
  let c (L : ℤ) : ℝ := ∫ ω, clip L (eps p0 ω) ∂μ
  let s (L : ℤ) : ℝ := Real.sqrt (∫ ω, (clip L (eps p0 ω) - c L) ^ 2 ∂μ)
  let tr (L : ℤ) (x : ℝ) : ℝ := (clip L x - c L) / s L
  let tau (L : ℤ) : ℝ := Real.sqrt (∫ ω, (eps p0 ω - tr L (eps p0 ω)) ^ 2 ∂μ)
  let W (δ : SkewSpikeNoiseIndex → Ω → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
    ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • skewSpikeTimesI (skewSpikeNoise δ n ω)
  have hclip : ∀ L, Measurable (clip L) := by
    intro L
    exact measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
  have hclip_le : ∀ L x, |clip L x| ≤ |x| := by
    intro L x
    unfold clip
    split <;> simp
  have hclip_lim : ∀ x, Tendsto (fun L => clip L x) atTop (𝓝 x) := by
    intro x
    obtain ⟨K, hK⟩ := exists_int_ge |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with L hL
    exact (if_pos (hK.trans (by exact_mod_cast hL))).symm
  have hInt : ∀ p, Integrable (eps p) μ := by
    intro p
    refine ((integrable_const (1 : ℝ)).add (hFourth p)).mono'
      (hMeasurable p).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖eps p ω‖ ≤ 1 + eps p ω ^ 4
    rw [Real.norm_eq_abs]
    by_cases h : |eps p ω| ≤ 1
    · linarith [show 0 ≤ eps p ω ^ 4 by positivity]
    · have h1 : 1 ≤ |eps p ω| := le_of_lt (lt_of_not_ge h)
      have hs1 : 1 ≤ |eps p ω| ^ 2 := by nlinarith [sq_nonneg (|eps p ω| - 1)]
      have hpow : |eps p ω| ^ 4 = eps p ω ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [← hpow]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg (eps p ω)),
        mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg (|eps p ω|))]
  have hSq : ∀ p, Integrable (fun ω => eps p ω ^ 2) μ := by
    intro p
    refine ((integrable_const (1 : ℝ)).add (hFourth p)).mono'
      ((hMeasurable p).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change eps p ω ^ 2 ≤ 1 + eps p ω ^ 4
    nlinarith [sq_nonneg (eps p ω ^ 2 - 1)]
  have hSq_one : ∀ p, (∫ ω, eps p ω ^ 2 ∂μ) = 1 := by
    intro p
    simpa [variance_eq_integral (hMeasurable p).aemeasurable, hMean p] using hVariance p
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    rw [← hMean p0]
    exact tendsto_integral_filter_of_dominated_convergence (fun ω => ‖eps p0 ω‖)
      (Eventually.of_forall fun L => ((hclip L).comp (hMeasurable p0)).aestronglyMeasurable)
      (Eventually.of_forall fun L => ae_of_all _ fun ω => by
        simpa only [Real.norm_eq_abs] using hclip_le L (eps p0 ω))
      (hInt p0).norm (ae_of_all _ fun ω => hclip_lim (eps p0 ω))
  have hc_bd : ∀ᶠ L in atTop, |c L| ≤ 1 := by
    filter_upwards [hc_lim.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num))] with L hL
    exact (abs_lt.mpr (Set.mem_Ioo.mp hL)).le
  have hcenter_lim (x : ℝ) : Tendsto (fun L => clip L x - c L) atTop (𝓝 x) := by
    simpa only [sub_zero] using (hclip_lim x).sub hc_lim
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    have h : Tendsto (fun L => ∫ ω, (clip L (eps p0 ω) - c L) ^ 2 ∂μ) atTop
        (𝓝 (∫ ω, eps p0 ω ^ 2 ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω => 2 * eps p0 ω ^ 2 + 2) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun L => ((((hclip L).comp (hMeasurable p0)).sub
          measurable_const).pow_const 2).aestronglyMeasurable
      · filter_upwards [hc_bd] with L hL
        refine ae_of_all _ fun ω => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := sq_le_sq.mpr (hclip_le L (eps p0 ω))
        have h2 : c L ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using hL)
        nlinarith [sq_nonneg (clip L (eps p0 ω) + c L)]
      · exact ((hSq p0).const_mul 2).add (integrable_const 2)
      · exact ae_of_all _ fun ω => (hcenter_lim (eps p0 ω)).pow 2
    rw [hSq_one] at h
    simpa [s] using (Real.continuous_sqrt.tendsto (1 : ℝ)).comp h
  have hs_bd : ∀ᶠ L in atTop, (1 / 2 : ℝ) < s L :=
    (tendsto_order.mp hs_lim).1 _ (by norm_num)
  have htr_lim (x : ℝ) : Tendsto (fun L => tr L x) atTop (𝓝 x) := by
    simpa only [div_one] using (hcenter_lim x).div hs_lim one_ne_zero
  have htr_meas (L : ℤ) : Measurable (tr L) :=
    ((hclip L).sub measurable_const).div_const _
  have htau_lim : Tendsto tau atTop (𝓝 0) := by
    have h : Tendsto (fun L => ∫ ω, (eps p0 ω - tr L (eps p0 ω)) ^ 2 ∂μ)
        atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ω => 18 * eps p0 ω ^ 2 + 8) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun L => (((hMeasurable p0).sub
          ((htr_meas L).comp (hMeasurable p0))).pow_const 2).aestronglyMeasurable
      · filter_upwards [hc_bd, hs_bd] with L hcL hsL
        refine ae_of_all _ fun ω => ?_
        let x := eps p0 ω
        have hspos : 0 < s L := by linarith
        have ht : |tr L x| ≤ 2 * (|x| + 1) := by
          change |(clip L x - c L) / s L| ≤ _
          rw [abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
          have hab : |clip L x - c L| ≤ |clip L x| + |c L| := by
            simpa [sub_eq_add_neg] using abs_add_le (clip L x) (-c L)
          have hmul := mul_nonneg (show 0 ≤ |x| + 1 by positivity)
            (show 0 ≤ 2 * s L - 1 by linarith)
          linarith [hclip_le L x]
        have he : |x - tr L x| ≤ 3 * |x| + 2 := calc
          _ ≤ |x| + |tr L x| := by
            simpa [sub_eq_add_neg] using abs_add_le x (-tr L x)
          _ ≤ _ := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        change (x - tr L x) ^ 2 ≤ 18 * x ^ 2 + 8
        have he2 : (x - tr L x) ^ 2 ≤ (3 * |x| + 2) ^ 2 :=
          sq_le_sq.mpr (by simpa only [abs_of_nonneg (show 0 ≤ 3 * |x| + 2 by positivity)] using he)
        have hx2 : |x| ^ 2 = x ^ 2 := by rw [← abs_pow, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (3 * |x| - 2)]
      · exact ((hSq p0).const_mul 18).add (integrable_const 8)
      · refine ae_of_all _ fun ω => ?_
        have hconst : Tendsto (fun _ : ℤ => eps p0 ω) atTop (𝓝 (eps p0 ω)) :=
          tendsto_const_nhds
        simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          (hconst.sub (htr_lim (eps p0 ω))).pow 2
    simpa [tau] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
      (show Tendsto (fun L => ∫ ω, (eps p0 ω - tr L (eps p0 ω)) ^ 2 ∂μ)
        atTop (𝓝 0) by simpa using h)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hs_bd
  let L0 : ℤ := max 1 K
  have hL0 : 1 ≤ L0 := le_max_left _ _
  have hs_pos (L : ℤ) (hL : L0 ≤ L) : 0 < s L :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (hK L ((le_max_right 1 K).trans hL))
  have htr_bound (L : ℤ) (hL : L0 ≤ L) (x : ℝ) :
      |tr L x| ≤ ((L : ℝ) + |c L|) / s L := by
    have hLn : 0 ≤ (L : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ L by omega)
    have hcl : |clip L x| ≤ (L : ℝ) := by
      unfold clip
      split <;> simp_all
    change |(clip L x - c L) / s L| ≤ _
    rw [abs_div, abs_of_pos (hs_pos L hL)]
    apply div_le_div_of_nonneg_right _ (hs_pos L hL).le
    calc
      |clip L x - c L| ≤ |clip L x| + |c L| := by
        simpa [sub_eq_add_neg] using abs_add_le (clip L x) (-c L)
      _ ≤ _ := by linarith
  have hclip_int (L : ℤ) (p : SkewSpikeNoiseIndex) :
      Integrable (fun ω => clip L (eps p ω)) μ := by
    refine (hInt p).norm.mono' ((hclip L).comp (hMeasurable p)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simpa only [Real.norm_eq_abs] using hclip_le L (eps p ω)
  have hclip_mean (L : ℤ) (p : SkewSpikeNoiseIndex) :
      (∫ ω, clip L (eps p ω) ∂μ) = c L :=
    ((hIdentical p p0).comp (hclip L)).integral_eq
  have htr_mean (L : ℤ) (p : SkewSpikeNoiseIndex) : (∫ ω, tr L (eps p ω) ∂μ) = 0 := by
    change (∫ ω, (clip L (eps p ω) - c L) / s L ∂μ) = 0
    rw [integral_div, integral_sub (hclip_int L p) (integrable_const (c L)), hclip_mean]
    simp
  have htr_var (L : ℤ) (hL : L0 ≤ L) (p : SkewSpikeNoiseIndex) :
      variance (fun ω => tr L (eps p ω)) μ = 1 := by
    have hv : variance (fun ω => tr L (eps p ω)) μ =
        variance (fun ω => tr L (eps p0 ω)) μ :=
      ((hIdentical p p0).comp (htr_meas L)).variance_eq
    have hm : Measurable (fun ω => tr L (eps p0 ω)) := (htr_meas L).comp (hMeasurable p0)
    rw [hv, variance_eq_integral hm.aemeasurable, htr_mean]
    simp only [sub_zero]
    have heq : (fun ω => tr L (eps p0 ω) ^ 2) =
        fun ω => (clip L (eps p0 ω) - c L) ^ 2 / s L ^ 2 := by
      funext ω
      exact div_pow _ _ _
    rw [heq, integral_div]
    have hs_sq : s L ^ 2 = ∫ ω, (clip L (eps p0 ω) - c L) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)
    rw [← hs_sq, div_self (pow_ne_zero _ (hs_pos L hL).ne')]
  have hnorm : ∀ L : ℤ, L0 ≤ L → ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => ‖W eps n ω - W (fun p ω => tr L (eps p ω)) n ω‖)
        atTop (𝓝 (2 * tau L)) := by
    intro L hL
    let g (x : ℝ) : ℝ := x - tr L x
    let δ (p : SkewSpikeNoiseIndex) (ω : Ω) : ℝ := g (eps p ω)
    have hg : Measurable g := measurable_id.sub (htr_meas L)
    have hδm (p : SkewSpikeNoiseIndex) : Measurable (δ p) := hg.comp (hMeasurable p)
    have habs2 (x : ℝ) : |x| ^ 2 = x ^ 2 := by rw [← abs_pow, abs_of_nonneg (sq_nonneg _)]
    have habs4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    have hδlp (p : SkewSpikeNoiseIndex) : MemLp (δ p) 4 μ := by
      have he : MemLp (eps p) 4 μ := by
        apply (integrable_norm_rpow_iff (hMeasurable p).aestronglyMeasurable
          (by norm_num : (4 : ENNReal) ≠ 0) (by simp : (4 : ENNReal) ≠ ⊤)).mp
        simpa [Real.rpow_natCast, Real.norm_eq_abs, habs4] using hFourth p
      have ht : MemLp (fun ω => tr L (eps p ω)) ⊤ μ :=
        memLp_top_of_bound ((htr_meas L).comp (hMeasurable p)).aestronglyMeasurable _
          (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using htr_bound L hL (eps p ω))
      exact he.sub (ht.mono_exponent le_top)
    have hδint (p : SkewSpikeNoiseIndex) : Integrable (δ p) μ :=
      (hδlp p).integrable (by norm_num)
    have hδ2i (p : SkewSpikeNoiseIndex) : Integrable (fun ω => δ p ω ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hδm p).aestronglyMeasurable).mp
        ((hδlp p).mono_exponent (by norm_num))
    have hδ4i (p : SkewSpikeNoiseIndex) : Integrable (fun ω => δ p ω ^ 4) μ := by
      have h : MemLp (δ p) (↑(4 : ℕ)) μ := by simpa using hδlp p
      simpa [Real.norm_eq_abs, habs4] using h.integrable_norm_pow (by decide)
    have hδmean (p : SkewSpikeNoiseIndex) : (∫ ω, δ p ω ∂μ) = 0 := by
      change (∫ ω, eps p ω - tr L (eps p ω) ∂μ) = 0
      have ht : Integrable (fun ω => tr L (eps p ω)) μ :=
        (((hclip_int L p).sub (integrable_const (c L))).div_const (s L))
      rw [integral_sub (hInt p) ht, hMean, htr_mean, sub_zero]
    have hδ2 (p : SkewSpikeNoiseIndex) : (∫ ω, δ p ω ^ 2 ∂μ) = tau L ^ 2 := by
      have heq : (∫ ω, δ p ω ^ 2 ∂μ) = ∫ ω, δ p0 ω ^ 2 ∂μ :=
        ((hIdentical p p0).comp (hg.pow_const 2)).integral_eq
      rw [heq]
      exact (Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (δ p0 ω))).symm
    have hWsub (n : ℕ) (ω : Ω) : W eps n ω - W (fun p ω => tr L (eps p ω)) n ω = W δ n ω := by
      ext a b : 2
      simp only [W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, skewSpikeTimesI, skewSpikeNoise]
      by_cases hab : a.val < b.val
      · simp [hab, δ, g, Complex.ofReal_sub] <;> ring
      · by_cases hba : b.val < a.val
        · simp [hab, hba, δ, g, Complex.ofReal_sub] <;> ring
        · simp [hab, hba]
    have htau_nonneg : 0 ≤ tau L := Real.sqrt_nonneg _
    rcases htau_nonneg.eq_or_lt with hzero | hpos
    · have hae : ∀ᵐ ω ∂μ, ∀ p, δ p ω = 0 := by
        apply ae_all_iff.mpr
        intro p
        have hi : (∫ ω, δ p ω ^ 2 ∂μ) = 0 := by rw [hδ2, ← hzero]; norm_num
        have ha := (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all μ fun ω => sq_nonneg (δ p ω)) (hδ2i p)).mp hi
        filter_upwards [ha] with ω hω
        change δ p ω ^ 2 = 0 at hω
        exact eq_zero_of_pow_eq_zero hω
      filter_upwards [hae] with ω hω
      have hmat (n : ℕ) : W δ n ω = 0 := by
        ext a b : 2
        simp only [W, Matrix.smul_apply, smul_eq_mul, skewSpikeTimesI, skewSpikeNoise]
        split
        · simp [hω]
        · split <;> simp [hω]
      have heq : (fun n => ‖W eps n ω - W (fun p ω => tr L (eps p ω)) n ω‖) =
          (fun _ : ℕ => (0 : ℝ)) := by
        funext n
        rw [hWsub, hmat, norm_zero]
      rw [heq, ← hzero, mul_zero]
      exact tendsto_const_nhds
    · let f (x : ℝ) : ℂ := Complex.I * (g x : ℂ)
      let z (p : SkewSpikeNoiseIndex) (ω : Ω) : ℂ := f (eps p ω)
      have hf : Measurable f := measurable_const.mul (Complex.measurable_ofReal.comp hg)
      have hz_norm (p : SkewSpikeNoiseIndex) (ω : Ω) : ‖z p ω‖ = |δ p ω| := by
        change ‖Complex.I * (δ p ω : ℂ)‖ = _
        rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hzi (p : SkewSpikeNoiseIndex) : Integrable (z p) μ :=
        (hδint p).ofReal.const_mul Complex.I
      have hzm (p : SkewSpikeNoiseIndex) : (∫ ω, z p ω ∂μ) = 0 := by
        change (∫ ω, Complex.I * (δ p ω : ℂ) ∂μ) = 0
        rw [integral_const_mul, integral_complex_ofReal, hδmean, Complex.ofReal_zero, mul_zero]
      have hz2i (p : SkewSpikeNoiseIndex) : Integrable (fun ω => ‖z p ω‖ ^ 2) μ := by
        simpa only [hz_norm, habs2] using hδ2i p
      have hz2 (p : SkewSpikeNoiseIndex) : (∫ ω, ‖z p ω‖ ^ 2 ∂μ) = tau L ^ 2 := by
        simpa only [hz_norm, habs2] using hδ2 p
      have hz4i (p : SkewSpikeNoiseIndex) : Integrable (fun ω => ‖z p ω‖ ^ 4) μ := by
        simpa only [hz_norm, habs4] using hδ4i p
      let T (n : ℕ) (ω : Ω) := skewSpikeTimesI (skewSpikeNoise δ n ω)
      have hT (n : ℕ) (ω : Ω) (a b : Fin n) :
          T n ω a b = if hab : a.val < b.val then z ⟨(a.val, b.val), hab⟩ ω
            else if hba : b.val < a.val then star (z ⟨(b.val, a.val), hba⟩ ω) else 0 := by
        by_cases hab : a.val < b.val
        · simp [T, skewSpikeTimesI, skewSpikeNoise, hab, z, f, δ]
        · by_cases hba : b.val < a.val
          · simp [T, skewSpikeTimesI, skewSpikeNoise, hab, hba, z, f, δ,
              Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
          · simp [T, skewSpikeTimesI, skewSpikeNoise, hab, hba]
      let A (n : ℕ) (ω : Ω) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ • skewSpikeNoise δ (n + 1) ω
      have hA (n : ℕ) (ω : Ω) (a b : Fin (n + 1)) : A n ω b a = -A n ω a b := by
        by_cases hab : a.val < b.val
        · simp [A, Matrix.smul_apply, smul_eq_mul, skewSpikeNoise, hab, lt_asymm hab]
        · by_cases hba : b.val < a.val
          · simp [A, Matrix.smul_apply, smul_eq_mul, skewSpikeNoise, hab, hba]
          · simp [A, Matrix.smul_apply, smul_eq_mul, skewSpikeNoise, hab, hba]
      let B (n : ℕ) (ω : Ω) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) • T (n + 1) ω
      have hAB (n : ℕ) (ω : Ω) : skewSpikeTimesI (A n ω) = B n ω := by
        ext a b : 2
        simp only [A, B, T, skewSpikeTimesI, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_inv]
        ring
      have hB (n : ℕ) (ω : Ω) : (B n ω).IsHermitian :=
        hAB n ω ▸ skewSpikeTimesI_isHermitian (A n ω) (hA n ω)
      have hnorm_eig {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) ℝ)
          (hX : ∀ a b, X b a = -X a b) (Y : Matrix (Fin m) (Fin m) ℂ)
          (hY : Y.IsHermitian) (he : skewSpikeTimesI X = Y) :
          ‖Y‖ = hY.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hm⟩ := by
        subst Y
        rw [(skew_spectral_reflection_f48ee31a hm X hX).2, skewSpikeEigenvalue, dif_pos hm]
        rfl
      have hae := ext_bai_yin_largest_eigenvalue_theorem_bai_1999_4e38c0b2 μ (tau L) hpos z
        (fun p => hf.comp (hMeasurable p)) (hIndependent.comp (fun _ => f) (fun _ => hf))
        (fun p q => (hIdentical p q).comp hf) hzi hzm hz2i hz2 hz4i T hT hB
      filter_upwards [hae] with ω hω
      apply (tendsto_add_atTop_iff_nat 1).mp
      refine Filter.Tendsto.congr (fun n => ?_) hω
      rw [hWsub]
      exact (hnorm_eig (Nat.succ_pos n) (A n ω) (hA n ω) (B n ω) (hB n ω) (hAB n ω)).symm
  refine ⟨L0, hL0, ?_, htau_lim, ?_⟩
  · intro L hL
    exact ⟨hs_pos L hL, fun p => (htr_meas L).comp (hMeasurable p),
      hIndependent.comp (fun _ => tr L) (fun _ => htr_meas L),
      fun p q => (hIdentical p q).comp (htr_meas L),
      ⟨_, fun p ω => htr_bound L hL (eps p ω)⟩, htr_mean L, htr_var L hL⟩
  · apply ae_all_iff.mpr
    intro L
    by_cases hL : L0 ≤ L
    · filter_upwards [hnorm L hL] with ω hω using fun _ => hω
    · exact ae_of_all _ fun _ h => (hL h).elim
  /- @proof-region region.target-node.session.52ca33281ee56874 end -/

end Statlib.Imported

