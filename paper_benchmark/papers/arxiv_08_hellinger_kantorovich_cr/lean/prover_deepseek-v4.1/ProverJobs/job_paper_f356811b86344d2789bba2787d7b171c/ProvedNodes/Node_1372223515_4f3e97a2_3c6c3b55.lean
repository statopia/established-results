import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem fixed_slice_integral_convergence_and_envelope_4f3e97a2 : ∀ {m : ℕ} (hm : 1 ≤ m)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ν : Measure (DataSpace m)) [hν_prob : IsProbabilityMeasure ν]
    (hν_ac : ν ≪ (volume : Measure (DataSpace m)))
    (ξ₀ : DataSpace m → ℝ) (v₀ : DataSpace m → DataSpace m)
    (hξ₀ : Measurable ξ₀) (hv₀ : Measurable v₀)
    (E : ENNReal)
    (hE : E =
      ∫⁻ x, ENNReal.ofReal
        ((lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x)) ∂ν)
    (hE_fin : E < ⊤)
    (g : DataSpace m → ℝ) (hg_cont : Continuous g)
    (N0 : ℕ) (hN0 : 1 ≤ N0)
    (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (g_seq : ℕ → DataSpace m → ℝ)
    (hseq_smooth : ∀ n : ℕ, N0 ≤ n → SmoothCompactSupport (g_seq n))
    (hseq_approx : ∀ n : ℕ, 0 < n → N0 ≤ n → ∀ x : DataSpace m,
      |g_seq n x - g x| ≤ C / (n : ℝ))
    (hseq_grad : ∀ n : ℕ, N0 ≤ n → ∀ x : DataSpace m,
      Real.sqrt (euclidNormSq (gradVec (g_seq n) x)) ≤ L)
    (hg_grad : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Real.sqrt (euclidNormSq (gradVec g x)) ≤ L)
    (hseq_conv : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Tendsto (fun n : ℕ => gradVec (g_seq n) x) atTop (𝓝 (gradVec g x))),
    ((lam < 1 →
        Integrable (fun x : DataSpace m => gradDotField g v₀ x) ν ∧
        ∀ n : ℕ, N0 ≤ n →
          Integrable (fun x : DataSpace m => gradDotField (g_seq n) v₀ x) ν) ∧
     (0 < lam →
        Integrable (fun x : DataSpace m => g x * ξ₀ x) ν ∧
        ∀ n : ℕ, N0 ≤ n →
          Integrable (fun x : DataSpace m => (g_seq n x) * ξ₀ x) ν) ∧
     Tendsto
       (fun n : ℕ =>
         (1 - lam) * (∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) +
           lam * (∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν))
       atTop
       (𝓝 ((1 - lam) * (∫ x : DataSpace m, gradDotField g v₀ x ∂ν) +
          lam * (∫ x : DataSpace m, g x * ξ₀ x ∂ν))) ∧
     ∀ n : ℕ, N0 ≤ n →
       |((1 - lam) * (∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) +
           lam * (∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν)) -
         ((1 - lam) * (∫ x : DataSpace m, gradDotField g v₀ x ∂ν) +
           lam * (∫ x : DataSpace m, g x * ξ₀ x ∂ν))| ≤
         (2 * L + C / (N0 : ℝ)) * Real.sqrt E.toReal) := by
  /- @proof-region region.target-node.session.2616951bea9a3561 begin -/
  intro m hm lam hlam0 hlam1 ν hν_prob hν_ac ξ₀ v₀ hξ₀ hv₀ E hE hE_fin
    g hg_cont N0 hN0 C L hC hL g_seq hseq_smooth hseq_approx hseq_grad
    hg_grad hseq_conv
  have hν_ae : ∀ {P : DataSpace m → Prop},
      (∀ᵐ x ∂(volume : Measure (DataSpace m)), P x) → ∀ᵐ x ∂ν, P x :=
    fun h => hν_ac.ae_le h
  have hg_gradν : ∀ᵐ x ∂ν,
      Real.sqrt (euclidNormSq (gradVec g x)) ≤ L := hν_ae hg_grad
  have hseq_convν : ∀ᵐ x ∂ν,
      Tendsto (fun n : ℕ => gradVec (g_seq n) x) atTop (𝓝 (gradVec g x)) :=
    hν_ae hseq_conv
  have hNormSq_nonneg : ∀ y : DataSpace m, 0 ≤ euclidNormSq y := by
    intro y
    unfold euclidNormSq
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
  have h_normSq_v₀_meas : Measurable
      (fun x : DataSpace m => euclidNormSq (v₀ x)) := by
    unfold euclidNormSq
    measurability
  have h_norm_v₀_meas : Measurable
      (fun x : DataSpace m => Real.sqrt (euclidNormSq (v₀ x))) :=
    Real.continuous_sqrt.measurable.comp h_normSq_v₀_meas
  have hA_meas : Measurable (fun x : DataSpace m => (lam * ξ₀ x) ^ 2) := by
    measurability
  have hB_meas : Measurable
      (fun x : DataSpace m => (1 - lam) ^ 2 * euclidNormSq (v₀ x)) := by
    exact measurable_const.mul h_normSq_v₀_meas
  have hA_nonneg : ∀ x : DataSpace m, 0 ≤ (lam * ξ₀ x) ^ 2 :=
    fun x => sq_nonneg _
  have hB_nonneg : ∀ x : DataSpace m,
      0 ≤ (1 - lam) ^ 2 * euclidNormSq (v₀ x) :=
    fun x => mul_nonneg (sq_nonneg _) (hNormSq_nonneg (v₀ x))
  have hA_lint_lt :
      ∫⁻ x, ENNReal.ofReal ((lam * ξ₀ x) ^ 2) ∂ν < ⊤ := by
    have hle : (fun x : DataSpace m => ENNReal.ofReal ((lam * ξ₀ x) ^ 2)) ≤
        (fun x : DataSpace m => ENNReal.ofReal
          ((lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x))) := by
      intro x
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hB_nonneg x))
    calc
      ∫⁻ x, ENNReal.ofReal ((lam * ξ₀ x) ^ 2) ∂ν
          ≤ ∫⁻ x, ENNReal.ofReal
              ((lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x)) ∂ν :=
            lintegral_mono hle
      _ = E := hE.symm
      _ < ⊤ := hE_fin
  have hB_lint_lt :
      ∫⁻ x, ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v₀ x)) ∂ν < ⊤ := by
    have hle : (fun x : DataSpace m =>
          ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v₀ x))) ≤
        (fun x : DataSpace m => ENNReal.ofReal
          ((lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x))) := by
      intro x
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (hA_nonneg x))
    calc
      ∫⁻ x, ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v₀ x)) ∂ν
          ≤ ∫⁻ x, ENNReal.ofReal
              ((lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x)) ∂ν :=
            lintegral_mono hle
      _ = E := hE.symm
      _ < ⊤ := hE_fin
  have hA_int : Integrable (fun x : DataSpace m => (lam * ξ₀ x) ^ 2) ν :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hA_meas.aestronglyMeasurable (Eventually.of_forall hA_nonneg)).mp
      (ne_of_lt hA_lint_lt)
  have hB_int : Integrable
      (fun x : DataSpace m => (1 - lam) ^ 2 * euclidNormSq (v₀ x)) ν :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hB_meas.aestronglyMeasurable (Eventually.of_forall hB_nonneg)).mp
      (ne_of_lt hB_lint_lt)
  have h_normSq_v₀_int_of_lam_lt : lam < 1 →
      Integrable (fun x : DataSpace m => euclidNormSq (v₀ x)) ν := by
    intro hlt
    have hc : (1 - lam) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (sub_pos.mpr hlt))
    have h := hB_int.const_mul (((1 - lam) ^ 2)⁻¹)
    convert h using 1
    ext x
    have h1 : 1 - lam ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    field_simp [hc, h1]
  have h_xi_sq_int_of_pos : 0 < lam →
      Integrable (fun x : DataSpace m => (ξ₀ x) ^ 2) ν := by
    intro hpos
    have hc : lam ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hpos)
    have h := hA_int.const_mul ((lam ^ 2)⁻¹)
    convert h using 1
    ext x
    field_simp [hc]
  have h_abs_xi_int_of_pos : 0 < lam →
      Integrable (fun x : DataSpace m => |ξ₀ x|) ν := by
    intro hpos
    have hdom : Integrable
        (fun x : DataSpace m => (1 : ℝ) + (ξ₀ x) ^ 2) ν :=
      (integrable_const (1 : ℝ)).add (h_xi_sq_int_of_pos hpos)
    refine hdom.mono' hξ₀.abs.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|ξ₀ x| - 1), abs_nonneg (ξ₀ x), sq_abs (ξ₀ x)]
  have h_norm_v₀_int_of_lam_lt : lam < 1 →
      Integrable (fun x : DataSpace m => Real.sqrt (euclidNormSq (v₀ x))) ν := by
    intro hlt
    have hdom : Integrable
        (fun x : DataSpace m => (1 : ℝ) + euclidNormSq (v₀ x)) ν :=
      (integrable_const (1 : ℝ)).add (h_normSq_v₀_int_of_lam_lt hlt)
    refine hdom.mono' h_norm_v₀_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [sq_nonneg (Real.sqrt (euclidNormSq (v₀ x)) - 1),
      Real.sqrt_nonneg (euclidNormSq (v₀ x)),
      Real.sq_sqrt (hNormSq_nonneg (v₀ x))]
  have h_cauchy_fin : ∀ (f w : Fin m → ℝ),
      |∑ a : Fin m, f a * w a| ≤
        Real.sqrt (∑ a : Fin m, (f a) ^ 2) *
          Real.sqrt (∑ a : Fin m, (w a) ^ 2) := by
    intro f w
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f w
    have hf0 : 0 ≤ ∑ a : Fin m, (f a) ^ 2 :=
      Finset.sum_nonneg (fun a _ => sq_nonneg (f a))
    have hw0 : 0 ≤ ∑ a : Fin m, (w a) ^ 2 :=
      Finset.sum_nonneg (fun a _ => sq_nonneg (w a))
    have h1 : |∑ a : Fin m, f a * w a| ≤
        Real.sqrt ((∑ a : Fin m, (f a) ^ 2) * ∑ a : Fin m, (w a) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    simpa [Real.sqrt_mul hf0] using h1
  have h_gradDot_abs_le : ∀ (f : DataSpace m → ℝ) (x : DataSpace m),
      |gradDotField f v₀ x| ≤
        Real.sqrt (euclidNormSq (gradVec f x)) *
          Real.sqrt (euclidNormSq (v₀ x)) := by
    intro f x
    exact h_cauchy_fin (fun a : Fin m => gradVec f x a) (fun a : Fin m => v₀ x a)
  have h_smooth0 := hseq_smooth N0 le_rfl
  have hcont0 : Continuous (g_seq N0) := h_smooth0.1.continuous
  obtain ⟨M0, hM0⟩ := h_smooth0.2.exists_bound_of_continuous hcont0
  let M : ℝ := max M0 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hseqN0_bound : ∀ x : DataSpace m, |g_seq N0 x| ≤ M := by
    intro x
    have h1 : ‖g_seq N0 x‖ ≤ M0 := hM0 x
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hN0_pos_nat : 0 < N0 := by omega
  have hN0_pos_real : 0 < (N0 : ℝ) := Nat.cast_pos.mpr hN0_pos_nat
  have hdivN0_nonneg : 0 ≤ C / (N0 : ℝ) := div_nonneg hC (le_of_lt hN0_pos_real)
  have hg_bound : ∀ x : DataSpace m, |g x| ≤ M + C / (N0 : ℝ) := by
    intro x
    have happ := hseq_approx N0 hN0_pos_nat le_rfl x
    have htri : |g x| ≤ |g_seq N0 x| + |g_seq N0 x - g x| := by
      have h1 : |g x| = |(g x - g_seq N0 x) + g_seq N0 x| := by ring_nf
      calc
        |g x| = |(g x - g_seq N0 x) + g_seq N0 x| := h1
        _ ≤ |g x - g_seq N0 x| + |g_seq N0 x| := abs_add_le _ _
        _ = |g_seq N0 x - g x| + |g_seq N0 x| := by rw [abs_sub_comm]
        _ = |g_seq N0 x| + |g_seq N0 x - g x| := add_comm _ _
    have h2 := htri.trans (add_le_add (hseqN0_bound x) happ)
    linarith
  have hseq_bound : ∀ (n : ℕ), N0 ≤ n → ∀ x : DataSpace m,
      |g_seq n x| ≤ (M + C / (N0 : ℝ)) + C / (N0 : ℝ) := by
    intro n hn x
    have hposn : 0 < n := by omega
    have happ := hseq_approx n hposn hn x
    have htri : |g_seq n x| ≤ |g_seq n x - g x| + |g x| := by
      have h1 : |g_seq n x| = |(g_seq n x - g x) + g x| := by ring_nf
      rw [h1]
      exact abs_add_le _ _
    have hdiv_le : C / (n : ℝ) ≤ C / (N0 : ℝ) := by
      have hnR : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      gcongr
    have h2 := htri.trans (add_le_add happ (hg_bound x))
    linarith
  have h_grad_smooth_meas : ∀ (n : ℕ), N0 ≤ n →
      Measurable (fun x : DataSpace m => gradVec (g_seq n) x) := by
    intro n hn
    have hcont : ContDiff ℝ ∞ (g_seq n) := (hseq_smooth n hn).1
    have hfderiv_cont : Continuous (fderiv ℝ (g_seq n)) :=
      hcont.continuous_fderiv (by simp)
    have hgrad_cont : Continuous (fun x : DataSpace m => gradVec (g_seq n) x) := by
      rw [continuous_pi_iff]
      intro a
      exact hfderiv_cont.clm_apply continuous_const
    exact hgrad_cont.measurable
  have h_qn_aes : ∀ (n : ℕ), N0 ≤ n →
      AEStronglyMeasurable (fun x : DataSpace m => gradDotField (g_seq n) v₀ x) ν := by
    intro n hn
    have hcoord : ∀ a : Fin m,
        Measurable (fun x : DataSpace m => pderiv (g_seq n) x a) :=
      fun a => (measurable_pi_apply a).comp (h_grad_smooth_meas n hn)
    have hvcoord : ∀ a : Fin m,
        Measurable (fun x : DataSpace m => v₀ x a) :=
      fun a => (measurable_pi_apply a).comp hv₀
    have hsum : Measurable (fun x : DataSpace m => gradDotField (g_seq n) v₀ x) := by
      unfold gradDotField
      exact Finset.measurable_sum Finset.univ
        (fun a _ => (hcoord a).mul (hvcoord a))
    exact hsum.aestronglyMeasurable
  have hpderiv_g_aes : ∀ a : Fin m,
      AEStronglyMeasurable (fun x : DataSpace m => pderiv g x a) ν := by
    intro a
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k x => pderiv (g_seq (k + N0)) x a) ?_ ?_
    · intro k
      have hn : N0 ≤ k + N0 := by omega
      exact ((measurable_pi_apply a).comp
        (h_grad_smooth_meas (k + N0) hn)).aestronglyMeasurable
    · filter_upwards [hseq_convν] with x hx
      have hxcoord : Tendsto (fun n : ℕ => gradVec (g_seq n) x a) atTop
          (𝓝 (gradVec g x a)) :=
        ((continuous_apply a).tendsto (gradVec g x)).comp hx
      have hxshift : Tendsto (fun k : ℕ => gradVec (g_seq (k + N0)) x a) atTop
          (𝓝 (gradVec g x a)) :=
        hxcoord.comp (tendsto_add_atTop_nat N0)
      simpa [gradVec] using hxshift
  have h_q_g_aes :
      AEStronglyMeasurable (fun x : DataSpace m => gradDotField g v₀ x) ν := by
    have hvcoord : ∀ a : Fin m,
        Measurable (fun x : DataSpace m => v₀ x a) :=
      fun a => (measurable_pi_apply a).comp hv₀
    have hsum0 := Finset.aestronglyMeasurable_sum Finset.univ
      (fun a _ => (hpderiv_g_aes a).mul (hvcoord a).aestronglyMeasurable)
    have hEq : (∑ a : Fin m,
          (fun x : DataSpace m => pderiv g x a) *
            (fun x : DataSpace m => v₀ x a)) =
        (fun x : DataSpace m => ∑ a : Fin m, pderiv g x a * v₀ x a) := by
      funext x
      simp [Finset.sum_apply, Pi.mul_apply]
    rw [hEq] at hsum0
    simpa [gradDotField] using hsum0
  have h_grad_int_of_lam_lt : lam < 1 →
      Integrable (fun x : DataSpace m => gradDotField g v₀ x) ν ∧
      ∀ n : ℕ, N0 ≤ n →
        Integrable (fun x : DataSpace m => gradDotField (g_seq n) v₀ x) ν := by
    intro hlt
    have hvint := h_norm_v₀_int_of_lam_lt hlt
    have hboundint : Integrable
        (fun x : DataSpace m => L * Real.sqrt (euclidNormSq (v₀ x))) ν :=
      hvint.const_mul L
    refine ⟨?_, ?_⟩
    · refine hboundint.mono' h_q_g_aes ?_
      filter_upwards [hg_gradν] with x hx
      rw [Real.norm_eq_abs]
      have h := h_gradDot_abs_le g x
      have hvnonneg : 0 ≤ Real.sqrt (euclidNormSq (v₀ x)) := Real.sqrt_nonneg _
      exact h.trans (mul_le_mul_of_nonneg_right hx hvnonneg)
    · intro n hn
      refine hboundint.mono' (h_qn_aes n hn) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      have h := h_gradDot_abs_le (g_seq n) x
      have hx := hseq_grad n hn x
      have hvnonneg : 0 ≤ Real.sqrt (euclidNormSq (v₀ x)) := Real.sqrt_nonneg _
      exact h.trans (mul_le_mul_of_nonneg_right hx hvnonneg)
  have h_scalar_int_of_pos : 0 < lam →
      Integrable (fun x : DataSpace m => g x * ξ₀ x) ν ∧
      ∀ n : ℕ, N0 ≤ n →
        Integrable (fun x : DataSpace m => (g_seq n x) * ξ₀ x) ν := by
    intro hpos
    have hξint := h_abs_xi_int_of_pos hpos
    have hB0_nonneg : 0 ≤ M + C / (N0 : ℝ) := by linarith
    have hB1_nonneg : 0 ≤ (M + C / (N0 : ℝ)) + C / (N0 : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · have hdom : Integrable
          (fun x : DataSpace m => (M + C / (N0 : ℝ)) * |ξ₀ x|) ν :=
        hξint.const_mul (M + C / (N0 : ℝ))
      have haes : AEStronglyMeasurable (fun x : DataSpace m => g x * ξ₀ x) ν :=
        (hg_cont.measurable.mul hξ₀).aestronglyMeasurable
      refine hdom.mono' haes ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hg_bound x) (abs_nonneg _)
    · intro n hn
      have hdom : Integrable
          (fun x : DataSpace m =>
            ((M + C / (N0 : ℝ)) + C / (N0 : ℝ)) * |ξ₀ x|) ν :=
        hξint.const_mul ((M + C / (N0 : ℝ)) + C / (N0 : ℝ))
      have haes : AEStronglyMeasurable
          (fun x : DataSpace m => (g_seq n x) * ξ₀ x) ν :=
        ((hseq_smooth n hn).1.continuous.measurable.mul hξ₀).aestronglyMeasurable
      refine hdom.mono' haes ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hseq_bound n hn x) (abs_nonneg _)
  have h_grad_tendsto : lam < 1 →
      Tendsto
        (fun n : ℕ => ∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν)
        atTop (𝓝 (∫ x : DataSpace m, gradDotField g v₀ x ∂ν)) := by
    intro hlt
    have hvint := h_norm_v₀_int_of_lam_lt hlt
    have hboundint : Integrable
        (fun x : DataSpace m => 2 * L * Real.sqrt (euclidNormSq (v₀ x))) ν :=
      hvint.const_mul (2 * L)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun n x => gradDotField (g_seq n) v₀ x)
      (f := fun x => gradDotField g v₀ x)
      (fun x : DataSpace m => 2 * L * Real.sqrt (euclidNormSq (v₀ x))) ?_ ?_ hboundint ?_
    · filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      exact h_qn_aes n hn
    · filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      filter_upwards with x
      rw [Real.norm_eq_abs]
      have h1 := h_gradDot_abs_le (g_seq n) x
      have h2 := hseq_grad n hn x
      have hv := Real.sqrt_nonneg (euclidNormSq (v₀ x))
      have hL2 : L ≤ 2 * L := by linarith
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 hv).trans
        (mul_le_mul_of_nonneg_right hL2 hv))
    · filter_upwards [hseq_convν] with x hx
      have hcont : Continuous
          (fun w : DataSpace m => ∑ a : Fin m, w a * v₀ x a) := by
        continuity
      have hcomp := (hcont.tendsto (gradVec g x)).comp hx
      simpa [gradDotField, gradVec] using hcomp
  have h_scalar_tendsto : 0 < lam →
      Tendsto
        (fun n : ℕ => ∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν)
        atTop (𝓝 (∫ x : DataSpace m, g x * ξ₀ x ∂ν)) := by
    intro hpos
    have hξint := h_abs_xi_int_of_pos hpos
    let B1 : ℝ := (M + C / (N0 : ℝ)) + C / (N0 : ℝ)
    have hB1_nonneg : 0 ≤ B1 := by
      dsimp [B1]
      linarith
    have hboundint : Integrable (fun x : DataSpace m => B1 * |ξ₀ x|) ν :=
      hξint.const_mul B1
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun n x => (g_seq n x) * ξ₀ x)
      (f := fun x => g x * ξ₀ x)
      (fun x : DataSpace m => B1 * |ξ₀ x|) ?_ ?_ hboundint ?_
    · filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      exact ((hseq_smooth n hn).1.continuous.measurable.mul hξ₀).aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hseq_bound n hn x) (abs_nonneg _)
    · filter_upwards with x
      have hdiff_zero : Tendsto (fun n : ℕ => |g_seq n x - g x|) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
        · filter_upwards with n
          exact abs_nonneg _
        · filter_upwards [Filter.eventually_ge_atTop N0] with n hn
          have hposn : 0 < n := by omega
          exact hseq_approx n hposn hn x
      have hgn : Tendsto (fun n : ℕ => g_seq n x) atTop (𝓝 (g x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa [Real.norm_eq_abs] using hdiff_zero
      exact hgn.mul tendsto_const_nhds
  have h_weighted_tendsto :
      Tendsto
        (fun n : ℕ =>
          (1 - lam) * (∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) +
            lam * (∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν))
        atTop
        (𝓝 ((1 - lam) * (∫ x : DataSpace m, gradDotField g v₀ x ∂ν) +
          lam * (∫ x : DataSpace m, g x * ξ₀ x ∂ν))) := by
    by_cases h0 : lam = 0
    · have hgt := h_grad_tendsto (by rw [h0]; norm_num)
      simpa [h0] using hgt
    · have hpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
      by_cases h1 : lam = 1
      · have hst := h_scalar_tendsto (by rw [h1]; norm_num)
        simpa [h1] using hst
      · have hlt : lam < 1 := lt_of_le_of_ne hlam1 h1
        have hgt := h_grad_tendsto hlt
        have hst := h_scalar_tendsto hpos
        exact (hgt.const_mul (1 - lam)).add (hst.const_mul lam)
  let Sxi : ℝ := ∫ x : DataSpace m, (ξ₀ x) ^ 2 ∂ν
  let Sv : ℝ := ∫ x : DataSpace m, euclidNormSq (v₀ x) ∂ν
  have hE_toReal_eq : E.toReal = lam ^ 2 * Sxi + (1 - lam) ^ 2 * Sv := by
    have hC_nonneg : ∀ x : DataSpace m,
        0 ≤ (lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x) :=
      fun x => add_nonneg (hA_nonneg x) (hB_nonneg x)
    have hC_int : Integrable
        (fun x : DataSpace m =>
          (lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x)) ν :=
      hA_int.add hB_int
    have hC_lin :
        ENNReal.ofReal
            (∫ x : DataSpace m,
              (lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x) ∂ν) =
          ∫⁻ x : DataSpace m, ENNReal.ofReal
            ((lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x)) ∂ν :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hC_int
        (Eventually.of_forall hC_nonneg)
    have hE_ofReal : E = ENNReal.ofReal
        (∫ x : DataSpace m,
          (lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x) ∂ν) := by
      rw [hE]
      exact hC_lin.symm
    have hIntC_nonneg : 0 ≤
        ∫ x : DataSpace m,
          (lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x) ∂ν :=
      integral_nonneg hC_nonneg
    calc
      E.toReal = (ENNReal.ofReal
          (∫ x : DataSpace m,
            (lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x) ∂ν)).toReal := by
        rw [hE_ofReal]
      _ = ∫ x : DataSpace m,
            (lam * ξ₀ x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v₀ x) ∂ν :=
        ENNReal.toReal_ofReal hIntC_nonneg
      _ = ∫ x : DataSpace m, (lam * ξ₀ x) ^ 2 ∂ν +
            ∫ x : DataSpace m, (1 - lam) ^ 2 * euclidNormSq (v₀ x) ∂ν :=
        integral_add hA_int hB_int
      _ = lam ^ 2 * Sxi + (1 - lam) ^ 2 * Sv := by
        have hA_eq : (fun x : DataSpace m => (lam * ξ₀ x) ^ 2) =
            (fun x : DataSpace m => lam ^ 2 * (ξ₀ x) ^ 2) := by
          funext x
          ring
        rw [hA_eq, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
  have h_prob_cs : ∀ (f : DataSpace m → ℝ), (∀ x, 0 ≤ f x) →
      Integrable f ν → Integrable (fun x : DataSpace m => (f x) ^ 2) ν →
      ∫ x : DataSpace m, f x ∂ν ≤
        Real.sqrt (∫ x : DataSpace m, (f x) ^ 2 ∂ν) := by
    intro f hf0 hf1 hf2
    let S : ℝ := ∫ x : DataSpace m, (f x) ^ 2 ∂ν
    let a : ℝ := Real.sqrt S
    have hS0 : 0 ≤ S := by
      dsimp [S]
      exact integral_nonneg (fun x => sq_nonneg (f x))
    have ha0 : 0 ≤ a := Real.sqrt_nonneg S
    have ha_sq : a ^ 2 = S := Real.sq_sqrt hS0
    have hconst_int : Integrable (fun _ : DataSpace m => a ^ 2) ν :=
      integrable_const _
    have hleft_int : Integrable (fun x : DataSpace m => (2 * a) * f x) ν :=
      hf1.const_mul (2 * a)
    have hright_int : Integrable (fun x : DataSpace m => a ^ 2 + (f x) ^ 2) ν :=
      hconst_int.add hf2
    have hmono : ∫ x : DataSpace m, (2 * a) * f x ∂ν ≤
        ∫ x : DataSpace m, a ^ 2 + (f x) ^ 2 ∂ν := by
      refine integral_mono hleft_int hright_int ?_
      intro x
      nlinarith [sq_nonneg (a - f x)]
    have hleft_eq : ∫ x : DataSpace m, (2 * a) * f x ∂ν =
        (2 * a) * ∫ x : DataSpace m, f x ∂ν := by
      rw [MeasureTheory.integral_const_mul]
    have hconst_eq : ∫ _ : DataSpace m, a ^ 2 ∂ν = a ^ 2 := by
      simp [MeasureTheory.integral_const]
    have hright_eq : ∫ x : DataSpace m, a ^ 2 + (f x) ^ 2 ∂ν = a ^ 2 + S := by
      rw [integral_add hconst_int hf2, hconst_eq]
    have hineq : (2 * a) * ∫ x : DataSpace m, f x ∂ν ≤ (2 * a) * a := by
      have h := hmono
      rw [hleft_eq, hright_eq] at h
      rw [ha_sq] at h
      linarith
    by_cases ha_pos : 0 < a
    · have h2a_pos : 0 < 2 * a := by positivity
      exact le_of_mul_le_mul_left hineq h2a_pos
    · have hzero : a = 0 := by linarith
      have hSzero : S = 0 := by
        rw [← ha_sq, hzero]
        ring
      have hf2_ae : (fun x : DataSpace m => (f x) ^ 2) =ᵐ[ν]
          (0 : DataSpace m → ℝ) :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg
          (fun x => sq_nonneg (f x)) hf2).mp (by simpa [S] using hSzero)
      have hf_ae : f =ᵐ[ν] (0 : DataSpace m → ℝ) := by
        filter_upwards [hf2_ae] with x hx
        exact sq_eq_zero_iff.mp hx
      have hIzero : ∫ x : DataSpace m, f x ∂ν = 0 :=
        MeasureTheory.integral_eq_zero_of_ae hf_ae
      rw [hIzero]
      exact Real.sqrt_nonneg _
  have hSxi_nonneg : 0 ≤ Sxi := by
    dsimp [Sxi]
    exact integral_nonneg (fun x => sq_nonneg (ξ₀ x))
  have hSv_nonneg : 0 ≤ Sv := by
    dsimp [Sv]
    exact integral_nonneg (fun x => hNormSq_nonneg (v₀ x))
  have h_xi_L1_le_sqrt : 0 < lam →
      ∫ x : DataSpace m, |ξ₀ x| ∂ν ≤ Real.sqrt Sxi := by
    intro hpos
    have hsq_int : Integrable (fun x : DataSpace m => (|ξ₀ x|) ^ 2) ν := by
      convert h_xi_sq_int_of_pos hpos using 1
      ext x
      exact sq_abs (ξ₀ x)
    have h := h_prob_cs (fun x : DataSpace m => |ξ₀ x|)
      (fun x => abs_nonneg _) (h_abs_xi_int_of_pos hpos) hsq_int
    simpa [Sxi, sq_abs] using h
  have h_sqrtv_L1_le_sqrt : lam < 1 →
      ∫ x : DataSpace m, Real.sqrt (euclidNormSq (v₀ x)) ∂ν ≤ Real.sqrt Sv := by
    intro hlt
    have hsq_fun : (fun x : DataSpace m =>
          (Real.sqrt (euclidNormSq (v₀ x))) ^ 2) =
        (fun x : DataSpace m => euclidNormSq (v₀ x)) := by
      funext x
      exact Real.sq_sqrt (hNormSq_nonneg (v₀ x))
    have hsq_int : Integrable
        (fun x : DataSpace m => (Real.sqrt (euclidNormSq (v₀ x))) ^ 2) ν := by
      rw [hsq_fun]
      exact h_normSq_v₀_int_of_lam_lt hlt
    have h := h_prob_cs
      (fun x : DataSpace m => Real.sqrt (euclidNormSq (v₀ x)))
      (fun x => Real.sqrt_nonneg _)
      (h_norm_v₀_int_of_lam_lt hlt) hsq_int
    rw [hsq_fun] at h
    simpa [Sv] using h
  have h_grad_integral_diff_bound : lam < 1 → ∀ (n : ℕ), N0 ≤ n →
      |(∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) -
        (∫ x : DataSpace m, gradDotField g v₀ x ∂ν)| ≤
        2 * L * Real.sqrt Sv := by
    intro hlt n hn
    have hint := h_grad_int_of_lam_lt hlt
    have hqn : Integrable (fun x : DataSpace m => gradDotField (g_seq n) v₀ x) ν :=
      hint.2 n hn
    have hq : Integrable (fun x : DataSpace m => gradDotField g v₀ x) ν := hint.1
    have h_abs_int : Integrable
        (fun x : DataSpace m =>
          |gradDotField (g_seq n) v₀ x - gradDotField g v₀ x|) ν :=
      (hqn.sub hq).abs
    have hboundint : Integrable
        (fun x : DataSpace m => 2 * L * Real.sqrt (euclidNormSq (v₀ x))) ν :=
      (h_norm_v₀_int_of_lam_lt hlt).const_mul (2 * L)
    have hqdiff_bound : ∀ᵐ x ∂ν,
        |gradDotField (g_seq n) v₀ x - gradDotField g v₀ x| ≤
          2 * L * Real.sqrt (euclidNormSq (v₀ x)) := by
      filter_upwards [hg_gradν] with x hxg
      have hvnonneg : 0 ≤ Real.sqrt (euclidNormSq (v₀ x)) := Real.sqrt_nonneg _
      have hbn : |gradDotField (g_seq n) v₀ x| ≤
          L * Real.sqrt (euclidNormSq (v₀ x)) :=
        (h_gradDot_abs_le (g_seq n) x).trans
          (mul_le_mul_of_nonneg_right (hseq_grad n hn x) hvnonneg)
      have hbg : |gradDotField g v₀ x| ≤
          L * Real.sqrt (euclidNormSq (v₀ x)) :=
        (h_gradDot_abs_le g x).trans
          (mul_le_mul_of_nonneg_right hxg hvnonneg)
      have htri : |gradDotField (g_seq n) v₀ x - gradDotField g v₀ x| ≤
          |gradDotField (g_seq n) v₀ x| + |gradDotField g v₀ x| := by
        simpa [sub_eq_add_neg, abs_neg] using
          abs_add_le (gradDotField (g_seq n) v₀ x) (-gradDotField g v₀ x)
      calc
        |gradDotField (g_seq n) v₀ x - gradDotField g v₀ x|
            ≤ |gradDotField (g_seq n) v₀ x| + |gradDotField g v₀ x| := htri
        _ ≤ L * Real.sqrt (euclidNormSq (v₀ x)) +
              L * Real.sqrt (euclidNormSq (v₀ x)) := add_le_add hbn hbg
        _ = 2 * L * Real.sqrt (euclidNormSq (v₀ x)) := by ring
    have h1 : |∫ x : DataSpace m,
          (gradDotField (g_seq n) v₀ x - gradDotField g v₀ x) ∂ν| ≤
        ∫ x : DataSpace m,
          |gradDotField (g_seq n) v₀ x - gradDotField g v₀ x| ∂ν := by
      simpa [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm
          (μ := ν)
          (f := fun x : DataSpace m =>
            gradDotField (g_seq n) v₀ x - gradDotField g v₀ x)
    have h1' : |(∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) -
          (∫ x : DataSpace m, gradDotField g v₀ x ∂ν)| ≤
        ∫ x : DataSpace m,
          |gradDotField (g_seq n) v₀ x - gradDotField g v₀ x| ∂ν := by
      rwa [integral_sub hqn hq] at h1
    calc
      |(∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) -
          (∫ x : DataSpace m, gradDotField g v₀ x ∂ν)|
          ≤ ∫ x : DataSpace m,
              |gradDotField (g_seq n) v₀ x - gradDotField g v₀ x| ∂ν := h1'
      _ ≤ ∫ x : DataSpace m,
            2 * L * Real.sqrt (euclidNormSq (v₀ x)) ∂ν :=
        integral_mono_ae h_abs_int hboundint hqdiff_bound
      _ = 2 * L * (∫ x : DataSpace m,
            Real.sqrt (euclidNormSq (v₀ x)) ∂ν) := by
        rw [MeasureTheory.integral_const_mul]
      _ ≤ 2 * L * Real.sqrt Sv :=
        mul_le_mul_of_nonneg_left (h_sqrtv_L1_le_sqrt hlt) (by linarith)
  have h_scalar_integral_diff_bound : 0 < lam → ∀ (n : ℕ), N0 ≤ n →
      |(∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν) -
        (∫ x : DataSpace m, g x * ξ₀ x ∂ν)| ≤
        (C / (N0 : ℝ)) * Real.sqrt Sxi := by
    intro hpos n hn
    have hint := h_scalar_int_of_pos hpos
    have hsn : Integrable (fun x : DataSpace m => (g_seq n x) * ξ₀ x) ν :=
      hint.2 n hn
    have hs : Integrable (fun x : DataSpace m => g x * ξ₀ x) ν := hint.1
    have h_abs_int : Integrable
        (fun x : DataSpace m => |(g_seq n x) * ξ₀ x - g x * ξ₀ x|) ν :=
      (hsn.sub hs).abs
    have hboundint : Integrable
        (fun x : DataSpace m => (C / (N0 : ℝ)) * |ξ₀ x|) ν :=
      (h_abs_xi_int_of_pos hpos).const_mul (C / (N0 : ℝ))
    have hpoint : ∀ x : DataSpace m,
        |(g_seq n x) * ξ₀ x - g x * ξ₀ x| ≤
          (C / (N0 : ℝ)) * |ξ₀ x| := by
      intro x
      have hrew : (g_seq n x) * ξ₀ x - g x * ξ₀ x =
          (g_seq n x - g x) * ξ₀ x := by ring
      rw [hrew, abs_mul]
      have hposn : 0 < n := by omega
      have happ := hseq_approx n hposn hn x
      have hdiv_le : C / (n : ℝ) ≤ C / (N0 : ℝ) := by
        have hnR : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        gcongr
      exact mul_le_mul_of_nonneg_right (happ.trans hdiv_le) (abs_nonneg _)
    have h1 : |∫ x : DataSpace m,
          ((g_seq n x) * ξ₀ x - g x * ξ₀ x) ∂ν| ≤
        ∫ x : DataSpace m, |(g_seq n x) * ξ₀ x - g x * ξ₀ x| ∂ν := by
      simpa [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm
          (μ := ν)
          (f := fun x : DataSpace m =>
            (g_seq n x) * ξ₀ x - g x * ξ₀ x)
    have h1' : |(∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν) -
          (∫ x : DataSpace m, g x * ξ₀ x ∂ν)| ≤
        ∫ x : DataSpace m, |(g_seq n x) * ξ₀ x - g x * ξ₀ x| ∂ν := by
      rwa [integral_sub hsn hs] at h1
    calc
      |(∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν) -
          (∫ x : DataSpace m, g x * ξ₀ x ∂ν)|
          ≤ ∫ x : DataSpace m, |(g_seq n x) * ξ₀ x - g x * ξ₀ x| ∂ν := h1'
      _ ≤ ∫ x : DataSpace m, (C / (N0 : ℝ)) * |ξ₀ x| ∂ν :=
        integral_mono h_abs_int hboundint hpoint
      _ = (C / (N0 : ℝ)) * (∫ x : DataSpace m, |ξ₀ x| ∂ν) := by
        rw [MeasureTheory.integral_const_mul]
      _ ≤ (C / (N0 : ℝ)) * Real.sqrt Sxi :=
        mul_le_mul_of_nonneg_left (h_xi_L1_le_sqrt hpos) hdivN0_nonneg
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h_grad_int_of_lam_lt
  · exact h_scalar_int_of_pos
  · exact h_weighted_tendsto
  · intro n hn
    let D0 : ℝ := C / (N0 : ℝ)
    have hD0_nonneg : 0 ≤ D0 := hdivN0_nonneg
    by_cases h0 : lam = 0
    · have hE0 : E.toReal = Sv := by
        simpa [h0] using hE_toReal_eq
      have hdiff := h_grad_integral_diff_bound (by rw [h0]; norm_num) n hn
      have hcoeff : 2 * L ≤ 2 * L + D0 := by linarith
      calc
        |((1 - lam) *
              (∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) +
            lam * (∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν)) -
          ((1 - lam) * (∫ x : DataSpace m, gradDotField g v₀ x ∂ν) +
            lam * (∫ x : DataSpace m, g x * ξ₀ x ∂ν))|
            = |(∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) -
                (∫ x : DataSpace m, gradDotField g v₀ x ∂ν)| := by
              simp [h0]
        _ ≤ 2 * L * Real.sqrt Sv := hdiff
        _ ≤ (2 * L + D0) * Real.sqrt Sv :=
          mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg Sv)
        _ = (2 * L + C / (N0 : ℝ)) * Real.sqrt E.toReal := by
          dsimp [D0]
          rw [hE0]
    · by_cases h1 : lam = 1
      · have hpos0 : 0 < lam := by rw [h1]; norm_num
        have hE1 : E.toReal = Sxi := by
          simpa [h1] using hE_toReal_eq
        have hdiff := h_scalar_integral_diff_bound hpos0 n hn
        have hcoeff : D0 ≤ 2 * L + D0 := by linarith
        calc
          |((1 - lam) *
                (∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) +
              lam * (∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν)) -
            ((1 - lam) * (∫ x : DataSpace m, gradDotField g v₀ x ∂ν) +
              lam * (∫ x : DataSpace m, g x * ξ₀ x ∂ν))|
              = |(∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν) -
                  (∫ x : DataSpace m, g x * ξ₀ x ∂ν)| := by
                simp [h1]
          _ ≤ D0 * Real.sqrt Sxi := hdiff
          _ ≤ (2 * L + D0) * Real.sqrt Sxi :=
            mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg Sxi)
          _ = (2 * L + C / (N0 : ℝ)) * Real.sqrt E.toReal := by
            dsimp [D0]
            rw [hE1]
      · have hpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
        have hlt : lam < 1 := lt_of_le_of_ne hlam1 h1
        have hgd := h_grad_integral_diff_bound hlt n hn
        have hsd := h_scalar_integral_diff_bound hpos n hn
        have hdecomp :
            ((1 - lam) *
                (∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) +
              lam * (∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν)) -
            ((1 - lam) * (∫ x : DataSpace m, gradDotField g v₀ x ∂ν) +
              lam * (∫ x : DataSpace m, g x * ξ₀ x ∂ν)) =
            (1 - lam) *
                ((∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) -
                  (∫ x : DataSpace m, gradDotField g v₀ x ∂ν)) +
              lam *
                ((∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν) -
                  (∫ x : DataSpace m, g x * ξ₀ x ∂ν)) := by ring
        have hY_le : (1 - lam) * Real.sqrt Sv ≤ Real.sqrt E.toReal := by
          have hY_nonneg : 0 ≤ (1 - lam) * Real.sqrt Sv :=
            mul_nonneg (sub_nonneg.mpr hlam1) (Real.sqrt_nonneg Sv)
          have hsq : ((1 - lam) * Real.sqrt Sv) ^ 2 ≤ E.toReal := by
            rw [hE_toReal_eq]
            have hsvsq : (Real.sqrt Sv) ^ 2 = Sv := Real.sq_sqrt hSv_nonneg
            have hlamterm : 0 ≤ lam ^ 2 * Sxi :=
              mul_nonneg (sq_nonneg lam) hSxi_nonneg
            calc
              ((1 - lam) * Real.sqrt Sv) ^ 2 =
                  (1 - lam) ^ 2 * (Real.sqrt Sv) ^ 2 := by ring
              _ = (1 - lam) ^ 2 * Sv := by rw [hsvsq]
              _ ≤ lam ^ 2 * Sxi + (1 - lam) ^ 2 * Sv := by linarith
          have hroot := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq_eq_abs] at hroot
          simpa [abs_of_nonneg hY_nonneg] using hroot
        have hX_le : lam * Real.sqrt Sxi ≤ Real.sqrt E.toReal := by
          have hX_nonneg : 0 ≤ lam * Real.sqrt Sxi :=
            mul_nonneg hlam0 (Real.sqrt_nonneg Sxi)
          have hsq : (lam * Real.sqrt Sxi) ^ 2 ≤ E.toReal := by
            rw [hE_toReal_eq]
            have hsxisq : (Real.sqrt Sxi) ^ 2 = Sxi := Real.sq_sqrt hSxi_nonneg
            have hmlterm : 0 ≤ (1 - lam) ^ 2 * Sv :=
              mul_nonneg (sq_nonneg (1 - lam)) hSv_nonneg
            calc
              (lam * Real.sqrt Sxi) ^ 2 = lam ^ 2 * (Real.sqrt Sxi) ^ 2 := by ring
              _ = lam ^ 2 * Sxi := by rw [hsxisq]
              _ ≤ lam ^ 2 * Sxi + (1 - lam) ^ 2 * Sv := by linarith
          have hroot := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq_eq_abs] at hroot
          simpa [abs_of_nonneg hX_nonneg] using hroot
        calc
          |((1 - lam) *
                (∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) +
              lam * (∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν)) -
            ((1 - lam) * (∫ x : DataSpace m, gradDotField g v₀ x ∂ν) +
              lam * (∫ x : DataSpace m, g x * ξ₀ x ∂ν))|
              = |(1 - lam) *
                    ((∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) -
                      (∫ x : DataSpace m, gradDotField g v₀ x ∂ν)) +
                  lam *
                    ((∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν) -
                      (∫ x : DataSpace m, g x * ξ₀ x ∂ν))| := by rw [hdecomp]
          _ ≤ |(1 - lam) *
                  ((∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) -
                    (∫ x : DataSpace m, gradDotField g v₀ x ∂ν))| +
                |lam *
                  ((∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν) -
                    (∫ x : DataSpace m, g x * ξ₀ x ∂ν))| := abs_add_le _ _
          _ = (1 - lam) *
                  |(∫ x : DataSpace m, gradDotField (g_seq n) v₀ x ∂ν) -
                    (∫ x : DataSpace m, gradDotField g v₀ x ∂ν)| +
                lam *
                  |(∫ x : DataSpace m, (g_seq n x) * ξ₀ x ∂ν) -
                    (∫ x : DataSpace m, g x * ξ₀ x ∂ν)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam1),
                  abs_of_nonneg hlam0]
          _ ≤ (1 - lam) * (2 * L * Real.sqrt Sv) +
                lam * (D0 * Real.sqrt Sxi) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hgd (sub_nonneg.mpr hlam1))
                  (mul_le_mul_of_nonneg_left hsd hlam0)
          _ = 2 * L * ((1 - lam) * Real.sqrt Sv) +
                D0 * (lam * Real.sqrt Sxi) := by ring
          _ ≤ 2 * L * Real.sqrt E.toReal + D0 * Real.sqrt E.toReal :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hY_le (by linarith))
                  (mul_le_mul_of_nonneg_left hX_le hD0_nonneg)
          _ = (2 * L + C / (N0 : ℝ)) * Real.sqrt E.toReal := by
                dsimp [D0]
                ring
  /- @proof-region region.target-node.session.2616951bea9a3561 end -/

end Statlib.Imported

