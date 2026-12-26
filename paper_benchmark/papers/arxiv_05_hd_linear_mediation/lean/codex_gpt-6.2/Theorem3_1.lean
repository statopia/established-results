import MediationCore
import MediationKernel
import Mediation

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation
namespace PaperModel

/-- The limiting variance factor in (3.8), with the coefficients expanded
    exactly as in Appendix A, equation (A.4). -/
def sigmaSquared (P : PaperModel) : ℝ :=
  (1-P.κ*f1 P.κ P.c₁)⁻¹^2 *
    (f2 P.κ P.c₁ * (P.c₁*(P.τ/(1-P.c₂)) + (1-P.c₂)⁻¹*P.b) +
      (1-2*P.κ*f1 P.κ P.c₁-P.κ^2*deriv (fun k => f1 k P.c₁) P.κ) *
        (P.τ/(1-P.c₂))*P.t +
      P.κ^2*(P.κ*f1 P.κ P.c₁)^4/(P.c₁*(1-P.c₂)) *
        (h1 (-P.κ) P.c₁*P.g^2 + h1 (-P.κ) P.c₁*P.b*P.t))

lemma variance_formula (P : PaperModel) : P.reduced.σ2 = P.sigmaSquared := by
  unfold ReducedModel.σ2 ReducedModel.V4 ReducedModel.W4 ReducedModel.V
    ReducedModel.cB ReducedModel.α biasLimit sigmaSquared
  simp only [reduced]
  ring

/-- Positivity assertion following (A.4). -/
lemma sigmaSquared_pos (P : PaperModel) : 0 < P.sigmaSquared := by
  let M := P.reduced
  have hcb : 0 < M.cB := by
    unfold ReducedModel.cB biasLimit
    exact inv_pos.mpr (sub_pos.mpr (f1_mul_lt_one M.hk M.hc₁))
  have hα : 0 < M.α := inv_pos.mpr (by linarith [M.hc₂.2] : 0 < 1-M.c₂)
  have h4 : 0 < M.V4 := by
    unfold ReducedModel.V4
    exact mul_pos (mul_pos (sq_pos_of_pos hcb) (f2_pos M.hk M.hc₁))
      (add_pos (mul_pos M.hc₁ M.hF) (mul_pos hα M.hb))
  have hw := pconv_nonneg M.W2lim (fun n z => sqnorm_nonneg (M.coef2 n z))
  have hv := M.lemma_B5.1
  rw [← P.variance_formula]
  change 0 < M.V4+M.W4+M.V
  linarith

/-- Lahiry, Mukherjee and Sur, arXiv:2611.25864v2, Theorem 3.1 (p. 12).
    For total sample size m=2N, the sample-split OLS/partial-ridge estimator
    has the centered Gaussian limit with variance 2σ² under Assumptions 1–4.
    GaussianLimit is convergence in distribution in characteristic-function form. -/
theorem Theorem3_1 (P : PaperModel) :
    GaussianLimit P.rawLaw P.rawStatistic (2*P.sigmaSquared) := by
  have hr : GaussianLimit P.reduced.μ₂ P.redStatistic (2*P.sigmaSquared) := by
    rw [← P.variance_formula]
    exact P.reduced.reduced_Theorem3_1
  refine ⟨hr.1, ?_⟩
  intro t t₀ ht
  have hb : Tendsto (fun n => (P.designs n {z | ¬P.good n z}).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp P.badlim
  have he : Tendsto
      (fun n => cf (P.rawLaw n) (P.rawStatistic n) (t n) -
        cf (P.reduced.μ₂ n) (P.redStatistic n) (t n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hb.const_mul 2) (fun _ => norm_nonneg _) (fun n => P.raw_red_cf_bound n (t n))
  simpa using he.add (hr.2 t t₀ ht)

/-- Characteristic-function convergence written using mathlib's pushforward
    measure and its actual centered Gaussian measure. -/
theorem Theorem3_1_charFun (P : PaperModel) (t : ℝ) :
    Tendsto (fun n => charFun ((P.rawLaw n).map (P.rawStatistic n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (2*P.sigmaSquared).toNNReal) t)) := by
  have h := P.Theorem3_1
  have hcf (n : ℕ) : charFun ((P.rawLaw n).map (P.rawStatistic n)) t =
      cf (P.rawLaw n) (P.rawStatistic n) t := by
    rw [charFun_apply, integral_map (P.rawStatisticm n).aemeasurable (by fun_prop)]
    unfold cf cexpR
    simp [mul_comm]
  have hg : charFun (gaussianReal 0 (2*P.sigmaSquared).toNNReal) t =
      normalCF (2*P.sigmaSquared) t := by
    rw [charFun_gaussianReal]
    unfold normalCF
    rw [Real.toNNReal_of_nonneg h.1]
    congr 1
    push_cast
    ring
  rw [hg]
  simp_rw [hcf]
  exact h.2 (fun _ => t) t tendsto_const_nhds

end PaperModel
end Mediation

#print axioms Mediation.PaperModel.Theorem3_1
