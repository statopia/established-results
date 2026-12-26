import Statlib.StatFoundation.RandomVariable.Gaussian.Standard
import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_2290921741_08aecf27_30454cb2

namespace PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5
open scoped NNReal
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported

open scoped NNReal
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem mixed_risk_phase_strict_sublevel_b7d493af : ∀ (delta : ℝ) (hDeltaPos : 0 < delta) (hDeltaLt : delta < 1),
    0 < lassoEpsStar delta ∧ lassoEpsStar delta < 1 ∧
      (∀ (e t : ℝ), 0 < e → e < 1 → 0 < t →
        lassoRisk e t < delta → e < lassoEpsStar delta) := by
  /- @proof-region region.target-node.session.56d4f5af6790e363 begin -/
  intro delta hDeltaPos hDeltaLt
  let R (t : ℝ) := 2 * lassoH t
  let L (t : ℝ) := 1 + t ^ 2
  let D (t : ℝ) := L t - R t
  have hrisk (e t : ℝ) : lassoRisk e t = R t + e * D t := by
    dsimp [lassoRisk, D, R, L]
    ring
  have hdensity (t : ℝ) : HasDerivAt lassoPhiDensity (-t * lassoPhiDensity t) t :=
    Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal t
  have hdpos (t : ℝ) : 0 < lassoPhiDensity t :=
    gaussianPDFReal_pos 0 1 t one_ne_zero
  have hdint : Integrable lassoPhiDensity volume := integrable_gaussianPDFReal 0 1
  have hdcont : Continuous lassoPhiDensity := continuous_iff_continuousAt.mpr
    (fun t => (hdensity t).continuousAt)
  have hphiInt (t : ℝ) : lassoPhi t = ∫ x in Set.Iic t, lassoPhiDensity x := by
    rw [lassoPhi, cdf_eq_real]
    change ((gaussianReal 0 1) (Set.Iic t)).toReal = _
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
    · rfl
    · exact setIntegral_nonneg measurableSet_Iic (fun x _ => (hdpos x).le)
  have hphi (t : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity t) t := by
    have heq : lassoPhi = fun u => lassoPhi 0 + ∫ x in (0 : ℝ)..u, lassoPhiDensity x := by
      funext u
      rw [← intervalIntegral.integral_Iic_sub_Iic hdint.integrableOn hdint.integrableOn,
        ← hphiInt, ← hphiInt]
      ring
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right hdint.intervalIntegrable
      (hdcont.stronglyMeasurableAtFilter volume (nhds t)) hdcont.continuousAt).const_add _
  have hRlim : Filter.Tendsto R Filter.atTop (nhds 0) :=
    lasso_null_risk_tendsto_zero_08aecf27
  have hdeven (x : ℝ) : lassoPhiDensity (-x) = lassoPhiDensity x := by
    unfold lassoPhiDensity
    rw [gaussianPDFReal_def]
    simp
  have hhalf : 2 * lassoPhi 0 = 1 := by
    rw [hphiInt]
    have heq : (∫ x in Set.Iic (0 : ℝ), lassoPhiDensity x) =
        ∫ x in Set.Ioi (0 : ℝ), lassoPhiDensity x := by
      simpa only [hdeven, neg_zero] using integral_comp_neg_Iic (0 : ℝ) lassoPhiDensity
    have hsum := integral_add_compl measurableSet_Iic hdint (s := Set.Iic (0 : ℝ))
    rw [Set.compl_Iic, ← heq] at hsum
    have hi : (∫ x, lassoPhiDensity x) = 1 :=
      integral_gaussianPDFReal_eq_one 0 one_ne_zero
    linarith
  have hDpos (t : ℝ) (ht : 0 < t) : 0 < D t := by
    have hle : lassoPhi (-t) ≤ lassoPhi 0 :=
      monotone_cdf (gaussianReal 0 1) (by linarith)
    have h₁ : 0 ≤ (1 + t ^ 2) * (1 - 2 * lassoPhi (-t)) :=
      mul_nonneg (by positivity) (by linarith)
    have h₂ := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht) (hdpos t)
    dsimp [D, L, R, lassoH]
    nlinarith only [h₁, h₂]
  have hRzero : R 0 = 1 := by
    simpa [R, lassoH] using hhalf
  have hriskZero (e : ℝ) : lassoRisk e 0 = 1 := by
    rw [hrisk]
    simp [D, L, hRzero]
  have hLderiv (t : ℝ) : HasDerivAt L (2 * t) t := by
    simpa [L, id] using (((hasDerivAt_id t).fun_pow 2).const_add (1 : ℝ))
  have hPhiNeg (t : ℝ) : HasDerivAt (fun u => lassoPhi (-u)) (-lassoPhiDensity t) t := by
    simpa [Function.comp_def, id, hdeven] using
      (hphi (-t)).comp t (hasDerivAt_id t).fun_neg
  let B (t : ℝ) := 4 * t * lassoPhi (-t) - 4 * lassoPhiDensity t
  have hRderiv (t : ℝ) : HasDerivAt R (B t) t := by
    convert (((hLderiv t).mul (hPhiNeg t)).fun_sub
      ((hasDerivAt_id t).mul (hdensity t))).const_mul (2 : ℝ) using 1
    simp only [B, L, id]
    ring
  have hBderiv (t : ℝ) : HasDerivAt B (4 * lassoPhi (-t)) t := by
    convert ((((hasDerivAt_id t).const_mul (4 : ℝ)).mul (hPhiNeg t)).fun_sub
      ((hdensity t).const_mul (4 : ℝ))) using 1
    simp only [id]
    ring
  have hRiskDeriv (e t : ℝ) :
      HasDerivAt (lassoRisk e) ((1 - e) * B t + e * (2 * t)) t := by
    have heq : lassoRisk e = fun u => (1 - e) * R u + e * L u := by
      funext u
      rw [hrisk]
      dsimp [D]
      ring
    rw [heq]
    exact ((hRderiv t).const_mul (1 - e)).add ((hLderiv t).const_mul e)
  have hRiskCont (e : ℝ) : Continuous (lassoRisk e) :=
    continuous_iff_continuousAt.mpr (fun t => (hRiskDeriv e t).continuousAt)
  have hStrict (e : ℝ) (he : 0 < e) (he' : e < 1) :
      StrictConvexOn ℝ Set.univ (lassoRisk e) := by
    apply strictConvexOn_univ_of_deriv2_pos (hRiskCont e)
    intro t
    have heq : deriv (lassoRisk e) = fun u => (1 - e) * B u + e * (2 * u) :=
      funext (fun u => (hRiskDeriv e u).deriv)
    change 0 < deriv (deriv (lassoRisk e)) t
    rw [heq]
    have h := (((hBderiv t).const_mul (1 - e)).add
      (((hasDerivAt_id t).const_mul (2 : ℝ)).const_mul e)).deriv
    change deriv (fun u => (1 - e) * B u + e * (2 * u)) t = _ at h
    rw [h]
    have hnon : 0 ≤ lassoPhi (-t) := cdf_nonneg (gaussianReal 0 1) (-t)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by positivity)
  have hLlim : Filter.Tendsto L Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono' Filter.atTop (f₁ := id)
      _ (Filter.tendsto_id : Filter.Tendsto id Filter.atTop Filter.atTop)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    change t ≤ 1 + t ^ 2
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t - 1 by linarith)]
  have hDlim : Filter.Tendsto D Filter.atTop Filter.atTop := by
    simpa only [D, sub_eq_add_neg] using hLlim.atTop_add hRlim.neg
  have hRiskLim (e : ℝ) (he : 0 < e) :
      Filter.Tendsto (lassoRisk e) Filter.atTop Filter.atTop := by
    have heq : lassoRisk e = fun t => D t * e + R t := by
      funext t
      rw [hrisk]
      ring
    rw [heq]
    exact (hDlim.atTop_mul_const he).atTop_add hRlim
  let A (t : ℝ) := (delta - R t) / D t
  have hAlim : Filter.Tendsto A Filter.atTop (nhds 0) :=
    (tendsto_const_nhds.sub hRlim).div_atTop hDlim
  have hRcont : Continuous R := continuous_iff_continuousAt.mpr
    (fun t => (hRderiv t).continuousAt)
  have hLcont : Continuous L := continuous_iff_continuousAt.mpr
    (fun t => (hLderiv t).continuousAt)
  obtain ⟨p, hp⟩ := Filter.eventually_atTop.mp (hRlim.eventually_lt_const hDeltaPos)
  let t₀ := max p 1
  have ht₀ : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA₀ : 0 < A t₀ := div_pos (sub_pos.mpr (hp _ (le_max_left _ _))) (hDpos _ ht₀)
  have hnear : ∀ᶠ t in nhds (0 : ℝ), delta < R t := by
    have hlim : Filter.Tendsto R (nhds (0 : ℝ)) (nhds 1) := by
      rw [← hRzero]
      exact hRcont.continuousAt
    exact hlim.eventually_const_lt hDeltaLt
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.mp hnear
  let lo := min a t₀
  have hlo : 0 < lo := lt_min ha ht₀
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (hAlim.eventually_lt_const hA₀)
  let hi := max b t₀
  have ht₀mem : t₀ ∈ Set.Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
  have hAcont : ContinuousOn A (Set.Icc lo hi) := by
    intro x hx
    have hDx : D x ≠ 0 := (hDpos x (hlo.trans_le hx.1)).ne'
    exact ((continuous_const.continuousAt.sub hRcont.continuousAt).div
      (hLcont.continuousAt.sub hRcont.continuousAt) hDx).continuousWithinAt
  obtain ⟨T, hT, hmax⟩ := (ConditionallyCompleteLinearOrder.isCompact_Icc lo hi).exists_isMaxOn
    ⟨t₀, ht₀mem⟩ hAcont
  have hTpos : 0 < T := hlo.trans_le hT.1
  have hApos : 0 < A T := hA₀.trans_le (hmax ht₀mem)
  have hglobal (t : ℝ) (ht : 0 < t) : A t ≤ A T := by
    by_cases hl : lo ≤ t
    · by_cases hh : t ≤ hi
      · exact hmax ⟨hl, hh⟩
      · exact ((hb t ((le_max_left _ _).trans (le_of_lt (lt_of_not_ge hh)))).trans_le
          (hmax ht₀mem)).le
    · have htlt : t < a := (lt_of_not_ge hl).trans_le (min_le_left _ _)
      have hdist : dist t (0 : ℝ) < a := by simpa [Real.dist_eq, abs_of_pos ht] using htlt
      exact (div_neg_of_neg_of_pos (sub_neg.mpr (ha' hdist)) (hDpos t ht)).le.trans hApos.le
  have hAeq (t : ℝ) (ht : 0 < t) : A t * D t = delta - R t :=
    (eq_div_iff (hDpos t ht).ne').mp rfl
  have hbalance (e t : ℝ) (ht : 0 < t) : lassoRisk e t - delta = D t * (e - A t) := by
    rw [hrisk]
    linear_combination hAeq t ht
  let c := A T
  have hcpos : 0 < c := hApos
  have hclt : c < 1 := by
    apply (div_lt_iff₀ (hDpos T hTpos)).mpr
    dsimp [D, L]
    nlinarith [sq_nonneg T]
  have hmin (t : ℝ) (ht : 0 < t) : delta ≤ lassoRisk c t := by
    have h := mul_nonneg (hDpos t ht).le (sub_nonneg.mpr (hglobal t ht))
    linarith only [h, hbalance c t ht]
  have hroot : lassoRisk c T = delta := by
    have h := hbalance c T hTpos
    change lassoRisk c T - delta = D T * (c - c) at h
    linarith
  have hunique : ∃! t : ℝ, 0 < t ∧ lassoRisk c t = delta := by
    have huniq (u : ℝ) (hu : 0 < u ∧ lassoRisk c u = delta) : u = T := by
      by_contra hne
      have hs := (hStrict c hcpos hclt).2
      have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
      have hh := hs (Set.mem_univ u) (Set.mem_univ T) hne
        hhalf_pos hhalf_pos (by norm_num)
      simp only [smul_eq_mul, hu.2, hroot] at hh
      have hhpos : 0 < (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * T := by linarith [hu.1]
      linarith only [hh, hmin _ hhpos]
    exact ⟨T, ⟨hTpos, hroot⟩, huniq⟩
  have hclass (e : ℝ) (he : 0 < e) (hu : ∃! t : ℝ, 0 < t ∧ lassoRisk e t = delta) : e = c := by
    rcases lt_trichotomy e c with h | h | h
    · have hsub : lassoRisk e T < delta := by
        have hneg := mul_neg_of_pos_of_neg (hDpos T hTpos) (sub_neg.mpr h)
        linarith only [hneg, hbalance e T hTpos]
      obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp ((hRiskLim e he).eventually_gt_atTop delta)
      let U := max s (T + 1)
      have hTU : T ≤ U := (show T ≤ T + 1 by linarith).trans (le_max_right _ _)
      have hsup : delta < lassoRisk e U := hs _ (le_max_left _ _)
      obtain ⟨u, huI, huroot⟩ := intermediate_value_Icc' hTpos.le (hRiskCont e).continuousOn
        (show delta ∈ Set.Icc (lassoRisk e T) (lassoRisk e 0) from
          ⟨hsub.le, (hriskZero e).symm ▸ hDeltaLt.le⟩)
      obtain ⟨v, hvI, hvroot⟩ := intermediate_value_Icc hTU (hRiskCont e).continuousOn
        (show delta ∈ Set.Icc (lassoRisk e T) (lassoRisk e U) from ⟨hsub.le, hsup.le⟩)
      have hup : 0 < u := by
        have hne : u ≠ 0 := by
          intro hz
          rw [hz, hriskZero] at huroot
          linarith
        exact lt_of_le_of_ne huI.1 (Ne.symm hne)
      have hvp : 0 < v := hTpos.trans_le hvI.1
      have huv : u = v := hu.unique ⟨hup, huroot⟩ ⟨hvp, hvroot⟩
      have huT : u = T := le_antisymm huI.2 (huv.symm ▸ hvI.1)
      rw [huT] at huroot
      linarith
    · exact h
    · obtain ⟨u, ⟨hup, hueq⟩, _⟩ := hu
      have hpos := mul_pos (hDpos u hup) (sub_pos.mpr ((hglobal u hup).trans_lt h))
      linarith only [hpos, hbalance e u hup, hueq]
  have hset : {e : ℝ | 0 < e ∧ e < 1 ∧ (∃! t : ℝ, 0 < t ∧ lassoRisk e t = delta)} = {c} := by
    ext e
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, _, hu⟩
      exact hclass e he hu
    · rintro rfl
      exact ⟨hcpos, hclt, hunique⟩
  have hstar : lassoEpsStar delta = c := by
    unfold lassoEpsStar
    rw [hset, csSup_singleton]
  rw [hstar]
  refine ⟨hcpos, hclt, by
    intro e t _ _ ht he
    by_contra hnot
    have hge : A t ≤ e := (hglobal t ht).trans (le_of_not_gt hnot)
    have h := mul_nonneg (hDpos t ht).le (sub_nonneg.mpr hge)
    linarith only [h, hbalance e t ht, he]⟩
  /- @proof-region region.target-node.session.56d4f5af6790e363 end -/

end

end Statlib.Imported

