import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base

namespace PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5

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

theorem paper_42a0781ef6a04abc9d08225ad78278d5
    (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (sigma : ℝ≥0) (hSigma : 0 < sigma) :
    ∀ (u : ℝ), 0 < u → u < lassoUStar delta eps →
      (∀ (prior : Measure ℝ), LassoPrior eps prior →
        ∀ (lam : ℝ), 0 < lam → ∀ (tau alpha : ℝ),
          LassoState delta sigma prior lam tau alpha →
          u ≤ lassoTPPInfinity eps prior tau alpha →
          lassoQStar delta eps u < lassoFDPInfinity eps prior tau alpha) ∧
      (∀ (tol : ℝ), 0 < tol →
        ∃ (prior : Measure ℝ) (lam tau alpha : ℝ),
          LassoPrior eps prior ∧ 0 < lam ∧
          LassoState delta sigma prior lam tau alpha ∧
          u ≤ lassoTPPInfinity eps prior tau alpha ∧
          |lassoFDPInfinity eps prior tau alpha - lassoQStar delta eps u| < tol)
:= by
  /- @proof-region region.root.d9b4bed4aee8 begin -/
  intro u hu huU
  have hQmono := boundary_fdp_monotone_016818d1 delta eps hDelta hEpsPos hEpsLt
  obtain ⟨hQcont, hQroot⟩ := boundary_root_branch_c480e8c8 delta eps hDelta hEpsPos hEpsLt
  constructor
  · intro prior hPrior lam hLam tau alpha hState huV
    let v := lassoTPPInfinity eps prior tau alpha
    change u ≤ v at huV
    have hv : 0 < v := lt_of_lt_of_le hu huV
    obtain ⟨z, hz, hvz, hrisk, hsel, _⟩ :=
      state_scalar_reduction_9ae10e44 delta eps hDelta hEpsPos hEpsLt sigma hSigma
        prior hPrior lam hLam tau alpha hState
    change v = (1 - z) * (2 * lassoPhi (-alpha)) + z at hvz
    have ha : 0 < alpha := lt_of_le_of_lt (le_max_right _ _) hState.2.1
    have hz0 : 0 < z := hz.1
    have hz1 : z < 1 := hz.2
    have he0 : 0 < eps * z := mul_pos hEpsPos hz0
    have he1 : eps * z < 1 := lt_trans (by nlinarith [mul_pos hEpsPos (sub_pos.mpr hz1)] : eps * z < eps) hEpsLt
    let B := 2 * lassoPhi (-alpha)
    let S := (1 - eps * z) * B + eps * z
    have hS : S < min 1 delta := hsel
    have hB : B < 1 := by
      have hS1 := lt_of_lt_of_le hS (min_le_left (1 : ℝ) delta)
      by_contra! h
      have hn := mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr h)
      dsimp only [S] at hS1
      nlinarith only [hn, hS1]
    have hv1 : v < 1 := by
      change v = (1 - z) * B + z at hvz
      nlinarith only [hvz, mul_pos (sub_pos.mpr hz1) (sub_pos.mpr hB)]
    have hvU : v < lassoUStar delta eps := by
      unfold lassoUStar
      dsimp only
      split_ifs with htr
      · let e := lassoEpsStar delta
        obtain ⟨_, heLt, heBound⟩ := mixed_risk_phase_strict_sublevel_b7d493af delta hDelta htr.1
        have hze : eps * z < e := heBound (eps * z) alpha he0 he1 ha hrisk
        have hEe : e < eps := htr.2
        have heOne : e < 1 := heLt
        have hden : 0 < eps * (1 - e) := mul_pos hEpsPos (sub_pos.mpr heOne)
        have hden' : 0 < 1 - eps * z := sub_pos.mpr he1
        have hratio : (eps - e) / (eps * (1 - e)) < (1 - z) / (1 - eps * z) := by
          apply (div_lt_div_iff₀ hden hden').2
          nlinarith only [mul_pos (sub_pos.mpr hEpsLt) (sub_pos.mpr hze)]
        have hSelDelta : S < delta := lt_of_lt_of_le hS (min_le_right (1 : ℝ) delta)
        have hvGap : (1 - delta) * ((1 - z) / (1 - eps * z)) < 1 - v := by
          rw [← mul_div_assoc]
          apply (div_lt_iff₀ hden').2
          change v = (1 - z) * B + z at hvz
          rw [hvz]
          have hprod := mul_pos (sub_pos.mpr hSelDelta) (sub_pos.mpr hz1)
          dsimp only [S] at hprod
          nlinarith only [hprod]
        have hh := lt_trans (mul_lt_mul_of_pos_left hratio (sub_pos.mpr htr.1)) hvGap
        rw [← mul_div_assoc] at hh
        change v < 1 - (1 - delta) * (eps - e) / (eps * (1 - e))
        linarith only [hh]
      · exact hv1
    have hTD : lassoTDInfinity prior tau alpha = eps * v := by
      change lassoTDInfinity prior tau alpha = eps * (lassoTDInfinity prior tau alpha / eps)
      field_simp [ne_of_gt hEpsPos]
    have hcmp : lassoQStar delta eps v < lassoFDPInfinity eps prior tau alpha := by
      obtain ⟨T, hTroot, hTmax, hTQ⟩ := hQroot v ⟨hv, hvU⟩
      let p : ℝ → ℝ := lassoPhiDensity
      let b : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
      have hp (t : ℝ) : 0 < p t := gaussianPDFReal_pos 0 1 t one_ne_zero
      have hpder (t : ℝ) : HasDerivAt p (-t * p t) t :=
        Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal t
      have hpint : Integrable p := integrable_gaussianPDFReal 0 1
      have hpc : Continuous p := continuous_iff_continuousAt.mpr (fun t => (hpder t).continuousAt)
      have hPhiInt (x : ℝ) : lassoPhi x = ∫ s in Set.Iic x, p s := by
        unfold lassoPhi
        rw [cdf_eq_real]
        change ((gaussianReal 0 1) (Set.Iic x)).toReal = _
        rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
        change (ENNReal.ofReal (∫ s in Set.Iic x, p s)).toReal = _
        exact ENNReal.toReal_ofReal (integral_nonneg (f := p) (fun s => (hp s).le))
      have hPhiDer (x : ℝ) : HasDerivAt lassoPhi (p x) x := by
        have hi := intervalIntegral.integral_hasDerivAt_right
          (a := x) (b := x) hpint.intervalIntegrable
          hpc.stronglyMeasurable.stronglyMeasurableAtFilter hpc.continuousAt
        have hd := (hasDerivAt_const x (lassoPhi x)).add hi
        simp only [zero_add] at hd
        apply hd.congr_of_eventuallyEq
        apply Filter.Eventually.of_forall
        intro y
        change lassoPhi y = lassoPhi x + ∫ s in x..y, p s
        rw [← intervalIntegral.integral_Iic_sub_Iic hpint.integrableOn hpint.integrableOn]
        rw [← hPhiInt y, ← hPhiInt x]
        ring
      have hPhiMono : StrictMono lassoPhi := by
        apply strictMono_of_deriv_pos
        intro t
        rw [(hPhiDer t).deriv]
        exact hp t
      have hbAnti : StrictAnti b := by
        intro x y hxy
        exact mul_lt_mul_of_pos_left (hPhiMono (neg_lt_neg hxy)) (by norm_num)
      have hbc : Continuous b := by
        have h := continuous_iff_continuousAt.mpr (fun t => (hPhiDer t).continuousAt)
        exact continuous_const.mul (h.comp continuous_neg)
      have hbLim : Filter.Tendsto b Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto (fun t : ℝ => lassoPhi (-t)) Filter.atTop (nhds 0) :=
          (tendsto_cdf_atBot (gaussianReal 0 1)).comp Filter.tendsto_neg_atTop_atBot
        simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h
      have hb0 (t : ℝ) : 0 ≤ b t := mul_nonneg (by norm_num) (cdf_nonneg _ _)
      have hb1 (t : ℝ) (ht : alpha ≤ t) : b t < 1 :=
        lt_of_le_of_lt (hbAnti.antitone ht) hB
      let a : ℝ → ℝ := fun t => eps * ((v - b t) / (1 - b t))
      let g : ℝ → ℝ := fun t => lassoRisk (a t) t - delta
      have haAlpha : a alpha = eps * z := by
        have hn := (sub_pos.mpr (hb1 alpha le_rfl)).ne'
        change v = (1 - z) * b alpha + z at hvz
        dsimp only [a]
        rw [hvz]
        field_simp [hn]
        ring
      have hgAlpha : g alpha < 0 := by
        dsimp only [g]
        rw [haAlpha]
        linarith only [hrisk]
      have haCont : ContinuousOn a (Set.Ici alpha) := by
        exact continuous_const.continuousOn.mul
          ((continuous_const.sub hbc).continuousOn.div
            ((continuous_const.sub hbc).continuousOn) (fun t ht =>
              (sub_pos.mpr (hb1 t ht)).ne'))
      have hgCont : ContinuousOn g (Set.Ici alpha) := by
        have hHc : Continuous lassoH := by
          change Continuous (fun t : ℝ => (1 + t ^ 2) * (lassoPhi (-t)) - t * p t)
          have h := continuous_iff_continuousAt.mpr (fun t => (hPhiDer t).continuousAt)
          exact (continuous_const.add (continuous_id.pow 2)).mul (h.comp continuous_neg) |>.sub (continuous_id.mul hpc)
        have hLc : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
        unfold g lassoRisk
        exact (((continuous_const.continuousOn.mul (continuous_const.continuousOn.sub haCont)).mul
          hHc.continuousOn).add (haCont.mul hLc.continuousOn)).sub continuous_const.continuousOn
      have hgLarge : ∃ s : ℝ, alpha < s ∧ 0 < g s := by
        let k := eps * (v / 2)
        have hk : 0 < k := mul_pos hEpsPos (by linarith)
        obtain ⟨c, hc⟩ := Filter.eventually_atTop.mp
          (hbLim.eventually (gt_mem_nhds (by linarith : 0 < v / 2)))
        let s := max (alpha + 1) (max c (max 1 ((delta + 2 * p 0) / k + 1)))
        have has : alpha < s := lt_of_lt_of_le (by linarith : alpha < alpha + 1) (le_max_left _ _)
        have hcs : c ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
        have hs1 : 1 ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hbig : (delta + 2 * p 0) / k < s := by
          apply lt_of_lt_of_le (show (delta + 2 * p 0) / k < (delta + 2 * p 0) / k + 1 by linarith)
          exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hs0 : 0 < s := by linarith only [hs1]
        have hbSmall := hc s hcs
        have hbs := hb0 s
        have hbDen := sub_pos.mpr (hb1 s has.le)
        have hka : k ≤ a s := by
          apply mul_le_mul_of_nonneg_left _ hEpsPos.le
          apply (le_div_iff₀ hbDen).2
          nlinarith only [hbSmall, mul_nonneg (show 0 ≤ v / 2 by linarith only [hv]) hbs]
        have ha1 : a s < 1 := by
          apply lt_trans _ hEpsLt
          conv_rhs => rw [← mul_one eps]
          apply mul_lt_mul_of_pos_left _ hEpsPos
          apply (div_lt_iff₀ hbDen).2
          linarith only [hv1]
        have hpBound : p s ≤ p 0 := by
          change gaussianPDFReal 0 1 s ≤ gaussianPDFReal 0 1 0
          rw [gaussianPDFReal_def]
          simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg s)) (by positivity))) (by positivity)
        have hhp : (1 - a s) * p s ≤ p 0 := by
          nlinarith only [hpBound, mul_nonneg (hk.le.trans hka) (hp s).le]
        have hR : -2 * s * p 0 ≤ 2 * (1 - a s) * lassoH s := by
          change -2 * s * p 0 ≤ 2 * (1 - a s) * ((1 + s ^ 2) * lassoPhi (-s) - s * p s)
          have hpos := mul_nonneg (sub_nonneg.mpr ha1.le)
            (mul_nonneg (show 0 ≤ 1 + s ^ 2 by positivity) hbs)
          change 0 ≤ (1 - a s) * ((1 + s ^ 2) * (2 * lassoPhi (-s))) at hpos
          nlinarith only [hpos, mul_le_mul_of_nonneg_left hhp hs0.le]
        have hlower := mul_le_mul_of_nonneg_right hka (show 0 ≤ 1 + s ^ 2 by positivity)
        have hpos := mul_pos (sub_pos.mpr ((div_lt_iff₀ hk).mp hbig)) hs0
        have hd := mul_nonneg hDelta.le (sub_nonneg.mpr hs1)
        refine ⟨s, has, ?_⟩
        dsimp only [g, lassoRisk]
        nlinarith only [hR, hlower, hpos, hd, hk]
      obtain ⟨s, has, hs⟩ := hgLarge
      have hgIcc : ContinuousOn g (Set.Icc alpha s) := hgCont.mono (fun _ ht => ht.1)
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc has.le hgIcc ⟨hgAlpha.le, hs.le⟩
      have hat : alpha < t := lt_of_le_of_ne ht.1 (by
        intro h
        rw [← h] at ht0
        linarith only [ht0, hgAlpha])
      have hroot : lassoBoundaryRoot delta eps v t := by
        let D := (1 + t ^ 2) * (1 - b t) + 2 * t * p t
        have hbt := sub_pos.mpr (hb1 t hat.le)
        have htpos := lt_trans ha hat
        have hD : 0 < D := by
          exact add_pos (mul_pos (by positivity) hbt) (mul_pos (mul_pos (by norm_num) htpos) (hp t))
        have heq : lassoRisk eps t - delta = (eps - a t) * D := by
          have h := ht0
          change lassoRisk (a t) t - delta = 0 at h
          dsimp only [D, b, p]
          unfold lassoRisk lassoH at h ⊢
          linear_combination h
        refine ⟨htpos, ?_⟩
        change (lassoRisk eps t - delta) / (eps * D) = (1 - v) / (1 - b t)
        rw [heq]
        apply (div_eq_div_iff (mul_pos hEpsPos hD).ne' hbt.ne').2
        have hweight : a t * (1 - b t) = eps * (v - b t) := by
          dsimp only [a]
          field_simp [hbt.ne']
        linear_combination -D * hweight
      have haT : alpha < T := lt_of_lt_of_le hat (hTmax t hroot)
      have hnLt : lassoFDInfinity eps T < lassoFDInfinity eps alpha := by
        change 2 * (1 - eps) * lassoPhi (-T) < 2 * (1 - eps) * lassoPhi (-alpha)
        exact mul_lt_mul_of_pos_left (hPhiMono (neg_lt_neg haT)) (by linarith)
      have hn0 (t : ℝ) : 0 ≤ lassoFDInfinity eps t := by
        exact mul_nonneg (by linarith : 0 ≤ 2 * (1 - eps)) (cdf_nonneg _ _)
      have hev : 0 < eps * v := mul_pos hEpsPos hv
      rw [lassoFDPInfinity, hTD, hTQ]
      apply (div_lt_div_iff₀ (add_pos_of_nonneg_of_pos (hn0 T) hev)
        (add_pos_of_nonneg_of_pos (hn0 alpha) hev)).2
      nlinarith only [mul_pos (sub_pos.mpr hnLt) hev]
    exact lt_of_le_of_lt (hQmono.monotoneOn ⟨hu, huU⟩ ⟨hv, hvU⟩ huV) hcmp
  · intro tol htol
    have hnear : ∃ w : ℝ, u < w ∧ w < lassoUStar delta eps ∧
        |lassoQStar delta eps w - lassoQStar delta eps u| < tol / 2 := by
      have hcu : ContinuousWithinAt (lassoQStar delta eps)
          (Set.Ioo 0 (lassoUStar delta eps)) u := hQcont (x := u) ⟨hu, huU⟩
      obtain ⟨r, hr, hclose⟩ := Metric.continuousWithinAt_iff.mp hcu
        (tol / 2) (by linarith)
      have hd : 0 < min r (lassoUStar delta eps - u) := lt_min hr (by linarith)
      let w := u + min r (lassoUStar delta eps - u) / 2
      have huw : u < w := by dsimp [w]; linarith
      have hwU : w < lassoUStar delta eps := by
        dsimp [w]
        linarith [min_le_right r (lassoUStar delta eps - u)]
      have hwDist : dist w u < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huw)]
        dsimp [w]
        linarith [min_le_left r (lassoUStar delta eps - u)]
      refine ⟨w, huw, hwU, ?_⟩
      simpa only [Real.dist_eq] using (hclose ⟨lt_trans hu huw, hwU⟩ hwDist)
    obtain ⟨w, huw, hwU, hwQ⟩ := hnear
    obtain ⟨z, _, _, M0, lam, alpha, _, hstate, hlim⟩ :=
      strong_weak_approximation_4d53e154 delta eps hDelta hEpsPos hEpsLt sigma hSigma
        w (lt_trans hu huw) hwU
    let mu : ℕ → Measure ℝ := fun M =>
      ENNReal.ofReal (eps * z) • Measure.dirac (M : ℝ) +
      ENNReal.ofReal (eps * (1 - z)) • Measure.dirac (1 / (M : ℝ)) +
      ENNReal.ofReal (1 - eps) • Measure.dirac (0 : ℝ)
    have hfinite : ∃ M : ℕ, M0 ≤ M ∧
        u ≤ lassoTPPInfinity eps (mu M) (Real.sqrt (M : ℝ)) (alpha M) ∧
        |lassoFDPInfinity eps (mu M) (Real.sqrt (M : ℝ)) (alpha M) -
          lassoQStar delta eps w| < tol / 2 := by
      rw [nhds_prod_eq] at hlim
      have hp := Metric.tendsto_nhds.mp hlim.fst ((w - u) / 2) (by linarith)
      have hf := Metric.tendsto_nhds.mp hlim.snd (tol / 2) (by linarith)
      have he := (Filter.eventually_ge_atTop M0).and (hp.and hf)
      obtain ⟨M, hM, hpM, hfM⟩ := he.exists
      rw [Real.dist_eq] at hpM hfM
      change |lassoTPPInfinity eps (mu M) (Real.sqrt (M : ℝ)) (alpha M) - w| <
        (w - u) / 2 at hpM
      exact ⟨M, hM, by linarith [(abs_lt.mp hpM).1], hfM⟩
    obtain ⟨M, hM, hpow, hfdp⟩ := hfinite
    obtain ⟨hLam, hPrior, hState⟩ := hstate M hM
    refine ⟨mu M, lam M, Real.sqrt (M : ℝ), alpha M, hPrior, hLam, hState, hpow, ?_⟩
    calc
      _ ≤ |lassoFDPInfinity eps (mu M) (Real.sqrt (M : ℝ)) (alpha M) -
            lassoQStar delta eps w| + |lassoQStar delta eps w - lassoQStar delta eps u| := by
        exact abs_sub_le _ _ _
      _ < tol := by linarith
  /- @proof-region region.root.d9b4bed4aee8 end -/

end

end Statlib.Imported

