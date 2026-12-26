import Lean
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Vocabulary
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Base
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.ProvedNodes.Node_1429743153_2b7e6cf7_554ed42c

namespace PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped NNReal
open Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem scalar_shift_profiles_15c9e10b : ∀ (alpha : ℝ) (hAlpha : 0 < alpha),
    let gamma : Measure ℝ := gaussianReal 0 1
    let x : ℝ → ℝ := fun t => gamma.real {w : ℝ | alpha < |t + w|}
    let r : ℝ → ℝ := fun t =>
      ∫ w : ℝ, (lassoSoftThreshold alpha (t + w) - t) ^ 2 ∂gamma
    Function.Even x ∧ Function.Even r ∧
    Differentiable ℝ x ∧ Differentiable ℝ r ∧
    (∀ t : ℝ,
      let a := alpha - t
      let b := -alpha - t
      let c := lassoPhi a - lassoPhi b
      x t = 1 - c ∧
      HasDerivAt x (lassoPhiDensity a - lassoPhiDensity b) t ∧
      HasDerivAt r (2 * t * c) t) ∧
    StrictMonoOn x (Set.Ici (0 : ℝ)) ∧
    (∀ t : ℝ, x t < 1) ∧
    (x 0, r 0) = (2 * lassoPhi (-alpha), 2 * lassoH alpha) ∧
    0 < 2 * lassoPhi (-alpha) ∧ 2 * lassoPhi (-alpha) < 1 ∧
    Tendsto (fun t : ℝ => (x t, r t)) atTop (𝓝 ((1 : ℝ), 1 + alpha ^ 2)) := by
  /- @proof-region region.target-node.session.84a926de6816f66a begin -/
  intro alpha hAlpha
  dsimp only
  let gamma : Measure ℝ := gaussianReal 0 1
  let x : ℝ → ℝ := fun t => gamma.real {w : ℝ | alpha < |t + w|}
  let r : ℝ → ℝ := fun t =>
    ∫ w : ℝ, (lassoSoftThreshold alpha (t + w) - t) ^ 2 ∂gamma
  let c : ℝ → ℝ := fun t => lassoPhi (alpha - t) - lassoPhi (-alpha - t)
  change Function.Even x ∧ Function.Even r ∧ Differentiable ℝ x ∧ Differentiable ℝ r ∧
    (∀ t, x t = 1 - c t ∧
      HasDerivAt x (lassoPhiDensity (alpha - t) - lassoPhiDensity (-alpha - t)) t ∧
      HasDerivAt r (2 * t * c t) t) ∧
    StrictMonoOn x (Set.Ici 0) ∧ (∀ t, x t < 1) ∧
    (x 0, r 0) = (2 * lassoPhi (-alpha), 2 * lassoH alpha) ∧
    0 < 2 * lassoPhi (-alpha) ∧ 2 * lassoPhi (-alpha) < 1 ∧
    Tendsto (fun t => (x t, r t)) atTop (𝓝 ((1 : ℝ), 1 + alpha ^ 2))
  letI : IsProbabilityMeasure gamma := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  obtain ⟨hDensity, hReflect, hAtoms, hOpen, hOne, hInt, hSq, hMean, hVar, hTail, hInterval⟩ :=
    gaussian_tail_calculus_2b7e6cf7
  letI : NoAtoms gamma := hAtoms
  have hCDF (z : ℝ) : lassoPhi z = gamma.real (Set.Iic z) := cdf_eq_real _ _
  have hPhi (z : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity z) z := (hTail z).1
  have hSym (z : ℝ) : 1 - lassoPhi z = lassoPhi (-z) := (hTail z).2.1
  have hC' (t : ℝ) : HasDerivAt c
      (lassoPhiDensity (-alpha - t) - lassoPhiDensity (alpha - t)) t := by
    have hA := (hasDerivAt_const t alpha).sub (hasDerivAt_id t)
    have hB := (hasDerivAt_const t (-alpha)).sub (hasDerivAt_id t)
    convert (((hPhi (alpha - t)).comp t hA).sub ((hPhi (-alpha - t)).comp t hB)) using 1 <;> ring
  have hMass (a b : ℝ) (hab : a ≤ b) :
      gamma.real (Set.Icc a b) = lassoPhi b - lassoPhi a := by
    rw [hCDF, hCDF]
    have hu : Set.Iic a ∪ Set.Icc a b = Set.Iic b := by
      ext w
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro (h | h) <;> linarith
      · intro h
        by_cases hwa : w ≤ a
        · exact Or.inl hwa
        · exact Or.inr ⟨le_of_not_ge hwa, h⟩
    have hi : Set.Iic a ∩ Set.Icc a b = {a} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · exact fun h => le_antisymm h.1 h.2.1
      · rintro rfl
        exact ⟨le_rfl, le_rfl, hab⟩
    have hm := measureReal_union_add_inter (μ := gamma) (s := Set.Iic a)
      (t := Set.Icc a b) measurableSet_Icc
    rw [hu, hi] at hm
    have hz : gamma.real {a} = 0 := by simp [Measure.real]
    linarith
  have hFormX (t : ℝ) : x t = 1 - c t := by
    have hs : {w : ℝ | alpha < |t + w|} = (Set.Icc (-alpha - t) (alpha - t))ᶜ := by
      ext w
      change alpha < |t + w| ↔ ¬(-alpha - t ≤ w ∧ w ≤ alpha - t)
      rw [← not_le, abs_le]
      constructor
      · intro h hw
        exact h ⟨by linarith [hw.1], by linarith [hw.2]⟩
      · intro h hw
        exact h ⟨by linarith [hw.1], by linarith [hw.2]⟩
    change gamma.real {w : ℝ | alpha < |t + w|} = 1 - c t
    rw [hs, measureReal_compl measurableSet_Icc, probReal_univ,
      hMass _ _ (by linarith)]
  have hX' (t : ℝ) : HasDerivAt x
      (lassoPhiDensity (alpha - t) - lassoPhiDensity (-alpha - t)) t := by
    rw [show x = fun u => 1 - c u from funext hFormX]
    convert (hasDerivAt_const t (1 : ℝ)).sub (hC' t) using 1 <;> ring
  have hXeven : Function.Even x := by
    intro t
    rw [hFormX, hFormX]
    dsimp [c]
    have h1 := hSym (alpha - t)
    have h2 := hSym (alpha - -t)
    rw [show -(alpha - t) = -alpha - -t by ring] at h1
    rw [show -(alpha - -t) = -alpha - t by ring] at h2
    linarith
  have hDensityForm (z : ℝ) : lassoPhiDensity z =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
    simp [lassoPhiDensity, gaussianPDFReal_def]
  have hDensityEven (z : ℝ) : lassoPhiDensity (-z) = lassoPhiDensity z := by
    rw [hDensityForm, hDensityForm]
    congr 2 <;> ring
  have hXmono : StrictMonoOn x (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hX' t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    rw [(hX' t).deriv, sub_pos, hDensityForm, hDensityForm]
    apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr _) (by positivity)
    nlinarith [mul_pos hAlpha ht']
  have hXzero : x 0 = 2 * lassoPhi (-alpha) := by
    rw [hFormX]
    dsimp [c]
    simp only [sub_zero]
    linarith [hSym alpha]
  have hPosMass (a b : ℝ) (hab : a < b) : 0 < gamma.real (Set.Ioo a b) :=
    ENNReal.toReal_pos (ne_of_gt (hOpen a b hab)) (ne_of_lt (measure_lt_top _ _))
  have hCpos (t : ℝ) : 0 < c t := by
    have hlt : -alpha - t < alpha - t := by linarith
    dsimp [c]
    rw [← hMass _ _ hlt.le]
    exact (hPosMass _ _ hlt).trans_le
      (measureReal_mono (fun _ hw => ⟨hw.1.le, hw.2.le⟩))
  have hXlt (t : ℝ) : x t < 1 := by
    rw [hFormX]
    linarith [hCpos t]
  have hXposZero : 0 < 2 * lassoPhi (-alpha) := by
    rw [← hXzero]
    apply (hPosMass alpha (alpha + 1) (by linarith)).trans_le
    refine measureReal_mono (μ := gamma) ?_ (ne_of_lt (measure_lt_top _ _))
    intro w hw
    change alpha < |0 + w|
    simpa using hw.1.trans_le (le_abs_self w)
  have hXlim : Tendsto x atTop (𝓝 1) := by
    have hShift (u : ℝ) : Tendsto (fun t : ℝ => u - t) atTop atBot := by
      refine tendsto_atTop_atBot.mpr (fun v => ⟨u - v, ?_⟩)
      intro t ht
      linarith
    have hf : Tendsto lassoPhi atBot (𝓝 0) := tendsto_cdf_atBot gamma
    have hc : Tendsto c atTop (𝓝 0) := by
      simpa [c, Function.comp_def] using ((hf.comp (hShift alpha)).sub (hf.comp (hShift (-alpha))))
    rw [show x = fun t => 1 - c t from funext hFormX]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  have hSoft (y : ℝ) : lassoSoftThreshold alpha y =
      max (y - alpha) 0 - max (-y - alpha) 0 := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [lassoSoftThreshold, Real.sign_of_neg hy, abs_of_neg hy,
        max_eq_right (by linarith : y - alpha ≤ 0)]
      ring
    · simp [lassoSoftThreshold]
    · rw [lassoSoftThreshold, Real.sign_of_pos hy, abs_of_pos hy,
        max_eq_right (by linarith : -y - alpha ≤ 0)]
      ring
  have hUpper (t w : ℝ) (hw : alpha - t < w) :
      lassoSoftThreshold alpha (t + w) - t = w - alpha := by
    rw [hSoft, max_eq_left (by linarith : 0 ≤ t + w - alpha),
      max_eq_right (by linarith : -(t + w) - alpha ≤ 0)]
    ring
  have hLower (t w : ℝ) (hw : w < -alpha - t) :
      lassoSoftThreshold alpha (t + w) - t = w + alpha := by
    rw [hSoft, max_eq_right (by linarith : t + w - alpha ≤ 0),
      max_eq_left (by linarith : 0 ≤ -(t + w) - alpha)]
    ring
  have hMid (t w : ℝ) (hw : w ∈ Set.Icc (-alpha - t) (alpha - t)) :
      lassoSoftThreshold alpha (t + w) - t = -t := by
    rw [hSoft, max_eq_right (by linarith [hw.2] : t + w - alpha ≤ 0),
      max_eq_right (by linarith [hw.1] : -(t + w) - alpha ≤ 0)]
    ring
  let F : ℝ → ℝ → ℝ := fun t w => (lassoSoftThreshold alpha (t + w) - t) ^ 2
  have hFmeas (t : ℝ) : Measurable (F t) := by
    simp only [F, hSoft]
    fun_prop
  have hBound (t w : ℝ) : ‖F t w‖ ≤ 2 * w ^ 2 + 2 * alpha ^ 2 := by
    change ‖(lassoSoftThreshold alpha (t + w) - t) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hhi : alpha - t < w
    · rw [hUpper t w hhi]
      nlinarith [sq_nonneg (w + alpha)]
    by_cases hlo : w < -alpha - t
    · rw [hLower t w hlo]
      nlinarith [sq_nonneg (w - alpha)]
    have hm : w ∈ Set.Icc (-alpha - t) (alpha - t) := ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
    rw [hMid t w hm]
    have hab : |t| ≤ |w| + alpha := by
      rw [abs_le]
      have hh := le_abs_self w
      have hl := neg_abs_le w
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hsq : t ^ 2 ≤ (|w| + alpha) ^ 2 := by
      calc
        t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ ≤ (|w| + alpha) ^ 2 := by gcongr
    nlinarith [sq_abs w, sq_nonneg (|w| - alpha)]
  have hBoundInt : Integrable (fun w : ℝ => 2 * w ^ 2 + 2 * alpha ^ 2) gamma := by
    exact (hSq.const_mul 2).add (integrable_const _)
  have hFint (t : ℝ) : Integrable (F t) gamma := by
    apply hBoundInt.mono (hFmeas t).aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_eq_abs (2 * w ^ 2 + 2 * alpha ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ 2 * w ^ 2 + 2 * alpha ^ 2)]
    exact hBound t w
  have hMinusInt : Integrable (fun w : ℝ => (w - alpha) ^ 2) gamma := by
    have heq : (fun w : ℝ => (w - alpha) ^ 2) =
        (fun w : ℝ => (w ^ 2 - (2 * alpha) * w) + alpha ^ 2) := by
      funext w
      ring
    rw [heq]
    exact (hSq.sub (hInt.const_mul _)).add (integrable_const _)
  have hRlim : Tendsto r atTop (𝓝 (1 + alpha ^ 2)) := by
    have hPoint (w : ℝ) : Tendsto (fun t => F t w) atTop (𝓝 ((w - alpha) ^ 2)) := by
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_gt_atTop (alpha - w)] with t ht
      change (w - alpha) ^ 2 = (lassoSoftThreshold alpha (t + w) - t) ^ 2
      rw [hUpper t w (by linarith)]
    have hLim := tendsto_integral_filter_of_dominated_convergence
      (μ := gamma) (F := F) (l := atTop) (f := fun w => (w - alpha) ^ 2)
      (fun w => 2 * w ^ 2 + 2 * alpha ^ 2)
      (Eventually.of_forall (fun t => (hFmeas t).aestronglyMeasurable))
      (Eventually.of_forall (fun t => Eventually.of_forall (hBound t)))
      hBoundInt (Eventually.of_forall hPoint)
    have hValue : (∫ w : ℝ, (w - alpha) ^ 2 ∂gamma) = 1 + alpha ^ 2 := by
      change (∫ w : ℝ, (w - alpha) ^ 2 ∂(gaussianReal 0 1)) = _
      have heq : (fun w : ℝ => (w - alpha) ^ 2) =
          (fun w : ℝ => (w ^ 2 - (2 * alpha) * w) + alpha ^ 2) := by
        funext w
        ring
      have hm : Integrable (fun w : ℝ => (2 * alpha) * w) (gaussianReal 0 1) := hInt.const_mul _
      have hs : Integrable (fun w : ℝ => w ^ 2 - (2 * alpha) * w) (gaussianReal 0 1) := hSq.sub hm
      have hk : Integrable (fun _ : ℝ => alpha ^ 2) (gaussianReal 0 1) := integrable_const _
      rw [heq, integral_add hs hk, integral_sub hSq hm, integral_const_mul, hMean, hVar,
        integral_const, probReal_univ]
      simp
    rw [hValue] at hLim
    exact hLim
  have hReven : Function.Even r := by
    intro t
    change (∫ w, F (-t) w ∂gamma) = ∫ w, F t w ∂gamma
    have hm : Measure.map (fun w : ℝ => -w) gamma = gamma := hReflect
    calc
      (∫ w, F (-t) w ∂gamma) = ∫ w, F (-t) w ∂Measure.map (fun w : ℝ => -w) gamma := by rw [hm]
      _ = ∫ w, F (-t) (-w) ∂gamma :=
        integral_map (measurable_id.neg.aemeasurable) ((hFmeas (-t)).aestronglyMeasurable)
      _ = ∫ w, F t w ∂gamma := by
        apply integral_congr_ae
        filter_upwards [] with w
        change (lassoSoftThreshold alpha (-t + -w) - -t) ^ 2 =
          (lassoSoftThreshold alpha (t + w) - t) ^ 2
        rw [show -t + -w = -(t + w) by ring, hSoft, hSoft, neg_neg]
        ring
  let J : ℝ → ℝ := fun z => (1 + alpha ^ 2) * lassoPhi (-z) + (z - 2 * alpha) * lassoPhiDensity z
  have hdpos (w : ℝ) : 0 ≤ lassoPhiDensity w := by
    rw [hDensityForm]
    positivity
  let d : ℝ → NNReal := fun w => (lassoPhiDensity w).toNNReal
  have hd (w : ℝ) : (d w : ℝ) = lassoPhiDensity w := Real.coe_toNNReal _ (hdpos w)
  have hdmeas : Measurable d := by
    apply Measurable.real_toNNReal
    rw [show lassoPhiDensity = _ from funext hDensityForm]
    fun_prop
  have hD : gamma = (volume : Measure ℝ).withDensity (fun w => (d w : ENNReal)) := by
    change gamma = _
    exact hDensity
  have hWeighted (g : ℝ → ℝ) (hg : Integrable g gamma) :
      Integrable (fun w => g w * lassoPhiDensity w) volume := by
    rw [hD] at hg
    have hi := (integrable_withDensity_iff_integrable_smul hdmeas).mp hg
    apply hi.congr
    filter_upwards [] with w
    change (d w : ℝ) * g w = g w * lassoPhiDensity w
    rw [hd, mul_comm]
  have hJint (z : ℝ) : (∫ w in Set.Ioi z, (w - alpha) ^ 2 ∂gamma) = J z := by
    rw [hD, setIntegral_withDensity_eq_setIntegral_smul hdmeas _ measurableSet_Ioi]
    have heq : (fun w : ℝ => d w • (w - alpha) ^ 2) =
        (fun w : ℝ => (w ^ 2 * lassoPhiDensity w - (2 * alpha) * (w * lassoPhiDensity w)) +
          alpha ^ 2 * lassoPhiDensity w) := by
      funext w
      change (d w : ℝ) * (w - alpha) ^ 2 = _
      rw [hd]
      ring
    have hs : Integrable (fun w : ℝ => w ^ 2 * lassoPhiDensity w) (volume.restrict (Set.Ioi z)) :=
      (hWeighted _ hSq).integrableOn
    have hm : Integrable (fun w : ℝ => (2 * alpha) * (w * lassoPhiDensity w))
        (volume.restrict (Set.Ioi z)) := ((hWeighted _ hInt).const_mul _).integrableOn
    have hd' : Integrable (fun w : ℝ => lassoPhiDensity w) volume := by
      simpa using hWeighted _ hOne
    have hk : Integrable (fun w : ℝ => alpha ^ 2 * lassoPhiDensity w)
        (volume.restrict (Set.Ioi z)) := (hd'.const_mul _).integrableOn
    have hsub : Integrable (fun w : ℝ => w ^ 2 * lassoPhiDensity w - (2 * alpha) * (w * lassoPhiDensity w))
        (volume.restrict (Set.Ioi z)) := hs.sub hm
    rw [heq, integral_add hsub hk, integral_sub hs hm, integral_const_mul, integral_const_mul]
    obtain ⟨_, _, h0, h1, h2⟩ := hTail z
    rw [h0, h1, h2]
    dsimp [J]
    ring
  have hJ' (z : ℝ) : HasDerivAt J (-(z - alpha) ^ 2 * lassoPhiDensity z) z := by
    have hd' : HasDerivAt lassoPhiDensity (-z * lassoPhiDensity z) z :=
      Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal z
    have hp := (hPhi (-z)).comp z (hasDerivAt_id z).neg
    have hj₁ := (hasDerivAt_const z (1 + alpha ^ 2)).mul hp
    have hj₂ := ((hasDerivAt_id z).sub (hasDerivAt_const z (2 * alpha))).mul hd'
    convert hj₁.add hj₂ using 1
    change -(z - alpha) ^ 2 * lassoPhiDensity z =
      (0 * lassoPhi (-z) + (1 + alpha ^ 2) * (lassoPhiDensity (-z) * -1)) +
      ((1 - 0) * lassoPhiDensity z + (z - 2 * alpha) * (-z * lassoPhiDensity z))
    rw [hDensityEven]
    ring
  have hFormR (t : ℝ) : r t = J (alpha - t) + J (alpha + t) + t ^ 2 * c t := by
    let a := alpha - t
    let b := -alpha - t
    have hab : b ≤ a := by dsimp [a, b]; linarith
    have hu : (Set.Ioi a ∪ Set.Iio b) ∪ Set.Icc b a = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_Icc, Set.mem_univ, iff_true]
      by_cases hwa : a < w
      · exact Or.inl (Or.inl hwa)
      by_cases hwb : w < b
      · exact Or.inl (Or.inr hwb)
      exact Or.inr ⟨le_of_not_gt hwb, le_of_not_gt hwa⟩
    have hd₁ : Disjoint (Set.Ioi a) (Set.Iio b) := by
      refine Set.disjoint_left.mpr (fun w hw hw' => ?_)
      exact (not_lt_of_ge hab) (lt_trans hw hw')
    have hd₂ : Disjoint (Set.Ioi a ∪ Set.Iio b) (Set.Icc b a) := by
      refine Set.disjoint_left.mpr (fun w hw hw' => ?_)
      rcases hw with hw | hw
      · exact (not_lt_of_ge hw'.2) hw
      · exact (not_lt_of_ge hw'.1) hw
    have ht₁ : (∫ w in Set.Ioi a, F t w ∂gamma) = J a := by
      rw [← hJint]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro w hw
      change (lassoSoftThreshold alpha (t + w) - t) ^ 2 = (w - alpha) ^ 2
      rw [hUpper t w hw]
    have ht₂ : (∫ w in Set.Iio b, F t w ∂gamma) = J (alpha + t) := by
      have hsub : Set.Iio b = (fun w : ℝ => -w) ⁻¹' Set.Ioi (alpha + t) := by
        ext w
        change w < -alpha - t ↔ alpha + t < -w
        constructor <;> intro h <;> linarith
      have hm : Measure.map (fun w : ℝ => -w) gamma = gamma := hReflect
      have hg : AEStronglyMeasurable (fun w : ℝ => (w - alpha) ^ 2)
          (Measure.map (fun w : ℝ => -w) gamma) := by
        rw [hm]
        exact hMinusInt.aestronglyMeasurable
      calc
        (∫ w in Set.Iio b, F t w ∂gamma) = ∫ w in Set.Iio b, (-w - alpha) ^ 2 ∂gamma := by
          apply setIntegral_congr_fun measurableSet_Iio
          intro w hw
          change (lassoSoftThreshold alpha (t + w) - t) ^ 2 = (-w - alpha) ^ 2
          rw [hLower t w hw]
          ring
        _ = ∫ w in Set.Ioi (alpha + t), (w - alpha) ^ 2 ∂Measure.map (fun w : ℝ => -w) gamma := by
          rw [setIntegral_map measurableSet_Ioi hg (measurable_id.neg.aemeasurable), ← hsub]
        _ = J (alpha + t) := by rw [hm, hJint]
    have ht₃ : (∫ w in Set.Icc b a, F t w ∂gamma) = t ^ 2 * c t := by
      calc
        (∫ w in Set.Icc b a, F t w ∂gamma) = ∫ _ in Set.Icc b a, t ^ 2 ∂gamma := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro w hw
          change (lassoSoftThreshold alpha (t + w) - t) ^ 2 = t ^ 2
          rw [hMid t w hw]
          ring
        _ = t ^ 2 * c t := by
          rw [setIntegral_const, hMass _ _ hab]
          change c t * t ^ 2 = t ^ 2 * c t
          exact mul_comm _ _
    change (∫ w, F t w ∂gamma) = J a + J (alpha + t) + t ^ 2 * c t
    rw [← setIntegral_univ, ← hu,
      setIntegral_union hd₂ measurableSet_Icc (hFint t).integrableOn (hFint t).integrableOn,
      setIntegral_union hd₁ measurableSet_Iio (hFint t).integrableOn (hFint t).integrableOn,
      ht₁, ht₂, ht₃]
  have hR' (t : ℝ) : HasDerivAt r (2 * t * c t) t := by
    rw [show r = _ from funext hFormR]
    have hA := (hJ' (alpha - t)).comp t ((hasDerivAt_const t alpha).sub (hasDerivAt_id t))
    have hB := (hJ' (alpha + t)).comp t ((hasDerivAt_const t alpha).add (hasDerivAt_id t))
    have hM := ((hasDerivAt_id t).pow 2).mul (hC' t)
    convert (hA.add hB).add hM using 1
    change 2 * t * c t =
      (-(alpha - t - alpha) ^ 2 * lassoPhiDensity (alpha - t) * (0 - 1) +
        -(alpha + t - alpha) ^ 2 * lassoPhiDensity (alpha + t) * (0 + 1)) +
      ((2 * t ^ 1 * 1) * c t + t ^ 2 *
        (lassoPhiDensity (-alpha - t) - lassoPhiDensity (alpha - t)))
    rw [show -alpha - t = -(alpha + t) by ring, hDensityEven]
    ring
  have hRzero : r 0 = 2 * lassoH alpha := by
    rw [hFormR]
    simp only [sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    dsimp [J, lassoH]
    ring
  refine ⟨hXeven, hReven, (fun t => (hX' t).differentiableAt),
    (fun t => (hR' t).differentiableAt), (fun t => ⟨hFormX t, hX' t, hR' t⟩),
    hXmono, hXlt, ?_, hXposZero, ?_, hXlim.prodMk_nhds hRlim⟩
  · rw [hXzero, hRzero]
  · exact hXzero ▸ hXlt 0
  /- @proof-region region.target-node.session.84a926de6816f66a end -/

end

end Statlib.Imported

