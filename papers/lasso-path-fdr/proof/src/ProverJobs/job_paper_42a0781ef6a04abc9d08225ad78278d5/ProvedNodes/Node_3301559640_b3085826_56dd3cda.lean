import Statlib.StatFoundation.RandomVariable.Gaussian.Standard
import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_851339817_d38e8881_74328f7e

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
theorem gaussian_soft_threshold_analytic_data_b3085826 : let mu : Measure ℝ := gaussianReal 0 1
    let X (c s : ℝ) : ℝ := mu.real {w : ℝ | c < |s + w|}
    let Y (c s : ℝ) : ℝ := ∫ w : ℝ, (lassoSoftThreshold c (s + w) - s) ^ 2 ∂mu
    ContinuousOn (fun p : ℝ × ℝ => (X p.1 p.2, Y p.1 p.2))
        (Set.prod (Set.Ioi (0 : ℝ)) (Set.Ici (0 : ℝ))) ∧
      (∀ (a d tol : ℝ), 0 < a → a ≤ d → 0 < tol →
        ∃ S : ℝ, 0 ≤ S ∧
          ∀ (c s : ℝ), c ∈ Set.Icc a d → S ≤ s →
            |X c s - 1| < tol ∧ |Y c s - (1 + c ^ 2)| < tol) ∧
      (∀ c : ℝ, 0 < c → X c 0 = 2 * lassoPhi (-c) ∧ Y c 0 = 2 * lassoH c) ∧
      (∀ (c s : ℝ), 0 < c → 0 < s →
        let slab : ℝ := ∫ w in (-c - s)..(c - s), lassoPhiDensity w
        HasDerivAt (X c) (lassoPhiDensity (c - s) - lassoPhiDensity (-c - s)) s ∧
          HasDerivAt (Y c) (2 * s * slab) s ∧
          slab = lassoPhi (c - s) - lassoPhi (-c - s)) := by
  /- @proof-region region.target-node.session.22e63c51c3e1bba8 begin -/
  intro mu X Y
  letI : NoAtoms mu := noAtoms_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hIic (t : ℝ) : mu.real (Set.Iic t) = lassoPhi t := (cdf_eq_real mu t).symm
  have hIio (t : ℝ) : mu.real (Set.Iio t) = lassoPhi t :=
    (measureReal_congr Iio_ae_eq_Iic).trans (hIic t)
  have hIoi (t : ℝ) : mu.real (Set.Ioi t) = 1 - lassoPhi t := by
    have h := measureReal_add_measureReal_compl (μ := mu) (s := Set.Iic t) measurableSet_Iic
    rw [hIic] at h
    simpa [Set.compl_Iic, eq_sub_iff_add_eq, add_comm] using h
  have hX (c s : ℝ) (hc : 0 < c) : X c s = 1 - lassoPhi (c - s) + lassoPhi (-c - s) := by
    change mu.real {w : ℝ | c < |s+w|} = _
    have he : {w : ℝ | c < |s+w|} = Set.Ioi (c-s) ∪ Set.Iio (-c-s) := by
      ext w
      change c < |s+w| ↔ c-s < w ∨ w < -c-s
      rw [lt_abs]
      constructor <;> rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [he, measureReal_union, hIoi, hIio]
    · exact Set.disjoint_left.mpr fun w hw hw' => by
        change c-s < w at hw
        change w < -c-s at hw'
        linarith
    · exact measurableSet_Iio
  have hClamp (c x : ℝ) (hc : 0 ≤ c) :
      lassoSoftThreshold c x = x - max (-c) (min x c) := by
    unfold lassoSoftThreshold
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, abs_of_neg hx, min_eq_left (by linarith : x ≤ c)]
      by_cases h : x ≤ -c
      · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ -x-c)]
        ring
      · rw [max_eq_right (by linarith : -c ≤ x), max_eq_right (by linarith : -x-c ≤ 0)]
        ring
    · simp [min_eq_left hc, max_eq_right (neg_nonpos.mpr hc)]
    · rw [Real.sign_of_pos hx, abs_of_pos hx]
      by_cases h : x ≤ c
      · rw [min_eq_left h, max_eq_right (by linarith : -c ≤ x), max_eq_right (by linarith : x-c ≤ 0)]
        ring
      · rw [min_eq_right (by linarith : c ≤ x), max_eq_right (by linarith : -c ≤ c), max_eq_left (by linarith : 0 ≤ x-c)]
        ring
  have hSym (t : ℝ) : 1 - lassoPhi t = lassoPhi (-t) := by
    have hm : Measure.map (fun w : ℝ => (-1 : ℝ) * w) mu = mu := by
      dsimp only [mu]
      rw [gaussianReal_map_const_mul]
      congr 1 <;> norm_num
    have he : (fun w : ℝ => (-1 : ℝ) * w) ⁻¹' Set.Ioi t = Set.Iio (-t) := by
      ext w
      change t < -1 * w ↔ w < -t
      constructor <;> intro hh <;> linarith
    have hh := Measure.map_apply (μ := mu) (f := fun w : ℝ => (-1 : ℝ) * w)
      (by fun_prop) (s := Set.Ioi t) measurableSet_Ioi
    rw [hm, he] at hh
    have hr : mu.real (Set.Ioi t) = mu.real (Set.Iio (-t)) := congrArg ENNReal.toReal hh
    rwa [hIoi, hIio] at hr
  have hNull (c : ℝ) (hc : 0 < c) : X c 0 = 2 * lassoPhi (-c) ∧ Y c 0 = 2 * lassoH c := by
    constructor
    · rw [hX c 0 hc, sub_zero, sub_zero, hSym]
      ring
    · simpa [Y, mu] using gaussian_soft_threshold_null_risk_d38e8881 c hc
  have hφ (t : ℝ) : HasDerivAt lassoPhiDensity (-t * lassoPhiDensity t) t :=
    Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal t
  have hφc : Continuous lassoPhiDensity := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have hφi : Integrable lassoPhiDensity := integrable_gaussianPDFReal 0 1
  have hPdf (A : Set ℝ) : mu.real A = ∫ w in A, lassoPhiDensity w := by
    change ((gaussianReal 0 1) A).toReal = _
    rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    exact ENNReal.toReal_ofReal (integral_nonneg (f := lassoPhiDensity) fun w => gaussianPDFReal_nonneg 0 1 w)
  have hSlab (a b : ℝ) (hab : a ≤ b) :
      (∫ w in a..b, lassoPhiDensity w) = lassoPhi b - lassoPhi a := by
    rw [intervalIntegral.integral_of_le hab]
    have hd : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.disjoint_left.mpr fun w hw hw' =>
      (not_lt_of_ge hw) hw'.1
    have hh := setIntegral_union hd measurableSet_Ioc hφi.integrableOn hφi.integrableOn
    rw [Set.Iic_union_Ioc_eq_Iic hab, ← hPdf, ← hPdf, ← hPdf, hIic, hIic] at hh
    rw [← hPdf]
    linarith
  have hΦrep (t : ℝ) : lassoPhi t = lassoPhi 0 + ∫ w in (0 : ℝ)..t, lassoPhiDensity w := by
    by_cases ht : 0 ≤ t
    · rw [hSlab 0 t ht]
      ring
    · rw [intervalIntegral.integral_symm (a := t) (b := 0), hSlab t 0 (le_of_not_ge ht)]
      ring
  have hΦ (t : ℝ) : HasDerivAt lassoPhi (lassoPhiDensity t) t := by
    simpa only [← hΦrep] using
      (intervalIntegral.integral_hasDerivAt_right (a := 0) hφi.intervalIntegrable
        (hφc.stronglyMeasurableAtFilter _ _) (hφc.continuousAt : ContinuousAt lassoPhiDensity t)).const_add (lassoPhi 0)
  have hXd (c s : ℝ) (hc : 0 < c) :
      HasDerivAt (X c) (lassoPhiDensity (c-s) - lassoPhiDensity (-c-s)) s := by
    have hA := (hΦ (c-s)).comp s ((hasDerivAt_id s).const_sub c)
    have hB := (hΦ (-c-s)).comp s ((hasDerivAt_id s).const_sub (-c))
    have h := (hA.const_sub 1).add hB
    simp only [mul_neg_one, neg_neg, Function.comp_def] at h
    rw [← sub_eq_add_neg] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hX c t hc)
  let E (c s w : ℝ) := w - max (-c) (min (s+w) c)
  have hY (c s : ℝ) (hc : 0 ≤ c) : Y c s = ∫ w, (E c s w)^2 ∂mu := by
    apply integral_congr_ae
    filter_upwards with w
    change (lassoSoftThreshold c (s+w)-s)^2 = (E c s w)^2
    rw [hClamp c (s+w) hc]
    dsimp [E]
    ring
  have hEb (c s w : ℝ) (hc : 0 ≤ c) : |E c s w| ≤ |w| + c := by
    have h : |max (-c) (min (s+w) c)| ≤ c := abs_le.mpr
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    exact (abs_sub _ _).trans (add_le_add_right h _)
  have h2 : MemLp (id : ℝ → ℝ) 2 mu := by
    simpa [mu] using (memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0))
  have hw : Integrable (fun w : ℝ => w) mu := h2.integrable (by norm_num)
  have hw2 : Integrable (fun w : ℝ => w^2) mu := h2.integrable_sq
  have hwa : Integrable (fun w : ℝ => |w|) mu := by simpa only [Real.norm_eq_abs] using hw.norm
  have hBi (C : ℝ) : Integrable (fun w : ℝ => (|w|+C)^2) mu := by
    have h := (hw2.add (hwa.const_mul (2*C))).add (integrable_const (μ := mu) (C^2))
    convert h using 1
    ext w
    change (|w| + C)^2 = w^2 + (2*C)*|w| + C^2
    rw [← sq_abs w] at *
    · ring
  have hEc (c s : ℝ) : Continuous (fun w => (E c s w)^2) := by
    unfold E
    fun_prop
  have hEsq (c s w : ℝ) (hc : 0 ≤ c) : ‖(E c s w)^2‖ ≤ (|w|+c)^2 := by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hEb c s w hc) 2
  have hEi (c s : ℝ) (hc : 0 ≤ c) : Integrable (fun w => (E c s w)^2) mu :=
    (hBi c).mono' (hEc c s).aestronglyMeasurable (Filter.Eventually.of_forall fun w => hEsq c s w hc)
  refine ⟨?_, ?_, hNull, ?_⟩
  · have hΦcont : Continuous lassoPhi := continuous_iff_continuousAt.mpr fun t => (hΦ t).continuousAt
    have hx : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ici 0) := by
      have ht : Continuous (fun p : ℝ × ℝ => 1 - lassoPhi (p.1-p.2) + lassoPhi (-p.1-p.2)) := by
        exact (continuous_const.sub (hΦcont.comp (continuous_fst.sub continuous_snd))).add
          (hΦcont.comp (continuous_fst.neg.sub continuous_snd))
      exact ht.continuousOn.congr fun p hp => hX p.1 p.2 hp.1
    refine hx.prodMk ?_
    intro p hp
    have hpc : 0 < p.1 := hp.1
    have hne : ∀ᶠ q : ℝ × ℝ in nhds p, 0 < q.1 ∧ q.1 < p.1 + 1 := by
      have hpre : IsOpen ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Ioo (0 : ℝ) (p.1+1)) := isOpen_Ioo.preimage continuous_fst
      exact hpre.mem_nhds ⟨hpc, by linarith⟩
    have hi : ContinuousAt (fun q : ℝ × ℝ => ∫ w, (E q.1 q.2 w)^2 ∂mu) p := by
      apply continuousAt_of_dominated (bound := fun w => (|w|+(p.1+1))^2)
      · exact Filter.Eventually.of_forall fun q => (hEc q.1 q.2).aestronglyMeasurable
      · filter_upwards [hne] with q hq
        exact Filter.Eventually.of_forall fun w => (hEsq q.1 q.2 w hq.1.le).trans
          (pow_le_pow_left₀ (add_nonneg (abs_nonneg w) hq.1.le) (by linarith [hq.2]) 2)
      · exact hBi (p.1+1)
      · apply Filter.Eventually.of_forall
        intro w
        apply Continuous.continuousAt
        unfold E
        fun_prop
    have he : (fun q : ℝ × ℝ => Y q.1 q.2) =ᶠ[nhds p] (fun q : ℝ × ℝ => ∫ w, (E q.1 q.2 w)^2 ∂mu) := by
      filter_upwards [hne] with q hq using hY q.1 q.2 hq.1.le
    exact (hi.congr he.symm).continuousWithinAt
  · intro a d tol ha had htol
    have hd : 0 < d := ha.trans_le had
    have hm : (∫ w : ℝ, w ∂mu) = 0 := integral_id_gaussianReal
    have hv : (∫ w : ℝ, w^2 ∂mu) = 1 := by
      have h := variance_eq_integral (μ := mu) (X := (id : ℝ → ℝ)) continuous_id.measurable.aemeasurable
      change Var[(id : ℝ → ℝ); gaussianReal 0 1] = _ at h
      rw [variance_id_gaussianReal] at h
      simpa [hm] using h.symm
    have hii (c : ℝ) : Integrable (fun w : ℝ => (w-c)^2) mu := by
      have h := (hw2.add (hw.const_mul (-2*c))).add (integrable_const (μ := mu) (c^2))
      convert h using 1
      ext w
      change (w-c)^2 = w^2 + (-2*c)*w + c^2
      ring
    have hMoment (c : ℝ) : (∫ w : ℝ, (w-c)^2 ∂mu) = 1+c^2 := by
      calc
        _ = ∫ w : ℝ, (w^2 + (-2*c)*w) + c^2 ∂mu := by
          apply integral_congr_ae
          filter_upwards with w
          change (w-c)^2 = (w^2 + (-2*c)*w) + c^2
          ring
        _ = _ := by
          have hi : Integrable (fun w : ℝ => w^2 + (-2*c)*w) mu := hw2.add (hw.const_mul (-2*c))
          rw [integral_add hi (integrable_const (c^2)), integral_add hw2 (hw.const_mul (-2*c)),
            integral_const_mul, hv, hm, integral_const, measureReal_univ_eq_one]
          simp
    let B (w : ℝ) := 2*(|w|+d)^2
    let T (t : ℝ) := (Set.Iic t).indicator B
    have hB : Integrable B mu := (hBi d).const_mul 2
    have hT (t : ℝ) : Integrable (T t) mu := hB.indicator measurableSet_Iic
    have hTlim : Filter.Tendsto (fun t => ∫ w, T t w ∂mu) Filter.atBot (nhds 0) := by
      have hD := tendsto_integral_filter_of_dominated_convergence (μ := mu) (F := T)
        (f := fun _ => (0 : ℝ)) (l := Filter.atBot) B
      rw [integral_zero] at hD
      apply hD
      · exact Filter.Eventually.of_forall fun t => (hT t).aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro t
        apply Filter.Eventually.of_forall
        intro w
        by_cases hw' : w ∈ Set.Iic t
        · simp [T, hw', Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ B w by dsimp [B]; positivity)]
        · simp [T, hw', show 0 ≤ B w by dsimp [B]; positivity]
      · exact hB
      · apply Filter.Eventually.of_forall
        intro w
        have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[Filter.atBot] (fun t => T t w) := by
          apply Filter.eventually_atBot.mpr
          refine ⟨w-1, fun t ht => ?_⟩
          have hn : w ∉ Set.Iic t := by simp only [Set.mem_Iic]; linarith
          simp [T, hn]
        exact tendsto_const_nhds.congr' he
    have hΦlim : Filter.Tendsto lassoPhi Filter.atBot (nhds 0) := tendsto_cdf_atBot mu
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atBot.mp
      ((hΦlim.eventually_lt_const htol).and (hTlim.eventually_lt_const htol))
    refine ⟨max 0 (d-t₀), le_max_left _ _, ?_⟩
    intro c s hcd hs
    have hc : 0 < c := ha.trans_le hcd.1
    have hts : d-s ≤ t₀ := by linarith [le_max_right 0 (d-t₀)]
    obtain ⟨htX, htY⟩ := ht₀ (d-s) hts
    constructor
    · have hsubset : Set.Ioi (d-s) ⊆ {w : ℝ | c < |s+w|} := by
        intro w hw'
        change d-s < w at hw'
        change c < |s+w|
        exact (show c < s+w by linarith [hcd.2]).trans_le (le_abs_self _)
      have hl : 1 - lassoPhi (d-s) ≤ X c s := by
        rw [← hIoi]
        exact measureReal_mono (μ := mu) hsubset
      have hu : X c s ≤ 1 := by
        rw [← measureReal_univ_eq_one (μ := mu)]
        exact measureReal_mono (μ := mu) (Set.subset_univ _)
      rw [abs_of_nonpos (by linarith : X c s - 1 ≤ 0)]
      linarith
    · rw [hY c s hc.le, ← hMoment c, ← integral_sub (hEi c s hc.le) (hii c), ← Real.norm_eq_abs]
      let F (w : ℝ) := (E c s w)^2 - (w-c)^2
      have hFi : Integrable F mu := (hEi c s hc.le).sub (hii c)
      have hb : ∀ w, ‖F w‖ ≤ T (d-s) w := by
        intro w
        by_cases hw' : w ∈ Set.Iic (d-s)
        · have hb₁ := hEsq c s w hc.le
          have hb₂ : ‖(w-c)^2‖ ≤ (|w|+c)^2 := by
            rw [Real.norm_eq_abs, abs_pow]
            apply pow_le_pow_left₀ (abs_nonneg _) _ 2
            exact (abs_sub w c).trans (by rw [abs_of_nonneg hc.le])
          have hcd' : (|w|+c)^2 ≤ (|w|+d)^2 :=
            pow_le_pow_left₀ (add_nonneg (abs_nonneg _) hc.le) (by linarith [hcd.2]) 2
          simp only [T, Set.indicator_of_mem hw', B]
          calc
            ‖F w‖ ≤ ‖(E c s w)^2‖ + ‖(w-c)^2‖ := norm_sub_le _ _
            _ ≤ _ := by linarith
        · have hs' : c ≤ s+w := by
            simp only [Set.mem_Iic, not_le] at hw'
            linarith [hcd.2]
          have he : E c s w = w-c := by
            unfold E
            rw [min_eq_right hs', max_eq_right (by linarith : -c ≤ c)]
          simp [F, he, T, hw']
      exact ((norm_integral_le_integral_norm F).trans
        (integral_mono_ae hFi.norm (hT (d-s)) (Filter.Eventually.of_forall hb))).trans_lt htY
  · intro c s hc hs
    refine ⟨hXd c s hc, ?_, hSlab _ _ (by linarith)⟩
    let A := Set.Ioo (-c-s) (c-s)
    let D := A.indicator (fun _ : ℝ => 2*s)
    have hA : MeasurableSet A := measurableSet_Ioo
    have hD : Measurable D := measurable_const.indicator hA
    have hLip (w : ℝ) : LipschitzWith 1 (fun t : ℝ => max (-c) (min (t+w) c)) := by
      have h : LipschitzWith 1 (fun t : ℝ => t+w) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub, le_refl]
      simpa using (LipschitzWith.const (-c)).max (h.min (LipschitzWith.const c))
    have hL (w : ℝ) : LipschitzWith (Real.nnabs (2*(|w|+c))) (fun t => (E c t w)^2) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq, Real.coe_nnabs]
      have hd : |E c x w - E c y w| ≤ |x-y| := by
        have h := (hLip w).dist_le_mul y x
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
        have he : E c x w - E c y w = max (-c) (min (y+w) c) - max (-c) (min (x+w) c) := by
          dsimp [E]
          ring
        rw [he, abs_sub_comm x y]
        exact h
      have ha : |E c x w + E c y w| ≤ 2*(|w|+c) := by
        calc
          _ ≤ |E c x w| + |E c y w| := abs_add_le _ _
          _ ≤ _ := by linarith [hEb c x w hc.le, hEb c y w hc.le]
      rw [show (E c x w)^2 - (E c y w)^2 = (E c x w + E c y w)*(E c x w - E c y w) by ring,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(|w|+c))]
      exact mul_le_mul ha hd (abs_nonneg _) (by positivity)
    have hBd : Integrable (fun w : ℝ => 2*(|w|+c)) mu :=
      (hwa.add (integrable_const c)).const_mul 2
    have hne (q : ℝ) : ∀ᵐ w ∂mu, w ≠ q := by
      rw [ae_iff]
      simpa
    have hpt : ∀ᵐ w ∂mu, HasDerivAt (fun t => (E c t w)^2) (D w) s := by
      filter_upwards [hne (-c-s), hne (c-s)] with w hl hr
      have hct : ContinuousAt (fun t : ℝ => t+w) s := by fun_prop
      rcases lt_or_gt_of_ne hl with hleft | hlo
      · have hev : ∀ᶠ t in nhds s, t+w < -c := hct.eventually_lt continuousAt_const (by linarith)
        have hzero : D w = 0 := by
          have hn : w ∉ A := fun h => (not_lt_of_ge hleft.le) h.1
          simp [D, hn]
        rw [hzero]
        apply (hasDerivAt_const s ((w-(-c))^2)).congr_of_eventuallyEq
        filter_upwards [hev] with t ht
        change (E c t w)^2 = _
        unfold E
        rw [min_eq_left (by linarith : t+w ≤ c), max_eq_left ht.le]
      · rcases lt_or_gt_of_ne hr with hhi | hright
        · have hev₁ : ∀ᶠ t in nhds s, -c < t+w := continuousAt_const.eventually_lt hct (by linarith)
          have hev₂ : ∀ᶠ t in nhds s, t+w < c := hct.eventually_lt continuousAt_const (by linarith)
          have hval : D w = 2*s := by
            have hm : w ∈ A := ⟨hlo, hhi⟩
            simp [D, hm]
          rw [hval]
          have hd : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by
            simpa using (hasDerivAt_id s).pow 2
          apply hd.congr_of_eventuallyEq
          filter_upwards [hev₁, hev₂] with t ht₁ ht₂
          change (E c t w)^2 = t^2
          unfold E
          rw [min_eq_left ht₂.le, max_eq_right ht₁.le]
          ring
        · have hev : ∀ᶠ t in nhds s, c < t+w := continuousAt_const.eventually_lt hct (by linarith)
          have hzero : D w = 0 := by
            have hn : w ∉ A := fun h => (not_lt_of_ge hright.le) h.2
            simp [D, hn]
          rw [hzero]
          apply (hasDerivAt_const s ((w-c)^2)).congr_of_eventuallyEq
          filter_upwards [hev] with t ht
          change (E c t w)^2 = _
          unfold E
          rw [min_eq_right ht.le, max_eq_right (by linarith : -c ≤ c)]
    have hdi := (hasDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ)
      Filter.univ_mem (Filter.Eventually.of_forall fun t => (hEc c t).aestronglyMeasurable)
      (hEi c s hc.le) hD.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => (hL w).lipschitzOnWith) hBd hpt).2
    have hInt : (∫ w, D w ∂mu) = 2*s*(∫ w in (-c-s)..(c-s), lassoPhiDensity w) := by
      rw [show D = A.indicator (fun _ : ℝ => 2*s) from rfl, integral_indicator hA,
        integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm,
        measureReal_congr (Ioo_ae_eq_Ioc (μ := mu)), hPdf, intervalIntegral.integral_of_le (by linarith : -c-s ≤ c-s)]
    rw [hInt] at hdi
    exact hdi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hY c t hc.le)
  /- @proof-region region.target-node.session.22e63c51c3e1bba8 end -/

end

end Statlib.Imported

