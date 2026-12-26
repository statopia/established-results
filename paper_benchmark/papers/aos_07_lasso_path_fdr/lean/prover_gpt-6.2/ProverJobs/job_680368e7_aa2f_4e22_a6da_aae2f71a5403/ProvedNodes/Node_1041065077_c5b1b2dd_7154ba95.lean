import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3573193583_50f7390d_badb00d2

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem three_atom_scalar_bracket_c5b1b2dd : ∀ (delta eps e t sStar : ℝ)
    (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (hePos : 0 < e) (heLt : e < eps) (htPos : 0 < t) (hsStarPos : 0 < sStar)
    (hRisk : lassoRisk e t = delta)
    (hDeriv : 0 < deriv (lassoRisk e) t)
    (hSel : let P := fun a : ℝ => 2 * lassoPhi (-a)
            P t + (1 - P t) * e < delta)
    (V : Set (ℝ × ℝ)) (hVOpen : IsOpen V)
    (hCenter : let P := fun a : ℝ => 2 * lassoPhi (-a)
               ((1 - eps) * P t, e + (eps - e) * P t) ∈ V),
    ∃ M aMinus aPlus kappa : ℝ,
      1 < M ∧ 0 < aMinus ∧ aMinus < t ∧ t < aPlus ∧ 0 < kappa ∧
      let mu : Measure ℝ :=
        ENNReal.ofReal (1 - eps) • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal e • Measure.dirac M +
          ENNReal.ofReal (eps - e) • Measure.dirac (M⁻¹)
      let tau := Real.sqrt M
      let J := mu.prod (gaussianReal 0 1)
      let P := fun a : ℝ => 2 * lassoPhi (-a)
      let F := fun a : ℝ => (1 - eps) * P a
      let H := fun a : ℝ => J.real {z : ℝ × ℝ | a * tau < |z.1 + tau * z.2|}
      let D := fun a : ℝ => J.real {z : ℝ × ℝ | z.1 ≠ 0 ∧ a * tau < |z.1 + tau * z.2|}
      let eta := fun c v : ℝ => Real.sign v * max (|v| - c) 0
      LassoPrior eps mu ∧
        ContinuousOn H (Set.Icc aMinus aPlus) ∧
        ContinuousOn D (Set.Icc aMinus aPlus) ∧
        (∀ a : ℝ, a ∈ Set.Icc aMinus aPlus → H a ≤ delta - kappa ∧ (F a, D a) ∈ V) ∧
        (∀ s : ℝ, 0 < s → s ≤ sStar →
          ∃ a : ℝ, a ∈ Set.Icc aMinus aPlus ∧
            tau ^ 2 = s ^ 2 + delta⁻¹ *
              (∫ z : ℝ × ℝ, (eta (a * tau) (z.1 + tau * z.2) - z.1) ^ 2 ∂J)) := by
  /- @proof-region region.target-node.session.b916bcb3b38543d4 begin -/
  intro delta eps e t sStar hDelta hEpsPos hEpsLt hePos heLt htPos hsStarPos
    hRisk hDeriv hSel V hVOpen hCenter
  let P : ℝ → ℝ := fun a => 2 * lassoPhi (-a)
  let F : ℝ → ℝ := fun a => (1 - eps) * P a
  let G : ℝ → ℝ := fun a => e + (eps - e) * P a
  let Q : ℝ → ℝ := fun a => P a + (1 - P a) * e
  have hQt : Q t < delta := hSel
  have hCt : (F t, G t) ∈ V := hCenter
  have hD := (differentiableAt_of_deriv_ne_zero hDeriv.ne').hasDerivAt
  have hSlope : ∀ᶠ a in nhdsWithin t ({t} : Set ℝ)ᶜ, 0 < slope (lassoRisk e) t a :=
    (tendsto_order.mp hD.tendsto_slope).1 0 hDeriv
  have hLocal : ∃ r > 0, ∀ a : ℝ, |a - t| < r → a ≠ t →
      0 < (lassoRisk e a - delta) / (a - t) := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hSlope
    refine ⟨r, hr, fun a ha hne => ?_⟩
    rw [← hRisk, ← slope_def_field]
    apply hsub
    exact ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), by simpa using hne⟩
  have hBracket : ∀ r > 0, ∃ l u : ℝ, 0 < l ∧ l < t ∧ t < u ∧
      lassoRisk e l < delta ∧ delta < lassoRisk e u ∧
      ∀ a ∈ Set.Icc l u, |a - t| < r := by
    intro r hr
    obtain ⟨d, hd, hloc⟩ := hLocal
    let b := min (r / 2) (min (d / 2) (t / 2))
    have hb : 0 < b := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hbr : b ≤ r / 2 := min_le_left _ _
    have hbd : b ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hbt : b ≤ t / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨t - b, t + b, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
    · have hh := hloc (t - b) (by rw [show t - b - t = -b by ring, abs_neg, abs_of_pos hb]; linarith) (by linarith)
      have hn : t - b - t < 0 := by linarith
      have := (div_pos_iff.mp hh).resolve_left (fun h => (not_lt_of_ge hn.le) h.2)
      linarith [this.1]
    · have hh := hloc (t + b) (by rw [show t + b - t = b by ring, abs_of_pos hb]; linarith) (by linarith)
      have hp : 0 < t + b - t := by linarith
      have := (div_pos_iff.mp hh).resolve_right (fun h => (not_lt_of_ge hp.le) h.2)
      linarith [this.1]
    · intro a ha
      have hal := ha.1
      have hau := ha.2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let γ := gaussianReal 0 1
  let η : ℝ → ℝ → ℝ := fun a w => Real.sign w * max (|w| - a) 0
  let R : ℝ → ℝ → ℝ := fun x a => ∫ w : ℝ, (η a (x + w) - x) ^ 2 ∂γ
  have hR0 (a : ℝ) (ha : 0 ≤ a) :
      R 0 a = 2 * ((1 + a ^ 2) * lassoPhi (-a) - a * lassoPhiDensity a) := by
    simpa [R, η, γ] using gaussian_soft_threshold_null_risk_50f7390d a ha
  have hRiskMix (a : ℝ) (ha : 0 ≤ a) :
      (1 - eps) * R 0 a + e * (1 + a ^ 2) + (eps - e) * R 0 a = lassoRisk e a := by
    rw [hR0 a ha, lassoRisk]
    ring
  have hPhiTop : Tendsto lassoPhi atTop (𝓝 1) := tendsto_cdf_atTop γ
  have hPhiBot : Tendsto lassoPhi atBot (𝓝 0) := tendsto_cdf_atBot γ
  have hNoAtoms : NoAtoms γ := ⟨fun x =>
    gaussianReal_absolutelyContinuous (0 : ℝ) (by norm_num : (1 : ℝ≥0) ≠ 0) (by simp)⟩
  have hPhi : Continuous lassoPhi :=
    Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms γ inferInstance hNoAtoms
  have hP : Continuous P := continuous_const.mul (hPhi.comp continuous_neg)
  have hF : Continuous F := continuous_const.mul hP
  have hG : Continuous G := continuous_const.add (continuous_const.mul hP)
  have hQ : Continuous Q := hP.add ((continuous_const.sub hP).mul continuous_const)
  let k := (delta - Q t) / 3
  have hk : 0 < k := by dsimp [k]; linarith
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hVOpen (F t, G t) hCt
  let θ := min (r / 2) k
  have hθ : 0 < θ := lt_min (by linarith) hk
  have hNear : ∀ᶠ a in 𝓝 t, ((F a, G a) ∈ Metric.ball (F t, G t) (r / 2) ∧
      Q a < delta - 2 * k) ∧ G a ∈ Metric.ball (G t) (θ / 4) := by
    refine (((hF.prodMk hG).continuousAt.eventually_mem (Metric.ball_mem_nhds _ (by linarith))).and ?_).and ?_
    · exact hQ.continuousAt.eventually_lt continuous_const.continuousAt (by dsimp [k]; linarith)
    · exact hG.continuousAt.eventually_mem (Metric.ball_mem_nhds _ (by linarith))
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨l, u, hl, hlt, htu, hRl, hRu, hI⟩ := hBracket d hd
  have hIn (a : ℝ) (ha : a ∈ Set.Icc l u) :
      (F a, G a) ∈ Metric.ball (F t, G t) (r / 2) ∧ Q a < delta - 2 * k :=
    (hdsub (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hI a ha))).1
  have hGnear (a : ℝ) (ha : a ∈ Set.Icc l u) : |G a - G t| < θ / 4 := by
    have hh := (hdsub (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hI a ha))).2
    simpa only [Metric.mem_ball, Real.dist_eq] using hh
  have hClose (a d' : ℝ) (ha : a ∈ Set.Icc l u)
      (hd' : |d' - G a| < min (r / 2) k) :
      F a + d' ≤ delta - k ∧ (F a, d') ∈ V := by
    have hFG : F a + G a = Q a := by dsimp [F, G, Q]; ring
    have hdk := hd'.trans_le (min_le_right _ _)
    have hdr := hd'.trans_le (min_le_left _ _)
    refine ⟨?_, hrV (Metric.mem_ball.mpr ?_)⟩
    · linarith [(abs_lt.mp hdk).2, (hIn a ha).2]
    · calc
        dist (F a, d') (F t, G t) ≤ dist (F a, d') (F a, G a) + dist (F a, G a) (F t, G t) := dist_triangle ..
        _ < r := by
          have hh := Metric.mem_ball.mp (hIn a ha).1
          rw [Prod.dist_eq]
          simp only [dist_self, Real.dist_eq] at *
          have hh' : max 0 |d' - G a| < r / 2 := max_lt (by linarith) hdr
          linarith
  let S : ℝ → ℝ → ℝ := fun x a => lassoPhi (x - a) + lassoPhi (-a - x)
  have hIio (b : ℝ) : γ.real (Set.Iio b) = lassoPhi b := by
    haveI : NoAtoms γ := hNoAtoms
    rw [lassoPhi, cdf_eq_real]
    apply measureReal_congr
    have hh : ∀ᵐ w ∂γ, w ≠ b := by rw [ae_iff]; simp
    filter_upwards [hh] with w hw
    change (w < b) = (w ≤ b)
    exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h hw⟩
  have hIoi (b : ℝ) : γ.real (Set.Ioi b) = lassoPhi (-b) := by
    rw [← hIio]
    have hmap : Measure.map (fun w : ℝ => -w) γ = γ := by
      simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
    have hh := Measure.map_apply measurable_neg (measurableSet_Iio (a := -b)) (μ := γ)
    rw [hmap] at hh
    have hset : (fun w : ℝ => -w) ⁻¹' Set.Iio (-b) = Set.Ioi b := by
      ext w
      simp
    rw [hset] at hh
    exact congrArg ENNReal.toReal hh.symm
  have hS (x a : ℝ) (ha : 0 ≤ a) : γ.real {w : ℝ | a < |x + w|} = S x a := by
    have hset : {w : ℝ | a < |x + w|} = Set.Ioi (a - x) ∪ Set.Iio (-a - x) := by
      ext w
      change a < |x + w| ↔ a - x < w ∨ w < -a - x
      constructor
      · intro h
        by_cases hw : 0 ≤ x + w
        · left; rw [abs_of_nonneg hw] at h; linarith
        · right; rw [abs_of_neg (lt_of_not_ge hw)] at h; linarith
      · rintro (h | h)
        · linarith [le_abs_self (x + w)]
        · linarith [neg_le_abs (x + w)]
    rw [hset, measureReal_union, hIoi, hIio]
    · simp only [S, neg_sub]
    · rw [Set.disjoint_left]
      intro w hw hw'
      change a - x < w at hw
      change w < -a - x at hw'
      linarith
    · exact measurableSet_Iio
  have hS0 (a : ℝ) : S 0 a = P a := by dsimp [S, P]; rw [zero_sub, sub_zero]; ring
  have hScont (x : ℝ) : Continuous (S x) :=
    (hPhi.comp (continuous_const.sub continuous_id)).add
      (hPhi.comp (continuous_neg.sub continuous_const))
  have hSweak (a : ℝ) : Tendsto (fun x => S x a) (𝓝 0) (𝓝 (P a)) := by
    rw [← hS0]
    exact ((hPhi.comp (continuous_id.sub continuous_const)).add
      (hPhi.comp (continuous_const.sub continuous_id))).continuousAt
  have hSstrong (a : ℝ) : Tendsto (fun x => S x a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => x - a) atTop atTop := by
      refine tendsto_atTop.mpr (fun b => ?_)
      filter_upwards [eventually_ge_atTop (b + a)] with x hx
      linarith
    have h2 : Tendsto (fun x : ℝ => -a - x) atTop atBot := by
      refine tendsto_atBot.mpr (fun b => ?_)
      filter_upwards [eventually_ge_atTop (-a - b)] with x hx
      linarith
    simpa only [add_zero] using (hPhiTop.comp h1).add (hPhiBot.comp h2)
  let w : ℝ → ℝ := fun m => (m⁻¹) ^ 3
  have hw0 : Tendsto w atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3
  let E : ℝ → ℝ → ℝ := fun m a => e * S m a + (eps - e) * S (w m) a
  have hEcont (m : ℝ) : Continuous (E m) :=
    (continuous_const.mul (hScont m)).add (continuous_const.mul (hScont (w m)))
  have hElim (a : ℝ) : Tendsto (fun m => E m a) atTop (𝓝 (G a)) := by
    simpa only [G, mul_one] using ((hSstrong a).const_mul e).add (((hSweak a).comp hw0).const_mul (eps - e))
  have hSanti (x a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : S x b ≤ S x a := by
    rw [← hS x a ha, ← hS x b (ha.trans hab)]
    exact measureReal_mono (fun z hz => lt_of_le_of_lt hab hz) (measure_ne_top γ _)
  have hEanti (m a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : E m b ≤ E m a :=
    add_le_add (mul_le_mul_of_nonneg_left (hSanti m a b ha hab) hePos.le)
      (mul_le_mul_of_nonneg_left (hSanti (w m) a b ha hab) (sub_nonneg.mpr heLt.le))
  have hlu : l ≤ u := hlt.le.trans htu.le
  have hlI : l ∈ Set.Icc l u := ⟨le_rfl, hlu⟩
  have huI : u ∈ Set.Icc l u := ⟨hlu, le_rfl⟩
  have hEventSel : ∀ᶠ m : ℝ in atTop, ∀ a ∈ Set.Icc l u,
      F a + E m a ≤ delta - k ∧ (F a, E m a) ∈ V := by
    have heL := Metric.tendsto_nhds.mp (hElim l) (θ / 4) (by linarith)
    have heU := Metric.tendsto_nhds.mp (hElim u) (θ / 4) (by linarith)
    filter_upwards [heL, heU] with m hmL hmU a ha
    apply hClose a (E m a) ha
    change |E m a - G a| < θ
    rw [Real.dist_eq] at hmL hmU
    have ha0 : 0 ≤ a := hl.le.trans ha.1
    have hle := hEanti m l a hl.le ha.1
    have hue := hEanti m a u ha0 ha.2
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hmU).1, (abs_lt.mp (hGnear u huI)).1, (abs_lt.mp (hGnear a ha)).2],
      by linarith [(abs_lt.mp hmL).2, (abs_lt.mp (hGnear l hlI)).2, (abs_lt.mp (hGnear a ha)).1]⟩
  have hηform (a v : ℝ) (ha : 0 ≤ a) : η a v = max (v - a) 0 - max (-v - a) 0 := by
    dsimp [η]
    rcases lt_trichotomy v 0 with hv | hv | hv
    · rw [Real.sign_of_neg hv, abs_of_neg hv, max_eq_right (by linarith : v - a ≤ 0)]
      ring
    · subst v
      simp [Real.sign_zero]
    · rw [Real.sign_of_pos hv, abs_of_pos hv, max_eq_right (by linarith : -v - a ≤ 0)]
      ring
  let K : ℝ → ℝ → ℝ := fun a v => max (v - a) 0 - max (-v - a) 0
  have hKx (a : ℝ) : Continuous (K a) :=
    ((continuous_id.sub continuous_const).max continuous_const).sub
      ((continuous_neg.sub continuous_const).max continuous_const)
  have hKa (v : ℝ) : Continuous (fun a => K a v) :=
    ((continuous_const.sub continuous_id).max continuous_const).sub
      ((continuous_const.sub continuous_id).max continuous_const)
  have hηbound (a v : ℝ) (ha : 0 ≤ a) : |η a v - v| ≤ a := by
    rw [hηform a v ha]
    apply abs_le.mpr
    by_cases hv : a < v
    · rw [max_eq_left (by linarith : 0 ≤ v - a), max_eq_right (by linarith : -v - a ≤ 0)]
      constructor <;> linarith
    · by_cases hv' : v < -a
      · rw [max_eq_right (by linarith : v - a ≤ 0), max_eq_left (by linarith : 0 ≤ -v - a)]
        constructor <;> linarith
      · rw [max_eq_right (by linarith : v - a ≤ 0), max_eq_right (by linarith : -v - a ≤ 0)]
        constructor <;> linarith
  have hErr (x a z : ℝ) (ha : 0 ≤ a) : |η a (x + z) - x| ≤ |z| + a := by
    rw [show η a (x + z) - x = z + (η a (x + z) - (x + z)) by ring]
    exact (abs_add_le _ _).trans (add_le_add_right (hηbound a (x + z) ha) _)
  have hIntPow (n : ℕ) : Integrable (fun z : ℝ => z ^ n) γ :=
    (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal n 1 (by norm_num)).integrable le_rfl
  have hIntZ : Integrable (fun z : ℝ => z) γ := by simpa using hIntPow 1
  have hIntBound (a : ℝ) : Integrable (fun z : ℝ => (|z| + a) ^ 2) γ := by
    have h := ((hIntPow 2).add (hIntZ.norm.const_mul (2 * a))).add (integrable_const (a ^ 2))
    convert h using 1
    ext z
    change (|z| + a) ^ 2 = z ^ 2 + 2 * a * ‖z‖ + a ^ 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs z]
  have hMeasRisk (x a : ℝ) (ha : 0 ≤ a) :
      AEStronglyMeasurable (fun z : ℝ => (η a (x + z) - x) ^ 2) γ := by
    simp only [hηform a _ ha]
    exact ((((hKx a).comp (continuous_const.add continuous_id)).sub continuous_const).pow 2).aestronglyMeasurable
  have hDom (x a b z : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      ‖(η a (x + z) - x) ^ 2‖ ≤ (|z| + b) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (η a (x + z) - x)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hErr x a z ha).trans (add_le_add_right hab _)) _
  have hIntRisk (x a : ℝ) (ha : 0 ≤ a) : Integrable (fun z : ℝ => (η a (x + z) - x) ^ 2) γ :=
    (hIntBound a).mono' (hMeasRisk x a ha) (Eventually.of_forall (fun z => hDom x a a z ha le_rfl))
  have hRcont (x : ℝ) : ContinuousOn (R x) (Set.Icc l u) := by
    intro a ha
    have hmem : ∀ᶠ b in 𝓝[Set.Icc l u] a, b ∈ Set.Icc l u := self_mem_nhdsWithin
    apply tendsto_integral_filter_of_dominated_convergence (fun z => (|z| + u) ^ 2)
    · exact hmem.mono fun b hb => hMeasRisk x b (hl.le.trans hb.1)
    · exact hmem.mono fun b hb => Eventually.of_forall fun z => hDom x b u z (hl.le.trans hb.1) hb.2
    · exact hIntBound u
    · apply Eventually.of_forall
      intro z
      have hc : Continuous (fun b => (K b (x + z) - x) ^ 2) := ((hKa (x + z)).sub continuous_const).pow 2
      have ht := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Icc l u) (a := a))
      rw [← show η a (x + z) = K a (x + z) from hηform _ _ (hl.le.trans ha.1)] at ht
      refine ht.congr' (hmem.mono fun b hb => ?_)
      change (K b (x + z) - x) ^ 2 = (η b (x + z) - x) ^ 2
      rw [show η b (x + z) = K b (x + z) from hηform _ _ (hl.le.trans hb.1)]
  have hRweak (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun x => R x a) (𝓝 0) (𝓝 (R 0 a)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => (|z| + a) ^ 2)
    · exact Eventually.of_forall fun x => hMeasRisk x a ha
    · exact Eventually.of_forall fun x => Eventually.of_forall fun z => hDom x a a z ha le_rfl
    · exact hIntBound a
    · apply Eventually.of_forall
      intro z
      simp only [hηform a _ ha]
      exact ((((hKx a).comp (continuous_id.add continuous_const)).sub continuous_id).pow 2).continuousAt
  have hMean : (∫ z : ℝ, z ∂γ) = 0 := integral_id_gaussianReal
  have hSecond : (∫ z : ℝ, z ^ 2 ∂γ) = 1 := by
    have hid : MemLp (id : ℝ → ℝ) 2 γ := by
      simpa [γ, id] using Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
        (μ₀ := 0) (v := 1) 1 2 (by norm_num)
    have hvar := variance_eq_sub hid
    rw [show γ = gaussianReal 0 1 from rfl, variance_id_gaussianReal] at hvar
    simpa [id, γ, integral_id_gaussianReal] using hvar.symm
  have hShift (a : ℝ) : (∫ z : ℝ, (z - a) ^ 2 ∂γ) = 1 + a ^ 2 := by
    simp_rw [show ∀ z : ℝ, (z - a) ^ 2 = (z ^ 2 - (2 * a) * z) + a ^ 2 from fun z => by ring]
    have hprod : Integrable (fun z : ℝ => 2 * a * z) γ := hIntZ.const_mul (2 * a)
    have hdiff : Integrable (fun z : ℝ => z ^ 2 - 2 * a * z) γ := (hIntPow 2).sub hprod
    rw [integral_add hdiff (integrable_const (a ^ 2)), integral_sub (hIntPow 2) hprod,
      integral_const_mul, hMean, hSecond]
    simp
  have hRstrong (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun x => R x a) atTop (𝓝 (1 + a ^ 2)) := by
    rw [← hShift a]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => (|z| + a) ^ 2)
    · exact Eventually.of_forall fun x => hMeasRisk x a ha
    · exact Eventually.of_forall fun x => Eventually.of_forall fun z => hDom x a a z ha le_rfl
    · exact hIntBound a
    · apply Eventually.of_forall
      intro z
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (a - z)] with x hx
      change (z - a) ^ 2 = (η a (x + z) - x) ^ 2
      rw [hηform _ _ ha, max_eq_left (by linarith : 0 ≤ x + z - a),
        max_eq_right (by linarith : -(x + z) - a ≤ 0)]
      ring
  let B : ℝ → ℝ → ℝ := fun m a => (1 - eps) * R 0 a + e * R m a + (eps - e) * R (w m) a
  have hBcont (m : ℝ) : ContinuousOn (B m) (Set.Icc l u) :=
    ((continuousOn_const.mul (hRcont 0)).add (continuousOn_const.mul (hRcont m))).add
      (continuousOn_const.mul (hRcont (w m)))
  have hBlim (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun m => B m a) atTop (𝓝 (lassoRisk e a)) := by
    rw [← hRiskMix a ha]
    exact (tendsto_const_nhds.add ((hRstrong a ha).const_mul e)).add
      (((hRweak a ha).comp hw0).const_mul (eps - e))
  let cap : ℝ → ℝ := fun m => delta * (1 - sStar ^ 2 * (m⁻¹) ^ 2)
  have hCap : Tendsto cap atTop (𝓝 delta) := by
    have hh := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (sStar ^ 2)
    have hh' := (tendsto_const_nhds (x := (1 : ℝ))).sub hh
    simpa [cap] using hh'.const_mul delta
  have hBl : ∀ᶠ m in atTop, B m l < cap m :=
    ((tendsto_order.mp (hCap.sub (hBlim l hl.le))).1 0 (by linarith)).mono
      (fun _ h => sub_pos.mp h)
  have hBu : ∀ᶠ m in atTop, delta < B m u :=
    (tendsto_order.mp (hBlim u (hl.le.trans hlu))).1 delta hRu
  obtain ⟨m, hm, hmSel, hmBl, hmBu⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hEventSel.and (hBl.and hBu))).exists
  have hm0 : 0 < m := by linarith
  let M := m ^ 2
  have hM : 1 < M := by dsimp [M]; nlinarith
  have hτ : Real.sqrt M = m := Real.sqrt_sq hm0.le
  have hMw : M⁻¹ / m = w m := by
    dsimp [M, w]
    field_simp [hm0.ne']
  have hMm : M / m = m := by
    dsimp [M]
    field_simp [hm0.ne']
  have hRoot (s : ℝ) (hs : 0 < s) (hss : s ≤ sStar) :
      ∃ a ∈ Set.Icc l u, B m a = delta * (1 - s ^ 2 * (m⁻¹) ^ 2) := by
    apply intermediate_value_Icc hlu (hBcont m)
    have hsq : s ^ 2 ≤ sStar ^ 2 := pow_le_pow_left₀ hs.le hss 2
    have hh := mul_le_mul_of_nonneg_right hsq (sq_nonneg (m⁻¹))
    refine ⟨hmBl.le.trans ?_, ?_⟩
    · change delta * (1 - sStar ^ 2 * (m⁻¹) ^ 2) ≤ _
      exact mul_le_mul_of_nonneg_left (by linarith) hDelta.le
    · exact (mul_le_of_le_one_right hDelta.le (by nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (m⁻¹))])).trans hmBu.le
  let μ : Measure ℝ := ENNReal.ofReal (1 - eps) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal e • Measure.dirac M + ENNReal.ofReal (eps - e) • Measure.dirac M⁻¹
  let J := μ.prod γ
  have hce : 0 ≤ 1 - eps := sub_nonneg.mpr hEpsLt.le
  have hcw : 0 ≤ eps - e := sub_nonneg.mpr heLt.le
  have hM0 : M ≠ 0 := by linarith
  have hMi0 : M⁻¹ ≠ 0 := inv_ne_zero hM0
  have hPrior : LassoPrior eps μ := by
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hce hePos.le, ← ENNReal.ofReal_add (add_nonneg hce hePos.le) hcw,
        show 1 - eps + e + (eps - e) = 1 by ring]
      simp
    · have hAt (b : ℝ) : Integrable (fun x : ℝ => x ^ 2) (Measure.dirac b) := integrable_dirac (by simp)
      exact ((hAt 0).smul_measure ENNReal.ofReal_ne_top |>.add_measure
        ((hAt M).smul_measure ENNReal.ofReal_ne_top)).add_measure ((hAt M⁻¹).smul_measure ENNReal.ofReal_ne_top)
    · simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
      have hzero : (0 : ℝ) ∉ {b : ℝ | b ≠ 0} := by simp
      have hb : M ∈ {b : ℝ | b ≠ 0} := hM0
      have hb' : M⁻¹ ∈ {b : ℝ | b ≠ 0} := hMi0
      simp only [Set.indicator_of_notMem hzero, Set.indicator_of_mem hb, Set.indicator_of_mem hb',
        mul_zero, zero_add]
      change ENNReal.ofReal e * 1 + ENNReal.ofReal (eps - e) * 1 = ENNReal.ofReal eps
      rw [mul_one, mul_one, ← ENNReal.ofReal_add hePos.le hcw, show e + (eps - e) = eps by ring]
  let A : ℝ → Measure (ℝ × ℝ) := fun b => Measure.map (Prod.mk b) γ
  have hJ : J = ENNReal.ofReal (1 - eps) • A 0 + ENNReal.ofReal e • A M +
      ENNReal.ofReal (eps - e) • A M⁻¹ := by
    simp only [J, μ, Measure.add_prod, Measure.prod_smul_left, Measure.dirac_prod, A]
  have hMeasA (b : ℝ) : Measurable (Prod.mk b : ℝ → ℝ × ℝ) := measurable_const.prodMk measurable_id
  have hJset (U : Set (ℝ × ℝ)) (hU : MeasurableSet U) :
      J.real U = (1 - eps) * γ.real (Prod.mk 0 ⁻¹' U) +
        e * γ.real (Prod.mk M ⁻¹' U) + (eps - e) * γ.real (Prod.mk M⁻¹ ⁻¹' U) := by
    have hAt (b : ℝ) : A b U = γ (Prod.mk b ⁻¹' U) := Measure.map_apply (hMeasA b) hU
    have hFin (c : ℝ) (U' : Set ℝ) : ENNReal.ofReal c * γ U' ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top γ U')
    rw [Measure.real, hJ]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hAt]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hFin _ _, hFin _ _⟩) (hFin _ _),
      ENNReal.toReal_add (hFin _ _) (hFin _ _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hce, ENNReal.toReal_ofReal hePos.le,
      ENNReal.toReal_ofReal hcw, Measure.real]
  let U : ℝ → Set (ℝ × ℝ) := fun a => {z | a * m < |z.1 + m * z.2|}
  let T : ℝ → Set (ℝ × ℝ) := fun a => {z | z.1 ≠ 0 ∧ a * m < |z.1 + m * z.2|}
  have hObs : Continuous (fun z : ℝ × ℝ => z.1 + m * z.2) :=
    continuous_fst.add (continuous_const.mul continuous_snd)
  have hU (a : ℝ) : MeasurableSet (U a) := measurableSet_lt measurable_const hObs.abs.measurable
  have hT (a : ℝ) : MeasurableSet (T a) := by
    have hz : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' ({0} : Set ℝ)) := measurable_fst (measurableSet_singleton 0)
    exact hz.compl.inter (hU a)
  have hscale (b z : ℝ) : b + m * z = m * (b / m + z) := by
    field_simp [hm0.ne']
  have hUpre (b a : ℝ) : Prod.mk b ⁻¹' U a = {z : ℝ | a < |b / m + z|} := by
    ext z
    change a * m < |b + m * z| ↔ a < |b / m + z|
    rw [hscale b z, abs_mul, abs_of_pos hm0, mul_comm a m, mul_lt_mul_iff_right₀ hm0]
  have hTpre (b a : ℝ) (hb : b ≠ 0) : Prod.mk b ⁻¹' T a = Prod.mk b ⁻¹' U a := by
    ext z
    change (b ≠ 0 ∧ a * m < |b + m * z|) ↔ a * m < |b + m * z|
    simp [hb]
  have hTpre0 (a : ℝ) : Prod.mk 0 ⁻¹' T a = ∅ := by
    ext z
    change ((0 : ℝ) ≠ 0 ∧ a * m < |0 + m * z|) ↔ z ∈ (∅ : Set ℝ)
    simp
  have hHform (a : ℝ) (ha : 0 ≤ a) : J.real (U a) = F a + E m a := by
    rw [hJset _ (hU a)]
    simp only [hUpre, hS _ a ha, zero_div, hS0, hMm, hMw, F, E]
    ring
  have hDform (a : ℝ) (ha : 0 ≤ a) : J.real (T a) = E m a := by
    rw [hJset _ (hT a), hTpre0, hTpre _ _ hM0, hTpre _ _ hMi0]
    simp only [measureReal_empty, mul_zero, zero_add, hUpre, hS _ a ha, hMm, hMw, E]
  have hηscale (a v : ℝ) (ha : 0 ≤ a) : η (a * m) (m * v) = m * η a v := by
    rw [hηform _ _ (mul_nonneg ha hm0.le), hηform _ _ ha, mul_sub,
      mul_max_of_nonneg _ _ hm0.le, mul_max_of_nonneg _ _ hm0.le]
    simp only [mul_zero]
    congr 2 <;> ring
  let L : ℝ → (ℝ × ℝ) → ℝ := fun a z => (η (a * m) (z.1 + m * z.2) - z.1) ^ 2
  have hLcont (a : ℝ) (ha : 0 ≤ a) : Continuous (L a) := by
    dsimp [L]
    simp only [hηform _ _ (mul_nonneg ha hm0.le)]
    exact (((hKx (a * m)).comp hObs).sub continuous_fst).pow 2
  have hLpre (a b z : ℝ) (ha : 0 ≤ a) :
      L a (b, z) = m ^ 2 * (η a (b / m + z) - b / m) ^ 2 := by
    change (η (a * m) (b + m * z) - b) ^ 2 = _
    rw [hscale b z, hηscale _ _ ha]
    have hb : m * (b / m) = b := by field_simp [hm0.ne']
    rw [← show m * (η a (b / m + z) - b / m) = m * η a (b / m + z) - b by rw [mul_sub, hb]]
    ring
  have hLInt (a b : ℝ) (ha : 0 ≤ a) : Integrable (L a) (A b) := by
    apply (integrable_map_measure (hLcont a ha).aestronglyMeasurable (hMeasA b).aemeasurable).2
    change Integrable (fun z => L a (b, z)) γ
    simp_rw [hLpre a b _ ha]
    exact (hIntRisk (b / m) a ha).const_mul (m ^ 2)
  have hLAt (a b : ℝ) (ha : 0 ≤ a) : (∫ z, L a z ∂A b) = m ^ 2 * R (b / m) a := by
    change (∫ z, L a z ∂Measure.map (Prod.mk b) γ) = _
    rw [integral_map (hMeasA b).aemeasurable (hLcont a ha).aestronglyMeasurable]
    change (∫ z, L a (b, z) ∂γ) = _
    simp_rw [hLpre a b _ ha, integral_const_mul]
    rfl
  have hLform (a : ℝ) (ha : 0 ≤ a) : (∫ z, L a z ∂J) = m ^ 2 * B m a := by
    have h0 := (hLInt a 0 ha).smul_measure (c := ENNReal.ofReal (1 - eps)) ENNReal.ofReal_ne_top
    have h1 := (hLInt a M ha).smul_measure (c := ENNReal.ofReal e) ENNReal.ofReal_ne_top
    have h2 := (hLInt a M⁻¹ ha).smul_measure (c := ENNReal.ofReal (eps - e)) ENNReal.ofReal_ne_top
    rw [hJ, integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1]
    simp only [integral_smul_measure, hLAt _ _ ha, ENNReal.toReal_ofReal hce,
      ENNReal.toReal_ofReal hePos.le, ENNReal.toReal_ofReal hcw, smul_eq_mul, zero_div, hMm, hMw, B]
    ring
  refine ⟨M, l, u, k, hM, hl, hlt, htu, hk, ?_⟩
  dsimp only
  rw [hτ]
  change LassoPrior eps μ ∧ ContinuousOn (fun a => J.real (U a)) (Set.Icc l u) ∧
    ContinuousOn (fun a => J.real (T a)) (Set.Icc l u) ∧
    (∀ a ∈ Set.Icc l u, J.real (U a) ≤ delta - k ∧ (F a, J.real (T a)) ∈ V) ∧
    (∀ s : ℝ, 0 < s → s ≤ sStar → ∃ a ∈ Set.Icc l u, m ^ 2 = s ^ 2 + delta⁻¹ * (∫ z, L a z ∂J))
  refine ⟨hPrior, ?_, ?_, ?_, ?_⟩
  · exact (hF.add (hEcont m)).continuousOn.congr (fun a ha => hHform a (hl.le.trans ha.1))
  · exact (hEcont m).continuousOn.congr (fun a ha => hDform a (hl.le.trans ha.1))
  · intro a ha
    rw [hHform a (hl.le.trans ha.1), hDform a (hl.le.trans ha.1)]
    exact hmSel a ha
  · intro s hs hss
    obtain ⟨a, ha, hEq⟩ := hRoot s hs hss
    refine ⟨a, ha, ?_⟩
    rw [hLform a (hl.le.trans ha.1), hEq]
    field_simp [hDelta.ne', hm0.ne']
    <;> ring
  /- @proof-region region.target-node.session.b916bcb3b38543d4 end -/

end

end Statlib.Imported

