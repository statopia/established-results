import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_1750318686_df8dbf48_b52a5501
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_3177763870_daa930d4_1ca7b2e9

namespace PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5


open scoped NNReal
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported
open Filter Topology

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
theorem strong_weak_approximation_4d53e154 : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (sigma : ℝ≥0) (hSigma : 0 < sigma)
    (w : ℝ) (hWPos : 0 < w) (hWLt : w < lassoUStar delta eps),
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧
      (let mu : ℕ → Measure ℝ := fun M =>
        ENNReal.ofReal (eps * z) • Measure.dirac (M : ℝ) +
        ENNReal.ofReal (eps * (1 - z)) • Measure.dirac (1 / (M : ℝ)) +
        ENNReal.ofReal (1 - eps) • Measure.dirac (0 : ℝ)
      ∃ (M0 : ℕ) (lam alpha : ℕ → ℝ),
        0 < M0 ∧
        (∀ M : ℕ, M0 ≤ M →
          0 < lam M ∧ LassoPrior eps (mu M) ∧
          LassoState delta sigma (mu M) (lam M) (Real.sqrt (M : ℝ)) (alpha M)) ∧
        Tendsto (fun M : ℕ =>
          (lassoTPPInfinity eps (mu M) (Real.sqrt (M : ℝ)) (alpha M),
           lassoFDPInfinity eps (mu M) (Real.sqrt (M : ℝ)) (alpha M)))
          atTop (𝓝 (w, lassoQStar delta eps w))) := by
  /- @proof-region region.target-node.session.79fa05509d9b02fc begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt sigma hSigma w hWPos hWLt
  obtain ⟨T, Z, _, _, _, hZ, hbranch, _⟩ :=
    boundary_root_branch_df8dbf48 delta eps hDelta hEpsPos hEpsLt
  have hw : w ∈ Set.Ioo (0 : ℝ) (lassoUStar delta eps) := ⟨hWPos, hWLt⟩
  obtain ⟨hz0, hz1⟩ := hZ hw
  obtain ⟨ht, hpower, hrisk, hderiv, hgap, _, _, hq⟩ := hbranch w hw
  let z := Z w
  let t := T w
  refine ⟨z, hz0, hz1, ?_⟩
  let mu : ℕ → Measure ℝ := fun M =>
    ENNReal.ofReal (eps * z) • Measure.dirac (M : ℝ) +
    ENNReal.ofReal (eps * (1 - z)) • Measure.dirac (1 / (M : ℝ)) +
    ENNReal.ofReal (1 - eps) • Measure.dirac (0 : ℝ)
  let X : ℝ → ℝ → ℝ := fun c s => (gaussianReal 0 1).real {v : ℝ | c < |s + v|}
  let Y : ℝ → ℝ → ℝ := fun c s =>
    ∫ v : ℝ, (lassoSoftThreshold c (s + v) - s) ^ 2 ∂(gaussianReal 0 1)
  let b : ℝ → ℝ := fun c => 2 * lassoPhi (-c)
  let a := eps * z
  let d := eps * (1 - z)
  let e := 1 - eps
  let tau : ℕ → ℝ := fun M => Real.sqrt (M : ℝ)
  let p : ℕ → ℝ := fun M => (M : ℝ) / tau M
  let q : ℕ → ℝ := fun M => (1 / (M : ℝ)) / tau M
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hfloor : max (lassoAlphaZero delta) 0 < t := by simpa only [max_comm] using ht
  have hend : ∀ c, 0 < c → X c 0 = b c ∧ Y c 0 = 2 * lassoH c := by
    intro c hc
    exact ⟨(gaussian_threshold_chord_daa930d4.1 c hc).1,
      (gaussian_threshold_chord_daa930d4.1 c hc).2.1⟩
  have hXY : ContinuousOn (fun v : ℝ × ℝ => (X v.1 v.2, Y v.1 v.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := gaussian_threshold_chord_daa930d4.2.1
  have hlarge : ∀ l r : ℝ, 0 < l → l ≤ r → ∀ η : ℝ, 0 < η →
      ∃ S : ℝ, 0 ≤ S ∧ ∀ c s : ℝ, c ∈ Set.Icc l r → S ≤ s →
        |X c s - 1| < η ∧ |Y c s - (1 + c ^ 2)| < η :=
    gaussian_threshold_chord_daa930d4.2.2
  change ∃ (M0 : ℕ) (lam alpha : ℕ → ℝ), 0 < M0 ∧
    (∀ M : ℕ, M0 ≤ M → 0 < lam M ∧ LassoPrior eps (mu M) ∧
      LassoState delta sigma (mu M) (lam M) (tau M) (alpha M)) ∧
    Tendsto (fun M : ℕ => (lassoTPPInfinity eps (mu M) (tau M) (alpha M),
      lassoFDPInfinity eps (mu M) (tau M) (alpha M))) atTop (𝓝 (w, lassoQStar delta eps w))
  have htau : ∀ M : ℕ, 0 < M → 0 < tau M := by
    intro M hM
    exact Real.sqrt_pos.2 (by exact_mod_cast hM)
  have htauSq : ∀ M, tau M ^ 2 = (M : ℝ) := fun M => Real.sq_sqrt (by positivity)
  have hp0 : ∀ M, 0 ≤ p M := by intro M; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hq0 : ∀ M, 0 ≤ q M := by
    intro M
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hnat : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htauInf : Tendsto tau atTop atTop := Real.tendsto_sqrt_atTop.comp hnat
  have hpInf : Tendsto p atTop atTop := by
    apply htauInf.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hm : 0 < M := by omega
    change tau M = (M : ℝ) / tau M
    rw [eq_div_iff (htau M hm).ne', ← htauSq M]
    ring
  have hinv : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hnat
  have hqLim : Tendsto q atTop (𝓝 0) := by
    have h := hinv.mul (tendsto_inv_atTop_zero.comp htauInf)
    simpa only [q, zero_mul, div_eq_mul_inv, one_mul, Function.comp_def] using h
  let G := lassoRisk a
  have hGt : G t = delta := hrisk
  have hd : 0 < deriv G t := hderiv
  have hD : HasDerivAt G (deriv G t) t := by
    apply DifferentiableAt.hasDerivAt
    by_contra hn
    exact hd.ne' (deriv_zero_of_not_differentiableAt hn)
  have hslope : ∀ᶠ x in 𝓝 t, x ∈ ({t} : Set ℝ)ᶜ → 0 < slope G t x :=
    eventually_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope.mp hD).eventually
      (Ioi_mem_nhds hd))
  obtain ⟨r, hr, hrBall⟩ := Metric.mem_nhds_iff.mp hslope
  have hcross : ∀ x, |x - t| < r →
      (x < t → G x < delta) ∧ (t < x → delta < G x) := by
    intro x hx
    have hxB : x ∈ Metric.ball t r := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
    have hsl (hne : x ≠ t) : 0 < (G x - G t) / (x - t) := by
      have h := hrBall hxB (by simpa using hne)
      simpa [slope, div_eq_mul_inv, mul_comm] using h
    constructor
    · intro hxt
      have hh := ((div_pos_iff.mp (hsl hxt.ne)).resolve_left
        (fun H => (sub_nonpos.mpr hxt.le).not_gt H.2)).1
      linarith
    · intro htx
      have hh := ((div_pos_iff.mp (hsl htx.ne')).resolve_right
        (fun H => (sub_nonneg.mpr htx.le).not_gt H.2)).1
      linarith
  have hjoin {f s : ℕ → ℝ} {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
      (hf : Tendsto f atTop (𝓝 c)) (hs : Tendsto s atTop (𝓝 u))
      (hS : ∀ᶠ M in atTop, 0 ≤ s M) :
      Tendsto (fun M => (X (f M) (s M), Y (f M) (s M))) atTop (𝓝 (X c u, Y c u)) := by
    have hv : Tendsto (fun v : ℝ × ℝ => (X v.1 v.2, Y v.1 v.2))
        (𝓝[(Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))] (c, u)) (𝓝 (X c u, Y c u)) :=
      hXY (c, u) ⟨hc, hu⟩
    have hm : Tendsto (fun M => (f M, s M)) atTop
        (𝓝[(Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))] (c, u)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hf.prodMk_nhds hs, ?_⟩
      filter_upwards [hf.eventually_const_lt hc, hS] with M hM hMs
      exact ⟨hM, hMs⟩
    exact hv.comp hm
  have hYc : ∀ s : ℝ, 0 ≤ s → ContinuousOn (fun c => Y c s) (Set.Ioi (0 : ℝ)) := by
    intro s hs
    have hC : Continuous (fun c : ℝ => (c, s)) := continuous_id.prodMk continuous_const
    have hm : Set.MapsTo (fun c : ℝ => (c, s)) (Set.Ioi 0) (Set.Ioi 0 ×ˢ Set.Ici 0) :=
      fun c hc => ⟨hc, hs⟩
    have hy : ContinuousOn (fun v : ℝ × ℝ => Y v.1 v.2) (Set.Ioi 0 ×ˢ Set.Ici 0) := hXY.snd
    change ContinuousOn ((fun v : ℝ × ℝ => Y v.1 v.2) ∘ (fun c : ℝ => (c, s))) (Set.Ioi 0)
    exact hy.comp (hC.continuousOn (s := Set.Ioi (0 : ℝ))) hm
  let R : ℕ → ℝ → ℝ := fun M c => a * Y c (p M) + d * Y c (q M) + e * Y c 0
  let target : ℕ → ℝ := fun M => delta * (1 - (sigma : ℝ) ^ 2 * (M : ℝ)⁻¹)
  have htarget : Tendsto target atTop (𝓝 delta) := by
    have h := (tendsto_const_nhds (x := delta)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (sigma : ℝ) ^ 2)).mul hinv))
    simpa only [target, mul_zero, sub_zero, mul_one] using h
  have hRcont : ∀ M, ContinuousOn (R M) (Set.Ioi (0 : ℝ)) := by
    intro M
    exact ((continuousOn_const.mul (hYc _ (hp0 M))).add
      (continuousOn_const.mul (hYc _ (hq0 M)))).add (continuousOn_const.mul (hYc 0 le_rfl))
  have hRlim : ∀ c, 0 < c → Tendsto (fun M => R M c) atTop (𝓝 (G c)) := by
    intro c hc
    have hpY : Tendsto (fun M => Y c (p M)) atTop (𝓝 (1 + c ^ 2)) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      obtain ⟨S, _, hS⟩ := hlarge c c hc le_rfl η hη
      filter_upwards [tendsto_atTop.mp hpInf S] with M hM
      simpa only [Real.dist_eq] using (hS c (p M) ⟨le_rfl, le_rfl⟩ hM).2
    have hqY := continuous_snd.tendsto _ |>.comp
      (hjoin hc (le_refl (0 : ℝ)) tendsto_const_nhds hqLim (Eventually.of_forall hq0))
    have h := ((tendsto_const_nhds (x := a)).mul hpY).add
      ((tendsto_const_nhds (x := d)).mul hqY)
    have hh := h.add (tendsto_const_nhds (x := e * Y c 0))
    change Tendsto (fun M => R M c) atTop
      (𝓝 (a * (1 + c ^ 2) + d * Y c 0 + e * Y c 0)) at hh
    convert hh using 1
    rw [(hend c hc).2]
    dsimp [G, lassoRisk, a, d, e]
    ring
  let rad := min r (t - max (lassoAlphaZero delta) 0) / 2
  have hrad : 0 < rad := div_pos (lt_min hr (sub_pos.mpr hfloor)) (by norm_num)
  have hradR : rad < r := by
    have hh := min_le_left r (t - max (lassoAlphaZero delta) 0)
    dsimp [rad] at hrad ⊢
    linarith
  have hradF : max (lassoAlphaZero delta) 0 < t - rad := by
    have hh := min_le_right r (t - max (lassoAlphaZero delta) 0)
    dsimp [rad] at hrad ⊢
    linarith
  have hbracket : ∀ ρ : ℝ, 0 < ρ → ρ ≤ rad →
      ∀ᶠ M in atTop, ∃ c ∈ Set.Icc (t - ρ) (t + ρ), R M c = target M := by
    intro ρ hρ hρr
    have hl : 0 < t - ρ := by
      have hh := le_max_right (lassoAlphaZero delta) (0 : ℝ)
      linarith
    have hh : ρ < r := lt_of_le_of_lt hρr hradR
    have hleft := (hcross (t - ρ) (by
      rw [show t - ρ - t = -ρ by ring, abs_neg, abs_of_pos hρ]
      exact hh)).1 (by linarith)
    have hright := (hcross (t + ρ) (by
      rw [show t + ρ - t = ρ by ring, abs_of_pos hρ]
      exact hh)).2 (by linarith)
    filter_upwards [(hRlim _ hl).eventually_lt htarget hleft,
      htarget.eventually_lt (hRlim (t + ρ) (by linarith)) hright] with M hML hMR
    exact intermediate_value_Icc (by linarith : t - ρ ≤ t + ρ)
      ((hRcont M).mono (fun c hc => hl.trans_le hc.1)) ⟨hML.le, hMR.le⟩
  let K := Set.Icc (t - rad) (t + rad)
  let F : ℕ → Set ℝ := fun M => K ∩ (R M ⁻¹' {target M})
  have hK : ∀ c ∈ K, max (lassoAlphaZero delta) 0 < c :=
    fun c hc => hradF.trans_le hc.1
  have hKpos : ∀ c ∈ K, 0 < c := fun c hc => (le_max_right _ _).trans_lt (hK c hc)
  have hFk : ∀ M, IsCompact (F M) := by
    intro M
    have hc : ContinuousOn (R M) K := (hRcont M).mono fun c hc => hKpos c hc
    have hClosed : IsClosed (F M) := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact (isCompact_Icc : IsCompact K).of_isClosed_subset hClosed Set.inter_subset_left
  let α : ℕ → ℝ := fun M => if h : (F M).Nonempty then
    ((hFk M).exists_isMinOn h (f := fun c => dist c t) (continuous_id.dist continuous_const).continuousOn).choose
    else t
  have hαmin : ∀ M, (F M).Nonempty → α M ∈ F M ∧ IsMinOn (fun c => dist c t) (F M) (α M) := by
    intro M hM
    simpa only [α, dif_pos hM] using
      ((hFk M).exists_isMinOn hM (f := fun c => dist c t)
        (continuous_id.dist continuous_const).continuousOn).choose_spec
  have hαR : ∀ᶠ M in atTop, α M ∈ F M := by
    filter_upwards [hbracket rad hrad le_rfl] with M hM
    obtain ⟨c, hc, hRc⟩ := hM
    exact (hαmin M ⟨c, hc, hRc⟩).1
  have hαlim : Tendsto α atTop (𝓝 t) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let ρ := min rad (η / 2)
    have hρ : 0 < ρ := lt_min hrad (by positivity)
    have hρr : ρ ≤ rad := min_le_left _ _
    have hρη : ρ < η := (min_le_right _ _).trans_lt (by linarith)
    filter_upwards [hbracket ρ hρ hρr] with M hM
    obtain ⟨c, hc, hRc⟩ := hM
    have hf : c ∈ F M := ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hRc⟩
    have hmin : dist (α M) t ≤ dist c t := (hαmin M ⟨c, hf⟩).2 hf
    have hclose : dist c t ≤ ρ := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact (hmin.trans hclose).trans_lt hρη
  have hpX : Tendsto (fun M => X (α M) (p M)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨S, _, hS⟩ := hlarge (t - rad) (t + rad) (hKpos _ ⟨le_rfl, by linarith⟩)
      (by linarith) η hη
    filter_upwards [hαR, tendsto_atTop.mp hpInf S] with M hM hMS
    simpa only [Real.dist_eq] using (hS (α M) (p M) hM.1 hMS).1
  have hqX : Tendsto (fun M => X (α M) (q M)) atTop (𝓝 (b t)) := by
    rw [← (hend t ht0).1]
    exact (continuous_fst.tendsto (X t 0, Y t 0)).comp
      (hjoin ht0 le_rfl hαlim hqLim (Eventually.of_forall hq0))
  have hzeroX : Tendsto (fun M => X (α M) 0) atTop (𝓝 (b t)) := by
    rw [← (hend t ht0).1]
    exact (continuous_fst.tendsto (X t 0, Y t 0)).comp
      (hjoin ht0 le_rfl hαlim tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl))
  have hbt : 0 ≤ b t := by
    rw [← (hend t ht0).1]
    dsimp [X, Measure.real]
    positivity
  have ha : 0 ≤ a := mul_nonneg hEpsPos.le hz0.le
  have hd0 : 0 ≤ d := mul_nonneg hEpsPos.le (sub_nonneg.mpr hz1.le)
  have he : 0 ≤ e := sub_nonneg.mpr hEpsLt.le
  have hsum : a + d + e = 1 := by dsimp [a, d, e]; ring
  have had : a + d = eps := by dsimp [a, d]; ring
  let D : ℕ → ℝ := fun M => a * X (α M) (p M) + d * X (α M) (q M)
  let S : ℕ → ℝ := fun M => D M + e * X (α M) 0
  have hDlim : Tendsto D atTop (𝓝 (eps * w)) := by
    have h := ((tendsto_const_nhds (x := a)).mul hpX).add
      ((tendsto_const_nhds (x := d)).mul hqX)
    have hpw : w = (1 - z) * b t + z := hpower
    have heq : a * 1 + d * b t = eps * w := by rw [hpw]; dsimp [a, d]; ring
    rw [← heq]
    exact h
  have hSlim : Tendsto S atTop (𝓝 ((1 - a) * b t + a)) := by
    have h := hDlim.add ((tendsto_const_nhds (x := e)).mul hzeroX)
    have hpw : w = (1 - z) * b t + z := hpower
    have heq : eps * w + e * b t = (1 - a) * b t + a := by rw [hpw]; dsimp [e, a]; ring
    rw [← heq]
    exact h
  have hSgap : ∀ᶠ M in atTop, S M < delta := hSlim.eventually_lt_const hgap
  have hFDlim : Tendsto (fun M => lassoFDInfinity eps (α M)) atTop (𝓝 (e * b t)) := by
    apply (((tendsto_const_nhds (x := e)).mul hzeroX)).congr'
    filter_upwards [hαR] with M hM
    change e * X (α M) 0 = lassoFDInfinity eps (α M)
    rw [(hend _ (hKpos _ hM.1)).1]
    dsimp [b, e, lassoFDInfinity]
    ring
  have hFDPden : (e * b t + eps * w) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg he hbt) (mul_pos hEpsPos hWPos)).ne'
  have hprior : ∀ M : ℕ, 0 < M → LassoPrior eps (mu M) := by
    intro M hM
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hm' : 1 / (M : ℝ) ≠ 0 := div_ne_zero one_ne_zero hm
    have hmass : mu M Set.univ = 1 := by
      simp only [mu, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
        Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one]
      change ENNReal.ofReal a + ENNReal.ofReal d + ENNReal.ofReal e = 1
      rw [← ENNReal.ofReal_add ha hd0, ← ENNReal.ofReal_add (add_nonneg ha hd0) he,
        hsum, ENNReal.ofReal_one]
    refine ⟨⟨hmass⟩, ?_, ?_⟩
    · have hi : ∀ (x : ℝ) (k : ℝ), Integrable (fun b : ℝ => b ^ 2)
          (ENNReal.ofReal k • Measure.dirac x) := by
        intro x k
        exact (integrable_dirac (a := x) (f := fun b : ℝ => b ^ 2) (by simp)).smul_measure
          ENNReal.ofReal_ne_top
      exact ((hi _ _).add_measure (hi _ _)).add_measure (hi _ _)
    · have hm0 : (M : ℝ) ∈ {b : ℝ | b ≠ 0} := hm
      have hm1 : 1 / (M : ℝ) ∈ {b : ℝ | b ≠ 0} := hm'
      have hzero : (0 : ℝ) ∉ {b : ℝ | b ≠ 0} := by simp
      simp only [mu, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
        Set.indicator_of_mem hm0, Set.indicator_of_mem hm1, Set.indicator_of_notMem hzero,
        Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
      change ENNReal.ofReal a + ENNReal.ofReal d = ENNReal.ofReal eps
      rw [← ENNReal.ofReal_add ha hd0, had]
  let N := gaussianReal 0 1
  have hlaw : ∀ M, lassoStateLaw (mu M) =
      ENNReal.ofReal a • Measure.map (Prod.mk (M : ℝ)) N +
      ENNReal.ofReal d • Measure.map (Prod.mk (1 / (M : ℝ))) N +
      ENNReal.ofReal e • Measure.map (Prod.mk (0 : ℝ)) N := by
    intro M
    simp only [lassoStateLaw, mu, Measure.add_prod, Measure.prod_smul_left, Measure.dirac_prod]
    rfl
  have hreal : ∀ M (A : Set (ℝ × ℝ)), MeasurableSet A →
      (lassoStateLaw (mu M)).real A =
        a * N.real (Prod.mk (M : ℝ) ⁻¹' A) +
        d * N.real (Prod.mk (1 / (M : ℝ)) ⁻¹' A) +
        e * N.real (Prod.mk (0 : ℝ) ⁻¹' A) := by
    intro M A hA
    have hmap : ∀ x : ℝ, (Measure.map (Prod.mk x) N) A = N (Prod.mk x ⁻¹' A) :=
      fun x => Measure.map_apply (measurable_const.prodMk measurable_id) hA
    have hne : ∀ (k : ℝ) (B : Set ℝ), ENNReal.ofReal k * N B ≠ ⊤ :=
      fun k B => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top N B)
    simp only [Measure.real, hlaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hmap]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne _ _, hne _ _⟩) (hne _ _),
      ENNReal.toReal_add (hne _ _) (hne _ _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hd0,
      ENNReal.toReal_ofReal he]
  have hsel : ∀ M, 0 < M →
      (lassoStateLaw (mu M)).real (lassoSelectionEvent (tau M) (α M)) = S M ∧
      lassoTDInfinity (mu M) (tau M) (α M) = D M := by
    intro M hM
    let A := lassoSelectionEvent (tau M) (α M)
    have hA : MeasurableSet A := by
      change MeasurableSet {bw : ℝ × ℝ | α M * tau M < |bw.1 + tau M * bw.2|}
      exact measurableSet_lt measurable_const (measurable_fst.add (measurable_const.mul measurable_snd)).abs
    have hslice : ∀ x : ℝ, Prod.mk x ⁻¹' A = {v : ℝ | α M < |x / tau M + v|} := by
      intro x
      ext v
      change α M * tau M < |x + tau M * v| ↔ α M < |x / tau M + v|
      have htM := htau M hM
      have heq : x + tau M * v = (x / tau M + v) * tau M := by
        field_simp [htM.ne']
      rw [heq, abs_mul, abs_of_pos htM]
      constructor <;> intro hh
      · exact lt_of_not_ge fun hh' => hh.not_ge (mul_le_mul_of_nonneg_right hh' htM.le)
      · exact mul_lt_mul_of_pos_right hh htM
    have hB : MeasurableSet {bw : ℝ × ℝ | bw.1 ≠ 0} :=
      (measurable_fst (measurableSet_singleton (0 : ℝ))).compl
    have hslice' : ∀ x : ℝ, x ≠ 0 →
        Prod.mk x ⁻¹' (A ∩ {bw : ℝ × ℝ | bw.1 ≠ 0}) = Prod.mk x ⁻¹' A := by
      intro x hx
      ext v
      change (_ ∧ x ≠ 0) ↔ _
      exact and_iff_left hx
    have hslice0 : Prod.mk (0 : ℝ) ⁻¹' (A ∩ {bw : ℝ × ℝ | bw.1 ≠ 0}) = ∅ := by
      ext v
      change (_ ∧ (0 : ℝ) ≠ 0) ↔ False
      simp
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    constructor
    · change (lassoStateLaw (mu M)).real A = S M
      rw [hreal M A hA, hslice, hslice, hslice, zero_div]
    · change (lassoStateLaw (mu M)).real (A ∩ {bw : ℝ × ℝ | bw.1 ≠ 0}) = D M
      have hempty : N.real ∅ = 0 := by simp [Measure.real]
      rw [hreal M _ (hA.inter hB), hslice' _ hm, hslice' _ (div_ne_zero one_ne_zero hm),
        hslice0, hslice, hslice, hempty, mul_zero, add_zero]
  have hsoftpos : ∀ c x : ℝ, 0 ≤ c →
      lassoSoftThreshold c x = max (x - c) 0 - max (-x - c) 0 := by
    intro c x hc
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rw [lassoSoftThreshold, Real.sign_of_neg hx, abs_of_neg hx,
        max_eq_right (show x - c ≤ 0 by linarith), neg_one_mul, zero_sub]
    · subst x
      simp [lassoSoftThreshold, Real.sign_zero, max_eq_right (neg_nonpos.mpr hc)]
    · rw [lassoSoftThreshold, Real.sign_of_pos hx, abs_of_pos hx,
        max_eq_right (show -x - c ≤ 0 by linarith), one_mul, sub_zero]
  have hscale : ∀ (τ c x : ℝ), 0 < τ → 0 ≤ c →
      lassoSoftThreshold (c * τ) (τ * x) = τ * lassoSoftThreshold c x := by
    intro τ c x hτ hc
    rw [hsoftpos _ _ (mul_nonneg hc hτ.le), hsoftpos _ _ hc]
    have hm : ∀ y : ℝ, max (τ * y) 0 = τ * max y 0 := by
      intro y
      by_cases hy : 0 ≤ y
      · rw [max_eq_left (mul_nonneg hτ.le hy), max_eq_left hy]
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hτ.le (le_of_not_ge hy)),
          max_eq_right (le_of_not_ge hy), mul_zero]
    rw [show τ * x - c * τ = τ * (x - c) by ring,
      show -(τ * x) - c * τ = τ * (-x - c) by ring, hm, hm, mul_sub]
  have habs : ∀ c x : ℝ, 0 ≤ c → |lassoSoftThreshold c x| ≤ |x| := by
    intro c x hc
    have hh : max (|x| - c) 0 ≤ |x| := max_le (sub_le_self _ hc) (abs_nonneg _)
    have hs : |Real.sign x| ≤ 1 := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [Real.sign_of_neg hx]
      · simp [Real.sign_zero]
      · simp [Real.sign_of_pos hx]
    rw [lassoSoftThreshold, abs_mul, abs_of_nonneg (le_max_right (|x| - c) (0 : ℝ))]
    calc
      _ ≤ 1 * max (|x| - c) 0 := mul_le_mul_of_nonneg_right hs (le_max_right _ _)
      _ ≤ |x| := by simpa only [one_mul] using hh
  have hYint : ∀ c s : ℝ, 0 ≤ c →
      Integrable (fun v : ℝ => (lassoSoftThreshold c (s + v) - s) ^ 2) N := by
    intro c s hc
    have hV : Integrable (fun v : ℝ => v ^ 2) N :=
      memLp_one_iff_integrable.mp (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
        (μ₀ := 0) (v := 1) 2 1 (by simp))
    have hI : Integrable (fun v : ℝ => 8 * s ^ 2 + 2 * v ^ 2) N :=
      (integrable_const _).add (hV.const_mul 2)
    apply hI.mono'
    · have hC : Continuous (fun v : ℝ => (lassoSoftThreshold c (s + v) - s) ^ 2) := by
        simp only [hsoftpos _ _ hc]
        fun_prop
      exact hC.aestronglyMeasurable
    · apply Eventually.of_forall
      intro v
      let y := lassoSoftThreshold c (s + v) - s
      have hh : |y| ≤ 2 * |s| + |v| := calc
        |y| ≤ |lassoSoftThreshold c (s + v)| + |s| := by
          simpa only [y, sub_eq_add_neg, abs_neg] using abs_add_le (lassoSoftThreshold c (s + v)) (-s)
        _ ≤ |s + v| + |s| := add_le_add (habs c (s + v) hc) le_rfl
        _ ≤ 2 * |s| + |v| := by linarith [abs_add_le s v]
      change ‖y ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
      calc
        y ^ 2 = |y| ^ 2 := by rw [sq_abs]
        _ ≤ (2 * |s| + |v|) ^ 2 := by gcongr
        _ ≤ _ := by
          have hh' := sq_nonneg (2 * |s| - |v|)
          nlinarith only [hh', sq_abs s, sq_abs v]
  let loss (τ c : ℝ) (bw : ℝ × ℝ) := (lassoSoftThreshold (c * τ) (bw.1 + τ * bw.2) - bw.1) ^ 2
  have hloss : ∀ τ c x v : ℝ, 0 < τ → 0 ≤ c →
      loss τ c (x, v) = τ ^ 2 * (lassoSoftThreshold c (x / τ + v) - x / τ) ^ 2 := by
    intro τ c x v hτ hc
    change (lassoSoftThreshold (c * τ) (x + τ * v) - x) ^ 2 = _
    have hx : τ * (x / τ) = x := by field_simp
    have hv : x + τ * v = τ * (x / τ + v) := by rw [mul_add, hx]
    rw [hv, hscale τ c _ hτ hc]
    calc
      _ = (τ * (lassoSoftThreshold c (x / τ + v) - x / τ)) ^ 2 := by rw [mul_sub, hx]
      _ = _ := mul_pow _ _ _
  have hintegral : ∀ M c, 0 < M → 0 ≤ c →
      (∫ bw, loss (tau M) c bw ∂(lassoStateLaw (mu M))) = tau M ^ 2 * R M c := by
    intro M c hM hc
    let τ := tau M
    let f := loss τ c
    have hτ : 0 < τ := htau M hM
    have hf : Continuous f := by
      dsimp [f, loss]
      simp only [hsoftpos _ _ (mul_nonneg hc hτ.le)]
      fun_prop
    have hmk : ∀ x : ℝ, Measurable (Prod.mk x : ℝ → ℝ × ℝ) :=
      fun _ => measurable_const.prodMk measurable_id
    have hi : ∀ x : ℝ, Integrable f (Measure.map (Prod.mk x) N) := by
      intro x
      apply (integrable_map_measure hf.aestronglyMeasurable (hmk x).aemeasurable).2
      change Integrable (fun v : ℝ => f (x, v)) N
      simp only [f, hloss τ c x _ hτ hc]
      exact (hYint c (x / τ) hc).const_mul _
    have hsingle : ∀ x k : ℝ, 0 ≤ k →
        (∫ bw, f bw ∂(ENNReal.ofReal k • Measure.map (Prod.mk x) N)) =
          k * (τ ^ 2 * Y c (x / τ)) := by
      intro x k hk
      rw [integral_smul_measure, ENNReal.toReal_ofReal hk, smul_eq_mul,
        integral_map (hmk x).aemeasurable hf.aestronglyMeasurable]
      simp only [f, hloss τ c x _ hτ hc, integral_const_mul, Y, N]
    have hweighted : ∀ x k : ℝ, Integrable f (ENNReal.ofReal k • Measure.map (Prod.mk x) N) :=
      fun x _ => (hi x).smul_measure ENNReal.ofReal_ne_top
    change (∫ bw, f bw ∂(lassoStateLaw (mu M))) = τ ^ 2 * R M c
    rw [hlaw, integral_add_measure ((hweighted _ _).add_measure (hweighted _ _)) (hweighted _ _),
      integral_add_measure (hweighted _ _) (hweighted _ _), hsingle _ _ ha,
      hsingle _ _ hd0, hsingle _ _ he, zero_div]
    change a * (τ ^ 2 * Y c (p M)) + d * (τ ^ 2 * Y c (q M)) + e * (τ ^ 2 * Y c 0) = _
    dsimp only [R]
    ring
  have htail : ∀ᶠ M in atTop, 0 < M ∧ α M ∈ F M ∧ S M < delta := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hαR, hSgap] with M hM hMF hMS
    exact ⟨by omega, hMF, hMS⟩
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp htail
  let lam : ℕ → ℝ := fun M => α M * tau M * (1 - (1 / delta) * S M)
  refine ⟨max 1 M₁, lam, α, lt_of_lt_of_le (by decide) (le_max_left _ _), ?_, ?_⟩
  · intro M hM
    obtain ⟨hMp, hc, hSlt⟩ := hM₁ M ((le_max_right 1 M₁).trans hM)
    have hτ := htau M hMp
    have hc0 := hKpos _ hc.1
    have hcal : R M (α M) = target M := hc.2
    refine ⟨?_, hprior M hMp, hτ, hK _ hc.1, ?_, ?_⟩
    · change 0 < α M * tau M * (1 - (1 / delta) * S M)
      apply mul_pos (mul_pos hc0 hτ)
      rw [one_div, ← div_eq_inv_mul, sub_pos, div_lt_iff₀ hDelta, one_mul]
      exact hSlt
    · change tau M ^ 2 = (sigma : ℝ) ^ 2 + (1 / delta) *
        (∫ bw, loss (tau M) (α M) bw ∂(lassoStateLaw (mu M)))
      rw [hintegral M (α M) hMp hc0.le, hcal, htauSq M]
      have hn : (M : ℝ) ≠ 0 := by exact_mod_cast hMp.ne'
      dsimp only [target]
      field_simp [hDelta.ne', hn]
      <;> ring
    · change α M * tau M * (1 - (1 / delta) * S M) = _
      rw [(hsel M hMp).1]
  · have hTD : Tendsto (fun M => lassoTDInfinity (mu M) (tau M) (α M)) atTop (𝓝 (eps * w)) := by
      apply hDlim.congr'
      filter_upwards [htail] with M hM
      exact (hsel M hM.1).2.symm
    have hTPP : Tendsto (fun M => lassoTPPInfinity eps (mu M) (tau M) (α M)) atTop (𝓝 w) := by
      have hh := hTD.div (tendsto_const_nhds (x := eps)) hEpsPos.ne'
      change Tendsto (fun M => lassoTPPInfinity eps (mu M) (tau M) (α M)) atTop
        (𝓝 (eps * w / eps)) at hh
      rwa [mul_comm eps w, mul_div_cancel_right₀ _ hEpsPos.ne'] at hh
    have hFDP : Tendsto (fun M => lassoFDPInfinity eps (mu M) (tau M) (α M)) atTop
        (𝓝 (lassoQStar delta eps w)) := by
      rw [show lassoQStar delta eps w = e * b t / (e * b t + eps * w) from hq]
      exact hFDlim.div (hFDlim.add hTD) hFDPden
    exact hTPP.prodMk_nhds hFDP
  /- @proof-region region.target-node.session.79fa05509d9b02fc end -/

end

end Statlib.Imported

