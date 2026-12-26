import Lean
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Vocabulary
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Base
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.ProvedNodes.Node_1429743153_2b7e6cf7_554ed42c
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.ProvedNodes.Node_3255167397_15c9e10b_991f1957

namespace PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped NNReal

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
theorem scalar_risk_chord_1be39291 : ∀ (alpha : ℝ) (hAlpha : 0 < alpha) (t : ℝ) (hT : 0 ≤ t),
    let gamma : Measure ℝ := gaussianReal 0 1
    let x : ℝ → ℝ := fun s => gamma.real {w : ℝ | alpha < |s + w|}
    let r : ℝ → ℝ := fun s =>
      ∫ w : ℝ, (lassoSoftThreshold alpha (s + w) - s) ^ 2 ∂gamma
    let b : ℝ := 2 * lassoPhi (-alpha)
    let limitRisk : ℝ := 1 + alpha ^ 2
    2 * lassoH alpha + (x t - b) / (1 - b) * (limitRisk - 2 * lassoH alpha) ≤ r t := by
  /- @proof-region region.target-node.session.831c0c957d1b3109 begin -/
  intro alpha hAlpha t hT gamma x r b limitRisk
  obtain ⟨_, _, hX, hR, hD, hMono, _, hZero, _, hb, hLim⟩ :=
    scalar_shift_profiles_15c9e10b alpha hAlpha
  have hx0 : x 0 = b := congrArg Prod.fst hZero
  have hr0 : r 0 = 2 * lassoH alpha := congrArg Prod.snd hZero
  change 2 * lassoH alpha + (x t - b) / (1 - b) * (limitRisk - 2 * lassoH alpha) ≤ r t
  rcases hT.eq_or_lt with ht | ht
  · rw [← ht, hx0, hr0]
    simp
  let X : ℝ → ℝ := fun s => lassoPhiDensity (alpha - s) - lassoPhiDensity (-alpha - s)
  let R : ℝ → ℝ := fun s => 2 * s * (lassoPhi (alpha - s) - lassoPhi (-alpha - s))
  have dx (s : ℝ) : HasDerivAt x (X s) s := (hD s).2.1
  have dr (s : ℝ) : HasDerivAt r (R s) s := (hD s).2.2
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
  have hDensity (z : ℝ) : lassoPhiDensity z = c * Real.exp (-z ^ 2 / 2) := by
    simp [lassoPhiDensity, gaussianPDFReal_def, c]
  have hShift (s z : ℝ) : lassoPhiDensity (z - s) =
      c * Real.exp (-s ^ 2 / 2) * (Real.exp (-z ^ 2 / 2) * Real.exp (s * z)) := by
    rw [hDensity, show -(z - s) ^ 2 / 2 = -s ^ 2 / 2 + (-z ^ 2 / 2 + s * z) by ring,
      Real.exp_add, Real.exp_add]
    ring
  have hXform (s : ℝ) : X s =
      c * Real.exp (-s ^ 2 / 2) * Real.exp (-alpha ^ 2 / 2) * (2 * Real.sinh (s * alpha)) := by
    dsimp [X]
    rw [hShift, hShift, Real.sinh_eq]
    rw [show (-alpha) ^ 2 = alpha ^ 2 by ring, show s * -alpha = -(s * alpha) by ring]
    ring
  have hPos (s : ℝ) (hs : 0 < s) : 0 < X s := by
    rw [hXform]
    exact mul_pos (mul_pos (mul_pos hc (by positivity)) (by positivity))
      (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (mul_pos hs hAlpha)))
  let f : ℝ → ℝ := fun z => Real.exp (-z ^ 2 / 2)
  let w : ℝ → ℝ → ℝ := fun s z => Real.cosh (s * z)
  let I : (ℝ → ℝ) → ℝ := fun g => ∫ z in (0 : ℝ)..alpha, g z
  have hf : Continuous f := by unfold f; fun_prop
  have hw (s : ℝ) : Continuous (w s) := by unfold w; fun_prop
  have hDpos (s : ℝ) : 0 < I (w s) :=
    intervalIntegral.integral_pos hAlpha (hw s).continuousOn
      (fun z _ => (Real.cosh_pos (s * z)).le)
      ⟨0, ⟨le_rfl, hAlpha.le⟩, Real.cosh_pos _⟩
  have hIntS (s : ℝ) : s * I (w s) = Real.sinh (s * alpha) := by
    dsimp [I]
    rw [← intervalIntegral.integral_const_mul]
    have hds (z : ℝ) : HasDerivAt (fun y : ℝ => Real.sinh (s * y)) (s * w s z) z := by
      simpa [w, Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sinh (s * z)).comp z ((hasDerivAt_id z).const_mul s)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hds z)
      ((continuous_const.mul (hw s)).intervalIntegrable _ _)]
    simp [Real.sinh_zero]
  have hRform (s : ℝ) : R s = 2 * s * (c * Real.exp (-s ^ 2 / 2) * (2 * I (fun z => f z * w s z))) := by
    change 2 * s * (lassoPhi (alpha - s) - lassoPhi (-alpha - s)) = _
    rw [gaussian_tail_calculus_2b7e6cf7.2.2.2.2.2.2.2.2.2.2 _ _ (by linarith)]
    have htrans : (∫ z in -alpha..alpha, lassoPhiDensity (z - s)) =
        ∫ z in (-alpha - s)..(alpha - s), lassoPhiDensity z :=
      intervalIntegral.integral_comp_add_right lassoPhiDensity (-s)
    rw [← htrans]
    have hsplit : (∫ z in -alpha..alpha, lassoPhiDensity (z - s)) =
        (∫ z in (0 : ℝ)..alpha, lassoPhiDensity (-z - s)) + I (fun z => lassoPhiDensity (z - s)) := by
      have hcont : Continuous (fun z => lassoPhiDensity (z - s)) := by simp only [hShift]; fun_prop
      rw [show (∫ z in (0 : ℝ)..alpha, lassoPhiDensity (-z - s)) =
          ∫ z in -alpha..(0 : ℝ), lassoPhiDensity (z - s) by
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg (a := (0 : ℝ))
          (b := alpha) (fun z => lassoPhiDensity (z - s))]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    rw [hsplit]
    congr 1
    calc
      _ = ∫ z in (0 : ℝ)..alpha, (lassoPhiDensity (-z - s) + lassoPhiDensity (z - s)) := by
        have hcont₁ : Continuous (fun z => lassoPhiDensity (-z - s)) := by simp only [hShift]; fun_prop
        have hcont₂ : Continuous (fun z => lassoPhiDensity (z - s)) := by simp only [hShift]; fun_prop
        exact (intervalIntegral.integral_add (hcont₁.intervalIntegrable _ _) (hcont₂.intervalIntegrable _ _)).symm
      _ = ∫ z in (0 : ℝ)..alpha, (c * Real.exp (-s ^ 2 / 2) * 2) * (f z * w s z) := by
        apply intervalIntegral.integral_congr
        intro z _
        dsimp only
        rw [hShift, hShift]
        dsimp [f, w]
        rw [Real.cosh_eq, show (-z)^2 = z^2 by ring, show s * -z = -(s * z) by ring]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, mul_assoc]
  have hNormal (s : ℝ) (hs : 0 < s) : R s / X s =
      (2 / Real.exp (-alpha ^ 2 / 2)) * (I (fun z => f z * w s z) / I (w s)) := by
    rw [hRform, hXform, ← hIntS]
    field_simp [hc.ne', hs.ne', (hDpos s).ne', (Real.exp_pos _).ne']
    <;> ring
  have hRatio (u v : ℝ) (hu : 0 < u) (huv : u < v) : R v / X v ≤ R u / X u := by
    rw [hNormal u hu, hNormal v (hu.trans huv)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_div_iff₀ (hDpos v) (hDpos u)).2
    have hwpos (s z : ℝ) : 0 < w s z := Real.cosh_pos _
    have hdw (s z : ℝ) : HasDerivAt (w s) (s * Real.sinh (s * z)) z := by
      simpa [w, Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cosh (s * z)).comp z ((hasDerivAt_id z).const_mul s)
    let k : ℝ → ℝ := fun z => w v z / w u z
    have hk (z : ℝ) : HasDerivAt k
        ((v * Real.sinh (v * z) * w u z - w v z * (u * Real.sinh (u * z))) / (w u z) ^ 2) z :=
      (hdw v z).div (hdw u z) (hwpos u z).ne'
    have hkm : MonotoneOn k (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (𝕜 := ℝ) (0 : ℝ))
        (fun z _ => (hk z).continuousAt.continuousWithinAt) (fun z _ => (hk z).hasDerivWithinAt)
      intro z hz
      have hz' : 0 ≤ z := interior_subset hz
      have hzv : 0 ≤ Real.sinh (v * z) := Real.sinh_nonneg_iff.mpr (mul_nonneg (hu.trans huv).le hz')
      have hbase : w v z * Real.sinh (u * z) ≤ Real.sinh (v * z) * w u z := by
        apply sub_nonneg.mp
        change 0 ≤ Real.sinh (v * z) * Real.cosh (u * z) - Real.cosh (v * z) * Real.sinh (u * z)
        rw [← Real.sinh_sub]
        exact Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right huv.le hz'))
      apply div_nonneg _ (sq_nonneg _)
      apply sub_nonneg.mpr
      calc
        w v z * (u * Real.sinh (u * z)) = u * (w v z * Real.sinh (u * z)) := by ring
        _ ≤ u * (Real.sinh (v * z) * w u z) := mul_le_mul_of_nonneg_left hbase hu.le
        _ ≤ v * (Real.sinh (v * z) * w u z) :=
          mul_le_mul_of_nonneg_right huv.le (mul_nonneg hzv (hwpos u z).le)
        _ = _ := by ring
    have hdet (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
        w v a * w u b ≤ w u a * w v b := by
      have h := (div_le_div_iff₀ (hwpos u a) (hwpos u b)).1
        (show w v a / w u a ≤ w v b / w u b from hkm ha (ha.trans hab) hab)
      simpa only [mul_comm (w v b) (w u a)] using h
    have hfm (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : f b ≤ f a := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul hab hab ha (ha.trans hab)
      nlinarith only [hm]
    let J : ℝ → ℝ → ℝ := fun a b =>
      (f a - f b) * (w u a * w v b - w v a * w u b)
    have hJ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ J a b := by
      rcases le_total a b with hab | hba
      · exact mul_nonneg (sub_nonneg.mpr (hfm a b ha hab)) (sub_nonneg.mpr (hdet a b ha hab))
      · have hd : w u a * w v b ≤ w v a * w u b := by
          rw [mul_comm (w u a), mul_comm (w v a)]
          exact hdet b a hb hba
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfm b a hb hba)) (sub_nonpos.mpr hd)
    have hPosInt : 0 ≤ I (fun a => I (J a)) :=
      intervalIntegral.integral_nonneg hAlpha.le fun a ha =>
        intervalIntegral.integral_nonneg hAlpha.le fun b hb => hJ a b ha.1 hb.1
    have hSub (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) :
        I (fun z => p z - q z) = I p - I q :=
      intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _)
    have hLin (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (d e : ℝ) :
        I (fun z => d * p z - e * q z) = d * I p - e * I q := by
      rw [hSub _ _ (continuous_const.mul hp) (continuous_const.mul hq)]
      exact congrArg₂ Sub.sub (intervalIntegral.integral_const_mul d p)
        (intervalIntegral.integral_const_mul e q)
    let F : ℝ → ℝ → ℝ := fun s z => f z * w s z
    have hF (s : ℝ) : Continuous (F s) := hf.mul (hw s)
    have hInner (a : ℝ) : I (J a) =
        (I (w v) * F u a - I (F v) * w u a) - (I (w u) * F v a - I (F u) * w v a) := by
      calc
        _ = I (fun z => (F u a * w v z - w u a * F v z) - (F v a * w u z - w v a * F u z)) := by
          apply congrArg I
          funext z
          dsimp [J, F]
          ring
        _ = _ := by
          rw [hSub _ _ ((continuous_const.mul (hw v)).sub (continuous_const.mul (hF v)))
            ((continuous_const.mul (hw u)).sub (continuous_const.mul (hF u))),
            hLin _ _ (hw v) (hF v), hLin _ _ (hw u) (hF u)]
          ring
    have hOuter : I (fun a => I (J a)) = 2 * (I (F u) * I (w v) - I (F v) * I (w u)) := by
      simp only [hInner]
      rw [hSub _ _ ((continuous_const.mul (hF u)).sub (continuous_const.mul (hw u)))
        ((continuous_const.mul (hF v)).sub (continuous_const.mul (hw v))),
        hLin _ _ (hF u) (hw u), hLin _ _ (hF v) (hw v)]
      ring
    rw [hOuter] at hPosInt
    change I (F v) * I (w u) ≤ I (F u) * I (w v)
    linarith only [hPosInt]
  have hSecant (a z : ℝ) (haz : a < z) (ha : 0 ≤ a) :
      ∃ c ∈ Set.Ioo a z, (r z - r a) / (x z - x a) = R c / X c := by
    obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope x X haz
      hX.continuous.continuousOn (fun s _ => dx s) r R
      hR.continuous.continuousOn (fun s _ => dr s)
    have hxc : 0 < X c := hPos c (ha.trans_lt hc.1)
    have hxa : 0 < x z - x a := sub_pos.mpr (hMono ha (ha.trans haz.le) haz)
    rw [mul_comm (x z - x a)] at he
    exact ⟨c, hc, (div_le_div_iff₀ hxa hxc).mpr he.le |>.antisymm
      ((div_le_div_iff₀ hxc hxa).mpr he.ge)⟩
  have hChord (T : ℝ) (hTt : t < T) :
      (x t - x 0) * (r T - r 0) ≤ (r t - r 0) * (x T - x 0) := by
    obtain ⟨u, hu, heu⟩ := hSecant 0 t ht le_rfl
    obtain ⟨v, hv, hev⟩ := hSecant t T hTt ht.le
    have hc := hRatio u v hu.1 (hu.2.trans hv.1)
    rw [← heu, ← hev] at hc
    have h₁ : 0 < x t - x 0 := sub_pos.mpr (hMono (show (0 : ℝ) ∈ Set.Ici 0 by change (0 : ℝ) ≤ 0; exact le_rfl) ht.le ht)
    have h₂ : 0 < x T - x t := sub_pos.mpr (hMono ht.le (ht.trans hTt).le hTt)
    have h := (div_le_div_iff₀ h₂ h₁).mp hc
    linarith only [h, show (x t - x 0) * (r T - r 0) - (r t - r 0) * (x T - x 0) =
      (r T - r t) * (x t - x 0) - (r t - r 0) * (x T - x t) by ring]
  have hXL : Filter.Tendsto x Filter.atTop (nhds (1 : ℝ)) :=
    (continuous_fst.tendsto ((1 : ℝ), limitRisk)).comp hLim
  have hRL : Filter.Tendsto r Filter.atTop (nhds limitRisk) :=
    (continuous_snd.tendsto ((1 : ℝ), limitRisk)).comp hLim
  have hEnd := le_of_tendsto_of_tendsto ((hRL.sub_const (r 0)).const_mul (x t - x 0))
    ((hXL.sub_const (x 0)).const_mul (r t - r 0))
    ((Filter.eventually_gt_atTop t).mono fun T hTt => hChord T hTt)
  rw [hx0, hr0] at hEnd
  have hb' : 0 < 1 - b := sub_pos.mpr hb
  rw [div_mul_eq_mul_div]
  have hh : (x t - b) * (limitRisk - 2 * lassoH alpha) / (1 - b) ≤ r t - 2 * lassoH alpha := by
    exact (div_le_iff₀ hb').2 hEnd
  linarith
  /- @proof-region region.target-node.session.831c0c957d1b3109 end -/

end

end Statlib.Imported

