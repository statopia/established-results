import Lean
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Vocabulary
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Base
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.ProvedNodes.Node_1969201982_b0c277c5_a7eb4a5c

namespace PaperProofTasks.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Statlib.Imported
open ProbabilityTheory
open scoped NNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem risk_maximal_root_branch_b137b180 : ∀ (delta : ℝ) (hDelta : 0 < delta),
    let eStar : ℝ := lassoEpsStar delta
    let roots : ℝ → Set ℝ := fun a => {t : ℝ | 0 < t ∧ lassoRisk a t = delta}
    let A : Set ℝ := {a : ℝ | 0 < a ∧ a < 1 ∧ (1 ≤ delta ∨ a ≤ eStar)}
    let T : ℝ → ℝ := fun a => sSup (roots a)
    (delta < 1 →
      0 < eStar ∧ eStar < 1 ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        (a < eStar → ∃ x y : ℝ, x < y ∧
          (∀ t : ℝ, t ∈ roots a ↔ t = x ∨ t = y)) ∧
        (a = eStar → ∃! t : ℝ, t ∈ roots a) ∧
        (eStar < a → roots a = ∅))) ∧
    (1 ≤ delta → ∀ a : ℝ, 0 < a → a < 1 → ∃! t : ℝ, t ∈ roots a) ∧
    (∀ a : ℝ, a ∈ A → IsGreatest (roots a) (T a)) ∧
    StrictAntiOn T A ∧
    ContinuousOn T A ∧
    Filter.Tendsto T (nhdsWithin (0 : ℝ) A) Filter.atTop ∧
    (∀ a : ℝ, a ∈ A → ∀ s : ℝ, T a < s → delta < lassoRisk a s) ∧
    (delta < 1 → delta = eStar + 2 * (1 - eStar) * lassoPhi (-(T eStar))) := by
  /- @proof-region region.target-node.session.95d4fe45383dcee1 begin -/
  classical
  intro delta hDelta eStar roots A T
  let P : ℝ → ℝ := fun t => lassoPhi (-t)
  let H : ℝ → ℝ := fun t => (1 + t ^ 2) * P t - t * lassoPhiDensity t
  obtain ⟨hP0, hH0, _, hHlim, hG⟩ := gaussian_tail_moment_calculus_b0c277c5
  change P 0 = _ at hP0
  change H 0 = _ at hH0
  change Filter.Tendsto H Filter.atTop (nhds (0 : ℝ)) at hHlim
  have hG' : ∀ t : ℝ, 0 ≤ t →
      0 < P t ∧ 0 < H t ∧ 0 < lassoPhiDensity t ∧
      HasDerivAt P (-lassoPhiDensity t) t ∧
      HasDerivAt H (2 * (t * P t - lassoPhiDensity t)) t ∧
      HasDerivAt (deriv H) (2 * P t) t := by
    intro t ht
    obtain ⟨_, hp, _, hh, hd, _, hp', hh', hh''⟩ := hG t ht
    exact ⟨hp, hh, hd, hp', hh', hh''⟩
  have hR : ∀ a t : ℝ, lassoRisk a t = 2 * (1 - a) * H t + a * (1 + t ^ 2) :=
    fun _ _ => rfl
  have hR0 (a : ℝ) : lassoRisk a 0 = 1 := by rw [hR, hH0]; ring
  have hLow (a t : ℝ) (ha : a ≤ 1) (ht : 0 ≤ t) :
      a * (1 + t ^ 2) ≤ lassoRisk a t := by
    rw [hR]
    have hn := mul_nonneg (show 0 ≤ 2 * (1 - a) by linarith) (hG' t ht).2.1.le
    linarith
  have hPanti : StrictAntiOn P (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ))
    · intro t ht
      exact (hG' t ht).2.2.2.1.continuousAt.continuousWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(hG' t ht').2.2.2.1.deriv]
      exact neg_neg_of_pos (hG' t ht').2.2.1
  have hParam (a b t : ℝ) (hab : a < b) (ht : 0 < t) :
      lassoRisk a t < lassoRisk b t := by
    have hp := hPanti (show (0 : ℝ) ∈ Set.Ici 0 from (le_refl (0 : ℝ))) ht.le ht
    rw [hP0] at hp
    have hd : 0 < 1 + t ^ 2 - 2 * H t := by
      change 0 < 1 + t ^ 2 - 2 * ((1 + t ^ 2) * P t - t * lassoPhiDensity t)
      have hh := mul_pos (show 0 < 1 + t ^ 2 by positivity) (show 0 < 1 - 2 * P t by linarith)
      have hd := mul_pos ht (hG' t ht.le).2.2.1
      nlinarith only [hh, hd]
    rw [hR, hR]
    nlinarith only [mul_pos (sub_pos.mpr hab) hd]
  let F : ℝ → ℝ → ℝ := fun a t => 2 * (1 - a) * deriv H t + 2 * a * t
  have hRd (a t : ℝ) (ht : 0 ≤ t) : HasDerivAt (lassoRisk a) (F a t) t := by
    have hh := (hG' t ht).2.2.2.2.1
    have h := (hh.const_mul (2 * (1 - a))).add
      (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)).const_mul a)
    convert h using 1
    dsimp only [F]
    rw [hh.deriv]
    dsimp only [id]
    ring
  have hFd (a t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (F a) (4 * (1 - a) * P t + 2 * a) t := by
    have h := (((hG' t ht).2.2.2.2.2).const_mul (2 * (1 - a))).add
      ((hasDerivAt_id t).const_mul (2 * a))
    convert h using 1
    ring
  have hFc (a : ℝ) : ContinuousOn (F a) (Set.Ici 0) := by
    intro t ht
    exact (hFd a t ht).continuousAt.continuousWithinAt
  have hRc (a : ℝ) : ContinuousOn (lassoRisk a) (Set.Ici 0) := by
    intro t ht
    exact (hRd a t ht).continuousAt.continuousWithinAt
  have hFmono (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : StrictMonoOn (F a) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) (hFc a)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hFd a t ht').deriv]
    nlinarith only [mul_pos (show 0 < 1 - a by linarith) (hG' t ht').1, ha]
  have hF0 (a : ℝ) (ha1 : a < 1) : F a 0 < 0 := by
    dsimp only [F]
    rw [(hG' 0 le_rfl).2.2.2.2.1.deriv]
    nlinarith only [mul_pos (show 0 < 1 - a by linarith) (hG' 0 le_rfl).2.2.1]
  have hFcont (a t : ℝ) (ht : 0 ≤ t) : ContinuousAt (fun b : ℝ => F b t) a := by
    dsimp only [F]
    fun_prop
  have hRcont (a t : ℝ) : ContinuousAt (fun b : ℝ => lassoRisk b t) a := by
    simp only [hR]
    fun_prop
  have hLarge (a s : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
      ∃ u : ℝ, s < u ∧ 0 < u ∧ delta < lassoRisk a u := by
    obtain ⟨u, hu⟩ := exists_gt (max (max s 1) (delta / a))
    have hs : s < u := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu
    have hu1 : 1 < u := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hu
    have hd := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right (max s 1) (delta / a)) hu)
    have hsq : u ≤ 1 + u ^ 2 := by nlinarith only [sq_nonneg (u - 1), hu1]
    exact ⟨u, hs, by linarith, lt_of_lt_of_le (by simpa [mul_comm] using hd)
      ((mul_le_mul_of_nonneg_left hsq ha.le).trans (hLow a u ha1 (by linarith)))⟩
  have hFpos (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : ∃ u : ℝ, 0 < u ∧ 0 < F a u := by
    let L : ℝ → ℝ := fun t => F a t - 2 * a * t
    have hLd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt L (4 * (1 - a) * P t) t := by
      convert (hFd a t ht).sub ((hasDerivAt_id t).const_mul (2 * a)) using 1
      ring
    have hLm : StrictMonoOn L (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
      · intro t ht
        exact (hLd t ht).continuousAt.continuousWithinAt
      · intro t ht
        have ht' : 0 ≤ t := interior_subset ht
        rw [(hLd t ht').deriv]
        exact mul_pos (by linarith) (hG' t ht').1
    obtain ⟨u, hu⟩ := exists_gt (max 0 (-F a 0 / (2 * a)))
    have hu0 := lt_of_le_of_lt (le_max_left _ _) hu
    have huF := (div_lt_iff₀ (show 0 < 2 * a by linarith)).mp
      (lt_of_le_of_lt (le_max_right (0 : ℝ) (-F a 0 / (2 * a))) hu)
    have hh := hLm (show (0 : ℝ) ∈ Set.Ici 0 from (le_refl (0 : ℝ))) hu0.le hu0
    change F a 0 - 2 * a * 0 < F a u - 2 * a * u at hh
    exact ⟨u, hu0, by linarith only [hh, huF]⟩
  have hFroot (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : ∃ m : ℝ, 0 < m ∧ F a m = 0 := by
    obtain ⟨u, hu, hf⟩ := hFpos a ha ha1
    obtain ⟨m, hm, he⟩ := intermediate_value_Icc hu.le
      ((hFc a).mono (fun _ hx => hx.1)) (show (0 : ℝ) ∈ Set.Icc (F a 0) (F a u) from
        ⟨(hF0 a ha1).le, hf.le⟩)
    have hm0 : 0 < m := lt_of_le_of_ne hm.1 (by
      intro h
      subst m
      exact (hF0 a ha1).ne he)
    exact ⟨m, hm0, he⟩
  let m : ℝ → ℝ := fun a => if h : 0 < a ∧ a < 1 then (hFroot a h.1 h.2).choose else 0
  have hm (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : 0 < m a ∧ F a (m a) = 0 := by
    simp only [m, dif_pos (And.intro ha ha1)]
    exact (hFroot a ha ha1).choose_spec
  have hRleft (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      StrictAntiOn (lassoRisk a) (Set.Icc 0 (m a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) (m a))
      ((hRc a).mono (fun _ ht => ht.1))
    intro t ht
    rw [interior_Icc] at ht
    rw [(hRd a t ht.1.le).deriv, ← (hm a ha ha1).2]
    exact hFmono a ha ha1 ht.1.le (hm a ha ha1).1.le ht.2
  have hRright (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      StrictMonoOn (lassoRisk a) (Set.Ici (m a)) := by
    have hsub : Set.Ici (m a) ⊆ Set.Ici (0 : ℝ) :=
      fun _ ht => (hm a ha ha1).1.le.trans ht
    apply strictMonoOn_of_deriv_pos (convex_Ici (m a)) ((hRc a).mono hsub)
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 ≤ t := (hm a ha ha1).1.le.trans ht.le
    rw [(hRd a t ht0).deriv, ← (hm a ha ha1).2]
    exact hFmono a ha ha1 (hm a ha ha1).1.le ht0 ht
  let v : ℝ → ℝ := fun a => lassoRisk a (m a)
  have hvmin (a t : ℝ) (ha : 0 < a) (ha1 : a < 1) (ht : 0 ≤ t) :
      v a ≤ lassoRisk a t := by
    rcases le_total t (m a) with hl | hr
    · exact (hRleft a ha ha1).antitoneOn ⟨ht, hl⟩ ⟨(hm a ha ha1).1.le, le_rfl⟩ hl
    · exact (hRright a ha ha1).monotoneOn (show m a ∈ Set.Ici (m a) from le_refl (m a)) hr hr
  have hvlt (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : v a < 1 := by
    rw [← hR0 a]
    exact hRleft a ha ha1 ⟨le_rfl, (hm a ha ha1).1.le⟩ ⟨(hm a ha ha1).1.le, le_rfl⟩
      (hm a ha ha1).1
  have hvmono : StrictMonoOn v (Set.Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    exact (hvmin a (m b) ha.1 ha.2 (hm b hb.1 hb.2).1.le).trans_lt
      (hParam a b (m b) hab (hm b hb.1 hb.2).1)
  have hmcont : ContinuousOn m (Set.Ioo (0 : ℝ) 1) := by
    intro a ha
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hm0 := (hm a ha.1 ha.2).1
    let d : ℝ := min (ε / 2) (m a / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hde : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have hdl : 0 ≤ m a - d := by
      have hh : d ≤ m a / 2 := min_le_right _ _
      linarith
    have hdu : 0 ≤ m a + d := by linarith
    have hl : F a (m a - d) < 0 := by
      rw [← (hm a ha.1 ha.2).2]
      exact hFmono a ha.1 ha.2 hdl hm0.le (by linarith)
    have hu : 0 < F a (m a + d) := by
      rw [← (hm a ha.1 ha.2).2]
      exact hFmono a ha.1 ha.2 hm0.le hdu (by linarith)
    have el := (hFcont a (m a - d) hdl).eventually_lt continuousAt_const hl
    have eu := continuousAt_const.eventually_lt (hFcont a (m a + d) hdu) hu
    filter_upwards [self_mem_nhdsWithin (a := a) (s := Set.Ioo (0 : ℝ) 1),
      el.filter_mono nhdsWithin_le_nhds, eu.filter_mono nhdsWithin_le_nhds] with b hb hbl hbu
    have hb0 : 0 < b := hb.1
    have hb1 : b < 1 := hb.2
    have hbm := hm b hb0 hb1
    have hl' : m a - d < m b := by
      by_contra! hn
      have hh := (hFmono b hb0 hb1).monotoneOn hbm.1.le hdl hn
      linarith only [hh, hbm.2, hbl]
    have hu' : m b < m a + d := by
      by_contra! hn
      have hh := (hFmono b hb0 hb1).monotoneOn hdu hbm.1.le hn
      linarith only [hh, hbm.2, hbu]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hvcont : ContinuousOn v (Set.Ioo (0 : ℝ) 1) := by
    intro a ha
    have hc : ContinuousWithinAt (fun b => H (m b)) (Set.Ioo (0 : ℝ) 1) a :=
      ((hG' (m a) (hm a ha.1 ha.2).1.le).2.2.2.2.1.continuousAt).comp_continuousWithinAt (hmcont a ha)
    change ContinuousWithinAt (fun b => 2 * (1 - b) * H (m b) + b * (1 + m b ^ 2)) _ a
    have hi : ContinuousWithinAt (fun b : ℝ => b) (Set.Ioo (0 : ℝ) 1) a := continuousWithinAt_id
    have h₁ : ContinuousWithinAt (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) a := continuousWithinAt_const
    have h₂ : ContinuousWithinAt (fun _ : ℝ => (2 : ℝ)) (Set.Ioo (0 : ℝ) 1) a := continuousWithinAt_const
    exact ((h₂.mul (h₁.sub hi)).mul hc).add (hi.mul (h₁.add ((hmcont a ha).pow 2)))
  have hSmall : ∀ s : ℝ, ∃ t : ℝ, s < t ∧ 0 < t ∧ 2 * H t < delta := by
    intro s
    have h := (Metric.tendsto_nhds.mp hHlim) (delta / 2) (by linarith)
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp h
    obtain ⟨t, ht⟩ := exists_gt (max (max s 0) b)
    have ht0 := lt_of_le_of_lt (le_trans (le_max_right s (0 : ℝ)) (le_max_left _ _)) ht
    have hs := lt_of_le_of_lt (le_trans (le_max_left s (0 : ℝ)) (le_max_left _ _)) ht
    have ht' := hb t ((le_max_right (max s 0) b).trans ht.le)
    rw [Real.dist_eq, sub_zero, abs_lt] at ht'
    exact ⟨t, hs, ht0, by linarith [ht'.2]⟩
  have hThreshold (hδ : delta < 1) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ v c = delta := by
    let b : ℝ := (delta + 1) / 2
    have hb : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
    have hvb : delta < v b := by
      have hl := hLow b (m b) hb.2.le (hm b hb.1 hb.2).1.le
      change delta < lassoRisk b (m b)
      nlinarith only [hl, mul_nonneg hb.1.le (sq_nonneg (m b)), show delta < b by dsimp [b]; linarith]
    obtain ⟨t, _, ht, htH⟩ := hSmall 0
    have hr0 : lassoRisk 0 t < delta := by rw [hR]; linarith
    have he := (hRcont 0 t).eventually_lt continuousAt_const hr0
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
    let a : ℝ := min r b / 2
    have ha : 0 < a := by dsimp [a]; linarith only [lt_min hr hb.1]
    have hab : a < b := by dsimp [a]; linarith only [min_le_right r b, hb.1]
    have ha1 := hab.trans hb.2
    have hRa : lassoRisk a t < delta := by
      apply hball
      change dist a 0 < r
      rw [Real.dist_eq, sub_zero, abs_of_pos ha]
      dsimp [a]
      linarith only [min_le_left r b, hr]
    obtain ⟨c, hc, heq⟩ := intermediate_value_Icc hab.le
      (hvcont.mono (fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb.2⟩))
      (show delta ∈ Set.Icc (v a) (v b) from ⟨(hvmin a t ha ha1 ht.le).trans hRa.le, hvb.le⟩)
    exact ⟨c, ha.trans_le hc.1, hc.2.trans_lt hb.2, heq⟩
  have hRightRoot (a s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hs : m a ≤ s)
      (hr : lassoRisk a s ≤ delta) : ∃ y : ℝ, s ≤ y ∧ y ∈ roots a := by
    obtain ⟨u, hsu, _, hu⟩ := hLarge a s ha ha1.le
    have hs0 : 0 ≤ s := (hm a ha ha1).1.le.trans hs
    obtain ⟨y, hy, hyR⟩ := intermediate_value_Icc hsu.le
      ((hRc a).mono (fun _ hx => hs0.trans hx.1)) (show delta ∈ Set.Icc (lassoRisk a s) (lassoRisk a u) from
        ⟨hr, hu.le⟩)
    exact ⟨y, hy.1, (hm a ha ha1).1.trans_le (hs.trans hy.1), hyR⟩
  have hGreat (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (hv : v a ≤ delta) :
      IsGreatest (roots a) (T a) ∧ m a ≤ T a := by
    obtain ⟨y, hy, hyR⟩ := hRightRoot a (m a) ha ha1 le_rfl hv
    have hg : IsGreatest (roots a) y := by
      refine ⟨hyR, ?_⟩
      intro t ht
      change t ≤ y
      by_contra! hyt
      have hh := hRright a ha ha1 hy (hy.trans hyt.le) hyt
      exact hh.not_ge (show lassoRisk a t ≤ lassoRisk a y from by rw [ht.2, hyR.2])
    have hTy : T a = y := hg.csSup_eq
    rw [hTy]
    exact ⟨hg, hy⟩
  have hTwo (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (hv : v a < delta) (hδ : delta < 1) :
      ∃ x y : ℝ, x < y ∧ (∀ t : ℝ, t ∈ roots a ↔ t = x ∨ t = y) := by
    have hm0 := (hm a ha ha1).1
    obtain ⟨x, hx, hxR⟩ := intermediate_value_Icc' hm0.le
      ((hRc a).mono (fun _ ht => ht.1))
      (show delta ∈ Set.Icc (lassoRisk a (m a)) (lassoRisk a 0) from ⟨hv.le, (hR0 a).symm ▸ hδ.le⟩)
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (by
      intro h
      subst x
      exact hδ.ne (hxR.symm.trans (hR0 a)))
    have hx' : x < m a := lt_of_le_of_ne hx.2 (by
      intro h
      subst x
      exact hv.ne hxR)
    obtain ⟨y, hy, hyR⟩ := hRightRoot a (m a) ha ha1 le_rfl hv.le
    refine ⟨x, y, hx'.trans_le hy, fun t => ⟨?_, ?_⟩⟩
    · intro ht
      rcases le_total t (m a) with hl | hr
      · exact Or.inl ((hRleft a ha ha1).injOn ⟨ht.1.le, hl⟩ hx (ht.2.trans hxR.symm))
      · exact Or.inr ((hRright a ha ha1).injOn hr hy (ht.2.trans hyR.2.symm))
    · rintro (rfl | rfl)
      · exact ⟨hx0, hxR⟩
      · exact hyR
  have hOne (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (hv : v a = delta) :
      ∃! t : ℝ, t ∈ roots a := by
    have hm0 := (hm a ha ha1).1
    refine ⟨m a, ⟨hm0, hv⟩, ?_⟩
    intro t ht
    rcases le_total t (m a) with hl | hr
    · exact (hRleft a ha ha1).injOn ⟨ht.1.le, hl⟩ ⟨hm0.le, le_rfl⟩ (ht.2.trans hv.symm)
    · exact (hRright a ha ha1).injOn hr (show m a ∈ Set.Ici (m a) from le_refl (m a)) (ht.2.trans hv.symm)
  have hNone (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (hv : delta < v a) : roots a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact hv.not_ge ((hvmin a t ha ha1 ht.1.le).trans_eq ht.2)
  have hThresh (hδ : delta < 1) : 0 < eStar ∧ eStar < 1 ∧ v eStar = delta := by
    obtain ⟨c, hc0, hc1, hcv⟩ := hThreshold hδ
    have he : {a : ℝ | 0 < a ∧ a < 1 ∧ (∃! t : ℝ, t ∈ roots a)} = {c} := by
      ext a
      constructor
      · rintro ⟨ha, ha1, h⟩
        change a = c
        rcases lt_trichotomy a c with hl | rfl | hr
        · have hv := hvmono (show a ∈ Set.Ioo (0 : ℝ) 1 from ⟨ha, ha1⟩)
            (show c ∈ Set.Ioo (0 : ℝ) 1 from ⟨hc0, hc1⟩) hl
          obtain ⟨x, y, hxy, hxyR⟩ := hTwo a ha ha1 (hv.trans_eq hcv) hδ
          obtain ⟨z, _, hz⟩ := h
          exact False.elim (hxy.ne ((hz x ((hxyR x).mpr (Or.inl rfl))).trans
            (hz y ((hxyR y).mpr (Or.inr rfl))).symm))
        · rfl
        · have hv := hvmono (show c ∈ Set.Ioo (0 : ℝ) 1 from ⟨hc0, hc1⟩)
            (show a ∈ Set.Ioo (0 : ℝ) 1 from ⟨ha, ha1⟩) hr
          obtain ⟨z, hz, _⟩ := h
          rw [hNone a ha ha1 (hcv.symm.trans_lt hv)] at hz
          exact False.elim hz
      · intro ha
        change a = c at ha
        subst a
        exact ⟨hc0, hc1, hOne c hc0 hc1 hcv⟩
    have hec : eStar = c := by
      change sSup {a : ℝ | 0 < a ∧ a < 1 ∧ (∃! t : ℝ, t ∈ roots a)} = c
      rw [he, csSup_singleton]
    rw [hec]
    exact ⟨hc0, hc1, hcv⟩
  have hCases (hδ : delta < 1) :
      0 < eStar ∧ eStar < 1 ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        (a < eStar → ∃ x y : ℝ, x < y ∧ (∀ t : ℝ, t ∈ roots a ↔ t = x ∨ t = y)) ∧
        (a = eStar → ∃! t : ℝ, t ∈ roots a) ∧ (eStar < a → roots a = ∅)) := by
    obtain ⟨he0, he1, hev⟩ := hThresh hδ
    refine ⟨he0, he1, fun a ha ha1 => ⟨?_, ?_, ?_⟩⟩
    · intro h
      exact hTwo a ha ha1 ((hvmono ⟨ha, ha1⟩ ⟨he0, he1⟩ h).trans_eq hev) hδ
    · rintro rfl
      exact hOne eStar he0 he1 hev
    · intro h
      exact hNone a ha ha1 (hev.symm.trans_lt (hvmono ⟨he0, he1⟩ ⟨ha, ha1⟩ h))
  have hHigh (hδ : 1 ≤ delta) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      ∃! t : ℝ, t ∈ roots a := by
    obtain ⟨hg, hmT⟩ := hGreat a ha ha1 ((hvlt a ha ha1).le.trans hδ)
    refine ⟨T a, hg.1, ?_⟩
    intro t ht
    have ht' : m a ≤ t := by
      by_contra! hlt
      have hh := hRleft a ha ha1 ⟨le_rfl, (hm a ha ha1).1.le⟩ ⟨ht.1.le, hlt.le⟩ ht.1
      rw [hR0, ht.2] at hh
      exact hh.not_ge hδ
    exact (hRright a ha ha1).injOn ht' hmT (ht.2.trans hg.1.2.symm)
  have hAd (a : ℝ) (ha : a ∈ A) : IsGreatest (roots a) (T a) ∧ m a ≤ T a := by
    apply hGreat a ha.1 ha.2.1
    rcases ha.2.2 with hδ | hae
    · exact (hvlt a ha.1 ha.2.1).le.trans hδ
    · by_cases hδ : delta < 1
      · obtain ⟨he0, he1, hev⟩ := hThresh hδ
        exact ((hvmono.monotoneOn (show a ∈ Set.Ioo (0 : ℝ) 1 from ⟨ha.1, ha.2.1⟩)
          (show eStar ∈ Set.Ioo (0 : ℝ) 1 from ⟨he0, he1⟩) hae)).trans_eq hev
      · exact (hvlt a ha.1 ha.2.1).le.trans (le_of_not_gt hδ)
  have hAfter (a : ℝ) (ha : a ∈ A) (s : ℝ) (hs : T a < s) : delta < lassoRisk a s := by
    obtain ⟨hg, hmT⟩ := hAd a ha
    exact hg.1.2 ▸ hRright a ha.1 ha.2.1 hmT (hmT.trans hs.le) hs
  have hBelow (a : ℝ) (ha : a ∈ A) (s : ℝ) (hs : lassoRisk a s < delta) : s < T a := by
    by_contra! hn
    have hh := (hRright a ha.1 ha.2.1).monotoneOn (hAd a ha).2 ((hAd a ha).2.trans hn) hn
    exact hs.not_ge ((hAd a ha).1.1.2.symm.trans_le hh)
  have hAnti : StrictAntiOn T A := by
    intro a ha b hb hab
    have ht := (hAd b hb).1.1
    exact hBelow a ha (T b) ((hParam a b (T b) hab ht.1).trans_eq ht.2)
  have hLimit : Filter.Tendsto T (nhdsWithin (0 : ℝ) A) Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro s
    obtain ⟨t, hst, _, ht⟩ := hSmall s
    have h0 : lassoRisk 0 t < delta := by rw [hR]; linarith
    have he := (hRcont 0 t).eventually_lt continuousAt_const h0
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := A),
      he.filter_mono nhdsWithin_le_nhds] with a ha hr
    exact hst.le.trans (hBelow a ha t hr).le
  have hCritical (hδ : delta < 1) : T eStar = m eStar := by
    obtain ⟨he0, he1, hv⟩ := hThresh hδ
    have hea : eStar ∈ A := ⟨he0, he1, Or.inr le_rfl⟩
    obtain ⟨z, _, hz⟩ := hOne eStar he0 he1 hv
    exact (hz (T eStar) (hAd eStar hea).1.1).trans
      (hz (m eStar) ⟨(hm eStar he0 he1).1, hv⟩).symm
  have hCont : ContinuousOn T A := by
    intro a ha
    have hda : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.1⟩
    obtain ⟨hg, hma⟩ := hAd a ha
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let u : ℝ := T a + ε / 2
    have hu : T a < u := by dsimp [u]; linarith
    have hmu : m a < u := hma.trans_lt hu
    have hmr : ∀ᶠ b in nhdsWithin a A, m b < u := by
      have hm' := (hmcont a hda).mono (show A ⊆ Set.Ioo (0 : ℝ) 1 from fun b hb => ⟨hb.1, hb.2.1⟩)
      have he := (Metric.tendsto_nhds.mp hm') (u - m a) (sub_pos.mpr hmu)
      filter_upwards [he] with b hb
      rw [Real.dist_eq, abs_lt] at hb
      linarith only [hb.2]
    have hur := continuousAt_const.eventually_lt (hRcont a u) (hAfter a ha u hu)
    have hupper : ∀ᶠ b in nhdsWithin a A, T b < T a + ε := by
      filter_upwards [self_mem_nhdsWithin (a := a) (s := A), hmr,
        hur.filter_mono nhdsWithin_le_nhds] with b hb hbm hbr
      have hbT : T b < u := by
        by_contra! hn
        have hh := (hRright b hb.1 hb.2.1).monotoneOn hbm.le (hAd b hb).2 hn
        exact (show delta < lassoRisk b u from hbr).not_ge (hh.trans_eq (hAd b hb).1.1.2)
      dsimp [u] at hbT
      linarith only [hbT, hε]
    have hlower : ∀ᶠ b in nhdsWithin a A, T a - ε < T b := by
      by_cases h : m a < T a
      · let l : ℝ := max (m a) (T a - ε / 2)
        have hlt : l < T a := max_lt h (by linarith)
        have hlR : lassoRisk a l < delta :=
          (hRright a ha.1 ha.2.1 (show m a ≤ l from le_max_left (m a) (T a - ε / 2)) hma hlt).trans_eq hg.1.2
        have hl := (hRcont a l).eventually_lt continuousAt_const hlR
        filter_upwards [self_mem_nhdsWithin (a := a) (s := A),
          hl.filter_mono nhdsWithin_le_nhds] with b hb hbl
        have hlb := hBelow b hb l hbl
        have hle : T a - ε / 2 ≤ l := le_max_right _ _
        linarith only [hlb, hle, hε]
      · have heq : m a = T a := hma.antisymm (le_of_not_gt h)
        have hv : v a = delta := by change lassoRisk a (m a) = delta; rw [heq]; exact hg.1.2
        have hδ : delta < 1 := hv ▸ hvlt a ha.1 ha.2.1
        obtain ⟨he0, he1, hev⟩ := hThresh hδ
        have hae := hvmono.injOn hda (show eStar ∈ Set.Ioo (0 : ℝ) 1 from ⟨he0, he1⟩)
          (hv.trans hev.symm)
        filter_upwards [self_mem_nhdsWithin (a := a) (s := A)] with b hb
        have hba : b ≤ a := by
          rw [hae]
          exact hb.2.2.resolve_left hδ.not_ge
        exact (by linarith : T a - ε < T a).trans_le (hAnti.antitoneOn hb ha hba)
    filter_upwards [hlower, hupper] with b hbl hbu
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hId (hδ : delta < 1) : delta = eStar + 2 * (1 - eStar) * lassoPhi (-(T eStar)) := by
    obtain ⟨he0, he1, hv⟩ := hThresh hδ
    rw [hCritical hδ]
    let t := m eStar
    change delta = eStar + 2 * (1 - eStar) * P t
    have hzero : F eStar t = 0 := (hm eStar he0 he1).2
    dsimp only [F] at hzero
    rw [(hG' t (hm eStar he0 he1).1.le).2.2.2.2.1.deriv] at hzero
    change lassoRisk eStar t = delta at hv
    rw [hR] at hv
    change 2 * (1 - eStar) * ((1+t^2) * P t - t * lassoPhiDensity t) + eStar * (1+t^2) = delta at hv
    linear_combination -hv + (t / 2) * hzero
  exact ⟨hCases, hHigh, fun a ha => (hAd a ha).1, hAnti, hCont, hLimit, hAfter, hId⟩
  /- @proof-region region.target-node.session.95d4fe45383dcee1 end -/

end

end Statlib.Imported

