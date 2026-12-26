import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_3748574993_fe0828bf_c31fb0d5
open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem local_window_calculus_473f0547 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAC : ν ≪ (volume : Measure ℝ))
    (S : Set ℝ) (hSupport : S = ν.support) (hInterval : S.OrdConnected)
    (F f : ℝ → ℝ) (hCDF : F = fun t : ℝ => cdf ν t)
    (xLimit : ℝ) (hxLimit : xLimit ∈ S) (p : ℕ) (hp : 1 ≤ p)
    (hSmooth : ContDiffWithinAt ℝ (↑(p + 1) : WithTop ℕ∞) F S xLimit)
    (hDensityAt : f xLimit = derivWithin F S xLimit)
    (hDensityPos : 0 < f xLimit)
    (h xEval : ℕ → ℝ) (hhPos : ∀ n : ℕ, 0 < h n)
    (hhZero : Tendsto h atTop (𝓝 0))
    (hRegime : lpDensityEvaluationRegime S h xEval xLimit)
    (hEvalMem : ∀ᶠ n : ℕ in atTop, xEval n ∈ S)
    (hDensityEval : ∀ᶠ n : ℕ in atTop, f (xEval n) = derivWithin F S (xEval n)),
    let y := fun (n : ℕ) (u : ℝ) => xEval n + h n * u
    let fn := fun n : ℕ => f (xEval n)
    let D := fun j : ℕ => iteratedDerivWithin j F S
    Tendsto xEval atTop (𝓝 xLimit) ∧
    ∃ (d b lo hi : ℝ) (g : ℝ → ℝ),
      let J := Set.Icc d b
      let I := Set.Icc lo hi
      d < b ∧ J ⊆ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ J ∧
      lo < hi ∧ I ⊆ S ∧ xLimit ∈ I ∧
      ContinuousOn g I ∧ Set.EqOn g (derivWithin F I) I ∧
      (∃ M : ℝ, ∀ t : ℝ, t ∈ I → 0 ≤ g t ∧ g t ≤ M) ∧
      ν.restrict I = (volume.restrict I).withDensity (fun t : ℝ => ENNReal.ofReal (g t)) ∧
      (∀ᶠ n : ℕ in atTop,
        J = Set.Icc (-1 : ℝ) 1 ∩ lpDensityRegion S (xEval n) (h n) ∧
        (fun u : ℝ => y n u) '' J ⊆ I ∧ g (xEval n) = fn n) ∧
      Tendsto fn atTop (𝓝 (f xLimit)) ∧
      (xLimit ∈ interior S → J = Set.Icc (-1 : ℝ) 1) ∧
      (IsLeast S xLimit → ∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 →
        (∀ᶠ n : ℕ in atTop, xEval n = xLimit + c * h n) → J = Set.Icc (-c) 1) ∧
      (IsGreatest S xLimit → ∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 →
        (∀ᶠ n : ℕ in atTop, xEval n = xLimit - c * h n) → J = Set.Icc (-1 : ℝ) c) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
        ∀ j : ℕ, j ≤ p + 1 → |D j (xEval n)| ≤ M) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u ∈ J →
        |g (y n u) - fn n| ≤ C * h n ∧
        |F (y n u) - F (xEval n) - h n * fn n * u| ≤ C * h n ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u ∈ J →
        |F (y n u) -
          (∑ j ∈ Finset.range (p + 1),
            D j (xEval n) * (h n * u) ^ j / (Nat.factorial j : ℝ)) -
          h n ^ (p + 1) * D (p + 1) (xEval n) * u ^ (p + 1) /
            (Nat.factorial (p + 1) : ℝ)| ≤ ε * h n ^ (p + 1)) ∧
      ((IsLeast S xLimit ∨ IsGreatest S xLimit) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u ∈ J →
          |F (y n u) * (1 - F (y n u))| ≤ C * h n) ∧
      (∀ᶠ n : ℕ in atTop, ∀ H : ℝ → ℝ, Measurable H →
        (∃ M : ℝ, ∀ u : ℝ, |H u| ≤ M) → Function.support H ⊆ Set.Icc (-1 : ℝ) 1 →
        (∫ t, H ((t - xEval n) / h n) ∂ν) = h n * ∫ u in J, H u * g (y n u)) := by
  /- @proof-region region.target-node.session.37a8a55b2100d607 begin -/
  intro ν _ hAC S hSupport hInterval F f hCDF xLimit hxLimit p hp hSmooth
    hDensityAt hDensityPos h hEval hhPos hhZero hRegime hEvalMem hDensityEval
  dsimp only
  have hx : Tendsto hEval atTop (𝓝 xLimit) := by
    rcases hRegime with he | ⟨_, c, _, he⟩ | ⟨_, c, _, he⟩
    · exact tendsto_const_nhds.congr' (he.mono fun n hn => hn.symm)
    · have ht : Tendsto (fun n => xLimit + c * h n) atTop (𝓝 xLimit) := by
        simpa using (tendsto_const_nhds (x := xLimit)).add
          ((tendsto_const_nhds (x := c)).mul hhZero)
      exact ht.congr' (he.mono fun n hn => hn.symm)
    · have ht : Tendsto (fun n => xLimit - c * h n) atTop (𝓝 xLimit) := by
        simpa using (tendsto_const_nhds (x := xLimit)).sub
          ((tendsto_const_nhds (x := c)).mul hhZero)
      exact ht.congr' (he.mono fun n hn => hn.symm)
  refine ⟨hx, ?_⟩
  have hClosed : IsClosed S := hSupport ▸ Measure.isClosed_support
  have hConull : ν Sᶜ = 0 := hSupport ▸ Measure.measure_compl_support
  have hNontriv : ∃ t ∈ S, t ≠ xLimit := by
    by_contra! he
    have hs : S = {xLimit} := by
      ext t
      exact ⟨fun ht => by simpa using he t ht, fun ht => by simpa using (show t = xLimit → t ∈ S from fun e => e ▸ hxLimit) (by simpa using ht)⟩
    have hnull : ν S = 0 := by
      rw [hs]
      exact hAC (by simp)
    have hu : ν (Set.univ : Set ℝ) = 0 := by
      have hd : Disjoint S Sᶜ := Set.disjoint_left.mpr fun t ht hc => hc ht
      rw [← Set.union_compl_self S, measure_union hd hClosed.measurableSet.compl,
        hnull, hConull, add_zero]
    simp at hu
  have hFin : (↑(p + 1) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by
    exact_mod_cast (ENat.coe_lt_top (p + 1)).ne
  obtain ⟨U, hU, -, hFU⟩ := hSmooth.contDiffOn (m := (↑(p + 1) : WithTop ℕ∞)) le_rfl
    (fun he => (hFin he).elim)
  rw [Set.insert_eq_of_mem hxLimit] at hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  let T := Set.Icc (xLimit - δ / 2) (xLimit + δ / 2) ∩ S
  have hxT : xLimit ∈ T := ⟨⟨by linarith, by linarith⟩, hxLimit⟩
  have hTc : IsCompact T := CompactIccSpace.isCompact_Icc.inter_right hClosed
  obtain ⟨lo, hlo⟩ := hTc.exists_isLeast ⟨xLimit, hxT⟩
  obtain ⟨hi, hhi⟩ := hTc.exists_isGreatest ⟨xLimit, hxT⟩
  let I := Set.Icc lo hi
  have hIT : I = T := by
    ext t
    exact ⟨fun ht => ⟨⟨hlo.1.1.1.trans ht.1, ht.2.trans hhi.1.1.2⟩,
      hInterval.out hlo.1.2 hhi.1.2 ht⟩, fun ht => ⟨hlo.2 ht, hhi.2 ht⟩⟩
  have hIS : I ⊆ S := fun t ht => (hIT ▸ ht).2
  have hxI : xLimit ∈ I := hIT.symm ▸ hxT
  have hIlt : lo < hi := by
    obtain ⟨t, ht, htx⟩ := hNontriv
    let r : ℝ := min 1 (δ / (2 * |t - xLimit|))
    have habs : 0 < |t - xLimit| := abs_pos.mpr (sub_ne_zero.mpr htx)
    have hr : 0 < r := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hr1 : r ≤ 1 := min_le_left _ _
    have hrδ : r * |t - xLimit| ≤ δ / 2 := by
      have hm : r ≤ (δ / 2) / |t - xLimit| := by
        calc
          r ≤ δ / (2 * |t - xLimit|) := min_le_right _ _
          _ = (δ / 2) / |t - xLimit| := by ring
      exact (le_div_iff₀ habs).mp hm
    let z := xLimit + r * (t - xLimit)
    have hzS : z ∈ S := by
      rcases le_total t xLimit with he | he
      · exact hInterval.out ht hxLimit ⟨by dsimp [z]; nlinarith, by dsimp [z]; nlinarith⟩
      · exact hInterval.out hxLimit ht ⟨by dsimp [z]; nlinarith, by dsimp [z]; nlinarith⟩
    have hzT : z ∈ T := by
      have hzabs : |z - xLimit| ≤ δ / 2 := by
        have hzEq : z - xLimit = r * (t - xLimit) := by dsimp [z]; ring
        simpa [hzEq, abs_mul, abs_of_pos hr] using hrδ
      rcases abs_le.mp hzabs with ⟨h₁, h₂⟩
      exact ⟨⟨by linarith, by linarith⟩, hzS⟩
    have hzN : z ≠ xLimit := by
      intro hz
      have hz0 : r * (t - xLimit) = 0 := by dsimp [z] at hz; linarith
      exact (mul_ne_zero hr.ne' (sub_ne_zero.mpr htx)) hz0
    by_contra! hle
    exact hzN (le_antisymm ((hhi.2 hzT).trans (hle.trans (hlo.2 hxT)))
      ((hhi.2 hxT).trans (hle.trans (hlo.2 hzT))))
  have hFI : ContDiffOn ℝ (↑(p + 1) : WithTop ℕ∞) F I := by
    apply hFU.mono
    intro t ht
    have htT : t ∈ T := hIT ▸ ht
    apply hδU
    refine ⟨Metric.mem_ball.mpr ?_, htT.2⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [htT.1.1], by linarith [htT.1.2]⟩
  have hUD : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hIlt
  let V := Metric.ball xLimit (δ / 2)
  have hxV : xLimit ∈ V := by simp [V, Metric.mem_ball, hδ]
  have hVI : ∀ t ∈ V, t ∈ I ↔ t ∈ S := by
    intro t ht
    have hab := abs_lt.mp (show |t - xLimit| < δ / 2 by
      simpa [V, Metric.mem_ball, Real.dist_eq] using ht)
    rw [hIT]
    exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [hab.1], by linarith [hab.2]⟩, h⟩⟩
  have hVnhds : ∀ t ∈ V, V ∈ 𝓝 t := by
    intro t ht
    exact Metric.isOpen_ball.mem_nhds ht
  have hAgree : ∀ j : ℕ, ∀ t ∈ V, t ∈ S →
      iteratedDerivWithin j F I t = iteratedDerivWithin j F S t := by
    intro j
    induction j with
    | zero => simp [iteratedDerivWithin_zero]
    | succ j ih =>
      intro t htV htS
      have hs : I =ᶠ[𝓝 t] S := by
        filter_upwards [hVnhds t htV] with z hz
        exact propext (hVI z hz)
      have he : iteratedDerivWithin j F I =ᶠ[𝓝[I] t] iteratedDerivWithin j F S := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hVnhds t htV),
          self_mem_nhdsWithin (s := I) (a := t)] with z hz hzI
        exact ih z hz (hIS hzI)
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, he.derivWithin_eq (ih t htV htS),
        derivWithin_congr_set hs]
  let g := derivWithin F I
  have hOne : ∀ (s : Set ℝ), iteratedDerivWithin 1 F s = derivWithin F s := by
    intro s
    funext t
    rw [show (1 : ℕ) = 0 + 1 by rfl, iteratedDerivWithin_succ, iteratedDerivWithin_zero]
  have hGcont : ContinuousOn g I := by
    rw [show g = iteratedDerivWithin 1 F I from (hOne I).symm]
    apply hFI.continuousOn_iteratedDerivWithin _ hUD
    exact_mod_cast (show 1 ≤ p + 1 by omega)
  have hMono : Monotone F := by rw [hCDF]; exact monotone_cdf ν
  have hGnonneg : ∀ t ∈ I, 0 ≤ g t := fun t _ =>
    (show MonotoneOn F I from fun _ _ _ _ hle => hMono hle).derivWithin_nonneg
  have hDF : ∀ t ∈ I, HasDerivWithinAt F (g t) I t := by
    intro t ht
    have hn : (↑(p + 1) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show p + 1 ≠ 0 by omega)
    exact (hFI.differentiableOn hn t ht).hasDerivWithinAt
  have hLaw := cdf_interval_density_affine_integral_fe0828bf ν hAC S hSupport F hCDF lo hi hIlt g
    hFI.continuousOn hGcont hGnonneg (fun t ht =>
      (hDF t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ hz => ⟨hz.1.le, hz.2.le⟩))
  let y := fun (n : ℕ) (u : ℝ) => hEval n + h n * u
  let R := fun n : ℕ => Set.Icc (-1 : ℝ) 1 ∩ lpDensityRegion S (hEval n) (h n)
  have hyDist : ∀ n u, u ∈ Set.Icc (-1 : ℝ) 1 → |y n u - hEval n| ≤ h n := by
    intro n u hu
    have he : y n u - hEval n = h n * u := by dsimp [y]; ring
    rw [he, abs_mul, abs_of_pos (hhPos n)]
    have hu' : |u| ≤ 1 := abs_le.mpr (by simpa using hu)
    nlinarith [mul_nonneg (hhPos n).le (sub_nonneg.mpr hu')]
  have hyClose : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      y n u ∈ Metric.ball xLimit η := by
    intro η hη
    filter_upwards [Metric.tendsto_nhds.mp hx (η / 2) (by positivity),
      Metric.tendsto_nhds.mp hhZero (η / 2) (by positivity)] with n hn hn'
    intro u hu
    rw [Real.dist_eq] at hn hn'
    rw [Metric.mem_ball, Real.dist_eq]
    have hb := abs_add_le (y n u - hEval n) (hEval n - xLimit)
    have he : y n u - hEval n + (hEval n - xLimit) = y n u - xLimit := by ring
    rw [he] at hb
    linarith [hyDist n u hu, le_abs_self (h n - 0)]
  have hLow : ∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 → IsLeast S xLimit →
      (∀ᶠ n in atTop, hEval n = xLimit + c * h n) →
      ∀ᶠ n in atTop, Set.Icc (-c) 1 = R n := by
    intro c hc hxL he
    obtain ⟨t, ht, hne⟩ := hNontriv
    have ht' : xLimit < t := lt_of_le_of_ne (hxL.2 ht) (Ne.symm hne)
    filter_upwards [he, hyClose (t - xLimit) (sub_pos.mpr ht')] with n hn hb
    have hcut : ∀ u, xLimit ≤ y n u ↔ -c ≤ u := by
      intro u
      change xLimit ≤ hEval n + h n * u ↔ -c ≤ u
      rw [hn]
      constructor <;> intro hu
      · by_contra! hbad
        nlinarith [mul_pos (hhPos n) (sub_pos.mpr hbad)]
      · nlinarith [mul_nonneg (hhPos n).le (show 0 ≤ c + u by linarith)]
    ext u
    change (-c ≤ u ∧ u ≤ 1) ↔ ((-1 ≤ u ∧ u ≤ 1) ∧ y n u ∈ S)
    constructor
    · intro hu
      have hw : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hc.2, hu.1], hu.2⟩
      have hb' : |y n u - xLimit| < t - xLimit := by
        simpa [Metric.mem_ball, Real.dist_eq] using hb u hw
      exact ⟨hw, hInterval.out hxLimit ht ⟨(hcut u).2 hu.1, by linarith [le_abs_self (y n u - xLimit)]⟩⟩
    · intro hu
      exact ⟨(hcut u).1 (hxL.2 hu.2), hu.1.2⟩
  have hHigh : ∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 → IsGreatest S xLimit →
      (∀ᶠ n in atTop, hEval n = xLimit - c * h n) →
      ∀ᶠ n in atTop, Set.Icc (-1 : ℝ) c = R n := by
    intro c hc hxG he
    obtain ⟨t, ht, hne⟩ := hNontriv
    have ht' : t < xLimit := lt_of_le_of_ne (hxG.2 ht) hne
    filter_upwards [he, hyClose (xLimit - t) (sub_pos.mpr ht')] with n hn hb
    have hcut : ∀ u, y n u ≤ xLimit ↔ u ≤ c := by
      intro u
      change hEval n + h n * u ≤ xLimit ↔ u ≤ c
      rw [hn]
      constructor <;> intro hu
      · by_contra! hbad
        nlinarith [mul_pos (hhPos n) (sub_pos.mpr hbad)]
      · nlinarith [mul_nonneg (hhPos n).le (sub_nonneg.mpr hu)]
    ext u
    change (-1 ≤ u ∧ u ≤ c) ↔ ((-1 ≤ u ∧ u ≤ 1) ∧ y n u ∈ S)
    constructor
    · intro hu
      have hw : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu.1, by linarith [hc.2, hu.2]⟩
      have hb' : |y n u - xLimit| < xLimit - t := by
        simpa [Metric.mem_ball, Real.dist_eq] using hb u hw
      exact ⟨hw, hInterval.out ht hxLimit ⟨by linarith [(abs_lt.mp hb').1], (hcut u).2 hu.2⟩⟩
    · intro hu
      exact ⟨hu.1.1, (hcut u).1 (hxG.2 hu.2)⟩
  have hInterior : xLimit ∈ interior S → ∀ᶠ n in atTop, Set.Icc (-1 : ℝ) 1 = R n := by
    intro ht
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
    filter_upwards [hyClose η hη] with n hn
    ext u
    change u ∈ Set.Icc (-1 : ℝ) 1 ↔ u ∈ Set.Icc (-1 : ℝ) 1 ∧ y n u ∈ S
    exact ⟨fun hu => ⟨hu, hsub (hn u hu)⟩, And.left⟩
  have hClass : IsLeast S xLimit ∨ IsGreatest S xLimit ∨ xLimit ∈ interior S := by
    by_cases hL : IsLeast S xLimit
    · exact Or.inl hL
    by_cases hG : IsGreatest S xLimit
    · exact Or.inr (Or.inl hG)
    have hl : ∃ t ∈ S, t < xLimit := by
      by_contra! he
      exact hL ⟨hxLimit, he⟩
    have hr : ∃ t ∈ S, xLimit < t := by
      by_contra! he
      exact hG ⟨hxLimit, he⟩
    obtain ⟨l, hl, hlt⟩ := hl
    obtain ⟨r, hr, hrt⟩ := hr
    exact Or.inr (Or.inr (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Ioo_mem_nhds hlt hrt) fun t ht =>
        hInterval.out hl hr ⟨ht.1.le, ht.2.le⟩)))
  obtain ⟨d, b, hdb, hJsub, hJ0, hJexact⟩ : ∃ d b : ℝ, d < b ∧
      Set.Icc d b ⊆ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Icc d b ∧
      ∀ᶠ n in atTop, Set.Icc d b = R n := by
    let P := ∃ d b : ℝ, d < b ∧ Set.Icc d b ⊆ Set.Icc (-1 : ℝ) 1 ∧
      (0 : ℝ) ∈ Set.Icc d b ∧ ∀ᶠ n in atTop, Set.Icc d b = R n
    have hl : ∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 → IsLeast S xLimit →
        (∀ᶠ n in atTop, hEval n = xLimit + c * h n) → P := by
      intro c hc hL he
      exact ⟨-c, 1, by linarith [hc.1], fun u hu => ⟨by linarith [hc.2, hu.1], hu.2⟩,
        ⟨by linarith [hc.1], by norm_num⟩, hLow c hc hL he⟩
    have hr : ∀ c : ℝ, c ∈ Set.Ico (0 : ℝ) 1 → IsGreatest S xLimit →
        (∀ᶠ n in atTop, hEval n = xLimit - c * h n) → P := by
      intro c hc hG he
      exact ⟨-1, c, by linarith [hc.1], fun u hu => ⟨hu.1, by linarith [hc.2, hu.2]⟩,
        ⟨by norm_num, hc.1⟩, hHigh c hc hG he⟩
    rcases hRegime with he | ⟨hL, c, hc, he⟩ | ⟨hG, c, hc, he⟩
    · rcases hClass with hL | hG | hInt
      · exact hl 0 (by norm_num) hL (by simpa using he)
      · exact hr 0 (by norm_num) hG (by simpa using he)
      · exact ⟨-1, 1, by norm_num, fun _ h => h, by norm_num, hInterior hInt⟩
    · exact hl c hc hL he
    · exact hr c hc hG he
  let J := Set.Icc d b
  have hWin : ∀ᶠ n in atTop, J = R n ∧ ∀ u ∈ J, y n u ∈ V ∧ y n u ∈ I := by
    filter_upwards [hJexact, hyClose (δ / 2) (by positivity)] with n hn hc
    refine ⟨hn, fun u hu => ?_⟩
    have hv : y n u ∈ V := hc u (hJsub hu)
    have hs : u ∈ R n := hn ▸ hu
    exact ⟨hv, (hVI _ hv).2 hs.2⟩
  have hEvalGeom : ∀ᶠ n in atTop, hEval n ∈ V ∧ hEval n ∈ I := by
    filter_upwards [hWin] with n hn
    simpa [y] using hn.2 0 hJ0
  have hGEval : ∀ᶠ n in atTop, g (hEval n) = f (hEval n) := by
    filter_upwards [hEvalGeom, hDensityEval] with n hn hf
    rw [hf, ← hOne S, ← hAgree 1 _ hn.1 (hIS hn.2), hOne I]
  have hGLimit : g xLimit = f xLimit := by
    rw [hDensityAt, ← hOne S, ← hAgree 1 _ hxV hxLimit, hOne I]
  have hfLimit : Tendsto (fun n => f (hEval n)) atTop (𝓝 (f xLimit)) := by
    rw [← hGLimit]
    exact ((hGcont xLimit hxI).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hx, hEvalGeom.mono fun _ hn => hn.2⟩)).congr' hGEval
  have hWinImage : ∀ᶠ n in atTop, J = R n ∧ y n '' J ⊆ I := by
    filter_upwards [hWin] with n hn
    exact ⟨hn.1, fun _ ⟨u, hu, he⟩ => he ▸ (hn.2 u hu).2⟩
  have hSpec : ∀ K : Set ℝ, (∀ᶠ n in atTop, K = R n) → J = K := by
    intro K hK
    obtain ⟨n, hn, hm⟩ := (hJexact.and hK).exists
    exact hn.trans hm.symm
  have hContD : ∀ j : ℕ, j ≤ p + 1 → ContinuousOn (iteratedDerivWithin j F I) I := by
    intro j hj
    exact hFI.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hUD
  have hDBound : ∀ k : ℕ, k ≤ p + 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ k, ∀ t ∈ I,
      |iteratedDerivWithin j F I t| ≤ B := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨A, hA⟩ := CompactIccSpace.isCompact_Icc.bddAbove_image (hContD 0 hk).abs
      refine ⟨max A 0, le_max_right _ _, fun j hj t ht => ?_⟩
      have e : j = 0 := by omega
      subst j
      exact (hA ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    | succ k ih =>
      intro hk
      obtain ⟨A, hA0, hA⟩ := ih (by omega)
      obtain ⟨B, hB⟩ := CompactIccSpace.isCompact_Icc.bddAbove_image (hContD (k+1) hk).abs
      refine ⟨max A B, hA0.trans (le_max_left _ _), fun j hj t ht => ?_⟩
      by_cases he : j = k + 1
      · subst j
        exact (hB ⟨t, ht, rfl⟩).trans (le_max_right _ _)
      · exact (hA j (by omega) t ht).trans (le_max_left _ _)
  obtain ⟨B, hB0, hB⟩ := hDBound (p + 1) le_rfl
  have hDiffD : ∀ k : ℕ, k < p + 1 → DifferentiableOn ℝ (iteratedDerivWithin k F I) I := by
    intro k hk
    exact hFI.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hUD
  have hFLip : ∀ s ∈ I, ∀ t ∈ I, |F t - F s| ≤ B * |t - s| := by
    intro s hs t ht
    have hgb : ∀ v ∈ I, ‖g v‖ ≤ B := by
      intro v hv
      rw [Real.norm_eq_abs, ← show iteratedDerivWithin 1 F I = g from hOne I]
      exact hB 1 (by omega) v hv
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDF hgb (convex_Icc lo hi) hs ht
  have hGLip : ∀ s ∈ I, ∀ t ∈ I, |g t - g s| ≤ B * |t - s| := by
    intro s hs t ht
    have hgd : DifferentiableOn ℝ g I := by
      rw [← show iteratedDerivWithin 1 F I = g from hOne I]
      exact hDiffD 1 (by omega)
    have hgb : ∀ v ∈ I, ‖derivWithin g I v‖ ≤ B := by
      intro v hv
      rw [Real.norm_eq_abs, ← show iteratedDerivWithin 1 F I = g from hOne I,
        ← iteratedDerivWithin_succ]
      exact hB 2 (by omega) v hv
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_derivWithin_le hgd hgb (convex_Icc lo hi) hs ht
  have hSegAbs : ∀ {s t v : ℝ}, v ∈ Set.uIcc s t → |v - s| ≤ |t - s| := by
    intro s t v hv
    rcases Set.mem_uIcc.mp hv with ⟨hsv, hvt⟩ | ⟨htv, hvs⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hsv), abs_of_nonneg (sub_nonneg.mpr (hsv.trans hvt))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hvs), abs_of_nonpos (sub_nonpos.mpr (htv.trans hvs))]
      linarith
  have hQuad : ∀ s ∈ I, ∀ t ∈ I, |F t - F s - g s * (t - s)| ≤ B * |t - s| ^ 2 := by
    intro s hs t ht
    let K := Set.uIcc s t
    have hki : K ⊆ I := Set.uIcc_subset_Icc hs ht
    have hd : ∀ v ∈ K, HasDerivWithinAt (fun z => F z - g s * z) (g v - g s) K v := by
      intro v hv
      simpa using ((hDF v (hki hv)).mono hki).sub ((hasDerivWithinAt_id v K).const_mul (g s))
    have hb : ∀ v ∈ K, ‖g v - g s‖ ≤ B * |t - s| := by
      intro v hv
      rw [Real.norm_eq_abs]
      exact (hGLip s hs v (hki hv)).trans (mul_le_mul_of_nonneg_left (hSegAbs hv) hB0)
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (convex_Icc (min s t) (max s t)) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
    rw [show F t - g s * t - (F s - g s * s) = F t - F s - g s * (t - s) by ring,
      show B * |t - s| * |t - s| = B * |t - s| ^ 2 by ring] at he
    exact he
  obtain ⟨M, hM⟩ := CompactIccSpace.isCompact_Icc.bddAbove_image hGcont
  refine ⟨d, b, lo, hi, g, hdb, hJsub, hJ0, hIlt, hIS, hxI, hGcont, (fun _ _ => rfl),
    ⟨M, fun t ht => ⟨hGnonneg t ht, hM ⟨t, ht, rfl⟩⟩⟩, hLaw.1, ?_, hfLimit,
    (fun hInt => hSpec _ (hInterior hInt)), (fun hL c hc he => hSpec _ (hLow c hc hL he)),
    (fun hG c hc he => hSpec _ (hHigh c hc hG he)), ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hWinImage, hGEval] with n hn hng
    exact ⟨hn.1, hn.2, hng⟩
  · refine ⟨B, hB0, ?_⟩
    filter_upwards [hEvalGeom] with n hn
    intro j hj
    rw [← hAgree j _ hn.1 (hIS hn.2)]
    exact hB j hj _ hn.2
  · refine ⟨B, hB0, ?_⟩
    filter_upwards [hWin, hEvalGeom, hGEval] with n hn he hg
    intro u hu
    have hb := hyDist n u (hJsub hu)
    have ht := (hn.2 u hu).2
    have heq : y n u - hEval n = h n * u := by dsimp [y]; ring
    change |g (y n u) - f (hEval n)| ≤ B * h n ∧
      |F (y n u) - F (hEval n) - h n * f (hEval n) * u| ≤ B * h n ^ 2
    rw [← hg]
    refine ⟨(hGLip _ he.2 _ ht).trans (mul_le_mul_of_nonneg_left hb hB0), ?_⟩
    have hq := hQuad _ he.2 _ ht
    rw [show h n * g (hEval n) * u = g (hEval n) * (y n u - hEval n) by rw [heq]; ring]
    have hsquare : |y n u - hEval n| ^ 2 ≤ h n ^ 2 := by
      have hsum : 0 ≤ h n + |y n u - hEval n| := add_nonneg (hhPos n).le (abs_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) hsum]
    exact hq.trans (mul_le_mul_of_nonneg_left hsquare hB0)
  · intro ε hε
    let E := iteratedDerivWithin (p + 1) F I
    have hE : ContinuousOn E I := hContD (p+1) le_rfl
    have hFac : ∀ k : ℕ, 0 < (k.factorial : ℝ) := by
      intro k
      exact_mod_cast Nat.factorial_pos k
    have hFacEq : ((p + 1).factorial : ℝ) = ((p : ℝ) + 1) * (p.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    have hSum : ∀ k : ℕ, ∀ s t : ℝ, taylorWithinEval F k I s t =
        ∑ j ∈ Finset.range (k + 1), iteratedDerivWithin j F I s * (t - s) ^ j / (j.factorial : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro s t
        simp [taylor_within_zero_eval, iteratedDerivWithin_zero]
      | succ k ih =>
        intro s t
        rw [taylorWithinEval_succ, ih]
        rw [Finset.sum_range_succ (n := k + 1), Nat.factorial_succ]
        push_cast
        change _ + (((k : ℝ) + 1) * (k.factorial : ℝ))⁻¹ * (t - s) ^ (k + 1) *
          iteratedDerivWithin (k + 1) F I s = _
        ring
    have hTaylor : ∀ s ∈ I, ∀ t ∈ I, (∀ v ∈ Set.uIcc s t, |E v - E s| ≤ ε) →
        |F t - taylorWithinEval F p I s t - E s * (t - s) ^ (p + 1) / ((p+1).factorial : ℝ)|
          ≤ ε * |t - s| ^ (p + 1) := by
      intro s hs t ht hosc
      let K := Set.uIcc s t
      let A : ℝ := E s / ((p+1).factorial : ℝ)
      let L : ℝ → ℝ := fun v => taylorWithinEval F p I v t + A * (t - v) ^ (p+1)
      let Q : ℝ := (p.factorial : ℝ)⁻¹
      have hKI : K ⊆ I := Set.uIcc_subset_Icc hs ht
      have hOrder : (↑p : WithTop ℕ∞) ≤ (↑(p + 1) : WithTop ℕ∞) := by
        exact_mod_cast (show p ≤ p + 1 by omega)
      have hA : A * ((p : ℝ) + 1) = Q * E s := by
        dsimp [A, Q]
        rw [hFacEq]
        have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
        field_simp [(hFac p).ne', hp1]
        <;> ring
      have hDerivative : ∀ v ∈ K, HasDerivWithinAt L (Q * (t-v)^p * (E v - E s)) K v := by
        intro v hv
        have hd := hasDerivWithinAt_taylorWithinEval_at_Icc t hIlt (hKI hv)
          (hFI.of_le hOrder) (hDiffD p (by omega))
        have hlin : HasDerivWithinAt (fun z : ℝ => t - z) (-1) K v := by
          simpa using (hasDerivWithinAt_const v K t).sub (hasDerivWithinAt_id v K)
        have hd' : HasDerivWithinAt (fun z => A * (t - z)^(p+1))
            (-(A * ((p:ℝ) + 1) * (t-v)^p)) K v := by
          convert (hlin.pow (p+1)).const_mul A using 1
          · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
            ring
        have hadd := (hd.mono hKI).add hd'
        change HasDerivWithinAt L (Q * (t-v)^p * E v + -(A * ((p:ℝ) + 1) * (t-v)^p)) K v at hadd
        rw [hA] at hadd
        convert hadd using 1
        ring
      have hQpos : 0 < Q := inv_pos.mpr (hFac p)
      have hQle : Q ≤ 1 := (inv_le_one₀ (hFac p)).mpr (by
        exact_mod_cast (show 1 ≤ p.factorial by have := Nat.factorial_pos p; omega))
      have hBound : ∀ v ∈ K, ‖Q * (t-v)^p * (E v - E s)‖ ≤ ε * |t-s|^p := by
        intro v hv
        have hv' : v ∈ Set.uIcc t s := Set.uIcc_comm s t ▸ hv
        have hdist : |t-v| ≤ |t-s| := by
          rw [abs_sub_comm t v, abs_sub_comm t s]
          exact hSegAbs hv'
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hQpos, abs_pow]
        calc
          Q * |t - v| ^ p * |E v - E s| ≤ 1 * |t - s| ^ p * ε := by
            gcongr
            exact hosc v hv
          _ = ε * |t - s| ^ p := by ring
      have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDerivative hBound
        (convex_Icc (min s t) (max s t)) Set.left_mem_uIcc Set.right_mem_uIcc
      have hLt : L t = F t := by simp [L, taylorWithinEval_self]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hLt] at he
      have hLE : F t - L s = F t - taylorWithinEval F p I s t -
          E s * (t-s)^(p+1) / ((p+1).factorial : ℝ) := by
        dsimp [L, A]
        ring
      rw [hLE] at he
      simpa only [pow_succ, mul_assoc] using he
    have hNear : {z : ℝ | dist (E z) (E xLimit) < ε / 2} ∈ 𝓝[I] xLimit :=
      Metric.tendsto_nhds.mp (hE xLimit hxI).tendsto (ε/2) (by positivity)
    obtain ⟨η, hη, hηE⟩ := Metric.mem_nhdsWithin_iff.mp hNear
    filter_upwards [hWin, hEvalGeom, Metric.tendsto_nhds.mp hx (η/2) (by positivity),
      Metric.tendsto_nhds.mp hhZero (η/2) (by positivity)] with n hn he hcen hhn
    intro u hu
    let s := hEval n
    let t := y n u
    have hs : s ∈ I := he.2
    have ht : t ∈ I := (hn.2 u hu).2
    have hLen : |t-s| ≤ h n := hyDist n u (hJsub hu)
    have hSη : |s-xLimit| < η / 2 := by simpa [s, Real.dist_eq] using hcen
    have hHη : h n < η / 2 := by simpa [Real.dist_eq, abs_of_pos (hhPos n)] using hhn
    have hOsc : ∀ v ∈ Set.uIcc s t, |E v - E s| ≤ ε := by
      intro v hv
      have hvs : |v-s| ≤ h n := (hSegAbs hv).trans hLen
      have hvη : v ∈ Metric.ball xLimit η := by
        rw [Metric.mem_ball, Real.dist_eq]
        have htri := abs_add_le (v-s) (s-xLimit)
        rw [show v-s+(s-xLimit) = v-xLimit by ring] at htri
        linarith
      have hsη : s ∈ Metric.ball xLimit η := Metric.mem_ball.mpr (by rw [Real.dist_eq]; linarith)
      have hbv : |E v - E xLimit| < ε / 2 := by
        simpa only [Set.mem_setOf_eq, Real.dist_eq] using hηE ⟨hvη, Set.uIcc_subset_Icc hs ht hv⟩
      have hbs : |E s - E xLimit| < ε / 2 := by
        simpa only [Set.mem_setOf_eq, Real.dist_eq] using hηE ⟨hsη, hs⟩
      have hh := abs_add_le (E v - E xLimit) (E xLimit - E s)
      rw [show E v - E xLimit + (E xLimit - E s) = E v - E s by ring,
        abs_sub_comm (E xLimit) (E s)] at hh
      linarith
    have heq : t - s = h n * u := by dsimp [s, t, y]; ring
    have hsum : taylorWithinEval F p I s t =
        ∑ j ∈ Finset.range (p + 1), iteratedDerivWithin j F S s * (h n * u) ^ j / (j.factorial : ℝ) := by
      rw [hSum p s t, heq]
      apply Finset.sum_congr rfl
      intro j _
      rw [hAgree j s he.1 (hIS he.2)]
    have hTop : E s = iteratedDerivWithin (p+1) F S s := hAgree _ _ he.1 (hIS he.2)
    have hest := hTaylor s hs t ht hOsc
    rw [hsum, hTop, heq, mul_pow] at hest
    have hOut : ε * |h n * u| ^ (p+1) ≤ ε * h n ^ (p+1) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (heq ▸ hLen) _) hε.le
    have hTerm : iteratedDerivWithin (p+1) F S s * (h n ^ (p+1) * u ^ (p+1)) /
        ((p+1).factorial : ℝ) = h n ^ (p+1) * iteratedDerivWithin (p+1) F S s *
          u ^ (p+1) / ((p+1).factorial : ℝ) := by ring
    rw [hTerm] at hest
    exact hest.trans hOut
  · intro hEnd
    have hFL : IsLeast S xLimit → F xLimit = 0 := by
      intro hL
      have hn : ν (Set.Iio xLimit) = 0 := measure_mono_null
        (fun t ht hts => (not_lt_of_ge (hL.2 hts)) ht) hConull
      have hs : ν ({xLimit} : Set ℝ) = 0 := hAC (by simp)
      have hu : Set.Iio xLimit ∪ {xLimit} = Set.Iic xLimit := by
        ext t
        change (t < xLimit ∨ t = xLimit) ↔ t ≤ xLimit
        exact ⟨fun h => h.elim LT.lt.le (fun e => e.le), fun h => lt_or_eq_of_le h⟩
      have hd : Disjoint (Set.Iio xLimit) ({xLimit} : Set ℝ) := by
        refine Set.disjoint_left.mpr ?_
        intro t ht hs'
        exact (ne_of_lt ht) hs'
      rw [show F xLimit = cdf ν xLimit from congrFun hCDF _, cdf_eq_real, Measure.real, ← hu,
        measure_union hd (by simp), hn, hs]
      simp
    have hFH : IsGreatest S xLimit → F xLimit = 1 := by
      intro hG
      have hz : ν (Set.Iic xLimit)ᶜ = 0 := measure_mono_null
        (fun t ht hts => ht (hG.2 hts)) hConull
      have hD : Disjoint (Set.Iic xLimit) (Set.Iic xLimit)ᶜ :=
        Set.disjoint_left.mpr fun t ht hc => hc ht
      have he : ν (Set.univ : Set ℝ) = ν (Set.Iic xLimit) := by
        rw [← Set.union_compl_self (Set.Iic xLimit),
          measure_union hD measurableSet_Iic.compl, hz, add_zero]
      rw [show F xLimit = cdf ν xLimit from congrFun hCDF _, cdf_eq_real, Measure.real, ← he]
      simp
    have hxRate : ∀ᶠ n in atTop, |hEval n - xLimit| ≤ h n := by
      rcases hRegime with he | ⟨_, c, hc, he⟩ | ⟨_, c, hc, he⟩
      · filter_upwards [he] with n hn
        simpa [hn] using (hhPos n).le
      · filter_upwards [he] with n hn
        rw [hn, show xLimit + c * h n - xLimit = c * h n by ring,
          abs_of_nonneg (mul_nonneg hc.1 (hhPos n).le)]
        simpa using mul_le_mul_of_nonneg_right hc.2.le (hhPos n).le
      · filter_upwards [he] with n hn
        rw [hn, show xLimit - c * h n - xLimit = -(c * h n) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg hc.1 (hhPos n).le)]
        simpa using mul_le_mul_of_nonneg_right hc.2.le (hhPos n).le
    refine ⟨2 * B, by positivity, ?_⟩
    filter_upwards [hWin, hxRate] with n hn hnr
    intro u hu
    let t := y n u
    have hdist : |t - xLimit| ≤ 2 * h n := by
      have htri := abs_add_le (t - hEval n) (hEval n - xLimit)
      rw [show t - hEval n + (hEval n - xLimit) = t - xLimit by ring] at htri
      linarith [hyDist n u (hJsub hu)]
    have hf0 : 0 ≤ F t := by rw [hCDF]; exact cdf_nonneg ν t
    have hf1 : F t ≤ 1 := by rw [hCDF]; exact cdf_le_one ν t
    change |F t * (1 - F t)| ≤ 2 * B * h n
    calc
      |F t * (1 - F t)| ≤ |F t - F xLimit| := by
        rw [abs_of_nonneg (mul_nonneg hf0 (sub_nonneg.mpr hf1))]
        rcases hEnd with hL | hG
        · rw [hFL hL, sub_zero, abs_of_nonneg hf0]
          nlinarith [sq_nonneg (F t)]
        · rw [hFH hG, abs_of_nonpos (sub_nonpos.mpr hf1)]
          nlinarith [sq_nonneg (1 - F t)]
      _ ≤ B * |t - xLimit| := hFLip xLimit hxI t (hn.2 u hu).2
      _ ≤ 2 * B * h n := by
        calc
          _ ≤ B * (2 * h n) := mul_le_mul_of_nonneg_left hdist hB0
          _ = _ := by ring
  · filter_upwards [hWinImage] with n hn
    intro H hH hBound hSupp
    apply hLaw.2 (hEval n) (h n) d b (hhPos n) hdb hn.1 hn.2 H hH hBound
    intro u hu
    by_contra hne
    exact hu (hSupp hne)
  /- @proof-region region.target-node.session.37a8a55b2100d607 end -/

end Statlib.Imported
