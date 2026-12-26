import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_831930683_7394ff65_dc4eaa1a
open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem density_window_positive_variance_5ae3e5d3 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAC : ν ≪ volume)
    (S : Set ℝ) (hSupport : S = ν.support) (hInterval : S.OrdConnected)
    (F f : ℝ → ℝ) (hCDF : F = fun t : ℝ => cdf ν t)
    (xLimit : ℝ) (hxLimit : xLimit ∈ S) (p : ℕ) (hp : 1 ≤ p)
    (hSmooth : ContDiffWithinAt ℝ (↑(p + 1) : WithTop ℕ∞) F S xLimit)
    (hDensityAt : f xLimit = derivWithin F S xLimit) (hDensityPos : 0 < f xLimit)
    (K : ℝ → ℝ) (hKNonneg : ∀ u : ℝ, 0 ≤ K u)
    (hKSupport : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hKCont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (h : ℕ → ℝ) (hhPos : ∀ n : ℕ, 0 < h n)
    (hhZero : Tendsto h atTop (𝓝 0))
    (xEval : ℕ → ℝ) (hRegime : lpDensityEvaluationRegime S h xEval xLimit)
    (hEvalMem : ∀ᶠ n : ℕ in atTop, xEval n ∈ S)
    (hDensityEval : ∀ᶠ n : ℕ in atTop, f (xEval n) = derivWithin F S (xEval n)),
    let A := fun n : ℕ => lpDensityA p S K (f (xEval n)) (xEval n) (h n)
    let B := fun n : ℕ => lpDensityB p S K (f (xEval n)) (xEval n) (h n)
    let e := lpDensitySlopeVector p
    let variance := fun n : ℕ =>
      dotProduct e ((A n)⁻¹.mulVec ((B n).mulVec ((A n)⁻¹.mulVec e)))
    (∀ᶠ n : ℕ in atTop, (A n).det ≠ 0) ∧
      ∃ v0 C D : ℝ, 0 < v0 ∧ 0 ≤ C ∧ 0 ≤ D ∧
        Tendsto variance atTop (𝓝 v0) ∧
        (∀ᶠ n : ℕ in atTop, ∀ i j : Fin (p + 1), |((A n)⁻¹) i j| ≤ C) ∧
        (∀ᶠ n : ℕ in atTop, ν.real (Set.Icc (xEval n - h n) (xEval n + h n)) ≤ D * h n) := by
  /- @proof-region region.target-node.session.f4b706cfc431778f begin -/
  intro ν hprob hAC S hSupport hInterval F f hCDF xLimit hxLimit p hp hSmooth
    hDensityAt hDensityPos K hKNonneg hKSupport hKCont h hhPos hhZero
    xEval hRegime hEvalMem hDensityEval A B e variance
  have hClosed : IsClosed S := hSupport ▸ Measure.isClosed_support
  have hNull : ν Sᶜ = 0 := hSupport ▸ Measure.measure_compl_support
  have hSingle (x : ℝ) : ν {x} = 0 := hAC (by simp)
  have hOther : ∃ y ∈ S, y ≠ xLimit := by
    by_contra! hc
    have he : S = {xLimit} := by
      ext y
      simp only [Set.mem_singleton_iff]
      exact ⟨hc y, fun hy => hy ▸ hxLimit⟩
    have hu : ν ({xLimit} ∪ {xLimit}ᶜ) = 0 := by
      have hn : ν ({xLimit} : Set ℝ)ᶜ = 0 := he ▸ hNull
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hSingle, hn, add_zero])) bot_le
    simp at hu
  have hShift : ∀ᶠ n in atTop, |xEval n - xLimit| ≤ h n := by
    rcases hRegime with hf | ⟨_, c, hc, he⟩ | ⟨_, c, hc, he⟩
    · filter_upwards [hf] with n hn
      rw [hn, sub_self, abs_zero]
      exact (hhPos n).le
    · filter_upwards [he] with n hn
      have hmul := mul_nonneg hc.1 (hhPos n).le
      have hle := mul_le_mul_of_nonneg_right hc.2.le (hhPos n).le
      rw [one_mul] at hle
      rw [hn, add_sub_cancel_left, abs_of_nonneg hmul]
      exact hle
    · filter_upwards [he] with n hn
      have hmul := mul_nonneg hc.1 (hhPos n).le
      have hle := mul_le_mul_of_nonneg_right hc.2.le (hhPos n).le
      rw [one_mul] at hle
      have heq : xLimit - c * h n - xLimit = -(c * h n) := by ring
      rw [hn, heq, abs_neg, abs_of_nonneg hmul]
      exact hle
  have hInterior : (interior S).Nonempty := by
    obtain ⟨y, hy, hne⟩ := hOther
    have aux (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
        (interior S).Nonempty := by
      refine ⟨(a + b) / 2, ?_⟩
      have hs : Set.Ioo a b ⊆ interior S := by
        apply interior_maximal _ isOpen_Ioo
        intro t ht
        exact hInterval.out ha hb ⟨ht.1.le, ht.2.le⟩
      exact hs ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact aux y xLimit hy hxLimit hlt
    · exact aux xLimit y hxLimit hy hgt
  have hUnique : UniqueDiffOn ℝ S := uniqueDiffOn_convex hInterval.convex hInterior
  have hOrder : (1 : WithTop ℕ∞) ≤ (↑(p + 1) : WithTop ℕ∞) := by
    exact_mod_cast (show 1 ≤ p + 1 by omega)
  have hDerivCont : ContinuousWithinAt (derivWithin F S) S xLimit := by
    have hd : ContDiffWithinAt ℝ 0 (derivWithin F S) S xLimit :=
      hSmooth.derivWithin hUnique (by simpa using hOrder) hxLimit
    exact hd.continuousWithinAt
  have hxConv : Tendsto xEval atTop (𝓝 xLimit) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hShift, Metric.tendsto_nhds.mp hhZero ε hε] with n hn hn'
    simpa [Real.dist_eq] using lt_of_le_of_lt hn
      (lt_of_le_of_lt (le_abs_self (h n)) (by simpa [Real.dist_eq] using hn'))
  have hfConv : Tendsto (fun n => f (xEval n)) atTop (𝓝 (f xLimit)) := by
    rw [hDensityAt]
    exact (hDerivCont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxConv, hEvalMem⟩)).congr'
      (by filter_upwards [hDensityEval] with n hn; exact hn.symm)
  have hLocal : ∃ δ > 0, ∀ t ∈ S, |t - xLimit| < δ →
      |F t - F xLimit| ≤ (1 + |f xLimit|) * |t - xLimit| := by
    have hd : HasDerivWithinAt F (f xLimit) S xLimit := by
      rw [hDensityAt]
      exact (hSmooth.differentiableWithinAt (ne_of_gt (lt_of_lt_of_le (by decide) hOrder))).hasDerivWithinAt
    have hs := (hasDerivWithinAt_iff_isLittleO.mp hd).def zero_lt_one
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    have hmem : t ∈ Metric.ball xLimit δ ∩ S := ⟨by simpa [Real.dist_eq] using hdist, ht⟩
    have hb : |F t - F xLimit - (t - xLimit) * f xLimit| ≤ |t - xLimit| := by
      simpa [Real.norm_eq_abs, smul_eq_mul] using hsub hmem
    calc
      |F t - F xLimit| = |(F t - F xLimit - (t - xLimit) * f xLimit) + (t - xLimit) * f xLimit| := by ring_nf
      _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (1 + |f xLimit|) * |t - xLimit| := by rw [abs_mul]; nlinarith only [hb]
  have hWindow : ∃ d b : ℝ, -1 ≤ d ∧ d < b ∧ b ≤ 1 ∧
      ∀ᶠ n in atTop, lpDensityRegion S (xEval n) (h n) ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc d b := by
    by_cases hl : ∃ y ∈ S, y < xLimit
    · obtain ⟨l, hlS, hlx⟩ := hl
      have hsmallL : ∀ᶠ n in atTop, 2 * h n < xLimit - l := by
        filter_upwards [Metric.tendsto_nhds.mp hhZero ((xLimit - l) / 2) (by linarith)] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hhPos n)] at hn
        linarith
      by_cases hr : ∃ y ∈ S, xLimit < y
      · obtain ⟨r, hrS, hxr⟩ := hr
        have hsmallR : ∀ᶠ n in atTop, 2 * h n < r - xLimit := by
          filter_upwards [Metric.tendsto_nhds.mp hhZero ((r - xLimit) / 2) (by linarith)] with n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos (hhPos n)] at hn
          linarith
        refine ⟨-1, 1, le_rfl, by norm_num, le_rfl, ?_⟩
        filter_upwards [hShift, hsmallL, hsmallR] with n hn hnl hnr
        ext u
        change (xEval n + h n * u ∈ S ∧ u ∈ Set.Icc (-1 : ℝ) 1) ↔ _
        refine ⟨And.right, fun hu => ⟨?_, hu⟩⟩
        have hs := abs_le.mp hn
        exact hInterval.out hlS hrS ⟨by nlinarith [hu.1, hhPos n], by nlinarith [hu.2, hhPos n]⟩
      · have hgreat : ∀ t ∈ S, t ≤ xLimit := fun t ht => le_of_not_gt (fun hlt => hr ⟨t, ht, hlt⟩)
        have hform : ∃ c ∈ Set.Ico (0 : ℝ) 1,
            ∀ᶠ n in atTop, xEval n = xLimit - c * h n := by
          rcases hRegime with hf | ⟨hmin, c, hc, he⟩ | ⟨_, c, hc, he⟩
          · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa using hf⟩
          · exact (not_le_of_gt hlx (hmin.2 hlS)).elim
          · exact ⟨c, hc, he⟩
        obtain ⟨c, hc, he⟩ := hform
        refine ⟨-1, c, le_rfl, by linarith [hc.1], hc.2.le, ?_⟩
        filter_upwards [hsmallL, he] with n hnl hn
        ext u
        change (xEval n + h n * u ∈ S ∧ u ∈ Set.Icc (-1 : ℝ) 1) ↔ u ∈ Set.Icc (-1 : ℝ) c
        rw [hn]
        constructor
        · rintro ⟨hs, hu⟩
          refine ⟨hu.1, le_of_not_gt fun hcu => ?_⟩
          have := hgreat _ hs
          nlinarith [mul_pos (hhPos n) (sub_pos.mpr hcu)]
        · intro hu
          have hcu := mul_le_mul_of_nonneg_left hu.2 (hhPos n).le
          have hc1 := mul_le_mul_of_nonneg_right hc.2.le (hhPos n).le
          refine ⟨hInterval.out hlS hxLimit ⟨by nlinarith [hu.1, hhPos n], by linarith⟩,
            ⟨hu.1, hu.2.trans hc.2.le⟩⟩
    · have hleast : ∀ t ∈ S, xLimit ≤ t := fun t ht => le_of_not_gt (fun hlt => hl ⟨t, ht, hlt⟩)
      obtain ⟨r, hrS, hrne⟩ := hOther
      have hxr : xLimit < r := lt_of_le_of_ne (hleast r hrS) hrne.symm
      have hsmallR : ∀ᶠ n in atTop, 2 * h n < r - xLimit := by
        filter_upwards [Metric.tendsto_nhds.mp hhZero ((r - xLimit) / 2) (by linarith)] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hhPos n)] at hn
        linarith
      have hform : ∃ c ∈ Set.Ico (0 : ℝ) 1,
          ∀ᶠ n in atTop, xEval n = xLimit + c * h n := by
        rcases hRegime with hf | ⟨_, c, hc, he⟩ | ⟨hmax, c, hc, he⟩
        · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa using hf⟩
        · exact ⟨c, hc, he⟩
        · exact (not_le_of_gt hxr (hmax.2 hrS)).elim
      obtain ⟨c, hc, he⟩ := hform
      refine ⟨-c, 1, by linarith [hc.2], by linarith [hc.1], le_rfl, ?_⟩
      filter_upwards [hsmallR, he] with n hnr hn
      ext u
      change (xEval n + h n * u ∈ S ∧ u ∈ Set.Icc (-1 : ℝ) 1) ↔ u ∈ Set.Icc (-c) 1
      rw [hn]
      constructor
      · rintro ⟨hs, hu⟩
        refine ⟨le_of_not_gt fun huc => ?_, hu.2⟩
        have := hleast _ hs
        nlinarith [mul_pos (hhPos n) (sub_pos.mpr huc)]
      · intro hu
        have hcu := mul_le_mul_of_nonneg_left hu.1 (hhPos n).le
        have hc1 := mul_le_mul_of_nonneg_right hc.2.le (hhPos n).le
        refine ⟨hInterval.out hxLimit hrS ⟨by linarith, by nlinarith [hu.2, hhPos n]⟩,
          ⟨by linarith [hu.1, hc.2], hu.2⟩⟩
  obtain ⟨d, b, hd, hdb, hb, hWindow⟩ := hWindow
  have hMass : ∀ᶠ n in atTop,
      ν.real (Set.Icc (xEval n - h n) (xEval n + h n)) ≤ (4 * (1 + |f xLimit|)) * h n := by
    obtain ⟨δ, hδ, hloc⟩ := hLocal
    filter_upwards [hWindow, hShift, Metric.tendsto_nhds.mp hhZero (δ / 2) (by positivity)] with n hw hs hs'
    let q := xEval n + h n * d
    let r := xEval n + h n * b
    have hqmem : d ∈ lpDensityRegion S (xEval n) (h n) ∩ Set.Icc (-1 : ℝ) 1 := by
      rw [hw]; exact ⟨le_rfl, hdb.le⟩
    have hrmem : b ∈ lpDensityRegion S (xEval n) (h n) ∩ Set.Icc (-1 : ℝ) 1 := by
      rw [hw]; exact ⟨hdb.le, le_rfl⟩
    have hqr : q ≤ r := by dsimp [q, r]; gcongr <;> exact (hhPos n).le
    have hbound (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
        |xEval n + h n * u - xLimit| ≤ 2 * h n := by
      have hm : |u| ≤ 1 := abs_le.mpr (by simpa using hu)
      calc
        _ = |(xEval n - xLimit) + h n * u| := by ring_nf
        _ ≤ |xEval n - xLimit| + |h n * u| := abs_add_le _ _
        _ ≤ 2 * h n := by rw [abs_mul, abs_of_pos (hhPos n)]; nlinarith [hhPos n]
    have hq := hbound d hqmem.2
    have hr := hbound b hrmem.2
    rw [Real.dist_eq, sub_zero, abs_of_pos (hhPos n)] at hs'
    have hFq := hloc q hqmem.1 (lt_of_le_of_lt hq (by linarith))
    have hFr := hloc r hrmem.1 (lt_of_le_of_lt hr (by linarith))
    have hsub : Set.Icc (xEval n - h n) (xEval n + h n) ∩ S ⊆ Set.Icc q r := by
      intro t ht
      let u := (t - xEval n) / h n
      have heu : h n * u = t - xEval n := by dsimp [u]; field_simp [(hhPos n).ne']
      have hum : u ∈ lpDensityRegion S (xEval n) (h n) ∩ Set.Icc (-1 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · change xEval n + h n * u ∈ S
          rw [heu]; convert ht.2 using 1 <;> ring
        · exact ⟨by dsimp [u]; rw [le_div_iff₀ (hhPos n)]; linarith [ht.1.1],
            by dsimp [u]; rw [div_le_iff₀ (hhPos n)]; linarith [ht.1.2]⟩
      rw [hw] at hum
      have h1 := mul_le_mul_of_nonneg_left hum.1 (hhPos n).le
      have h2 := mul_le_mul_of_nonneg_left hum.2 (hhPos n).le
      rw [heu] at h1 h2
      exact ⟨by dsimp [q]; linarith, by dsimp [r]; linarith⟩
    have hIcc : ν (Set.Icc q r) = ν (Set.Ioc q r) := by
      have hsmall : Set.Ioc q r ⊆ Set.Icc q r := fun _ ht => ⟨ht.1.le, ht.2⟩
      apply le_antisymm _ (measure_mono hsmall)
      have hsu : Set.Icc q r ⊆ Set.Ioc q r ∪ {q} := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with he | hlt
        · exact Or.inr (Set.mem_singleton_iff.mpr he.symm)
        · exact Or.inl ⟨hlt, ht.2⟩
      exact (measure_mono hsu).trans ((measure_union_le _ _).trans (by rw [hSingle, add_zero]))
    have hReal : ν.real (Set.Icc q r) = F r - F q := by
      have he : ν.real (Set.Icc q r) = ν.real (Set.Ioc q r) := by
        change (ν (Set.Icc q r)).toReal = (ν (Set.Ioc q r)).toReal
        rw [hIcc]
      rw [he, ← Set.Iic_diff_Iic, measureReal_diff (Set.Iic_subset_Iic.mpr hqr) measurableSet_Iic,
        hCDF]
      simp only [cdf_eq_real]
    calc
      _ = ν.real (Set.Icc (xEval n - h n) (xEval n + h n) ∩ S) := by
        unfold Measure.real
        rw [measure_inter_conull hNull]
      _ ≤ ν.real (Set.Icc q r) := measureReal_mono hsub
      _ = F r - F q := hReal
      _ ≤ (4 * (1 + |f xLimit|)) * h n := by
        have h1 := le_abs_self (F r - F xLimit)
        have h2 := neg_abs_le (F q - F xLimit)
        change |q - xLimit| ≤ _ at hq
        change |r - xLimit| ≤ _ at hr
        have h3 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 1 + |f xLimit| by positivity)
        have h4 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + |f xLimit| by positivity)
        linarith
  let J := Set.Icc d b
  let r := lpDensityBasis p
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun i j =>
    ∫ u in J, r u i * r u j * K u
  let H (i j : Fin (p + 1)) (u v : ℝ) :=
    min u v * r u i * r v j * K u * K v
  let G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun i j =>
    ∫ u in J, ∫ v in J, H i j u v
  have hJsub : J ⊆ Set.Icc (-1 : ℝ) 1 := fun u hu => ⟨hd.trans hu.1, hu.2.trans hb⟩
  have hKJ := hKCont.mono hJsub
  have hKzero (u : ℝ) (hu : u ∉ Set.Icc (-1 : ℝ) 1) : K u = 0 := by
    by_contra hn
    exact hu (hKSupport ▸ subset_closure (show u ∈ Function.support K from hn))
  have hRclosed (x a : ℝ) : IsClosed (lpDensityRegion S x a) := by
    change IsClosed ((fun u : ℝ => x + a * u) ⁻¹' S)
    exact hClosed.preimage (by fun_prop)
  have hCut (x a : ℝ) (g : ℝ → ℝ)
      (hg : ∀ u ∉ Set.Icc (-1 : ℝ) 1, g u = 0) :
      (∫ u in lpDensityRegion S x a, g u) =
        ∫ u in lpDensityRegion S x a ∩ Set.Icc (-1 : ℝ) 1, g u := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (hRclosed x a).measurableSet
      Set.inter_subset_left
    intro u hu
    exact hg u (fun h => hu.2 ⟨hu.1, h⟩)
  have hFactors : ∀ᶠ n in atTop, A n = f (xEval n) • M ∧ B n = f (xEval n) ^ 3 • G := by
    filter_upwards [hWindow] with n hw
    constructor
    · ext i j
      change f (xEval n) * (∫ u in lpDensityRegion S (xEval n) (h n), r u i * r u j * K u) =
        f (xEval n) * (∫ u in J, r u i * r u j * K u)
      rw [hCut _ _ _ (fun u hu => by rw [hKzero u hu, mul_zero]), hw]
    · ext i j
      let R := lpDensityRegion S (xEval n) (h n)
      change f (xEval n) ^ 3 * (∫ u in R, ∫ v in R, H i j u v) =
        f (xEval n) ^ 3 * (∫ u in J, ∫ v in J, H i j u v)
      congr 1
      have hain (u : ℝ) : (∫ v in R, H i j u v) = ∫ v in J, H i j u v := by
        change (∫ v in lpDensityRegion S (xEval n) (h n), H i j u v) = _
        rw [hCut _ _ _ (fun v hv => by simp [H, hKzero v hv]), hw]
      simp only [hain]
      change (∫ u in lpDensityRegion S (xEval n) (h n), ∫ v in J, H i j u v) = _
      rw [hCut _ _ _ (fun u hu => by simp [H, hKzero u hu]), hw]
  have hr (i : Fin (p + 1)) : Continuous (fun u => r u i) := by
    dsimp [r, lpDensityBasis]
    fun_prop
  have hMcont (i j : Fin (p + 1)) : ContinuousOn (fun u => r u i * r u j * K u) J :=
    ((hr i).continuousOn.mul (hr j).continuousOn).mul hKJ
  have hMInt (i j : Fin (p + 1)) : IntegrableOn (fun u => r u i * r u j * K u) J :=
    (hMcont i j).integrableOn_compact isCompact_Icc
  have hMsym : M.transpose = M := by
    ext i j
    change (∫ u in J, r u j * r u i * K u) = ∫ u in J, r u i * r u j * K u
    congr 1
    funext u
    ring
  let P (z : Fin (p + 1) → ℝ) (u : ℝ) := ∑ i : Fin (p + 1), z i * r u i
  have hPcont (z : Fin (p + 1) → ℝ) : Continuous (P z) := by
    dsimp only [P]
    fun_prop (disch := assumption)
  have hPnz (z : Fin (p + 1) → ℝ) (hz : z ≠ 0) :
      ∃ u ∈ J, P z u ≠ 0 ∧ 0 < K u := by
    let Q : Polynomial ℝ := ∑ i : Fin (p + 1), Polynomial.monomial i.val (z i)
    have heval (u : ℝ) : Q.eval u = P z u := by
      simp [Q, P, r, lpDensityBasis, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    have hcoeff (i : Fin (p + 1)) : Q.coeff i.val = z i := by
      classical
      let c : Polynomial ℝ →+ ℝ :=
        { toFun := fun q => q.coeff i.val
          map_zero' := by simp
          map_add' := fun a b => Polynomial.coeff_add a b i.val }
      change c (∑ j : Fin (p + 1), Polynomial.monomial j.val (z j)) = _
      rw [map_sum]
      change (∑ j : Fin (p + 1), (Polynomial.monomial j.val (z j)).coeff i.val) = _
      simp [Polynomial.coeff_monomial, Fin.val_inj]
    have hQ : Q ≠ 0 := by
      intro hn
      apply hz
      funext i
      rw [← hcoeff i, hn]
      simp
    obtain ⟨t, ht, htne⟩ : ∃ t ∈ Set.Ioo d b, P z t ≠ 0 := by
      by_contra! hno
      have hsub : Set.Ioo d b ⊆ {x | Q.IsRoot x} := by
        intro u hu
        change Q.eval u = 0
        rw [heval]; exact hno u hu
      exact ((Set.Ioo_infinite hdb).mono hsub) (Polynomial.finite_setOf_isRoot hQ)
    let O := Set.Ioo d b ∩ {u : ℝ | P z u ≠ 0}
    have hO : IsOpen O := by
      apply isOpen_Ioo.inter
      change IsOpen ((P z) ⁻¹' ({0} : Set ℝ)ᶜ)
      exact isClosed_singleton.isOpen_compl.preimage (hPcont z)
    have htJ : t ∈ J := ⟨ht.1.le, ht.2.le⟩
    have htCl : t ∈ closure (Function.support K) := hKSupport.symm ▸ hJsub htJ
    obtain ⟨u, hu, huK⟩ := mem_closure_iff.mp htCl O hO ⟨ht, htne⟩
    exact ⟨u, ⟨hu.1.1.le, hu.1.2.le⟩, hu.2, lt_of_le_of_ne (hKNonneg u) (Ne.symm huK)⟩
  have hMVec (z : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
      M.mulVec z i = ∫ u in J, r u i * (P z u * K u) := by
    change (∑ j : Fin (p + 1), (∫ u in J, r u i * r u j * K u) * z j) = _
    simp_rw [← integral_mul_const]
    rw [← integral_finset_sum _ (fun j _ => (hMInt i j).mul_const (z j))]
    congr 1
    funext u
    simp only [P, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hMpos : M.PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · change M.conjTranspose = M
      simpa [Matrix.conjTranspose, Matrix.transpose] using hMsym
    · intro z hz
      have heq : dotProduct (star z) (M.mulVec z) = ∫ u in J, P z u ^ 2 * K u := by
        change (∑ i : Fin (p + 1), star (z i) * M.mulVec z i) = _
        simp_rw [star_trivial, hMVec, ← integral_const_mul]
        rw [← integral_finset_sum _]
        · congr 1
          funext u
          rw [pow_two]
          nth_rw 2 [show P z u = ∑ i : Fin (p + 1), z i * r u i from rfl]
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        · intro i _
          exact ((((hr i).continuousOn.mul ((hPcont z).continuousOn.mul hKJ)).integrableOn_compact
            isCompact_Icc).const_mul (z i))
      rw [heq]
      change 0 < ∫ u in Set.Icc d b, P z u ^ 2 * K u
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hdb.le]
      apply intervalIntegral.integral_pos hdb (((hPcont z).continuousOn.pow 2).mul hKJ)
      · intro u _; exact mul_nonneg (sq_nonneg _) (hKNonneg u)
      · obtain ⟨u, hu, hne, hku⟩ := hPnz z hz
        exact ⟨u, hu, mul_pos (sq_pos_of_ne_zero hne) hku⟩
  have hMdet : M.det ≠ 0 := ne_of_gt hMpos.det_pos
  let z := M⁻¹.mulVec e
  let L : ℝ → ℝ := fun u => P z u * K u
  have hL : ContinuousOn L J := (hPcont z).continuousOn.mul hKJ
  have hMz : M.mulVec z = e := by
    change M.mulVec (M⁻¹.mulVec e) = e
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet), Matrix.one_mulVec]
  let i0 : Fin (p + 1) := ⟨0, by omega⟩
  let i1 : Fin (p + 1) := ⟨1, by omega⟩
  have hZero : (∫ u in J, L u) = 0 := by
    have hi := congrFun hMz i0
    rw [hMVec] at hi
    simpa [r, lpDensityBasis, i0, e, lpDensitySlopeVector, L] using hi
  have hOne : (∫ u in J, u * L u) = 1 := by
    have hi := congrFun hMz i1
    rw [hMVec] at hi
    simpa [r, lpDensityBasis, i1, e, lpDensitySlopeVector, L] using hi
  have hHright (i j : Fin (p + 1)) (u : ℝ) : IntegrableOn (H i j u) J := by
    have hm : Continuous (fun v : ℝ => min u v) := by fun_prop
    exact (((hm.continuousOn.mul continuousOn_const).mul (hr j).continuousOn).mul
      continuousOn_const |>.mul hKJ).integrableOn_compact isCompact_Icc
  have hHouter (i j : Fin (p + 1)) : IntegrableOn (fun u => ∫ v in J, H i j u v) J := by
    let μ : Measure ℝ := volume.restrict J
    have hprod : ContinuousOn (fun uv : ℝ × ℝ => H i j uv.1 uv.2) (J ×ˢ J) := by
      have hm : Continuous (fun uv : ℝ × ℝ => min uv.1 uv.2) := by fun_prop
      have hri : Continuous (fun uv : ℝ × ℝ => r uv.1 i) := (hr i).comp continuous_fst
      have hrj : Continuous (fun uv : ℝ × ℝ => r uv.2 j) := (hr j).comp continuous_snd
      exact ((((hm.continuousOn.mul hri.continuousOn).mul hrj.continuousOn).mul
        (hKJ.comp continuous_fst.continuousOn (fun _ hu => hu.1))).mul
        (hKJ.comp continuous_snd.continuousOn (fun _ hu => hu.2)))
    have hInt : Integrable (fun uv : ℝ × ℝ => H i j uv.1 uv.2) (μ.prod μ) := by
      rw [show μ.prod μ = ((volume : Measure ℝ).prod volume).restrict (J ×ˢ J) from
        Measure.prod_restrict J J]
      exact hprod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hInt.integral_prod_left
  let κ := dotProduct e (M⁻¹.mulVec (G.mulVec z))
  have hInvSym : M⁻¹.transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMsym]
  have hκsym : κ = dotProduct z (G.mulVec z) := by
    dsimp only [κ, z]
    rw [Matrix.dotProduct_mulVec, ← hInvSym, Matrix.vecMul_transpose, hInvSym]
  have hκeq : κ = ∫ u in J, ∫ v in J, min u v * L u * L v := by
    rw [hκsym]
    change (∑ i : Fin (p + 1), z i * ∑ j : Fin (p + 1),
      (∫ u in J, ∫ v in J, H i j u v) * z j) = _
    simp only [Finset.mul_sum]
    have hterm (i j : Fin (p + 1)) :
        z i * (∫ u in J, ∫ v in J, H i j u v) * z j =
          ∫ u in J, ∫ v in J, z i * H i j u v * z j := by
      simp [integral_mul_const, integral_const_mul]
    simp_rw [← mul_assoc, hterm]
    have hWI (i j : Fin (p + 1)) (u : ℝ) :
        IntegrableOn (fun v => z i * H i j u v * z j) J :=
      ((hHright i j u).const_mul (z i)).mul_const (z j)
    have hWO (i j : Fin (p + 1)) :
        IntegrableOn (fun u => ∫ v in J, z i * H i j u v * z j) J := by
      simp only [integral_mul_const, integral_const_mul]
      exact ((hHouter i j).const_mul (z i)).mul_const (z j)
    have hsumO (i : Fin (p + 1)) :=
      integral_finset_sum Finset.univ (fun j _ => hWO i j)
    simp_rw [← hsumO]
    rw [← integral_finset_sum Finset.univ (fun i _ =>
      MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => hWO i j))]
    congr 1
    funext u
    have hsumI (i : Fin (p + 1)) :=
      integral_finset_sum Finset.univ (fun j _ => hWI i j u)
    simp_rw [← hsumI]
    rw [← integral_finset_sum Finset.univ (fun i _ =>
      MeasureTheory.integrable_finset_sum Finset.univ (fun j _ => hWI i j u))]
    congr 1
    funext v
    simp only [L, P, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [H]
    ring
  have hκpos : 0 < κ := by
    rw [hκeq]
    exact min_kernel_positive_of_moments_7394ff65 d b hdb L hL hZero hOne
  have hfLower : ∀ᶠ n in atTop, f xLimit / 2 ≤ f (xEval n) := by
    filter_upwards [Metric.tendsto_nhds.mp hfConv (f xLimit / 2) (by positivity)] with n hn
    rw [Real.dist_eq] at hn
    have hl := neg_abs_le (f (xEval n) - f xLimit)
    linarith
  have hTail : ∀ᶠ n in atTop, (A n).det ≠ 0 ∧
      (A n)⁻¹ = (f (xEval n))⁻¹ • M⁻¹ ∧ B n = f (xEval n) ^ 3 • G := by
    filter_upwards [hfLower, hFactors] with n hf hn
    have hpos : 0 < f (xEval n) := lt_of_lt_of_le (by positivity) hf
    have hdet : (A n).det ≠ 0 := by
      rw [hn.1, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hpos.ne') hMdet
    refine ⟨hdet, ?_, hn.2⟩
    let N := (f (xEval n))⁻¹ • M⁻¹
    have hAN : A n * N = 1 := by
      dsimp only [N]
      rw [hn.1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hpos.ne',
        one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet)]
    calc
      (A n)⁻¹ = (A n)⁻¹ * (A n * N) := by rw [hAN, mul_one]
      _ = N := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mul]
  have hVariance : Tendsto variance atTop (𝓝 (f xLimit * κ)) := by
    apply (hfConv.mul_const κ).congr'
    filter_upwards [hTail, hfLower] with n hn hf
    have hpos : 0 < f (xEval n) := lt_of_lt_of_le (by positivity) hf
    change f (xEval n) * κ = dotProduct e ((A n)⁻¹.mulVec ((B n).mulVec ((A n)⁻¹.mulVec e)))
    rw [hn.2.1, hn.2.2]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    change f (xEval n) * κ = (f (xEval n))⁻¹ * (f (xEval n) ^ 3 * ((f (xEval n))⁻¹ * κ))
    field_simp [hpos.ne']
  let U : ℝ := ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |M⁻¹ i j|
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hEntry (i j : Fin (p + 1)) : |M⁻¹ i j| ≤ U := by
    calc
      _ ≤ ∑ k : Fin (p + 1), |M⁻¹ i k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ U := by
        change (∑ k : Fin (p + 1), |M⁻¹ i k|) ≤
          ∑ a : Fin (p + 1), ∑ k : Fin (p + 1), |M⁻¹ a k|
        exact Finset.single_le_sum (f := fun a : Fin (p + 1) => ∑ k : Fin (p + 1), |M⁻¹ a k|)
          (fun a _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨hTail.mono (fun n hn => hn.1), f xLimit * κ, (f xLimit / 2)⁻¹ * U,
    4 * (1 + |f xLimit|), mul_pos hDensityPos hκpos, by positivity, by positivity,
    hVariance, ?_, hMass⟩
  filter_upwards [hTail, hfLower] with n hn hf
  intro i j
  have hhalf : 0 < f xLimit / 2 := by positivity
  have hpos := hhalf.trans_le hf
  rw [hn.2.1, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  exact mul_le_mul ((inv_le_inv₀ hpos hhalf).mpr hf) (hEntry i j) (abs_nonneg _) (by positivity)
  /- @proof-region region.target-node.session.f4b706cfc431778f end -/

end Statlib.Imported
