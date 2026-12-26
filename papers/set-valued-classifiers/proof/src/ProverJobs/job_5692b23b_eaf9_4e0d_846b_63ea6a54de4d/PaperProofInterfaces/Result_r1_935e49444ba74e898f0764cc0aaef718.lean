import Lean
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Vocabulary
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.ProvedNodes
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Base

namespace PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_14 {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (gamma c1 c2 s0 : ℝ) (hGamma : 0 < gamma) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hs0 : 0 < s0) :
    (∀ {K : ℕ}, 0 < K →
      ∀ (P : Measure (S × Fin K)) [IsProbabilityMeasure P]
        (p : S × Fin K → ℝ≥0∞) (pClass : Fin K → S → ℝ≥0∞) (post : S × Fin K → ℝ),
        Label14Population S P p pClass post →
        ∀ (alphaY : Fin K → ℝ), (∀ y : Fin K, alphaY y ∈ Set.Ioo (0 : ℝ) 1) →
          let GY : Fin K → ℝ → ℝ := label14ClassCDF P post
          let tY : Fin K → ℝ := fun y : Fin K => label14Quantile (GY y) (alphaY y)
          let oracleClass : Fin K → Set S := fun y : Fin K => {x : S | tY y ≤ post (x, y)}
          (∀ y : Fin K, (label14Conditional P y).real (oracleClass y) = 1 - alphaY y) →
          label14DensityCondition GY tY gamma c1 c2 s0 →
          ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 2 ≤ n0 ∧
            ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
              (n : ℕ), n0 ≤ n →
              ∀ (draw : Fin n → Ω → S × Fin K) (estimate : Ω → S × Fin K → ℝ)
                (eps delta : ℝ), label14SamplingAccuracy P μ post draw estimate eps delta →
                1 - (K : ℝ) * delta - (n : ℝ)⁻¹ ≤
                  μ.real {ω : Ω |
                    ∃ present : ∀ y : Fin K,
                        (label14ClassIndices (fun i : Fin n => draw i ω) y).Nonempty,
                      ∀ y : Fin K,
                        (label14Conditional P y).real
                          (symmDiff (label14FittedClass (fun i : Fin n => draw i ω)
                            (estimate ω) y (alphaY y) (present y)) (oracleClass y)) ≤
                        c * (Real.rpow eps gamma + Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))}) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ {K : ℕ}, 0 < K →
        ∀ (P : Measure (S × Fin K)) [IsProbabilityMeasure P]
          (p : S × Fin K → ℝ≥0∞) (pClass : Fin K → S → ℝ≥0∞) (post : S × Fin K → ℝ),
          Label14Population S P p pClass post →
          ∀ (alpha : ℝ), alpha ∈ Set.Ioo (0 : ℝ) 1 →
            let GY : Fin K → ℝ → ℝ := label14ClassCDF P post
            let tAlpha : ℝ := label14Quantile (label14TotalCDF P post) alpha
            let oracleTotal : Set (S × Fin K) := {z | tAlpha ≤ post z}
            P {z : S × Fin K | post z = tAlpha} = 0 →
            label14DensityCondition GY (fun _ : Fin K => tAlpha) gamma c1 c2 s0 →
            ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
              (n : ℕ) (hn : 0 < n)
              (draw : Fin n → Ω → S × Fin K) (estimate : Ω → S × Fin K → ℝ)
              (eps delta : ℝ), label14SamplingAccuracy P μ post draw estimate eps delta →
                1 - (K : ℝ) * delta - (n : ℝ)⁻¹ ≤
                  μ.real {ω : Ω |
                    P.real (symmDiff (label14FittedTotal hn (fun i : Fin n => draw i ω)
                        (estimate ω) alpha) oracleTotal) ≤
                    c * (Real.rpow eps gamma +
                      (K : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))})
:= by
  /- @proof-region region.root.12d7f3d3e67b begin -/
  classical
  let D : ℝ := max (c2 * (1 + (2 : ℝ) ^ gamma)) ((2 / s0) ^ gamma)
  have hD : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let R : ℕ → ℝ := fun n => Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hRpos (n : ℕ) (hn : 2 ≤ n) : 0 < R n := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact Real.sqrt_pos.2 (div_pos (Real.log_pos hn') (by linarith))
  have hDscale (eps b : ℝ) (heps : 0 ≤ eps) (hb : 0 < b) :
      D * (2 * eps + 2 * b) ^ gamma ≤ 4 ^ gamma * D * (eps ^ gamma + b ^ gamma) := by
    have hm : 0 ≤ max eps b := heps.trans (le_max_left _ _)
    have hB : 2 * eps + 2 * b ≤ 4 * max eps b := by
      linarith [le_max_left eps b, le_max_right eps b]
    have hpow := Real.rpow_le_rpow (show 0 ≤ 2 * eps + 2 * b by positivity) hB hGamma.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hm] at hpow
    have hmax : (max eps b) ^ gamma ≤ eps ^ gamma + b ^ gamma := by
      rcases le_total eps b with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg heps gamma]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb.le gamma]
    calc
      _ ≤ D * (4 ^ gamma * (max eps b) ^ gamma) := mul_le_mul_of_nonneg_left hpow hD.le
      _ = (4 ^ gamma * D) * (max eps b) ^ gamma := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hLarge (eps b : ℝ) (heps : 0 ≤ eps) (hb : 0 < b)
      (h : s0 < 2 * (2 * eps + 2 * b)) : 1 ≤ D * (2 * eps + 2 * b) ^ gamma := by
    let B : ℝ := 2 * eps + 2 * b
    have hB : 0 < B := by dsimp [B]; positivity
    have hh : 1 ≤ (2 / s0) * B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs0]; linarith
    calc
      1 = (1 : ℝ) ^ gamma := by simp
      _ ≤ ((2 / s0) * B) ^ gamma := Real.rpow_le_rpow (by norm_num) hh hGamma.le
      _ = (2 / s0) ^ gamma * B ^ gamma := Real.mul_rpow (by positivity) hB.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hB.le _)
  have hRadius (r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
      let b := (2 * r / a) ^ (1 / gamma)
      0 < b ∧ b ^ gamma = 2 * r / a := by
    dsimp
    have hbase : 0 < 2 * r / a := by positivity
    refine ⟨by positivity, ?_⟩
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hGamma.ne']
    simp
  have hRate (eps b r a : ℝ) (heps : 0 ≤ eps) (hr : 0 ≤ r)
      (hp : b ^ gamma = (2 / a) * r) :
      4 ^ gamma * D * (eps ^ gamma + b ^ gamma) ≤
        (4 ^ gamma * D * max 1 (2 / a)) * (eps ^ gamma + r) := by
    rw [hp, mul_assoc (4 ^ gamma * D)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add]
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (2 / a)) (Real.rpow_nonneg heps gamma)
    rw [one_mul] at h1
    exact add_le_add h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
  have hEndpoints (F : ℝ → ℝ) (hF : Monotone F) (t beta b : ℝ)
      (ht : F t = beta) (hb : 0 < b) (hb0 : b ≤ s0)
      (hloc : ∀ s ∈ Set.Icc (-s0) s0, c1 * |s| ^ gamma ≤ |F (t + s) - F t|) :
      F (t - b) ≤ beta - c1 * b ^ gamma ∧ beta + c1 * b ^ gamma ≤ F (t + b) := by
    have hl := hloc (-b) ⟨by linarith, by linarith⟩
    have hu := hloc b ⟨by linarith, hb0⟩
    rw [abs_neg, abs_of_pos hb, abs_of_nonpos (sub_nonpos.mpr (hF (show t + -b ≤ t by linarith))), ht, ← sub_eq_add_neg] at hl
    rw [abs_of_pos hb, abs_of_nonneg (sub_nonneg.mpr (hF (show t ≤ t + b by linarith))), ht] at hu
    exact ⟨by linarith, by linarith⟩
  have hBand {X : Type} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
      (f w : X → ℝ) (hf : Measurable f) (eps b t q : ℝ) (heps : 0 ≤ eps) (hb : 0 < b)
      (hErr : ∀ x, |w x - f x| ≤ eps)
      (hlo : t - 2 * b - eps ≤ q) (hhi : q ≤ t + 2 * b + eps)
      (hu : ∀ s ∈ Set.Icc (-s0) s0,
        |Q.real {x | f x ≤ t + s} - Q.real {x | f x ≤ t}| ≤ c2 * |s| ^ gamma) :
      Q.real (symmDiff {x | q ≤ w x} {x | t ≤ f x}) ≤
        4 ^ gamma * D * (eps ^ gamma + b ^ gamma) := by
    apply le_trans _ (hDscale eps b heps hb)
    by_cases h : 2 * (2 * eps + 2 * b) ≤ s0
    · exact (label14_local_disagreement_band_b8890873 Q f w hf eps b t q s0 c2 gamma
        heps hErr hb hs0 hc2 hGamma hlo hhi h hu).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _ : c2 * (1 + (2 : ℝ) ^ gamma) ≤ D)
          (Real.rpow_nonneg (show 0 ≤ 2 * eps + 2 * b by positivity) _))
    · exact measureReal_le_one.trans (hLarge eps b heps hb (lt_of_not_ge h))
  have hRlim : Filter.Tendsto R Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    simpa only [R, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (h.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hError {K : ℕ} {Ω : Type u_1} (post : S × Fin K → ℝ)
      (estimate : Ω → S × Fin K → ℝ) (eps : ℝ) (heps : 0 < eps) (ω : Ω)
      (hgood : ∀ y : Fin K, ¬ ENNReal.ofReal eps ≤
        ⨆ x : S, ENNReal.ofReal |estimate ω (x,y) - post (x,y)|) :
      ∀ z, |estimate ω z - post z| ≤ eps := by
    rintro ⟨x,y⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff heps).mp
      ((le_iSup (fun x : S => ENNReal.ofReal |estimate ω (x,y) - post (x,y)|) x).trans_lt
        (lt_of_not_ge (hgood y)))).le
  have hCover {Ω : Type u_1} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {ι : Type} (I : Finset ι) (bad : ι → Set Ω) (good : Set Ω)
      (lim : ι → ℝ) (hbad : ∀ i ∈ I, μ.real (bad i) ≤ lim i)
      (hgood : ∀ ω, (∀ i ∈ I, ω ∉ bad i) → ω ∈ good) :
      1 - ∑ i ∈ I, lim i ≤ μ.real good := by
    have hsub : (Set.univ : Set Ω) ⊆ good ∪ (⋃ i ∈ I, bad i) := by
      intro ω _
      by_cases h : ∀ i ∈ I, ω ∉ bad i
      · exact Or.inl (hgood ω h)
      · push_neg at h
        rcases h with ⟨i, hi, hw⟩
        exact Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, hw⟩⟩)
    have h : 1 ≤ μ.real good + ∑ i ∈ I, lim i := calc
      1 = μ.real Set.univ := by simp [Measure.real]
      _ ≤ μ.real (good ∪ (⋃ i ∈ I, bad i)) := measureReal_mono hsub
      _ ≤ μ.real good + μ.real (⋃ i ∈ I, bad i) := measureReal_union_le _ _
      _ ≤ _ := add_le_add_right ((measureReal_biUnion_finset_le I bad).trans
        (Finset.sum_le_sum hbad)) _
    linarith
  have hTestReal {Ω : Type u_1} [MeasurableSpace Ω] (μ : Measure Ω)
      (E : Set Ω) (n : ℕ) (hn : 2 ≤ n)
      (h : μ E ≤ ENNReal.ofReal ((n : ℝ) ^ (-(2 : ℤ)))) :
      μ.real E ≤ ((n : ℝ) ^ 2)⁻¹ := by
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hr := ENNReal.toReal_mono (by simp : ENNReal.ofReal ((n : ℝ) ^ (-(2 : ℤ))) ≠ ⊤) h
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    simpa [Measure.real, zpow_neg] using hr
  have hBudget (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n) :
      (m : ℝ) * ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      _ = _ := by field_simp
  constructor
  · intro K hK P hP p pClass post hPop alphaY hAlpha GY tY oracleClass hOracle hLoc
    have hDis := label14_fiber_disintegration_2b88ebc4 hK P hPop.hPrior
    letI (y : Fin K) : IsProbabilityMeasure (label14Conditional P y) := hDis.1 y
    have hMeas (y : Fin K) : Measurable (fun x : S => post (x, y)) :=
      hPop.hPostMeas.comp (measurable_id.prodMk measurable_const)
    have hCenter (y : Fin K) : GY y (tY y) = alphaY y :=
      label14_cdf_center_a03bc144 (label14Conditional P y) (fun x => post (x,y))
        (hMeas y) (fun x => hPop.hPostRange (x,y)) (tY y) (alphaY y) gamma c2 s0
        (hAlpha y) hGamma hc2 hs0 (fun s hs => (hLoc y s hs).2) (Or.inl (hOracle y))
    have hnK : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0,hK⟩⟩
    obtain ⟨y0, _, hy0⟩ := Finset.exists_min_image Finset.univ (fun y : Fin K => P.real (label14Fiber y)) hnK
    let rho := P.real (label14Fiber y0)
    have hrho : 0 < rho := hPop.hPrior y0
    have hrho_le (y : Fin K) : rho ≤ P.real (label14Fiber y) := hy0 y (Finset.mem_univ y)
    let a := rho * c1
    have ha : 0 < a := mul_pos hrho hc1
    have hsmall := hRlim.eventually (Iio_mem_nhds (show 0 < a * s0 ^ gamma / 2 by positivity))
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hsmall
    refine ⟨4 ^ gamma * D * max 1 (2 / a), by positivity, max N (max 2 (2*K)), by omega, ?_⟩
    intro Ω inst μ hμ n hn draw estimate eps delta hAcc
    have hn2 : 2 ≤ n := by omega
    have hnK' : 2*K ≤ n := by omega
    obtain ⟨hDraw,hInd,hLaw,_,heps,hdelta,hAcc⟩ := hAcc
    let b := (2 * R n / a) ^ (1 / gamma)
    obtain ⟨hb,hpow⟩ : 0 < b ∧ b ^ gamma = 2 * R n / a := hRadius (R n) a (hRpos n hn2) ha
    have hb0 : b ≤ s0 := by
      by_contra! h
      have h1 := Real.rpow_lt_rpow hs0.le h hGamma
      have h2 : R n < a * s0 ^ gamma / 2 := hN n (by omega)
      rw [hpow, lt_div_iff₀ ha] at h1
      linarith
    have hMargin (y : Fin K) : 2 * R n ≤ P.real (label14Fiber y) * c1 * b ^ gamma := by
      calc
        _ = a * b ^ gamma := by rw [hpow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hrho_le y) hc1.le) (by positivity)
    let T (y : Fin K) (u : ℝ) (ω : Ω) : ℝ :=
      ∑ i : Fin n, (label14Fiber y).indicator
        (fun z : S × Fin K => (if post z < u then (1 : ℝ) else 0) - alphaY y) (draw i ω)
    let L (y : Fin K) : Set Ω := {ω | 0 ≤ T y (tY y - 2*b) ω}
    let U (y : Fin K) : Set Ω := {ω | T y (tY y + 2*b) ω ≤ 0}
    let A (y : Fin K) : Set Ω := {ω | ENNReal.ofReal eps ≤
      ⨆ x : S, ENNReal.ofReal |estimate ω (x,y) - post (x,y)|}
    have hTest (y : Fin K) : μ.real (L y) ≤ ((n : ℝ)^2)⁻¹ ∧ μ.real (U y) ≤ ((n : ℝ)^2)⁻¹ := by
      have hMon : Monotone (GY y) := fun u v huv =>
        measureReal_mono (fun x hx => le_trans hx huv : {x : S | post (x,y) ≤ u} ⊆ {x : S | post (x,y) ≤ v})
      have he := hEndpoints (GY y) hMon (tY y) (alphaY y) b (hCenter y) hb hb0
        (fun s hs => (hLoc y s hs).1)
      have hfib (u : ℝ) : P.real (label14Fiber y ∩ {z | post z ≤ u}) =
          P.real (label14Fiber y) * GY y u := by
        rw [Set.inter_comm]
        exact (hDis.2 _ (measurableSet_le hPop.hPostMeas measurable_const)).1 y
      have hgate : MeasurableSet (label14Fiber (A := S) y) :=
        measurableSet_eq_fun measurable_snd measurable_const
      have hh := label14_gated_endpoint_tests_1abd5062 P μ n hn2 draw hDraw hInd hLaw
        (label14Fiber y) hgate post hPop.hPostMeas (alphaY y) (tY y) b c1 gamma (hAlpha y)
        hb hc1 hGamma (by rw [hfib]; exact mul_le_mul_of_nonneg_left he.1 (hPop.hPrior y).le)
        (by rw [hfib]; exact mul_le_mul_of_nonneg_left he.2 (hPop.hPrior y).le) (hMargin y)
      exact ⟨hTestReal μ (L y) n hn2 hh.1, hTestReal μ (U y) n hn2 hh.2⟩
    have hSum (y : Fin K) (u : ℝ) (ω : Ω) :
        (∑ i ∈ label14ClassIndices (fun i => draw i ω) y,
          ((if post (draw i ω) < u then (1 : ℝ) else 0) - alphaY y)) = T y u ω := by
      rw [label14ClassIndices, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp [Set.indicator, label14Fiber]
    have hPoint (ω : Ω) (haω : ∀ y, ω ∉ A y) (hlω : ∀ y, ω ∉ L y) (huω : ∀ y, ω ∉ U y) :
        ∃ present : ∀ y, (label14ClassIndices (fun i => draw i ω) y).Nonempty,
          ∀ y, (label14Conditional P y).real
            (symmDiff (label14FittedClass (fun i => draw i ω) (estimate ω) y (alphaY y) (present y)) (oracleClass y)) ≤
              (4 ^ gamma * D * max 1 (2 / a)) * (eps ^ gamma + R n) := by
      have hErr := hError post estimate eps heps ω haω
      have hbr (y : Fin K) := label14_empirical_cutoff_bracket_19924552
        (label14ClassIndices (fun i => draw i ω) y) (fun i => post (draw i ω))
        (fun i => estimate ω (draw i ω)) (tY y) b eps (alphaY y) hb heps.le
        (hAlpha y).1 (hAlpha y).2 (fun i _ => hErr (draw i ω))
        (by rw [hSum]; exact lt_of_not_ge (hlω y)) (by rw [hSum]; exact lt_of_not_ge (huω y))
      choose present hbr using hbr
      refine ⟨present, fun y => ?_⟩
      let q := label14EmpiricalCutoff (label14ClassIndices (fun i => draw i ω) y)
        (present y) (fun i => estimate ω (draw i ω)) (alphaY y)
      have hq : tY y - 2*b - eps ≤ q ∧ q ≤ tY y + 2*b + eps := hbr y
      have hu (s : ℝ) (hs : s ∈ Set.Icc (-s0) s0) :
          |(label14Conditional P y).real {x | post (x,y) ≤ tY y + s} -
            (label14Conditional P y).real {x | post (x,y) ≤ tY y}| ≤ c2 * |s| ^ gamma := (hLoc y s hs).2
      letI : IsProbabilityMeasure (label14Conditional P y) := hDis.1 y
      have hh : (label14Conditional P y).real
          (symmDiff {x : S | q ≤ estimate ω (x,y)} {x : S | tY y ≤ post (x,y)}) ≤
            4 ^ gamma * D * (eps ^ gamma + b ^ gamma) := by
        exact hBand (X := S) (label14Conditional P y) (fun x => post (x,y)) (fun x => estimate ω (x,y))
          (hMeas y) eps b (tY y) q heps.le hb (fun x => hErr (x,y)) hq.1 hq.2 hu
      have hp : b ^ gamma = 2 / a * R n := by rw [hpow]; ring
      exact hh.trans (hRate eps b (R n) a heps.le (hRpos n hn2).le hp)
    let bad (y : Fin K) := A y ∪ (L y ∪ U y)
    let k := ((n : ℝ)^2)⁻¹
    have hbad (y : Fin K) : μ.real (bad y) ≤ delta + 2*k := calc
      _ ≤ μ.real (A y) + μ.real (L y ∪ U y) := measureReal_union_le _ _
      _ ≤ μ.real (A y) + (μ.real (L y) + μ.real (U y)) :=
        add_le_add_right (measureReal_union_le _ _) _
      _ ≤ delta + 2*k := by linarith [hAcc y, (hTest y).1, (hTest y).2]
    refine le_trans ?_ (hCover μ Finset.univ bad _ (fun _ => delta + 2*k) (fun y _ => hbad y) ?_)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hh := hBudget n (2*K) hn2 hnK'
      push_cast at hh
      change (2 * (K : ℝ)) * k ≤ (n : ℝ)⁻¹ at hh
      nlinarith only [hh]
    · intro ω hω
      have hh (y : Fin K) : ω ∉ bad y := hω y (Finset.mem_univ y)
      exact hPoint ω (fun y h => hh y (Or.inl h)) (fun y h => hh y (Or.inr (Or.inl h)))
        (fun y h => hh y (Or.inr (Or.inr h)))
  · refine ⟨4 ^ gamma * D * max 1 (2 / c1), by positivity, ?_⟩
    intro K hK P hP p pClass post hPop alpha hAlpha GY t oracleTotal hAtom hLoc
    have hDis := label14_fiber_disintegration_2b88ebc4 hK P hPop.hPrior
    letI (y : Fin K) : IsProbabilityMeasure (label14Conditional P y) := hDis.1 y
    let π (y : Fin K) := P.real (label14Fiber y)
    have hπ (y : Fin K) : 0 ≤ π y := (hPop.hPrior y).le
    have hsumπ : ∑ y : Fin K, π y = 1 := by
      have hh := (hDis.2 Set.univ MeasurableSet.univ).2
      simpa [Measure.real, π] using hh.symm
    let F (u : ℝ) := P.real {z | post z ≤ u}
    have hMix (u : ℝ) : F u = ∑ y : Fin K, π y * GY y u :=
      (hDis.2 _ (measurableSet_le hPop.hPostMeas measurable_const)).2
    have hF : Monotone F := fun u v huv =>
      measureReal_mono (fun z hz => le_trans hz huv : {z | post z ≤ u} ⊆ {z | post z ≤ v})
    have hGY (y : Fin K) : Monotone (GY y) := fun u v huv =>
      measureReal_mono (fun x hx => le_trans hx huv : {x : S | post (x,y) ≤ u} ⊆ {x : S | post (x,y) ≤ v})
    have hAbs (u v : ℝ) (huv : u ≤ v) :
        F v - F u = ∑ y : Fin K, π y * |GY y v - GY y u| := by
      rw [hMix v, hMix u, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_of_nonneg (sub_nonneg.mpr (hGY y huv)), mul_sub]
    have hAbs' (s : ℝ) : |F (t+s) - F t| = ∑ y : Fin K, π y * |GY y (t+s) - GY y t| := by
      rcases le_total t (t+s) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr (hF h)), hAbs t (t+s) h]
      · rw [abs_of_nonpos (sub_nonpos.mpr (hF h)), neg_sub, hAbs (t+s) t h]
        apply Finset.sum_congr rfl
        intro y _
        rw [← neg_sub (GY y (t+s)) (GY y t), abs_neg]
    have hWeighted (v : ℝ) : ∑ y : Fin K, π y * v = v := by rw [← Finset.sum_mul, hsumπ, one_mul]
    have hLocal (s : ℝ) (hs : s ∈ Set.Icc (-s0) s0) :
        c1 * |s| ^ gamma ≤ |F (t+s) - F t| ∧ |F (t+s) - F t| ≤ c2 * |s| ^ gamma := by
      rw [hAbs']
      constructor
      · calc
          _ = ∑ y : Fin K, π y * (c1 * |s| ^ gamma) := (hWeighted _).symm
          _ ≤ _ := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hLoc y s hs).1 (hπ y))
      · calc
          _ ≤ ∑ y : Fin K, π y * (c2 * |s| ^ gamma) :=
            Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hLoc y s hs).2 (hπ y))
          _ = _ := hWeighted _
    have ht : t = label14Quantile F alpha := by
      have hEq : label14TotalCDF P post = F := funext (fun u => (hMix u).symm)
      change label14Quantile (label14TotalCDF P post) alpha = _
      rw [hEq]
    have hCenter : F t = alpha := label14_cdf_center_a03bc144 P post hPop.hPostMeas hPop.hPostRange
      t alpha gamma c2 s0 hAlpha hGamma hc2 hs0 (fun s hs => (hLocal s hs).2) (Or.inr ht)
    intro Ω inst μ hμ n hn draw estimate eps delta hAcc
    obtain ⟨hDraw,hInd,hLaw,_,heps,hdelta,hAcc⟩ := hAcc
    by_cases hn2 : 2 ≤ n
    swap
    · have hn1 : n = 1 := by omega
      have hn1' : (n : ℝ) = 1 := by exact_mod_cast hn1
      have hnon := mul_nonneg (by positivity : (0 : ℝ) ≤ K) hdelta.1
      exact le_trans (by rw [hn1', inv_one]; linarith) measureReal_nonneg
    let b := (2 * R n / c1) ^ (1 / gamma)
    obtain ⟨hb,hpow⟩ : 0 < b ∧ b ^ gamma = 2 * R n / c1 := hRadius (R n) c1 (hRpos n hn2) hc1
    let c := 4 ^ gamma * D * max 1 (2 / c1)
    have hc : 0 < c := by dsimp [c]; positivity
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hRate' : 4 ^ gamma * D * (eps ^ gamma + b ^ gamma) ≤ c * (eps ^ gamma + (K : ℝ) * R n) := by
      have hr := (hRpos n hn2).le
      have hp : b ^ gamma = 2 / c1 * R n := by rw [hpow]; ring
      apply (hRate eps b (R n) c1 heps.le hr hp).trans
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact add_le_add_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK' hr) _
    let good : Set Ω := {ω | P.real (symmDiff (label14FittedTotal hn (fun i => draw i ω)
      (estimate ω) alpha) oracleTotal) ≤ c * (eps ^ gamma + (K : ℝ) * R n)}
    change 1 - (K : ℝ) * delta - (n : ℝ)⁻¹ ≤ μ.real good
    by_cases hB : 2 * (2 * eps + 2 * b) ≤ s0
    swap
    · have hgood : good = Set.univ := by
        apply Set.eq_univ_of_forall
        intro ω
        exact measureReal_le_one.trans ((hLarge eps b heps.le hb (lt_of_not_ge hB)).trans
          ((hDscale eps b heps.le hb).trans hRate'))
      rw [hgood]
      simpa [Measure.real] using (show 1 - (K : ℝ) * delta - (n : ℝ)⁻¹ ≤ 1 by
        have hh := mul_nonneg (by positivity : (0 : ℝ) ≤ K) hdelta.1
        have hh' : 0 ≤ (n : ℝ)⁻¹ := by positivity
        linarith)
    have hb0 : b ≤ s0 := by linarith [heps.le, hb.le]
    have he := hEndpoints F hF t alpha b hCenter hb hb0 (fun s hs => (hLocal s hs).1)
    have h1 : P.real (Set.univ : Set (S × Fin K)) = 1 := by simp [Measure.real]
    have hM : 2 * R n ≤ P.real (Set.univ : Set (S × Fin K)) * c1 * b ^ gamma := by
      rw [h1, one_mul, hpow]
      exact le_of_eq (by field_simp)
    let T (u : ℝ) (ω : Ω) : ℝ := ∑ i : Fin n, ((if post (draw i ω) < u then (1 : ℝ) else 0) - alpha)
    let L : Set Ω := {ω | 0 ≤ T (t - 2*b) ω}
    let U : Set Ω := {ω | T (t + 2*b) ω ≤ 0}
    let A (y : Fin K) : Set Ω := {ω | ENNReal.ofReal eps ≤
      ⨆ x : S, ENNReal.ofReal |estimate ω (x,y) - post (x,y)|}
    have hT := label14_gated_endpoint_tests_1abd5062 P μ n hn2 draw hDraw hInd hLaw
      Set.univ MeasurableSet.univ post hPop.hPostMeas alpha t b c1 gamma hAlpha hb hc1 hGamma
      (by simpa only [h1, one_mul, Set.univ_inter] using he.1)
      (by simpa only [h1, one_mul, Set.univ_inter] using he.2) hM
    let k := ((n : ℝ)^2)⁻¹
    have hkpos : 0 ≤ k := by dsimp [k]; positivity
    have hbL : μ L ≤ ENNReal.ofReal k := by simpa [Set.indicator, L, T, k, zpow_neg] using hT.1
    have hbU : μ U ≤ ENNReal.ofReal k := by simpa [Set.indicator, U, T, k, zpow_neg] using hT.2
    have htoReal (E : Set Ω) (hE : μ E ≤ ENNReal.ofReal k) : μ.real E ≤ k := by
      have hh := ENNReal.toReal_mono (by simp : ENNReal.ofReal k ≠ ⊤) hE
      rwa [ENNReal.toReal_ofReal hkpos] at hh
    have hL := htoReal L hbL
    have hU := htoReal U hbU
    have hPoint (ω : Ω) (haω : ∀ y, ω ∉ A y) (hlω : ω ∉ L) (huω : ω ∉ U) : ω ∈ good := by
      have hErr : ∀ z, |estimate ω z - post z| ≤ eps := by
        rintro ⟨x,y⟩
        exact ((ENNReal.ofReal_lt_ofReal_iff heps).mp
          ((le_iSup (fun x : S => ENNReal.ofReal |estimate ω (x,y) - post (x,y)|) x).trans_lt
            (lt_of_not_ge (haω y)))).le
      obtain ⟨present,hbr⟩ := label14_empirical_cutoff_bracket_19924552 Finset.univ
        (fun i => post (draw i ω)) (fun i => estimate ω (draw i ω)) t b eps alpha hb heps.le
        hAlpha.1 hAlpha.2 (fun i _ => hErr (draw i ω)) (lt_of_not_ge hlω) (lt_of_not_ge huω)
      let q := label14EmpiricalCutoff Finset.univ present (fun i => estimate ω (draw i ω)) alpha
      have hq : t - 2*b - eps ≤ q ∧ q ≤ t + 2*b + eps := hbr
      have hh := hBand P post (estimate ω) hPop.hPostMeas eps b t q heps.le hb hErr hq.1 hq.2
        (fun s hs => (hLocal s hs).2)
      exact hh.trans hRate'
    have hsub : (Set.univ : Set Ω) ⊆ good ∪ ((⋃ y ∈ (Finset.univ : Finset (Fin K)), A y) ∪ (L ∪ U)) := by
      intro ω _
      by_cases hh : ω ∈ (⋃ y ∈ (Finset.univ : Finset (Fin K)), A y) ∪ (L ∪ U)
      · exact Or.inr hh
      · exact Or.inl (hPoint ω (fun y hy => hh (Or.inl (Set.mem_iUnion.2
          ⟨y, Set.mem_iUnion.2 ⟨Finset.mem_univ y, hy⟩⟩)))
          (fun h => hh (Or.inr (Or.inl h))) (fun h => hh (Or.inr (Or.inr h))))
    have hA : μ.real (⋃ y ∈ (Finset.univ : Finset (Fin K)), A y) ≤ (K : ℝ) * delta := by
      apply (measureReal_biUnion_finset_le Finset.univ A).trans
      calc
        _ ≤ ∑ _y : Fin K, delta := Finset.sum_le_sum (fun y _ => hAcc y)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hLU : μ.real (L ∪ U) ≤ (n : ℝ)⁻¹ := by
      have hh := hBudget n 2 hn2 hn2
      have h' := (measureReal_union_le L U).trans (add_le_add hL hU)
      norm_num at hh
      change 2 * k ≤ (n : ℝ)⁻¹ at hh
      linarith
    have hBad := (measureReal_union_le (⋃ y ∈ (Finset.univ : Finset (Fin K)), A y) (L ∪ U)).trans
      (add_le_add hA hLU)
    have hFinal : 1 ≤ μ.real good + ((K : ℝ) * delta + (n : ℝ)⁻¹) := calc
      1 = μ.real Set.univ := by simp [Measure.real]
      _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add_right hBad _)
    linarith
  /- @proof-region region.root.12d7f3d3e67b end -/

end Statlib.Imported

