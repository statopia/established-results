import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

theorem Theorem_3_2
    (d : ℕ) (Omega : Set (Vec d)) (hCompact : IsCompact Omega)
    (hConvex : Convex ℝ Omega) (hZero : (0 : Vec d) ∈ Omega)
    (wStar : Vec d → Vec d) (hMeasurable : Measurable wStar)
    (hSelected : ∀ z : Vec d, wStar z ∈ argmax Omega z)
    (mu : Vec d) (hMu : mu ≠ 0)
    (hSmooth : ∃ U : Set (Vec d), IsOpen U ∧ mu ∈ U ∧
      ContDiffOn ℝ 2 (support Omega) U)
    (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper) :
    let H : Mat d := hessian (support Omega) mu
    let C : Set (Mat d) := covClass d lower upper
    (∀ (M : ℝ), 0 < M → ∀ A : Mat d, A ∈ C →
      Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * minimaxRegret Omega (k + 1) M mu A)
        atTop (𝓝 ((1 / 2 : ℝ) * bayesBenchmark M A H))) ∧
    (∀ A : Mat d, A ∈ C →
      Tendsto (fun M : ℝ => (1 / 2 : ℝ) * bayesBenchmark M A H)
        atTop (𝓝 ((1 / 2 : ℝ) * Matrix.trace (A * H)))) ∧
    (∀ (M : ℝ), 0 < M →
      Tendsto (fun k : ℕ =>
        ⨆ A : {B : Mat d // B ∈ C}, ⨆ t : Ball d M,
          |((k + 1 : ℕ) : ℝ) * expectedRegret Omega (k + 1)
              (localMean (k + 1) mu (t : Vec d)) (A : Mat d)
              (fun x : Fin (k + 1) → Vec d => wStar (sampleMean x)) -
            (1 / 2 : ℝ) * Matrix.trace ((A : Mat d) * H)|)
        atTop (𝓝 (0 : ℝ)))
:= by
  /- @proof-region region.root.bef773a0e013 begin -/
  dsimp only
  let H : Mat d := hessian (support Omega) mu
  have hsmooth := smooth_support_quadratic_remainder_ed3a6525 d Omega hCompact
    mu (wStar mu) (hSelected mu) hSmooth
  have hH : H.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · change H.conjTranspose = H
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hsmooth.1.1
    · intro x
      have hx := hsmooth.1.2 (WithLp.toLp 2 x : Vec d)
      simpa [quadratic, WithLp.ofLp_toLp, dotProduct, Matrix.mulVec, Finset.mul_sum,
        mul_assoc] using hx
  have hGaussian (A : Mat d) (hA : A ∈ covClass d lower upper) :
      IsProbabilityMeasure (gaussianLaw (0 : Vec d) A) := by
    have hs : ((1 / 2 : ℝ) • (A + A.transpose)).PosSemidef := by
      have heq : (1 / 2 : ℝ) • (A + A.transpose) = A := by
        rw [hA.1]
        ext i j
        change (1 / 2 : ℝ) * (A i j + A i j) = A i j
        ring
      rw [heq, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · change A.conjTranspose = A
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hA.1
      · intro x
        have hx := (hA.2 (WithLp.toLp 2 x : Vec d)).1
        have hx' := (show 0 ≤ lower * ‖(WithLp.toLp 2 x : Vec d)‖ ^ 2 by positivity).trans hx
        simpa [quadratic, WithLp.ofLp_toLp, dotProduct, Matrix.mulVec, Finset.mul_sum,
          mul_assoc] using hx'
    unfold gaussianLaw Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hs]
    have hm : Measurable (fun y : Fin d → ℝ => (0 : Vec d).ofLp + hs.sqrt.mulVec y) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    letI := Measure.isProbabilityMeasure_map (μ := Measure.pi
      (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)) hm.aemeasurable
    exact Measure.isProbabilityMeasure_map (WithLp.measurable_toLp 2 _).aemeasurable
  refine ⟨?_, ?_, ?_⟩
  · intro M hM A hA
    obtain ⟨e, he_nonneg, he, hTaylor⟩ := hsmooth.2 M hM
    have hgap (n : ℕ) (hn : 1 ≤ n) :=
      local_minimax_jensen_gap_52efee3f d n hn M hM mu lower upper hLower hBounds
        A hA Omega hCompact hConvex hZero wStar hMeasurable hSelected
    let r : Vec d → ℝ := fun v => support Omega (mu + v) - support Omega mu -
      inner ℝ (wStar mu) v
    let F (k : ℕ) (p : Prior d M) : ℝ :=
      ∫ q, (r ((Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ • q.1) -
        r ((Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ • posteriorMean p.val A q)) ∂(shiftLaw p.val A)
    let B (p : Prior d M) : ℝ :=
      ∫ q, quadratic H (q.1 - posteriorMean p.val A q) ∂(shiftLaw p.val A)
    have hpost (p : Prior d M) :=
      bounded_prior_posterior_quadratic_6dcd1a6f d M hM p lower upper hLower hBounds A hA
    haveI : IsProbabilityMeasure (gaussianLaw (0 : Vec d) A) := hGaussian A hA
    have hQ : Continuous (quadratic H) := by
      unfold quadratic
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).mul continuous_const).mul
          (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)
    have hQbound : ∃ b : ℝ, ∀ v : Vec d, ‖v‖ ≤ 2 * M → |quadratic H v| ≤ b := by
      have hc := (isCompact_closedBall (0 : Vec d) (2 * M)).image hQ.abs
      obtain ⟨b, hb⟩ := hc.bddAbove
      refine ⟨b, fun v hv => hb ⟨v, ?_, rfl⟩⟩
      simpa using hv
    obtain ⟨b, hb⟩ := hQbound
    have hB : BddAbove (Set.range B) := by
      refine ⟨b, ?_⟩
      rintro _ ⟨p, rfl⟩
      letI : IsProbabilityMeasure (shiftLaw p.val A) := by
        unfold shiftLaw
        infer_instance
      have hp : ∀ᵐ q ∂(shiftLaw p.val A),
          ‖quadratic H (q.1 - posteriorMean p.val A q)‖ ≤ b := by
        filter_upwards [(hpost p).1] with q hq
        rw [Real.norm_eq_abs]
        apply hb
        linarith [norm_sub_le q.1 (posteriorMean p.val A q), hq.1, hq.2]
      have hh := norm_integral_le_of_norm_le_const hp
      rw [probReal_univ, mul_one] at hh
      exact (le_abs_self _).trans hh
    have hI : Nonempty (Prior d M) := by
      let p : ProbabilityMeasure (Vec d) := ⟨Measure.dirac 0, inferInstance⟩
      refine ⟨⟨p, ?_⟩⟩
      change Measure.dirac (0 : Vec d) {t : Vec d | ¬ ‖t‖ ≤ M} = 0
      simp [hM.le]
    letI := hI
    have he2 : Tendsto (fun k => 2 * e k) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using he.const_mul (2 : ℝ)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hev : ∀ᶠ k in atTop, 2 * e k < ε := (tendsto_order.1 he2).2 ε hε
    rw [eventually_atTop] at hev hTaylor
    obtain ⟨N, hN⟩ := hev
    obtain ⟨N', hN'⟩ := hTaylor
    refine ⟨max N N', ?_⟩
    intro k hk
    have hkT := hN' k ((le_max_right N N').trans hk)
    have hkE := hN k ((le_max_left N N').trans hk)
    have hn : 1 ≤ k + 1 := by omega
    have hnreal : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcompare (p : Prior d M) :
        |((k + 1 : ℕ) : ℝ) * F k p - B p / 2| ≤ 2 * e k := by
      let ν := shiftLaw p.val A
      letI : IsProbabilityMeasure ν := by
        unfold ν shiftLaw
        infer_instance
      let m := posteriorMean p.val A
      let c := (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹
      let J : Vec d × Vec d → ℝ := fun q => ((k + 1 : ℕ) : ℝ) *
        (r (c • q.1) - r (c • m q))
      let Q : Vec d × Vec d → ℝ := fun q => (quadratic H q.1 - quadratic H (m q)) / 2
      have hpoint : ∀ᵐ q ∂ν, ‖J q - Q q‖ ≤ 2 * e k := by
        filter_upwards [(hpost p).1] with q hq
        have hu : |((k + 1 : ℕ) : ℝ) * r (c • q.1) - quadratic H q.1 / 2| ≤ e k :=
          hkT q.1 hq.1
        have hv : |((k + 1 : ℕ) : ℝ) * r (c • m q) - quadratic H (m q) / 2| ≤ e k :=
          hkT (m q) hq.2
        rw [Real.norm_eq_abs]
        apply abs_le.mpr
        dsimp [J, Q]
        constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2,
          (abs_le.mp hv).1, (abs_le.mp hv).2]
      have hQint : Integrable Q ν := by
        apply (integrable_const b).mono'
        · have hm : AEStronglyMeasurable m ν := (integrable_condExp (f := Prod.fst)).aestronglyMeasurable
          have hf : AEStronglyMeasurable (fun q : Vec d × Vec d => quadratic H q.1) ν :=
            (hQ.comp continuous_fst).aestronglyMeasurable
          have hg : AEStronglyMeasurable (fun q => quadratic H (m q)) ν :=
            hQ.comp_aestronglyMeasurable hm
          simpa only [Q, div_eq_mul_inv] using (hf.sub hg).mul
            (aestronglyMeasurable_const (b := ((2 : ℝ)⁻¹)))
        · filter_upwards [(hpost p).1] with q hq
          have hu := hb q.1 (by linarith [hq.1])
          have hv := hb (m q) (by linarith [hq.2])
          rw [Real.norm_eq_abs]
          dsimp [Q]
          apply abs_le.mpr
          constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2,
            (abs_le.mp hv).1, (abs_le.mp hv).2]
      have hJint : Integrable J ν := by
        have hsupport : Measurable (support Omega) := by
          have heq : support Omega = fun z => inner ℝ (wStar z) z := by
            funext z
            exact (hSelected z).2.symm
          rw [heq]
          exact hMeasurable.inner measurable_id
        have hrmeas : Measurable r := by
          dsimp [r]
          exact ((hsupport.comp (by fun_prop)).sub measurable_const).sub
            (measurable_const.inner measurable_id)
        have hm : AEStronglyMeasurable m ν := (integrable_condExp (f := Prod.fst)).aestronglyMeasurable
        have hc : Continuous (fun v : Vec d => c • v) := by fun_prop
        have hJT : AEStronglyMeasurable (fun q : Vec d × Vec d => r (c • q.1)) ν :=
          (hrmeas.comp (hc.comp continuous_fst).measurable).aestronglyMeasurable
        have hJm : AEStronglyMeasurable (fun q => r (c • m q)) ν :=
          hrmeas.comp_aemeasurable (hc.comp_aestronglyMeasurable hm).aemeasurable |>.aestronglyMeasurable
        apply (hQint.norm.add (integrable_const (2 * e k))).mono'
        · exact aestronglyMeasurable_const.mul (hJT.sub hJm)
        · filter_upwards [hpoint] with q hq
          change ‖J q‖ ≤ ‖Q q‖ + 2 * e k
          have hh := norm_sub_le (J q - Q q) (-Q q)
          rw [norm_neg, sub_neg_eq_add, sub_add_cancel] at hh
          linarith
      have herror := norm_integral_le_of_norm_le_const hpoint
      rw [probReal_univ, mul_one, integral_sub hJint hQint, Real.norm_eq_abs] at herror
      have hJeq : (∫ q, J q ∂ν) = ((k + 1 : ℕ) : ℝ) * F k p := by
        exact integral_const_mul _ _
      have hQeq : (∫ q, Q q ∂ν) = B p / 2 := by
        dsimp [Q]
        rw [integral_div, (hpost p).2 H hsmooth.1.1]
      rwa [hJeq, hQeq] at herror
    rw [Real.dist_eq, hgap _ hn]
    change |((k + 1 : ℕ) : ℝ) * (⨆ p, F k p) - (1 / 2 : ℝ) * (⨆ p, B p)| < ε
    suffices hh : |((k + 1 : ℕ) : ℝ) * (⨆ p, F k p) - (1 / 2 : ℝ) * (⨆ p, B p)| ≤
        2 * e k from hh.trans_lt hkE
    rw [Real.mul_iSup_of_nonneg hnreal.le, Real.mul_iSup_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 1 / 2)]
    let X (p : Prior d M) := ((k + 1 : ℕ) : ℝ) * F k p
    let Y (p : Prior d M) := (1 / 2 : ℝ) * B p
    change |(⨆ p, X p) - (⨆ p, Y p)| ≤ 2 * e k
    have hXY (p : Prior d M) : |X p - Y p| ≤ 2 * e k := by
      convert hcompare p using 2 <;> dsimp [X, Y] <;> ring
    have hY : BddAbove (Set.range Y) := by
      obtain ⟨b, hb⟩ := hB
      refine ⟨(1 / 2 : ℝ) * b, ?_⟩
      rintro _ ⟨p, rfl⟩
      exact mul_le_mul_of_nonneg_left (hb ⟨p, rfl⟩) (by norm_num)
    have hX : BddAbove (Set.range X) := by
      refine ⟨(⨆ p, Y p) + 2 * e k, ?_⟩
      rintro _ ⟨p, rfl⟩
      linarith [(abs_le.mp (hXY p)).2, le_ciSup hY p]
    apply abs_le.mpr
    constructor
    · have hh : (⨆ p, Y p) ≤ (⨆ p, X p) + 2 * e k := by
        apply ciSup_le
        intro p
        linarith [(abs_le.mp (hXY p)).1, le_ciSup hX p]
      linarith
    · have hh : (⨆ p, X p) ≤ (⨆ p, Y p) + 2 * e k := by
        apply ciSup_le
        intro p
        linarith [(abs_le.mp (hXY p)).2, le_ciSup hY p]
      linarith
  · intro A hA
    exact (expanding_bayes_radius_aaa18fe0 d lower upper hLower hBounds A hA H hH).const_mul
      (1 / 2 : ℝ)
  · intro M hM
    obtain ⟨r, K, R, eta, hr, hK, hR, heta_nonneg, heta, hbound⟩ :=
      saa_uniform_bound_12b9ef8b d Omega hCompact hConvex hZero wStar hMeasurable
        hSelected mu hSmooth lower upper hLower hBounds
    let G := gaussianLaw (0 : Vec d) (1 : Mat d)
    let S (u : ℝ) : Set (Vec d) := {g | u / Real.sqrt upper < ‖g‖}
    let D (u : ℝ) : ℝ := upper * ∫ g in S u, ‖g‖ ^ (2 : ℕ) ∂G
    have hupper : 0 < upper := hLower.trans_le hBounds
    have hsu : 0 < Real.sqrt upper := by positivity
    have hGI : Integrable (fun g : Vec d => ‖g‖ ^ (2 : ℕ)) G := by
      let P := Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
      have hp : ((1 / 2 : ℝ) • ((1 : Mat d) + (1 : Mat d).transpose)).PosSemidef := by
        have hm : (1 / 2 : ℝ) • ((1 : Mat d) + (1 : Mat d).transpose) = 1 := by
          rw [Matrix.transpose_one]
          ext i j
          change (1 / 2 : ℝ) * ((1 : Mat d) i j + (1 : Mat d) i j) = (1 : Mat d) i j
          ring
        rw [hm]
        exact Matrix.PosSemidef.one
      let V : Mat d := hp.sqrt
      have heq : G = Measure.map ((WithLp.toLp 2 : (Fin d → ℝ) → Vec d) ∘ V.mulVec) P := by
        unfold G gaussianLaw Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        rw [dif_pos hp]
        have hm : Measurable V.mulVec := by
          unfold Matrix.mulVec dotProduct
          fun_prop
        rw [← Measure.map_map (WithLp.measurable_toLp 2 _) hm]
        congr 1
        simp [V, P]
      rw [heq]
      have hm : Measurable V.mulVec := by
        unfold Matrix.mulVec dotProduct
        fun_prop
      apply (integrable_map_measure (by fun_prop)
        ((WithLp.measurable_toLp 2 _).comp hm).aemeasurable).2
      have hn (u : Fin d → ℝ) : ‖(WithLp.toLp 2 u : Vec d)‖ ^ 2 = ∑ i, u i ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [Real.norm_eq_abs, sq_abs]
      simp only [hn]
      apply integrable_finset_sum
      intro i _
      have hi : MemLp (fun y => V.mulVec y i) 2 P := by
        unfold Matrix.mulVec dotProduct
        apply memLp_finset_sum
        intro j _
        have hj : MemLp (fun y => y j) 2 P := by
          have h := Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
            (μ₀ := 0) (v := 1) 1 2 (by simp)
          simpa [P, Function.comp_def, Function.eval] using h.comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) j)
        exact hj.const_mul (V i j)
      have hh := (hi.norm_rpow (by simp) (by simp)).integrable le_rfl
      simpa [Real.norm_eq_abs, Real.rpow_natCast, sq_abs] using hh
    have hD : Tendsto D atTop (𝓝 0) := by
      have hSmeas (u : ℝ) : MeasurableSet (S u) := by
        change MeasurableSet {g : Vec d | u / Real.sqrt upper < ‖g‖}
        exact measurableSet_lt measurable_const continuous_norm.measurable
      have hAnti : Antitone S := by
        intro u v huv g hg
        exact (div_le_div_of_nonneg_right huv hsu.le).trans_lt hg
      have hEmpty : (⋂ u, S u) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro g hg
        have hh := Set.mem_iInter.mp hg (‖g‖ * Real.sqrt upper)
        change ‖g‖ * Real.sqrt upper / Real.sqrt upper < ‖g‖ at hh
        have heq : ‖g‖ * Real.sqrt upper / Real.sqrt upper = ‖g‖ := by
          field_simp
        rw [heq] at hh
        exact (lt_irrefl (‖g‖)) hh
      have htail := tendsto_setIntegral_of_antitone (μ := G) hSmeas hAnti
        ⟨0, hGI.integrableOn (s := S 0)⟩
      rw [hEmpty, setIntegral_empty] at htail
      simpa only [D, mul_zero] using htail.const_mul upper
    have hCov : Nonempty {A : Mat d // A ∈ covClass d lower upper} := by
      refine ⟨⟨lower • (1 : Mat d), ?_⟩⟩
      refine ⟨by rw [Matrix.transpose_smul, Matrix.transpose_one], ?_⟩
      intro x
      have hq : quadratic (lower • (1 : Mat d)) x = lower * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp only [quadratic, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        simp_rw [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hq]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right hBounds (sq_nonneg _)⟩
    letI := hCov
    letI : Nonempty (Ball d M) := ⟨⟨0, by simpa using hM.le⟩⟩
    let N (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ)
    have hN : Tendsto N atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hsqrt : Tendsto (fun k => Real.sqrt (N k)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hN
    have hsmall (a : ℝ) : Tendsto (fun k => a / Real.sqrt (N k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hKL : ∀ᶠ L in atTop, K * D L < ε / 2 := by
      have hh : Tendsto (fun L => K * D L) atTop (𝓝 0) := by
        simpa only [mul_zero] using hD.const_mul K
      exact hh.eventually_lt_const (by positivity)
    obtain ⟨L, hL, hKL⟩ := ((eventually_gt_atTop (0 : ℝ)).and hKL).exists
    have hsM := (hsmall M).eventually_le_const (show 0 < r / 2 by positivity)
    have hsL := (hsmall (M + L)).eventually_le_const hr
    have hEta : Tendsto (fun k => eta ((M + L) / Real.sqrt (N k))) atTop (𝓝 0) := by
      apply heta.comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hsmall (M + L), ?_⟩
      filter_upwards [hsL] with k hk
      refine ⟨?_, hk⟩
      have hnk : 0 < N k := by dsimp [N]; positivity
      positivity
    have hExp : Tendsto (fun k => N k * Real.exp (-(r ^ 2 * N k) / (16 * upper)))
        atTop (𝓝 0) := by
      have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1
        (r ^ 2 / (16 * upper)) (by positivity)).comp hN
      convert hh using 1
      funext k
      simp only [Function.comp_apply, Real.rpow_one]
      congr 2
      ring
    have hThird : Tendsto (fun k => 2 * N k * R * (‖mu‖ + M / Real.sqrt (N k)) *
        Real.rpow 2 ((d : ℝ) / 2) * Real.exp (-(r ^ 2 * N k) / (16 * upper))) atTop (𝓝 0) := by
      have hh := (((tendsto_const_nhds (x := ‖mu‖)).add (hsmall M)).mul hExp).const_mul
        (2 * R * Real.rpow 2 ((d : ℝ) / 2))
      rw [mul_zero, mul_zero] at hh
      convert hh using 1
      funext k
      ring
    have hFar : Tendsto (fun k => (K / 2) * D (r * Real.sqrt (N k) / 2)) atTop (𝓝 0) := by
      have hh := hD.comp ((hsqrt.const_mul_atTop hr).atTop_div_const (show (0 : ℝ) < 2 by norm_num))
      simpa only [Function.comp_apply, mul_zero] using hh.const_mul (K / 2)
    let E (k : ℕ) : ℝ := (L ^ 2 / 2) * eta ((M + L) / Real.sqrt (N k)) +
      (2 * N k * R * (‖mu‖ + M / Real.sqrt (N k)) * Real.rpow 2 ((d : ℝ) / 2) *
        Real.exp (-(r ^ 2 * N k) / (16 * upper))) +
      (K / 2) * D (r * Real.sqrt (N k) / 2)
    have hE : Tendsto E atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((hEta.const_mul (L ^ 2 / 2)).add hThird).add hFar
    have hEs := hE.eventually_lt_const (show 0 < ε / 2 by positivity)
    have hEventually : ∀ᶠ k in atTop, dist
        (⨆ A : {A : Mat d // A ∈ covClass d lower upper}, ⨆ t : Ball d M,
          |N k * expectedRegret Omega (k + 1) (localMean (k + 1) mu (t : Vec d)) (A : Mat d)
            (fun x => wStar (sampleMean x)) - (1 / 2 : ℝ) * Matrix.trace ((A : Mat d) * H)|)
        0 < ε := by
      filter_upwards [hsM, hsL, hEs] with k hkM hkL hkE
      let Err (A : {A : Mat d // A ∈ covClass d lower upper}) (t : Ball d M) : ℝ :=
        |N k * expectedRegret Omega (k + 1) (localMean (k + 1) mu (t : Vec d)) (A : Mat d)
            (fun x => wStar (sampleMean x)) - (1 / 2 : ℝ) * Matrix.trace ((A : Mat d) * H)|
      have hErr (A) (t) : Err A t ≤ E k + K * D L := by
        have hh := hbound M L hM hL (k + 1) (by omega) hkM hkL A.val A.property t.val t.property
        have hhalf : (1 / 2 : ℝ) * Matrix.trace (A.val * H) = Matrix.trace (A.val * H) / 2 := by ring
        have hrew : Err A t = |N k * expectedRegret Omega (k + 1)
            (localMean (k + 1) mu t.val) A.val (fun x => wStar (sampleMean x)) -
              Matrix.trace (A.val * H) / 2| := by
          dsimp only [Err]
          rw [hhalf]
        rw [hrew]
        calc
          _ ≤ (L ^ 2 / 2) * eta ((M + L) / Real.sqrt (N k)) + K * D L +
              (2 * N k * R * (‖mu‖ + M / Real.sqrt (N k)) * Real.rpow 2 ((d : ℝ) / 2) *
                Real.exp (-(r ^ 2 * N k) / (16 * upper))) +
              (K / 2) * D (r * Real.sqrt (N k) / 2) := hh
          _ = E k + K * D L := by dsimp only [E]; ring
      change dist (⨆ A, ⨆ t, Err A t) 0 < ε
      rw [Real.dist_eq, sub_zero]
      have hsup (A) : (⨆ t, Err A t) ≤ E k + K * D L := ciSup_le (hErr A)
      have hnonneg : 0 ≤ (⨆ A, ⨆ t, Err A t) := by
        let A := Classical.choice hCov
        let t : Ball d M := ⟨0, by simpa using hM.le⟩
        have h1 : BddAbove (Set.range (Err A)) := ⟨_, by rintro _ ⟨s, rfl⟩; exact hErr A s⟩
        have h2 : BddAbove (Set.range fun A => ⨆ t, Err A t) :=
          ⟨_, by rintro _ ⟨B, rfl⟩; exact hsup B⟩
        exact (abs_nonneg _).trans ((le_ciSup h1 t).trans (le_ciSup h2 A))
      rw [abs_of_nonneg hnonneg]
      exact (ciSup_le hsup).trans_lt (by linarith)
    exact eventually_atTop.mp hEventually
  /- @proof-region region.root.bef773a0e013 end -/

end Statlib.Imported
