import Lean
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Vocabulary
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.ProvedNodes
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Base

namespace PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison

lemma paper_b8373908d6d64bf085b2d496ff7601b0
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p : ℕ}
    (theta0 : Vec p) (reference : ProbabilityMeasure X)
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (reference : Measure X))
    (hFisher : (fisher (reference : Measure X) score).PosDef)
    (lam : ℝ≥0∞) (hlam_pos : 0 < lam) (hlam_finite : lam < ⊤) :
    let P0 : Measure X := (reference : Measure X)
    ∃ C : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ C R) ∧
      ∀ (Theta : Set (Vec p)) (hopen : IsOpen Theta) (hzero : theta0 ∈ Theta)
        (P : Vec p → ProbabilityMeasure X) (hreference : P theta0 = reference)
        (mu : Measure X) (density : Vec p → X → ℝ)
        (hdensity : ∀ theta : Vec p, theta ∈ Theta →
          HasDensity (P theta : Measure X) mu (density theta))
        (hdqm : DQM mu density Theta theta0 score)
        (epsilon delta : ℕ → ℝ)
        (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
        (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
        (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
        (htau : Tendsto (tau epsilon delta) atTop atTop)
        (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
        (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 lam)),
        (∀ part : PositivePartition P0,
          let sPart : X → Vec p := frozenScore part score
          let pPart : Vec p → X → ℝ := fun theta => frozenDensity part (P theta) (density theta0)
          (∀ theta : Vec p, theta ∈ Theta →
            HasDensity (frozenLaw part (P theta)) mu (pPart theta)) ∧
          MemLp sPart 2 P0 ∧ DQM mu pPart Theta theta0 sPart ∧
          HasFDerivWithinAt
            (fun theta : Vec p => categoricalProb part (frozenLaw part (P theta)))
            (categoricalDerivative part score) Theta theta0) ∧
        (∀ R : ℝ, 0 ≤ R → ∀ part : PositivePartition P0,
          Filter.limsup (fun n : ℕ =>
            ⨆ h : {h : Vec p // qZero P0 score h ≤ R},
              let theta : Vec p := theta0 + sigma epsilon delta n • h.val
              totalVariation
                (Measure.pi (fun _ : Fin n => (P theta : Measure X)))
                (Measure.pi (fun _ : Fin n => frozenLaw part (P theta)))) atTop ≤
            C R * (eLpNorm (fun x : X => score x - frozenScore part score x) 2 P0).toReal)
:= by
  /- @proof-region region.root.8c6801206d64 begin -/
  dsimp only
  obtain ⟨K, hK, hcontrol⟩ := qzero_euclidean_control_dc7c72c1 reference score hscore hscoreL2 hFisher
  let L := lam.toReal
  let A := Real.sqrt ((1 + L) / L)
  refine ⟨fun R => A * (K * R) / 2, ?_, ?_⟩
  · intro R hR
    dsimp [A]
    positivity
  intro Theta hopen hzero P hreference mu density hdensity hdqm epsilon delta hprivacy
    kappa hkappa hgamma htau hkappaLimit hlambdaLimit
  have hTheta : Theta ∈ 𝓝 theta0 := hopen.mem_nhds hzero
  have hbase : HasDensity (reference : Measure X) mu (density theta0) := by
    simpa only [hreference] using hdensity theta0 hzero
  have hcat (part : PositivePartition (reference : Measure X)) :
      HasFDerivWithinAt (fun theta => categoricalProb part (P theta : Measure X))
        (categoricalDerivative part score) Theta theta0 := by
    exact categorical_derivative_from_dqm_7309c05b theta0 Theta hopen hzero P reference
      hreference mu density hdensity score hscore hscoreL2 hdqm part
  have hfreeze (part : PositivePartition (reference : Measure X)) :=
    frozen_dqm_b32aeccd theta0 Theta hTheta hzero P reference hreference mu (density theta0)
      hbase score hscore hscoreL2 part (hcat part)
  have hrep (part : PositivePartition (reference : Measure X)) (theta : Vec p) :=
    frozen_law_representation_48b6de38 reference (P theta) part
  refine ⟨?_, ?_⟩
  · intro part
    have heq : (fun theta => categoricalProb part (frozenLaw part (P theta))) =
        (fun theta => categoricalProb part (P theta : Measure X)) := by
      funext theta
      unfold categoricalProb
      congr 1
      funext j
      unfold Measure.real
      rw [(hrep part theta).2.1 j]
    exact ⟨fun theta _ => (hrep part theta).2.2 mu (density theta0) hbase,
      (hfreeze part).1, (hfreeze part).2, heq ▸ hcat part⟩
  let Ln : ℕ → ℝ := fun n => (lambdaSeq epsilon delta n).toReal
  have hL : 0 < L := ENNReal.toReal_pos (ne_of_gt hlam_pos) (ne_of_lt hlam_finite)
  have hLn : Tendsto Ln atTop (𝓝 L) :=
    (ENNReal.continuousAt_toReal (ne_of_lt hlam_finite)).tendsto.comp hlambdaLimit
  have hLn_eq (n : ℕ) : Ln n = (n : ℝ) * gamma (epsilon n) (delta n) ^ 2 := by
    exact ENNReal.toReal_ofReal (by positivity)
  have htNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinvNat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htNat
  have hinvTau : Tendsto (fun n => (tau epsilon delta n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htau
  have hsig : Tendsto (sigma epsilon delta) atTop (𝓝 0) := by
    have he := Real.continuous_sqrt.continuousAt.tendsto.comp (hinvNat.add (hinvTau.pow 2))
    simpa only [Function.comp_def, sigma, inv_pow, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_zero] using he
  have hA : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * sigma epsilon delta n) atTop (𝓝 A) := by
    have he : Tendsto (fun n => Real.sqrt ((1 + Ln n) / Ln n)) atTop (𝓝 A) := by
      exact Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds.add hLn).div hLn (ne_of_gt hL))
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hLn.eventually_const_lt hL] with n hn hLnpos
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    have hg : gamma (epsilon n) (delta n) ≠ 0 := by
      intro hz
      rw [hLn_eq, hz] at hLnpos
      simp at hLnpos
    rw [sigma, ← Real.sqrt_mul (by positivity), hLn_eq, tau]
    congr 1
    field_simp [hn', hg]
    <;> ring
  intro R hR part
  let B := K * R
  let D := (eLpNorm (fun x : X => score x - frozenScore part score x) 2
    (reference : Measure X)).toReal
  let pPart : Vec p → X → ℝ := fun theta => frozenDensity part (P theta) (density theta0)
  have hB : 0 ≤ B := mul_nonneg hK hR
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  let S := {h : Vec p // qZero (reference : Measure X) score h ≤ R}
  haveI : Nonempty S := ⟨⟨0, by simpa [qZero, scoreEval] using hR⟩⟩
  have hdir (h : S) : ‖h.val‖ ≤ B :=
    (hcontrol h.val).trans (mul_le_mul_of_nonneg_left h.property hK)
  have hlocal (η : ℝ) (hη : 0 < η) :
      ∀ᶠ t : Vec p in 𝓝 0, theta0 + t ∈ Theta ∧
        (eLpNorm (fun x => Real.sqrt (density (theta0 + t) x) -
          Real.sqrt (pPart (theta0 + t) x)) 2 mu).toReal ≤ ‖t‖ * (D / 2 + η) := by
    let sPart := frozenScore part score
    let g0 : X → ℝ := fun x => Real.sqrt (density theta0 x)
    have hg0 : Measurable g0 := hbase.1.sqrt
    have hPart0 : pPart theta0 = density theta0 := by
      funext x
      dsimp only [pPart, frozenDensity]
      rw [hreference]
      change cellProb part (part.label x) / cellProb part (part.label x) * density theta0 x = _
      have hpos : 0 < cellProb part (part.label x) := part.positive (part.label x)
      rw [div_self (ne_of_gt hpos), one_mul]
    have hsPart : Measurable sPart := by
      change Measurable ((fun j : Fin part.size => (cellProb part j)⁻¹ •
        (∫ y in cell part j, score y ∂(reference : Measure X))) ∘ part.label)
      exact (measurable_of_countable _).comp part.measurable_label
    have hweight {Q : Measure X} {a : X → ℝ} (ha : HasDensity Q mu a)
        (f : X → ℝ) (hf : Measurable f) :
        eLpNorm (fun x => f x * Real.sqrt (a x)) 2 mu = eLpNorm f 2 Q := by
      have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), htwo, ha.2.2]
      rw [lintegral_withDensity_eq_lintegral_mul mu ha.1.ennreal_ofReal
        (hf.enorm.pow_const (2 : ℝ))]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ha.2.1] with x hx
      change ‖f x * Real.sqrt (a x)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (a x) * ‖f x‖ₑ ^ (2 : ℝ)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_mul hx, abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hx, mul_comm]
    have hsqrt {Q : Measure X} [IsProbabilityMeasure Q] {a : X → ℝ}
        (ha : HasDensity Q mu a) : MemLp (fun x => Real.sqrt (a x)) 2 mu := by
      refine ⟨ha.1.sqrt.aestronglyMeasurable, ?_⟩
      have hw := hweight ha (fun _ => (1 : ℝ)) measurable_const
      simp only [one_mul] at hw
      rw [hw]
      exact (memLp_const (μ := Q) (p := 2) (1 : ℝ)).eLpNorm_lt_top
    have heval (s : X → Vec p) (t : Vec p) (x : X) :
        scoreEval s t x = inner ℝ t (s x) := by
      rw [PiLp.inner_apply]
      simp only [scoreEval, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    have hcoef (s : X → Vec p) (hs : Measurable s)
        (hsL2 : MemLp s 2 (reference : Measure X)) (t : Vec p) :
        MemLp (fun x => (1 / 2 : ℝ) * scoreEval s t x * g0 x) 2 mu ∧
        (eLpNorm (fun x => (1 / 2 : ℝ) * scoreEval s t x * g0 x) 2 mu).toReal ≤
          (‖t‖ / 2) * (eLpNorm s 2 (reference : Measure X)).toReal := by
      let f := fun x => (1 / 2 : ℝ) * scoreEval s t x
      have hf : Measurable f := by
        simpa only [f, heval] using (measurable_const (a := (1 / 2 : ℝ))).mul
          ((measurable_const (a := t)).inner hs)
      have hpt : ∀ᵐ x ∂(reference : Measure X), ‖f x‖ ≤ (‖t‖ / 2) * ‖s x‖ := by
        exact Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, show f x = (1 / 2 : ℝ) * inner ℝ t (s x) from
            congrArg ((1 / 2 : ℝ) * ·) (heval s t x), abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
          linarith [abs_real_inner_le_norm t (s x)]
      have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hpt 2
      have hfinite : ENNReal.ofReal (‖t‖ / 2) * eLpNorm s 2 (reference : Measure X) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsL2.eLpNorm_lt_top.ne
      change MemLp (fun x => f x * g0 x) 2 mu ∧ (eLpNorm (fun x => f x * g0 x) 2 mu).toReal ≤ _
      have hw := hweight hbase f hf
      refine ⟨⟨(hf.mul hg0).aestronglyMeasurable, ?_⟩, ?_⟩
      · rw [hw]
        exact hle.trans_lt (lt_top_iff_ne_top.mpr hfinite)
      · rw [hw]
        have hv := ENNReal.toReal_mono hfinite hle
        simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖t‖ / 2)] using hv
    have hmem0 : ∀ᶠ t : Vec p in 𝓝 0, theta0 + t ∈ Theta := by
      have hc : Continuous (fun t : Vec p => theta0 + t) := by fun_prop
      exact hc.continuousAt.tendsto (by simpa using hTheta)
    have h1 := hdqm.bound (show 0 < η / 2 by positivity)
    have h2 := (hfreeze part).2.bound (show 0 < η / 2 by positivity)
    rw [nhdsWithin_eq_nhds.mpr hmem0] at h1 h2
    filter_upwards [hmem0, h1, h2] with t ht h1t h2t
    refine ⟨ht, ?_⟩
    let θ := theta0 + t
    let g : X → ℝ := fun x => Real.sqrt (density θ x)
    let gP : X → ℝ := fun x => Real.sqrt (pPart θ x)
    let a (s : X → Vec p) : X → ℝ := fun x => (1 / 2 : ℝ) * scoreEval s t x * g0 x
    let r : X → ℝ := (g - g0) - a score
    let rP : X → ℝ := (gP - g0) - a sPart
    let d : X → Vec p := fun x => score x - sPart x
    have hsp : MemLp sPart 2 (reference : Measure X) := (hfreeze part).1
    have hd : MemLp d 2 (reference : Measure X) := hscoreL2.sub hsp
    letI := (hrep part θ).1
    have hgL : MemLp g 2 mu := hsqrt (hdensity θ ht)
    have hgPL : MemLp gP 2 mu := hsqrt ((hrep part θ).2.2 mu (density theta0) hbase)
    have hg0L : MemLp g0 2 mu := hsqrt hbase
    have hr : MemLp r 2 mu := (hgL.sub hg0L).sub (hcoef score hscore hscoreL2 t).1
    have hrP : MemLp rP 2 mu := (hgPL.sub hg0L).sub (hcoef sPart hsPart hsp t).1
    obtain ⟨haL, ha⟩ := hcoef d (hscore.sub hsPart) hd t
    have hdecomp : g - gP = (r - rP) + a d := by
      funext x
      have he : scoreEval d t x = scoreEval score t x - scoreEval sPart t x := by
        simp only [heval, d, inner_sub_right]
      change g x - gP x = (g x - g0 x - a score x) - (gP x - g0 x - a sPart x) + a d x
      simp only [a, he]
      ring
    have htri : (eLpNorm (g - gP) 2 mu).toReal ≤
        (eLpNorm r 2 mu).toReal + (eLpNorm rP 2 mu).toReal + (eLpNorm (a d) 2 mu).toReal := by
      have hm : eLpNorm (g - gP) 2 mu ≤ eLpNorm r 2 mu + eLpNorm rP 2 mu + eLpNorm (a d) 2 mu := by
        rw [hdecomp]
        exact (eLpNorm_add_le (hr.sub hrP).aestronglyMeasurable haL.aestronglyMeasurable (by norm_num)).trans
          (add_le_add_left (eLpNorm_sub_le hr.aestronglyMeasurable hrP.aestronglyMeasurable
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _)
      have hrfin := hr.eLpNorm_lt_top.ne
      have hrPfin := hrP.eLpNorm_lt_top.ne
      have hafin := haL.eLpNorm_lt_top.ne
      have hsum := ENNReal.add_ne_top.mpr ⟨hrfin, hrPfin⟩
      have hm' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsum, hafin⟩) hm
      simpa only [ENNReal.toReal_add hsum hafin, ENNReal.toReal_add hrfin hrPfin] using hm'
    have hrem : (eLpNorm r 2 mu).toReal ≤ (η / 2) * ‖t‖ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using h1t
    have hremP : (eLpNorm rP 2 mu).toReal ≤ (η / 2) * ‖t‖ := by
      change ‖(eLpNorm (fun x => Real.sqrt (pPart (theta0 + t) x) - Real.sqrt (pPart theta0 x) -
        (1 / 2 : ℝ) * scoreEval sPart t x * Real.sqrt (pPart theta0 x)) 2 mu).toReal‖ ≤ _ at h2t
      rw [hPart0] at h2t
      simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using h2t
    change (eLpNorm (g - gP) 2 mu).toReal ≤ _
    apply htri.trans
    change (eLpNorm (a d) 2 mu).toReal ≤ (‖t‖ / 2) * D at ha
    linarith [hrem, hremP, ha]
  let tv (n : ℕ) (h : S) :=
    let theta := theta0 + sigma epsilon delta n • h.val
    totalVariation (Measure.pi (fun _ : Fin n => (P theta : Measure X)))
      (Measure.pi (fun _ : Fin n => frozenLaw part (P theta)))
  let u (n : ℕ) := ⨆ h : S, tv n h
  change limsup u atTop ≤ A * B / 2 * D
  have hu (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      u n ≤ (Real.sqrt (n : ℝ) * sigma epsilon delta n) * B * (D / 2 + η) := by
    obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.mp (hlocal η hη)
    have hrad : Tendsto (fun n => sigma epsilon delta n * B) atTop (𝓝 0) := by
      simpa using hsig.mul (tendsto_const_nhds (x := B))
    filter_upwards [hrad.eventually_lt_const hr] with n hn
    apply ciSup_le
    intro h
    let t : Vec p := sigma epsilon delta n • h.val
    have hs : 0 ≤ sigma epsilon delta n := Real.sqrt_nonneg _
    have ht : ‖t‖ ≤ sigma epsilon delta n * B := by
      simpa only [t, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] using
        mul_le_mul_of_nonneg_left (hdir h) hs
    obtain ⟨hmem, hhell⟩ := hsmall (y := t) (by rw [dist_zero_right]; exact ht.trans_lt hn)
    letI := (hrep part (theta0 + t)).1
    have hp := product_tv_of_hellinger_77080c96 (P (theta0 + t) : Measure X)
      (frozenLaw part (P (theta0 + t))) mu (density (theta0 + t)) (pPart (theta0 + t))
      (hdensity _ hmem) ((hrep part _).2.2 mu (density theta0) hbase) n
    change tv n h ≤ _
    refine hp.trans ?_
    calc
      _ ≤ Real.sqrt (n : ℝ) * (‖t‖ * (D / 2 + η)) :=
        mul_le_mul_of_nonneg_left hhell (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (n : ℝ) * ((sigma epsilon delta n * B) * (D / 2 + η)) := by
        gcongr
      _ = _ := by ring
  have htv (n : ℕ) (h : S) : 0 ≤ tv n h := by
    let theta := theta0 + sigma epsilon delta n • h.val
    letI := (hrep part theta).1
    let M := Measure.pi (fun _ : Fin n => (P theta : Measure X))
    let N := Measure.pi (fun _ : Fin n => frozenLaw part (P theta))
    change 0 ≤ totalVariation M N
    unfold totalVariation
    have hb : BddAbove (Set.range (fun E : {E : Set (Fin n → X) // MeasurableSet E} =>
        |M.real E.val - N.real E.val|)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨E, rfl⟩
      exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := M) (s := E.val),
          measureReal_le_one (μ := N) (s := E.val)],
        by linarith [measureReal_le_one (μ := M) (s := E.val),
          measureReal_nonneg (μ := N) (s := E.val)]⟩
    exact (abs_nonneg _).trans (le_ciSup hb ⟨∅, MeasurableSet.empty⟩)
  have hcu : IsCoboundedUnder (· ≤ ·) atTop u := by
    have hnonneg (n : ℕ) : 0 ≤ u n := by
      by_cases hb : BddAbove (Set.range (tv n))
      · let h : S := Classical.choice inferInstance
        exact (htv n h).trans (le_ciSup hb h)
      · simp [u, ciSup_of_not_bddAbove hb]
    exact (isBoundedUnder_of (r := (· ≥ ·)) (f := atTop) ⟨0, hnonneg⟩).isCoboundedUnder_le
  have hlim (η : ℝ) (hη : 0 < η) : limsup u atTop ≤ A * B * (D / 2 + η) := by
    have hv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) * sigma epsilon delta n) * B *
        (D / 2 + η)) atTop (𝓝 (A * B * (D / 2 + η))) :=
      (hA.mul tendsto_const_nhds).mul tendsto_const_nhds
    rw [← hv.limsup_eq]
    exact limsup_le_limsup (hu η hη) hcu hv.isBoundedUnder_le
  apply le_of_forall_pos_le_add
  intro e he
  have hAB : 0 ≤ A * B := mul_nonneg (Real.sqrt_nonneg _) hB
  let η := e / (A * B + 1)
  have hη : 0 < η := div_pos he (by linarith)
  have heq : η * (A * B + 1) = e := div_mul_cancel₀ _ (by linarith)
  linarith [hlim η hη]
  /- @proof-region region.root.8c6801206d64 end -/

end
end Statlib.Imported

