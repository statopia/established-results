import Lean
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Vocabulary
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Base

namespace PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ModelDirectionLimits then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ModelDirectionLimits))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits
open ModelDirectionLimits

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ModelDirectionLimits then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ModelDirectionLimits))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits

set_option autoImplicit false in
theorem tangent_record_distance_da18e6c7 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x : X ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hL1 : L1Regularity mu (P theta0 : Measure X) density Theta theta0 score)
    (sigma : ℕ → ℝ) (hsigma : Tendsto sigma atTop atTop) (h : Vec p),
    let P0 : Measure X := P theta0
    let fh : Lp ℝ 1 P0 := (memLp_one_iff_integrable.mpr (hL1.1 h)).toLp (scoreEval score h)
    let dTV : Measure X → Measure X → ℝ := fun U V =>
      ⨆ A : {A : Set X // MeasurableSet A}, |U.real A.val - V.real A.val|
    ∃ hmean : (∫ x : X, fh x ∂P0) = 0,
      ∀ f : TangentSpace P0, MemLp (f.val : X → ℝ) ∞ P0 →
        let Q : ℕ → Measure X := fun n : ℕ => perturbationLaw P0 (sigma n) f
        (∀ n : ℕ, IsProbabilityMeasure (Q n)) ∧
          Tendsto (fun n : ℕ => sigma n * dTV (P (theta0 + (sigma n)⁻¹ • h) : Measure X) (Q n))
            atTop (𝓝 (tangentDist ⟨fh, hmean⟩ f)) := by
  /- @proof-region region.target-node.session.d60f7cf033d3a344 begin -/
  classical
  intro X _ _ p Theta hopen theta0 hzero P mu density hdensity score hscore hL1 sigma hsigma h
  dsimp only
  let P0 : Measure X := P theta0
  letI : IsProbabilityMeasure P0 := inferInstanceAs (IsProbabilityMeasure (P theta0 : Measure X))
  let fh : Lp ℝ 1 P0 := (memLp_one_iff_integrable.mpr (hL1.1 h)).toLp (scoreEval score h)
  let t : ℕ → Vec p := fun n => (sigma n)⁻¹ • h
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_inv_atTop_zero.comp hsigma).smul
      (tendsto_const_nhds (x := h))
  have htheta : ∀ᶠ n in atTop, theta0 + t n ∈ Theta := by
    have ht' : Tendsto (fun n => theta0 + t n) atTop (𝓝 theta0) := by
      simpa using (tendsto_const_nhds (x := theta0)).add ht
    exact ht' (hopen.mem_nhds hzero)
  have htw : Tendsto t atTop (nhdsWithin 0 {u | theta0 + u ∈ Theta}) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, htheta⟩
  have hpos : ∀ᶠ n in atTop, 0 < sigma n :=
    (hsigma.eventually_ge_atTop 1).mono fun n hn => lt_of_lt_of_le zero_lt_one hn
  have hscore_t (n : ℕ) (x : X) : scoreEval score (t n) x = (sigma n)⁻¹ * scoreEval score h x := by
    simp only [scoreEval, t, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hmass (theta : Vec p) (hθ : theta ∈ Theta) :
      Integrable (density theta) mu ∧ (∫ x, density theta x ∂mu) = 1 := by
    obtain ⟨hm, hn, he⟩ := hdensity theta hθ
    have he' : (∫⁻ x, ENNReal.ofReal (density theta x) ∂mu) = 1 := by
      simpa using (congrArg (fun m : Measure X => m Set.univ) he).symm
    exact ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
        (by rw [he']; simp), by rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable, he']; simp⟩
  obtain ⟨hm0, hn0, he0⟩ := hdensity theta0 hzero
  have hchange (g : X → ℝ) :
      (Integrable g P0 ↔ Integrable (fun x => g x * density theta0 x) mu) ∧
        (∫ x, g x ∂P0) = ∫ x, g x * density theta0 x ∂mu := by
    have hfin : ∀ᵐ x ∂mu, ENNReal.ofReal (density theta0 x) < ⊤ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hme := hm0.ennreal_ofReal
    have heq : (fun x => g x * (ENNReal.ofReal (density theta0 x)).toReal) =ᵐ[mu]
        (fun x => g x * density theta0 x) := by
      filter_upwards [hn0] with x hx using by rw [ENNReal.toReal_ofReal hx]
    dsimp only [P0]
    rw [he0]
    constructor
    · rw [integrable_withDensity_iff hme hfin]
      exact ⟨fun hg => hg.congr heq, fun hg => hg.congr heq.symm⟩
    · rw [integral_withDensity_eq_integral_toReal_smul hme hfin]
      apply integral_congr_ae
      simpa only [smul_eq_mul, mul_comm] using heq
  let r : ℕ → X → ℝ := fun n x =>
    sigma n * (density (theta0 + t n) x - density theta0 x) - scoreEval score h x * density theta0 x
  let err : ℕ → ℝ := fun n => ∫ x, |r n x| ∂mu
  have his := (hchange (scoreEval score h)).1.mp (hL1.1 h)
  have hir (n : ℕ) (hn : theta0 + t n ∈ Theta) : Integrable (r n) mu :=
    (((hmass _ hn).1.sub (hmass _ hzero).1).const_mul (sigma n)).sub his
  have herr : Tendsto err atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Filter.Eventually.of_forall fun n => ha.trans_le (integral_nonneg fun x => abs_nonneg _)
    · intro a ha
      let c := a / (‖h‖ + 1)
      have hc : 0 < c := div_pos ha (by positivity)
      have hca : c * ‖h‖ < a := by
        have hex : c * (‖h‖ + 1) = a := div_mul_cancel₀ _ (by positivity)
        linarith
      filter_upwards [htw.eventually (hL1.2 c hc), hpos, htheta] with n hb hp hn
      let u : X → ℝ := fun x => density (theta0 + t n) x - density theta0 x -
        scoreEval score (t n) x * density theta0 x
      have hu : Integrable u mu := by
        simpa only [u, hscore_t, mul_assoc] using
          ((hmass _ hn).1.sub (hmass _ hzero).1).sub (his.const_mul (sigma n)⁻¹)
      have hub : (∫ x, |u x| ∂mu) ≤ c * ‖t n‖ := by
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => abs_nonneg (u x))
          hu.abs.aestronglyMeasurable]
        have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
        rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ c * ‖t n‖)] at hh
      have hre (x : X) : r n x = sigma n * u x := by
        dsimp only [r, u]
        rw [hscore_t]
        field_simp [ne_of_gt hp]
      calc
        err n = sigma n * (∫ x, |u x| ∂mu) := by
          simp only [err, hre, abs_mul, abs_of_pos hp, integral_const_mul]
        _ ≤ sigma n * (c * ‖t n‖) := mul_le_mul_of_nonneg_left hub hp.le
        _ = c * ‖h‖ := by
          simp only [t, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp]
          field_simp [ne_of_gt hp]
        _ < a := hca
  have hzeroScore : (∫ x, scoreEval score h x ∂P0) = 0 := by
    by_contra hne
    have hlt := (tendsto_order.mp herr).2 _ (abs_pos.mpr hne)
    have hev := (htheta.and hlt).exists
    obtain ⟨n, hn, hsmall⟩ := hev
    have hval : (∫ x, r n x ∂mu) = -(∫ x, scoreEval score h x ∂P0) := by
      let d := density (theta0 + t n) - density theta0
      have hd : Integrable d mu := (hmass _ hn).1.sub (hmass _ hzero).1
      change (∫ x, sigma n * d x - scoreEval score h x * density theta0 x ∂mu) = _
      rw [integral_sub (hd.const_mul (sigma n)) his, integral_const_mul]
      have hid : (∫ x, d x ∂mu) = 0 := by
        dsimp only [d, Pi.sub_apply]
        rw [integral_sub (hmass _ hn).1 (hmass _ hzero).1, (hmass _ hn).2, (hmass _ hzero).2, sub_self]
      rw [hid, mul_zero, zero_sub, (hchange (scoreEval score h)).2]
    have hbound := norm_integral_le_integral_norm (r n) (μ := mu)
    rw [hval, norm_neg, Real.norm_eq_abs] at hbound
    exact (not_lt_of_ge hbound) hsmall
  have hfh : (fh : X → ℝ) =ᵐ[P0] scoreEval score h := MemLp.coeFn_toLp _
  have hmean : (∫ x, fh x ∂P0) = 0 := (integral_congr_ae hfh).trans hzeroScore
  refine ⟨hmean, ?_⟩
  intro f hf
  let q : ℕ → X → ℝ := fun n x => 1 + f.val x / sigma n
  have hmf : Measurable (f.val : X → ℝ) := (Lp.stronglyMeasurable f.val).measurable
  have hif : Integrable (f.val : X → ℝ) P0 := memLp_one_iff_integrable.mp (Lp.memLp f.val)
  have hmq (n : ℕ) : Measurable (q n) := measurable_const.add (hmf.div_const _)
  have hiq (n : ℕ) : Integrable (q n) P0 := (integrable_const 1).add (hif.div_const _)
  have hqval (n : ℕ) : (∫ x, q n x ∂P0) = 1 := by
    dsimp only [q]
    rw [integral_add (integrable_const 1) (hif.div_const _), integral_div, f.property]
    simp [integral_const, Measure.real]
  constructor
  · intro n
    unfold perturbationLaw
    split_ifs with hh
    · constructor
      change (P0.withDensity (fun x => ENNReal.ofReal (q n x))) Set.univ = 1
      rw [withDensity_apply _ MeasurableSet.univ]
      simp only [Measure.restrict_univ]
      have hfin := (lintegral_ofReal_ne_top_iff_integrable (hiq n).aestronglyMeasurable hh.2).mpr (hiq n)
      have hval := integral_eq_lintegral_of_nonneg_ae hh.2 (hiq n).aestronglyMeasurable
      change (∫ x, q n x ∂P0) = _ at hval
      rw [hqval] at hval
      rw [← ENNReal.ofReal_toReal hfin, ← hval]
      simp
    · infer_instance
  · let B := (eLpNormEssSup (f.val : X → ℝ) P0).toReal
    have hBfin : eLpNormEssSup (f.val : X → ℝ) P0 ≠ ⊤ := by
      have hh := hf.2
      rwa [eLpNorm_exponent_top, lt_top_iff_ne_top] at hh
    have hB : ∀ᵐ x ∂P0, |f.val x| ≤ B := by
      filter_upwards [ae_le_eLpNormEssSup (f := (f.val : X → ℝ)) (μ := P0)] with x hx
      have hh := ENNReal.toReal_mono hBfin hx
      rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hh
    have hqpos : ∀ᶠ n in atTop, 0 < sigma n ∧ (∀ᵐ x ∂P0, 0 ≤ q n x) := by
      filter_upwards [hpos, hsigma.eventually_ge_atTop B] with n hp hb
      refine ⟨hp, ?_⟩
      filter_upwards [hB] with x hx
      have hh := (neg_abs_le (f.val x)).trans' (neg_le_neg (hx.trans hb))
      have hdiv : -1 ≤ f.val x / sigma n := (le_div_iff₀ hp).mpr (by simpa using hh)
      dsimp only [q]
      linarith
    let b : ℕ → X → ℝ := fun n x => q n x * density theta0 x
    have hib (n : ℕ) : Integrable (b n) mu := (hchange _).1.mp (hiq n)
    have hbval (n : ℕ) : (∫ x, b n x ∂mu) = 1 := ((hchange _).2.symm.trans (hqval n))
    have hbrep (n : ℕ) (hq : 0 < sigma n ∧ ∀ᵐ x ∂P0, 0 ≤ q n x) :
        (∀ᵐ x ∂mu, 0 ≤ b n x) ∧
        perturbationLaw P0 (sigma n) f = mu.withDensity (fun x => ENNReal.ofReal (b n x)) := by
      have hv := hq.2
      change ∀ᵐ x ∂(P theta0 : Measure X), 0 ≤ q n x at hv
      rw [he0, ae_withDensity_iff hm0.ennreal_ofReal] at hv
      constructor
      · filter_upwards [hv, hn0] with x hx hx0
        by_cases h0 : density theta0 x = 0
        · simp [b, h0]
        · exact mul_nonneg (hx (by simpa using lt_of_le_of_ne hx0 (Ne.symm h0))) hx0
      · unfold perturbationLaw
        rw [if_pos hq]
        change (P theta0 : Measure X).withDensity (fun x => ENNReal.ofReal (q n x)) = _
        rw [he0, ← withDensity_mul _ hm0.ennreal_ofReal (hmq n).ennreal_ofReal]
        apply withDensity_congr_ae
        filter_upwards [hn0] with x hx
        change ENNReal.ofReal (density theta0 x) * ENNReal.ofReal (q n x) = ENNReal.ofReal (q n x * density theta0 x)
        rw [mul_comm (q n x), ENNReal.ofReal_mul hx]
    let Events := {A : Set X // MeasurableSet A}
    letI : Nonempty Events := ⟨⟨∅, MeasurableSet.empty⟩⟩
    have hhalf (d : X → ℝ) (hdm : Measurable d) (hdi : Integrable d mu)
        (hdz : (∫ x, d x ∂mu) = 0) :
        (⨆ A : Events, |∫ x in A.val, d x ∂mu|) = (1 / 2 : ℝ) * ∫ x, |d x| ∂mu := by
      let C : Set X := {x | 0 ≤ d x}
      have hC : MeasurableSet C := measurableSet_le measurable_const hdm
      let v : X → ℝ := fun x => (|d x| + d x) / 2
      have hiv : Integrable v mu := (hdi.abs.add hdi).div_const 2
      have hv : (∫ x, v x ∂mu) = (1 / 2 : ℝ) * ∫ x, |d x| ∂mu := by
        dsimp only [v]
        rw [integral_div, integral_add hdi.abs hdi, hdz]
        ring
      have huv (A : Set X) (hA : MeasurableSet A) :
          (∫ x in A, d x ∂mu) ≤ ∫ x, v x ∂mu := by
        rw [← integral_indicator hA]
        apply integral_mono (hdi.indicator hA) hiv
        intro x
        have hd1 := le_abs_self (d x)
        have hd2 := neg_abs_le (d x)
        by_cases hx : x ∈ A <;> simp [Set.indicator, hx, v] <;> linarith
      have habs (A : Events) : |∫ x in A.val, d x ∂mu| ≤ ∫ x, v x ∂mu := by
        refine abs_le.mpr ⟨?_, huv A.val A.property⟩
        have hc := huv A.valᶜ A.property.compl
        have ht := (integral_add_compl A.property hdi).trans hdz
        linarith
      rw [← hv]
      refine le_antisymm (ciSup_le habs) ?_
      have hbound : BddAbove (Set.range fun A : Events => |∫ x in A.val, d x ∂mu|) :=
        ⟨_, by rintro _ ⟨A, rfl⟩; exact habs A⟩
      have hc : (∫ x in C, d x ∂mu) = ∫ x, v x ∂mu := by
        rw [← integral_indicator hC]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        by_cases hx : 0 ≤ d x
        · have hx' : x ∈ C := hx
          simp [Set.indicator, hx', v, abs_of_nonneg hx]
        · have hx' : x ∉ C := hx
          simp [Set.indicator, hx', v, abs_of_neg (lt_of_not_ge hx)]
      exact hc.ge.trans ((le_abs_self _).trans (le_ciSup hbound (⟨C, hC⟩ : Events)))
    have hreal (a : X → ℝ) (ha : Measurable a) (han : ∀ᵐ x ∂mu, 0 ≤ a x)
        (A : Events) : (mu.withDensity fun x => ENNReal.ofReal (a x)).real A.val =
          ∫ x in A.val, a x ∂mu := by
      rw [Measure.real, withDensity_apply _ A.property,
        integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae han) ha.aestronglyMeasurable]
    have htv (a b' : X → ℝ) (ha : Measurable a) (hb' : Measurable b')
        (hia : Integrable a mu) (hib' : Integrable b' mu)
        (han : ∀ᵐ x ∂mu, 0 ≤ a x) (hbn : ∀ᵐ x ∂mu, 0 ≤ b' x)
        (heq : (∫ x, a x ∂mu) = ∫ x, b' x ∂mu) :
        (⨆ A : Events, |(mu.withDensity fun x => ENNReal.ofReal (a x)).real A.val -
          (mu.withDensity fun x => ENNReal.ofReal (b' x)).real A.val|) =
          (1 / 2 : ℝ) * ∫ x, |a x - b' x| ∂mu := by
      have hz : (∫ x, a x - b' x ∂mu) = 0 := by rw [integral_sub hia hib', heq, sub_self]
      change _ = (1 / 2 : ℝ) * ∫ x, |(a - b') x| ∂mu
      rw [← hhalf (a - b') (ha.sub hb') (hia.sub hib') hz]
      congr 1
      funext A
      rw [hreal a ha han A, hreal b' hb' hbn A]
      simp only [Pi.sub_apply]
      rw [integral_sub hia.integrableOn hib'.integrableOn]
    let k : X → ℝ := fun x => scoreEval score h x - f.val x
    let w : X → ℝ := fun x => k x * density theta0 x
    have hik : Integrable k P0 := (hL1.1 h).sub hif
    have hiw : Integrable w mu := (hchange k).1.mp hik
    have hnorm : ‖fh - f.val‖ = ∫ x, |w x| ∂mu := by
      let j : Lp ℝ 1 P0 := fh - f.val
      have hij : Integrable (j : X → ℝ) P0 := memLp_one_iff_integrable.mp (Lp.memLp j)
      have haj : (j : X → ℝ) =ᵐ[P0] k := by
        filter_upwards [Lp.coeFn_sub fh f.val, hfh] with x hx hs
        simpa only [k, Pi.sub_apply, hs] using hx
      calc
        ‖fh - f.val‖ = ∫ x, |j x| ∂P0 := by
          change ‖j‖ = _
          rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
            integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => abs_nonneg (j x))
              hij.abs.aestronglyMeasurable]
          simp only [Real.enorm_eq_ofReal_abs]
        _ = ∫ x, |k x| ∂P0 := integral_congr_ae (haj.mono fun _ hx => congrArg abs hx)
        _ = ∫ x, |w x| ∂mu := by
          rw [(hchange (fun x => |k x|)).2]
          apply integral_congr_ae
          filter_upwards [hn0] with x hx
          simp only [w, abs_mul, abs_of_nonneg hx]
    let D : ℕ → ℝ := fun n => sigma n * (⨆ A : Events,
      |(P (theta0 + t n) : Measure X).real A.val - (perturbationLaw P0 (sigma n) f).real A.val|)
    change Tendsto D atTop (𝓝 ((1 / 2 : ℝ) * ‖fh - f.val‖))
    rw [hnorm]
    have hscaled : D =ᶠ[atTop] fun n => (1 / 2 : ℝ) * ∫ x, |r n x + w x| ∂mu := by
      filter_upwards [htheta, hqpos] with n hn hq
      obtain ⟨ha, han, hrep⟩ := hdensity _ hn
      obtain ⟨hbn, hqrep⟩ := hbrep n hq
      have hh := htv _ _ ha ((hmq n).mul hm0) (hmass _ hn).1 (hib n) han hbn
        ((hmass _ hn).2.trans (hbval n).symm)
      dsimp only [D]
      rw [hrep, hqrep, hh]
      have hp (x : X) : r n x + w x = sigma n * (density (theta0 + t n) x - b n x) := by
        dsimp only [r, w, k, b, q]
        field_simp [ne_of_gt hq.1]
        <;> ring
      simp only [hp, abs_mul, abs_of_pos hq.1, integral_const_mul]
      ring
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hscaled, htheta, (tendsto_order.mp herr).2 (2 * ε) (by positivity)] with n hs hn he
    rw [Real.dist_eq, hs]
    have hid : Integrable (fun x => |r n x + w x|) mu := ((hir n hn).add hiw).abs
    have hle : |(∫ x, |r n x + w x| ∂mu) - ∫ x, |w x| ∂mu| ≤ err n := by
      rw [← integral_sub hid hiw.abs]
      calc
        _ ≤ ∫ x, abs (|r n x + w x| - |w x|) ∂mu := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun x => |r n x + w x| - |w x|) (μ := mu))
        _ ≤ err n := by
          apply integral_mono (hid.sub hiw.abs).abs (hir n hn).abs
          intro x
          simpa only [add_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (r n x + w x) (w x)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  /- @proof-region region.target-node.session.d60f7cf033d3a344 end -/

end
end Statlib.Imported

