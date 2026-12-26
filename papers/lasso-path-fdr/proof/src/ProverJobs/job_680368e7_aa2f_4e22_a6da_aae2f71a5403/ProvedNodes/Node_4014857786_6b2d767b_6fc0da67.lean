import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1438375480_be18fee8_327fc44b
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1929077745_c193304f_9fa0c521
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2833335878_d17efaf6_b0cea8ea
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_713255634_9242fb52_0fbd3e14
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_857842466_5d24d087_205515ea
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_adb9163e1ee449fe8c72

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
theorem noisy_compact_path_6b2d767b : ∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1) (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior) (s : ℝ≥0) (hs : 0 < s)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)) (l L : ℝ) (hl : 0 < l) (hlL : l < L),
    let I : Set ℝ := Set.Icc l L
    let law := fun m : ℕ => lassoWorkingLaw (n m) (p m) prior s
    let joint : Measure (ℝ × ℝ) := prior.prod (gaussianReal 0 1)
    let soft := Statlib.HighDim.MatrixAnalysis.soft
    let u := fun (t : ℝ) (bw : ℝ × ℝ) => bw.1 + t * bw.2
    let selection := fun (a t : ℝ) => joint.real {bw : ℝ × ℝ | a * t < |u t bw|}
    let calibrated := fun (lam : ℝ) (z : ℝ × ℝ) =>
      let a := z.1
      let t := z.2
      0 < a ∧ 0 < t ∧
        t ^ 2 = (s : ℝ) ^ 2 +
          (∫ bw : ℝ × ℝ, (soft (u t bw) (a * t) - bw.1) ^ 2 ∂joint) / delta ∧
        lam = a * t * (1 - selection a t / delta)
    ∃ state : ℝ → ℝ × ℝ,
      (∀ lam : ℝ, lam ∈ I →
        calibrated lam (state lam) ∧ lassoRisk 0 (state lam).1 < delta ∧
          ∀ z : ℝ × ℝ, calibrated lam z → z = state lam) ∧
      let theta := fun lam : ℝ => (state lam).1 * (state lam).2
      let fd := fun lam : ℝ => 2 * (1 - eps) * lassoPhi (-(state lam).1)
      let td := fun lam : ℝ =>
        joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ theta lam < |u (state lam).2 bw|}
      ContinuousOn fd I ∧ ContinuousOn td I ∧
      (∀ e0 : ℝ, 0 < e0 →
        ∃ E : ∀ m : ℕ, Set (LassoSample (n m) (p m)),
          (∀ m : ℕ, MeasurableSet (E m)) ∧
          Tendsto (fun m : ℕ => (law m).real (E m)) atTop (𝓝 (1 : ℝ)) ∧
          ∀ (m : ℕ) (sample : LassoSample (n m) (p m)), sample ∈ E m →
            ∀ lam : ℝ, lam ∈ I →
              let support := lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)
              let signal := lassoSupport sample.2.1
              |((support \ signal).card : ℝ) / (p m : ℝ) - fd lam| ≤ e0 ∧
              |((support ∩ signal).card : ℝ) / (p m : ℝ) - td lam| ≤ e0) := by
  /- @proof-region region.target-node.session.2c0c7cc986fc637d begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior
    s hs fitPath l L hl hlL I law joint soft u selection calibrated
  have hex (r : ℝ≥0) (lam : ℝ) (hr : 0 < r) (hlam : 0 < lam) :=
    noisy_anchor_bands_c193304f delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp
      hRatio prior hPrior r hr fitPath lam hlam
  let st : (ℝ≥0 × ℝ) → ℝ × ℝ := fun q =>
    if h : 0 < q.1 ∧ 0 < q.2 then
      ((hex q.1 q.2 h.1 h.2).choose, (hex q.1 q.2 h.1 h.2).choose_spec.choose)
    else (0, 0)
  have hcompact := state_compactness_5d24d087 delta eps hDelta hEpsPos hEpsLt prior hPrior st
  specialize hcompact (by
    intro r lam hr hlam
    have h : 0 < (r, lam).1 ∧ 0 < (r, lam).2 := ⟨hr, hlam⟩
    have hh := (hex r lam hr hlam).choose_spec.choose_spec
    dsimp only [st]
    rw [dif_pos h]
    exact ⟨hh.1, hh.2.2.1⟩)
  refine ⟨fun lam => st (s, lam), ?_, ?_⟩
  · intro lam hlam
    have hp' : 0 < lam := hl.trans_le hlam.1
    have h : 0 < (s, lam).1 ∧ 0 < (s, lam).2 := ⟨hs, hp'⟩
    have hh := (hex s lam hs hp').choose_spec.choose_spec
    dsimp only [st]
    rw [dif_pos h]
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  · intro theta fd td
    have hst : ContinuousOn (fun lam => st (s, lam)) I :=
      hcompact.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hlam => ⟨hs, hl.trans_le hlam.1⟩)
    letI : IsProbabilityMeasure prior := hPrior.1
    letI : ∀ m : ℕ, IsProbabilityMeasure (law m) := fun m => by
      dsimp [law, lassoWorkingLaw]
      infer_instance
    let normal : Measure ℝ := gaussianReal 0 1
    letI : NoAtoms normal := ProbabilityTheory.noAtoms_gaussianReal (by norm_num)
    have hcdf : Continuous (fun x => (cdf normal x : ℝ)) :=
      Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms normal inferInstance inferInstance
    have hfd : ContinuousOn fd I :=
      continuousOn_const.mul (hcdf.continuousOn.comp hst.fst.neg (fun _ _ => Set.mem_univ _))
    obtain ⟨aMin, aMax, tMin, tMax, kappa, haMin, haMax, htMin, htMax, kappaPos, hwindow⟩ :=
      (hcompact.1 s l L hs hl hlL.le).1
    have hbounds (lam : ℝ) (hlam : lam ∈ I) :=
      hwindow (s, lam) ⟨⟨hs, le_rfl⟩, hlam⟩
    let Dset (lam : ℝ) : Set (ℝ × ℝ) :=
      {bw | bw.1 ≠ 0 ∧ theta lam < |u (st (s, lam)).2 bw|}
    have humeas (t : ℝ) : Measurable (u t) :=
      measurable_fst.add (measurable_const.mul measurable_snd)
    have hDm (lam : ℝ) : MeasurableSet (Dset lam) :=
      ((measurableSet_singleton (0 : ℝ)).compl.preimage measurable_fst).inter
        (measurableSet_lt measurable_const (humeas _).abs)
    have htheta : ContinuousOn theta I := hst.fst.mul hst.snd
    have htd : ContinuousOn td I := by
      intro lam hlam
      let t := (st (s, lam)).2
      have ht : 0 < t := htMin.trans_le (hbounds lam hlam).1.2.1
      have hnull (d : ℝ) : joint {bw | u t bw = d} = 0 := by
        have hm : MeasurableSet {bw | u t bw = d} :=
          (measurableSet_singleton d).preimage (humeas t)
        rw [show joint = prior.prod normal from rfl, Measure.prod_apply hm]
        have hf (x : ℝ) : Prod.mk x ⁻¹' {bw | u t bw = d} = {(d-x)/t} := by
          ext w
          change x + t * w = d ↔ w = (d-x)/t
          rw [eq_div_iff ht.ne']
          constructor <;> intro h <;> linarith
        simp [hf]
      have hae : ∀ᵐ bw ∂joint, |u t bw| ≠ theta lam := by
        rw [ae_iff, show {bw | ¬ |u t bw| ≠ theta lam} =
          {bw | u t bw = theta lam} ∪ {bw | u t bw = -theta lam} by
            ext bw; change (¬ |u t bw| ≠ theta lam) ↔ _
            have hpos : 0 ≤ theta lam := mul_nonneg
              (haMin.le.trans (hbounds lam hlam).1.1.1) ht.le
            rw [not_ne_iff, ← abs_of_nonneg hpos, abs_eq_abs, abs_of_nonneg hpos]
            rfl]
        exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, hnull, zero_add])) bot_le
      change Tendsto td (𝓝[I] lam) (𝓝 (td lam))
      have hrepr (x : ℝ) : (∫ bw, (Dset x).indicator (fun _ => (1 : ℝ)) bw ∂joint) = td x :=
        integral_indicator_one (hDm x)
      have hfun : td = fun x => ∫ bw, (Dset x).indicator (fun _ => (1 : ℝ)) bw ∂joint :=
        funext fun x => (hrepr x).symm
      rw [hfun]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
        (Eventually.of_forall fun x => (measurable_const.indicator (hDm x)).aestronglyMeasurable)
        (Eventually.of_forall fun x => Eventually.of_forall fun bw => ?_)
        (integrable_const _) ?_
      · by_cases h : bw ∈ Dset x <;> simp [Set.indicator, h]
      filter_upwards [hae] with bw hw
      have hU : Tendsto (fun x => |u (st (s, x)).2 bw|) (𝓝[I] lam) (𝓝 |u t bw|) :=
        (tendsto_const_nhds.add ((hst.snd lam hlam).mul tendsto_const_nhds)).abs
      have hT := htheta lam hlam
      by_cases h0 : bw.1 = 0
      · simpa [Dset, h0, Set.indicator] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[I] lam) (𝓝 0))
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · have he := hU.eventually_lt hT hlt
        have hl' : bw ∉ Dset lam := fun hh => (not_lt_of_ge hlt.le) hh.2
        rw [Set.indicator_of_notMem hl']
        apply Tendsto.congr' _ (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[I] lam) (𝓝 0))
        filter_upwards [he] with x hx
        exact (Set.indicator_of_notMem (show bw ∉ Dset x from fun hh => (not_lt_of_ge hx.le) hh.2) _).symm
      · have he := hT.eventually_lt hU hgt
        have hl' : bw ∈ Dset lam := ⟨h0, hgt⟩
        rw [Set.indicator_of_mem hl']
        apply Tendsto.congr' _ (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[I] lam) (𝓝 1))
        filter_upwards [he] with x hx
        exact (Set.indicator_of_mem (show bw ∈ Dset x from ⟨h0, hx⟩) (fun _ => (1 : ℝ))).symm
    refine ⟨hfd, htd, ?_⟩
    intro e0 he0
    have hmodel := model_kkt_tail_9242fb52 delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp
      hRatio prior hPrior s fitPath
    obtain ⟨⟨G, hG, _⟩, hkkt, _, _⟩ := hmodel
    have hMarg (m : ℕ) : (law m).map (fun sample : LassoSample (n m) (p m) => sample.1) =
        Measure.pi (fun _ : Fin (n m) =>
          Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))) := by
      dsimp [law, lassoWorkingLaw]
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    let rho := (max 0 (delta - kappa) + delta) / 2
    have hrho0 : 0 < rho := by dsimp [rho]; linarith [le_max_left (0 : ℝ) (delta - kappa)]
    have hrho1 : rho < delta := by
      dsimp [rho]
      have : max 0 (delta - kappa) < delta := max_lt hDelta (by linarith)
      linarith
    let K := 2 + (Real.sqrt delta)⁻¹
    have hK : 1 + (Real.sqrt delta)⁻¹ < K := by dsimp [K]; linarith
    have hK0 : 0 < K := by dsimp [K]; positivity
    obtain ⟨b0, hb0, hDmeas, hDlim⟩ := gaussian_sparse_conditioning_d17efaf6
      delta hDelta n p hnPos hpPos hn hp hRatio law (fun _ sample => sample.1)
      (fun _ => measurable_fst) hMarg rho K hrho0 hrho1 hK
    have hsel (lam : ℝ) (hlam : lam ∈ I) : fd lam + td lam =
        selection (st (s, lam)).1 (st (s, lam)).2 := by
      let a := (st (s, lam)).1
      let t := (st (s, lam)).2
      have ha : 0 < a := haMin.trans_le (hbounds lam hlam).1.1.1
      have ht : 0 < t := htMin.trans_le (hbounds lam hlam).1.2.1
      let A : Set ℝ := {w | a < |w|}
      have hA : A = Set.Iio (-a) ∪ Set.Ioi a := by
        ext w
        change a < |w| ↔ w < -a ∨ a < w
        rcases le_or_gt 0 w with hw | hw
        · rw [abs_of_nonneg hw]; constructor <;> intro h
          · exact Or.inr h
          · rcases h with h | h <;> linarith
        · rw [abs_of_neg hw]; constructor <;> intro h
          · exact Or.inl (by linarith)
          · rcases h with h | h <;> linarith
      have hneg : normal.map (fun w : ℝ => -w) = normal := by
        simpa [normal] using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
      have htail : normal (Set.Ioi a) = normal (Set.Iio (-a)) := by
        have he := congrArg (fun (mu : Measure ℝ) => mu (Set.Iio (-a))) hneg
        change (normal.map (fun w : ℝ => -w)) (Set.Iio (-a)) = normal (Set.Iio (-a)) at he
        have hm : Measurable (fun w : ℝ => -w) := measurable_id.neg
        rw [Measure.map_apply hm measurableSet_Iio] at he
        rwa [show (fun w : ℝ => -w) ⁻¹' Set.Iio (-a) = Set.Ioi a by
          ext w; change -w < -a ↔ a < w; constructor <;> intro h <;> linarith] at he
      have hleft : normal.real (Set.Iio (-a)) = lassoPhi (-a) := by
        rw [lassoPhi, cdf_eq_real]
        apply measureReal_congr (μ := normal)
        change (∀ᵐ w ∂normal, (w < -a) = (w ≤ -a))
        have hne : ∀ᵐ w ∂normal, w ≠ -a := by
          rw [ae_iff]
          simpa only [not_ne_iff] using (measure_singleton (-a) : normal {-a} = 0)
        filter_upwards [hne] with w hw
        exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h hw⟩
      have hAr : normal.real A = 2 * lassoPhi (-a) := by
        rw [hA]
        have hh := measureReal_union_add_inter (μ := normal) (s := Set.Iio (-a)) (t := Set.Ioi a)
          measurableSet_Ioi
        have he : Set.Iio (-a) ∩ Set.Ioi a = ∅ := by
          ext w
          change (w < -a ∧ a < w) ↔ False
          constructor
          · rintro ⟨h₁, h₂⟩; linarith
          · exact False.elim
        rw [he, show normal.real ∅ = 0 by simp [measureReal_def], add_zero] at hh
        rw [hh, show normal.real (Set.Ioi a) = normal.real (Set.Iio (-a)) by
          simp only [measureReal_def, htail], hleft]
        ring
      have hzero : prior.real {0} = 1 - eps := by
        have hh := measureReal_compl (μ := prior) (s := {0}) (measurableSet_singleton 0)
        have hne : ({0} : Set ℝ)ᶜ = {x | x ≠ 0} := by ext x; rfl
        rw [hne] at hh
        rw [measureReal_def, hPrior.2.2, ENNReal.toReal_ofReal hEpsPos.le] at hh
        have hun : prior.real Set.univ = 1 := by simp [measureReal_def]
        linarith
      have hsplit : {bw : ℝ × ℝ | a * t < |u t bw|} = ({0} ×ˢ A) ∪ Dset lam := by
        ext bw
        change a * t < |bw.1 + t * bw.2| ↔
          (bw.1 = 0 ∧ a < |bw.2|) ∨ (bw.1 ≠ 0 ∧ a * t < |bw.1 + t * bw.2|)
        by_cases h : bw.1 = 0
        · have hm : a * t < t * |bw.2| ↔ a < |bw.2| := by
            constructor
            · intro hh
              by_contra! hn'
              nlinarith [mul_nonneg (sub_nonneg.mpr hn') ht.le]
            · intro hh
              nlinarith [mul_pos (sub_pos.mpr hh) ht]
          simp [h, abs_mul, abs_of_pos ht, hm]
        · simp [h]
      change fd lam + joint.real (Dset lam) = joint.real {bw | a * t < |u t bw|}
      rw [hsplit]
      have hd := measureReal_union_add_inter (μ := joint) (s := {0} ×ˢ A) (hDm lam)
      have he : ({0} ×ˢ A) ∩ Dset lam = ∅ := by
        ext bw
        change ((bw.1 = 0 ∧ _) ∧ bw.1 ≠ 0 ∧ _) ↔ False
        constructor
        · rintro ⟨⟨h, _⟩, hn, _⟩; exact hn h
        · exact False.elim
      rw [he, show joint.real ∅ = 0 by simp [measureReal_def], add_zero] at hd
      rw [hd]
      have hpA : joint.real ({0} ×ˢ A) = prior.real {0} * normal.real A := by
        simp only [measureReal_def, show joint = prior.prod normal from rfl,
          Measure.prod_prod, ENNReal.toReal_mul]
      rw [hpA, hzero, hAr]
      change 2 * (1 - eps) * lassoPhi (-a) + _ = _
      ring
    let c := (rho - (delta - kappa)) / 8
    have hc : 0 < c := by
      dsimp [c, rho]
      linarith [le_max_right (0 : ℝ) (delta - kappa)]
    let q := min c (e0 / 10)
    have hq : 0 < q := lt_min hc (by positivity)
    have hqc : q ≤ c := min_le_left ..
    have hqe : q ≤ e0 / 10 := min_le_right ..
    let d := Real.sqrt (2 * Real.pi)
    have hd : 0 < d := Real.sqrt_pos.2 (by positivity [Real.pi_pos])
    have haMax0 : 0 < aMax := haMin.trans_le haMax
    let a := min (1/2 : ℝ) (q * d / (2 * aMax))
    have ha : 0 < a := lt_min (by norm_num) (by positivity)
    have ha1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let nu := q * (tMin * d) / 2
    have hnu : 0 < nu := by dsimp [nu]; positivity
    have hband1 (ell : ℝ) (hell : ell ∈ I) : 2 * a * (st (s, ell)).1 / d ≤ q := by
      have h' : a * (2 * aMax) ≤ q * d :=
        (le_div_iff₀ (by positivity : 0 < 2 * aMax)).mp (min_le_right _ _)
      apply (div_le_iff₀ hd).2
      nlinarith [mul_le_mul_of_nonneg_left (hbounds ell hell).1.1.2 ha.le]
    have hband2 (ell : ℝ) (hell : ell ∈ I) : 2 * nu / ((st (s, ell)).2 * d) ≤ q := by
      have ht := htMin.trans_le (hbounds ell hell).1.2.1
      apply (div_le_iff₀ (by positivity : 0 < (st (s, ell)).2 * d)).2
      dsimp [nu]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hbounds ell hell).1.2.1 hd.le) hq.le]
    let b (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) :=
      (fitPath m).fit sample.1 (lassoResponse sample) lam
    let S (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) := lassoSupport (b m sample lam)
    let g (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) (j : Fin (p m)) :=
      (sample.1.transpose.mulVec (lassoResponse sample - sample.1.mulVec (b m sample lam))) j / lam
    let A (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) :=
      Finset.univ.filter (fun j => 1 - a ≤ |g m sample lam j|)
    let B (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) :=
      @Finset.filter _ (fun j => 0 < |b m sample lam j| ∧ |b m sample lam j| < nu)
        (Classical.decPred _) Finset.univ
    let Q (m : ℕ) : Set (LassoSample (n m) (p m)) := {sample | sample.1 ∈ G m}
    have hQm (m : ℕ) : MeasurableSet (Q m) := (hG m).1.preimage measurable_fst
    have hQ (m : ℕ) : (law m) (Q m) = 1 := by
      change (law m) (Prod.fst ⁻¹' G m) = 1
      rw [← Measure.map_apply measurable_fst (hG m).1]
      exact (hG m).2.1
    let externalPath (m : ℕ) :
        PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported.LassoPath (n m) (p m) :=
      ⟨(fitPath m).fit, (fitPath m).minimizes⟩
    obtain ⟨C, hC, hCext⟩ :=
      PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported.paper_77ab50c3588e49a89da73da905e7ef98
        delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s hs externalPath l L hl hlL
    obtain ⟨h, hh, hstep⟩ := lasso_one_sided_support_stability_be18fee8 l K b0 C rho c nu q a
      hl hK0 hb0 hC hrho0 hc hnu hq ha ha1
    have hresp (m : ℕ) : Continuous (lassoResponse : LassoSample (n m) (p m) → _) := by
      unfold lassoResponse
      fun_prop
    have hbcont (m : ℕ) (ell : ℝ) (hell : 0 < ell) :
        Continuous (fun x : Q m => b m x.1 ell) := by
      apply (hG m).2.2.2.comp_continuous
        (continuous_fst.comp continuous_subtype_val |>.prodMk
          (((hresp m).comp continuous_subtype_val).prodMk continuous_const))
      exact fun x => ⟨x.2, hell⟩
    let normSet (m : ℕ) : Set (LassoSample (n m) (p m)) :=
      {sample | ∀ lam ∈ I,
        ‖(WithLp.toLp 2 (b m sample lam) : EuclideanSpace ℝ (Fin (p m)))‖ ≤ C * Real.sqrt (p m)}
    have hNorm : Tendsto (fun m => (law m).real (normSet m)) atTop (𝓝 1) := by
      convert hCext using 3
      ext sample
      change (∀ lam ∈ I, ‖(WithLp.toLp 2 (b _ sample lam) : EuclideanSpace ℝ _)‖ ≤ _) ↔ _
      simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      rfl
    have liftMeas (m : ℕ) (T : Set (LassoSample (n m) (p m)))
        (hT : MeasurableSet ((Subtype.val : Q m → _) ⁻¹' T)) :
        MeasurableSet (T ∩ Q m) := by
      have hh' := (MeasurableEmbedding.subtype_coe (hQm m)).measurableSet_image.mpr hT
      rwa [Set.image_preimage_eq_inter_range, show Set.range (Subtype.val : Q m → _) = Q m by
        ext x; constructor
        · rintro ⟨y, rfl⟩; exact y.2
        · intro hx; exact ⟨⟨x, hx⟩, rfl⟩] at hh'
    have hNormM (m : ℕ) : MeasurableSet (normSet m ∩ Q m) := by
      apply liftMeas
      apply IsClosed.measurableSet
      have he : (Subtype.val : Q m → _) ⁻¹' normSet m =
          ⋂ lam : I, {x : Q m | ‖(WithLp.toLp 2 (b m x.1 lam) : EuclideanSpace ℝ (Fin (p m)))‖ ≤
            C * Real.sqrt (p m)} := by
        ext x; simp only [Set.mem_preimage, normSet, Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun hh' z => hh' z z.2, fun hh' z hz => hh' ⟨z, hz⟩⟩
      rw [he]
      apply isClosed_iInter
      intro lam
      apply isClosed_le _ continuous_const
      simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
      apply Continuous.sqrt
      suffices hs' : ∀ U : Finset (Fin (p m)), Continuous (fun x : Q m => ∑ i ∈ U, b m x.1 lam i ^ 2) from
        hs' Finset.univ
      intro U
      induction U using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : Q m => (0 : ℝ)))
      | @insert i T hi ih =>
        simp only [Finset.sum_insert hi]
        exact (((continuous_apply i).comp (hbcont m lam.1 (hl.trans_le lam.2.1))).pow 2).add ih
    have hQnull (m : ℕ) : (law m) (Q m)ᶜ = 0 := by
      rw [measure_compl (hQm m) (measure_ne_top _ _), hQ m, measure_univ, tsub_self]
    have htrim (m : ℕ) (T : Set (LassoSample (n m) (p m))) :
        (law m).real (T ∩ Q m) = (law m).real T := by
      apply measureReal_congr
      have hmem : ∀ᵐ x ∂law m, x ∈ Q m := by
        rw [ae_iff]
        exact hQnull m
      filter_upwards [hmem] with x hx
      change (x ∈ T ∩ Q m) = (x ∈ T)
      simp [hx]
    have hgood (T : ∀ m, Set (LassoSample (n m) (p m)))
        (hTm : ∀ m, MeasurableSet (T m ∩ Q m))
        (hTl : Tendsto (fun m => (law m).real (T m)ᶜ) atTop (𝓝 0)) :
        Tendsto (fun m => (law m).real (T m ∩ Q m)) atTop (𝓝 1) := by
      have hEq (m : ℕ) : (law m).real (T m ∩ Q m) = 1 - (law m).real (T m)ᶜ := by
        have hh' := measureReal_compl (μ := law m) (hTm m)
        have hA : (law m).real (T m ∩ Q m)ᶜ = (law m).real (T m)ᶜ := by
          apply measureReal_congr
          have hm : ∀ᵐ x ∂law m, x ∈ Q m := by rw [ae_iff]; exact hQnull m
          filter_upwards [hm] with x hx
          change (x ∉ T m ∩ Q m) = (x ∉ T m)
          simp [hx]
        rw [hA, show (law m).real Set.univ = 1 by simp [measureReal_def]] at hh'
        linarith
      simpa only [hEq, sub_zero] using tendsto_const_nhds.sub hTl
    have hinter (T U : ∀ m, Set (LassoSample (n m) (p m)))
        (hT : ∀ m, MeasurableSet (T m)) (hU : ∀ m, MeasurableSet (U m))
        (hlT : Tendsto (fun m => (law m).real (T m)) atTop (𝓝 1))
        (hlU : Tendsto (fun m => (law m).real (U m)) atTop (𝓝 1)) :
        Tendsto (fun m => (law m).real (T m ∩ U m)) atTop (𝓝 1) := by
      have hL (m : ℕ) : (law m).real (T m) + (law m).real (U m) - 1 ≤ (law m).real (T m ∩ U m) := by
        have he := measureReal_union_add_inter (μ := law m) (s := T m) (hU m)
        have hu : (law m).real (T m ∪ U m) ≤ 1 := measureReal_le_one
        linarith
      have ht := (hlT.add hlU).sub (tendsto_const_nhds (x := (1 : ℝ)))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using ht) tendsto_const_nhds hL (fun _ => measureReal_le_one)
    have hcountMeas (m : ℕ) (P : Q m → Fin (p m) → Prop)
        (hP : ∀ j, MeasurableSet {x | P x j}) :
        Measurable (fun x : Q m => ((@Finset.filter _ (P x) (Classical.decPred _) Finset.univ).card : ℝ) / (p m : ℝ)) := by
      let f (j : Fin (p m)) (x : Q m) : ℝ := if P x j then 1 else 0
      have he (x : Q m) : ((@Finset.filter _ (P x) (Classical.decPred _) Finset.univ).card : ℝ) = ∑ j, f j x := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        push_cast
        exact Finset.sum_filter (P x) (fun _ => (1 : ℝ))
      simp only [he]
      exact (Finset.measurable_sum _ (fun j _ => Measurable.ite (hP j) measurable_const measurable_const)).div
        measurable_const
    have hgm (m : ℕ) (ell : ℝ) (hell : 0 < ell) (j : Fin (p m)) :
        Measurable (fun x : Q m => g m x.1 ell j) := by
      have hX (i : Fin (n m)) (k : Fin (p m)) : Measurable (fun x : Q m => x.1.1 i k) := by
        have h1 : Continuous (fun x : Q m => x.1.1) := continuous_fst.comp continuous_subtype_val
        have h2 : Continuous (fun x : Q m => x.1.1 i) := (continuous_apply i).comp h1
        exact ((continuous_apply k).comp h2).measurable
      have hb (k : Fin (p m)) := ((continuous_apply k).comp (hbcont m ell hell)).measurable
      have hy (i : Fin (n m)) : Measurable (fun x : Q m => lassoResponse x.1 i) :=
        ((continuous_apply i).comp ((hresp m).comp continuous_subtype_val)).measurable
      unfold g Matrix.mulVec dotProduct
      exact (Finset.measurable_sum _ (fun i _ => (hX i j).mul ((hy i).sub
        (Finset.measurable_sum _ (fun k _ => (hX i k).mul (hb k)))))).div measurable_const
    let F (m : ℕ) (x : LassoSample (n m) (p m)) (ell : ℝ) := S m x ell \ lassoSupport x.2.1
    let T (m : ℕ) (x : LassoSample (n m) (p m)) (ell : ℝ) := S m x ell ∩ lassoSupport x.2.1
    let V (m : ℕ) (x : LassoSample (n m) (p m)) (ell : ℝ) := A m x ell \ S m x ell
    let frac (m : ℕ) (U : Finset (Fin (p m))) := (U.card : ℝ) / (p m : ℝ)
    have hcoord (m : ℕ) (ell : ℝ) (hell : 0 < ell) (j : Fin (p m)) :
        MeasurableSet {x : Q m | b m x.1 ell j ≠ 0} :=
      ((measurableSet_singleton 0).compl.preimage
        (((continuous_apply j).comp (hbcont m ell hell)).measurable))
    have hsignal (m : ℕ) (j : Fin (p m)) : MeasurableSet {x : Q m | x.1.2.1 j ≠ 0} := by
      have h1 : Continuous (fun x : Q m => x.1.2.1) :=
        continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      exact (measurableSet_singleton 0).compl.preimage (((continuous_apply j).comp h1).measurable)
    have hFm (m : ℕ) (ell : ℝ) (hell : 0 < ell) : Measurable (fun x : Q m => frac m (F m x.1 ell)) := by
      have he (x : Q m) : F m x.1 ell =
          @Finset.filter _ (fun j => b m x.1 ell j ≠ 0 ∧ ¬ x.1.2.1 j ≠ 0) (Classical.decPred _) Finset.univ := by
        ext j; simp [F, S, lassoSupport]
      simp only [he, frac]
      exact hcountMeas m (fun x j => b m x.1 ell j ≠ 0 ∧ ¬ x.1.2.1 j ≠ 0)
        (fun j => (hcoord m ell hell j).inter (hsignal m j).compl)
    have hTm (m : ℕ) (ell : ℝ) (hell : 0 < ell) : Measurable (fun x : Q m => frac m (T m x.1 ell)) := by
      have he (x : Q m) : T m x.1 ell =
          @Finset.filter _ (fun j => b m x.1 ell j ≠ 0 ∧ x.1.2.1 j ≠ 0) (Classical.decPred _) Finset.univ := by
        ext j; simp [T, S, lassoSupport]
      simp only [he, frac]
      exact hcountMeas m (fun x j => b m x.1 ell j ≠ 0 ∧ x.1.2.1 j ≠ 0)
        (fun j => (hcoord m ell hell j).inter (hsignal m j))
    have hVm (m : ℕ) (ell : ℝ) (hell : 0 < ell) : Measurable (fun x : Q m => frac m (V m x.1 ell)) := by
      have he (x : Q m) : V m x.1 ell =
          @Finset.filter _ (fun j => 1 - a ≤ |g m x.1 ell j| ∧ ¬ b m x.1 ell j ≠ 0) (Classical.decPred _) Finset.univ := by
        ext j; simp [V, A, S, lassoSupport]
      simp only [he, frac]
      exact hcountMeas m (fun x j => 1 - a ≤ |g m x.1 ell j| ∧ ¬ b m x.1 ell j ≠ 0)
        (fun j => (measurableSet_le measurable_const (hgm m ell hell j).abs).inter
          (hcoord m ell hell j).compl)
    have hBm (m : ℕ) (ell : ℝ) (hell : 0 < ell) : Measurable (fun x : Q m => frac m (B m x.1 ell)) := by
      exact hcountMeas m (fun x j => 0 < |b m x.1 ell j| ∧ |b m x.1 ell j| < nu) (by
        intro j
        have hb := ((continuous_apply j).comp (hbcont m ell hell)).measurable.abs
        exact (measurableSet_lt measurable_const hb).inter (measurableSet_lt hb measurable_const))
    let W (ell : ℝ) (i : ℕ) (x : LassoSample (n i) (p i)) : Prop :=
      |frac i (F i x ell) - fd ell| ≤ q ∧ |frac i (T i x ell) - td ell| ≤ q ∧
      frac i (V i x ell) ≤ 2*q ∧ frac i (B i x ell) ≤ 2*q
    have hAnchor (ell : ℝ) (hell : ell ∈ I) :
        ∃ U : ∀ m, Set (LassoSample (n m) (p m)),
          (∀ m, MeasurableSet (U m)) ∧ Tendsto (fun m => (law m).real (U m)) atTop (𝓝 1) ∧
          ∀ m x, x ∈ U m → W ell m x := by
      have hp' : 0 < ell := hl.trans_le hell.1
      have hs' : 0 < (s, ell).1 ∧ 0 < (s, ell).2 := ⟨hs, hp'⟩
      have hz : st (s, ell) = ((hex s ell hs hp').choose, (hex s ell hs hp').choose_spec.choose) := by
        dsimp only [st]
        rw [dif_pos hs']
      let v0 := joint.real {bw | (1 - a) * theta ell ≤ |u (st (s, ell)).2 bw| ∧
        |u (st (s, ell)).2 bw| < theta ell}
      let b0' := joint.real {bw | theta ell < |u (st (s, ell)).2 bw| ∧
        |u (st (s, ell)).2 bw| < theta ell + nu}
      let Good (J : ∀ m, LassoSample (n m) (p m) → Finset (Fin (p m))) (v : ℝ)
          (m : ℕ) : Set (LassoSample (n m) (p m)) := {x | |frac m (J m x) - v| ≤ q}
      have hsingle (J : ∀ m, LassoSample (n m) (p m) → Finset (Fin (p m))) (v : ℝ)
          (hJ : ∀ m, Measurable (fun x : Q m => frac m (J m x.1)))
          (hv : Tendsto (fun m => (law m).real {x | q < |frac m (J m x) - v|}) atTop (𝓝 0)) :
          (∀ m, MeasurableSet (Good J v m ∩ Q m)) ∧
            Tendsto (fun m => (law m).real (Good J v m ∩ Q m)) atTop (𝓝 1) := by
        have hm (m : ℕ) : MeasurableSet (Good J v m ∩ Q m) :=
          liftMeas m _ (measurableSet_le ((hJ m).sub measurable_const).abs measurable_const)
        refine ⟨hm, hgood _ hm ?_⟩
        simpa only [Good, Set.compl_setOf, not_le] using hv
      have key := (hex s ell hs hp').choose_spec.choose_spec.2.2.2
      have hFl : Tendsto (fun m => (law m).real {x | q < |frac m (F m x ell) - fd ell|}) atTop (𝓝 0) := by
        dsimp only [fd]
        rw [hz]
        exact key.1 q hq
      have hTl : Tendsto (fun m => (law m).real {x | q < |frac m (T m x ell) - td ell|}) atTop (𝓝 0) := by
        dsimp only [td, theta]
        rw [hz]
        exact key.2.1 q hq
      have hVl : Tendsto (fun m => (law m).real {x | q < |frac m (V m x ell) - v0|}) atTop (𝓝 0) ∧
          v0 ≤ 2*a*(st (s, ell)).1/d := by
        dsimp only [v0, theta]
        rw [hz]
        have hh' := key.2.2.1 a ha ha1
        exact ⟨hh'.1 q hq, hh'.2⟩
      have hBl : Tendsto (fun m => (law m).real {x | q < |frac m (B m x ell) - b0'|}) atTop (𝓝 0) ∧
          b0' ≤ 2*nu/((st (s, ell)).2*d) := by
        dsimp only [b0', theta]
        rw [hz]
        have hh' := key.2.2.2 nu hnu
        refine ⟨?_, hh'.2⟩
        apply Tendsto.congr' _ (hh'.1 q hq)
        apply Eventually.of_forall
        intro m
        apply congrArg ((law m).real)
        ext x
        simp only [Set.mem_setOf_eq, frac]
        have he : B m x ell = Finset.univ.filter
            (fun j => 0 < |b m x ell j| ∧ |b m x ell j| < nu) := by
          ext j; simp [B]
        rw [he]
      obtain ⟨hmF, hlF⟩ := hsingle (fun m x => F m x ell) (fd ell) (fun m => hFm m ell hp') hFl
      obtain ⟨hmT, hlT⟩ := hsingle (fun m x => T m x ell) (td ell) (fun m => hTm m ell hp') hTl
      obtain ⟨hmV, hlV⟩ := hsingle (fun m x => V m x ell) v0 (fun m => hVm m ell hp') hVl.1
      obtain ⟨hmB, hlB⟩ := hsingle (fun m x => B m x ell) b0' (fun m => hBm m ell hp') hBl.1
      refine ⟨_, fun m => ((hmF m).inter (hmT m)).inter ((hmV m).inter (hmB m)),
        hinter _ _ (fun m => (hmF m).inter (hmT m)) (fun m => (hmV m).inter (hmB m))
          (hinter _ _ hmF hmT hlF hlT) (hinter _ _ hmV hmB hlV hlB), ?_⟩
      rintro m x ⟨⟨⟨hf, _⟩, ⟨ht, _⟩⟩, ⟨⟨hv, _⟩, ⟨hb, _⟩⟩⟩
      refine ⟨hf, ht, ?_, ?_⟩
      · have hv' : |frac m (V m x ell) - v0| ≤ q := hv
        linarith [(abs_le.mp hv').2, hVl.2.trans (hband1 ell hell)]
      · have hb' : |frac m (B m x ell) - b0'| ≤ q := hb
        linarith [(abs_le.mp hb').2, hBl.2.trans (hband2 ell hell)]
    have hI : IsCompact I := isCompact_Icc
    obtain ⟨rF, hrF, hoscF⟩ := Metric.uniformContinuousOn_iff.mp
      (hI.uniformContinuousOn_of_continuous hfd) q hq
    obtain ⟨rT, hrT, hoscT⟩ := Metric.uniformContinuousOn_iff.mp
      (hI.uniformContinuousOn_of_continuous htd) q hq
    let r := min h (min rF rT)
    have hr : 0 < r := lt_min hh (lt_min hrF hrT)
    let cell (x : I) := Set.Ioo ((x : ℝ) - r/2) ((x : ℝ) + r/2)
    let anchor (x : I) := max l ((x : ℝ) - r/2)
    have haI (x : I) : anchor x ∈ I := by
      refine ⟨le_max_left _ _, max_le hlL.le ?_⟩
      exact (by linarith : (x : ℝ) - r/2 ≤ x).trans x.2.2
    have hcov : I ⊆ ⋃ x : I, cell x := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by change x-r/2 < x ∧ x < x+r/2; constructor <;> linarith⟩
    obtain ⟨mesh, hmesh⟩ := hI.elim_finite_subcover cell (fun _ => isOpen_Ioo) hcov
    have hMeshEvent (U : Finset I) :
        ∃ E : ∀ m, Set (LassoSample (n m) (p m)),
          (∀ m, MeasurableSet (E m)) ∧ Tendsto (fun m => (law m).real (E m)) atTop (𝓝 1) ∧
          ∀ m x, x ∈ E m → ∀ i ∈ U, W (anchor i) m x := by
      induction U using Finset.induction_on with
      | empty =>
        refine ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, ?_, by simp⟩
        simpa [measureReal_def] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
      | @insert x U hx ih =>
        obtain ⟨E, hEm, hEl, hEw⟩ := ih
        obtain ⟨D, hDm', hDl, hDw⟩ := hAnchor (anchor x) (haI x)
        refine ⟨fun m => D m ∩ E m, fun m => (hDm' m).inter (hEm m),
          hinter D E hDm' hEm hDl hEl, ?_⟩
        intro m z hz i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hDw m z hz.1
        · exact hEw m z hz.2 i hi
    obtain ⟨Egrid, hGridM, hGridL, hGrid⟩ := hMeshEvent mesh
    let Edesign (m : ℕ) : Set (LassoSample (n m) (p m)) := {sample |
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin sample.1)‖ ≤ K ∧
      ∀ v : EuclideanSpace ℝ (Fin (p m)),
        ((lassoSupport (WithLp.ofLp v)).card : ℝ) ≤ rho * (p m : ℝ) →
        b0 * ‖v‖ ≤ ‖Matrix.toEuclideanLin sample.1 v‖}
    have hDesignM (m : ℕ) : MeasurableSet (Edesign m) := (hDmeas m).preimage measurable_fst
    have hDesignL : Tendsto (fun m => (law m).real (Edesign m)) atTop (𝓝 1) := hDlim
    have hNormL : Tendsto (fun m => (law m).real (normSet m ∩ Q m)) atTop (𝓝 1) := by
      simpa only [htrim] using hNorm
    refine ⟨fun m => Egrid m ∩ (Edesign m ∩ (normSet m ∩ Q m)),
      fun m => (hGridM m).inter ((hDesignM m).inter (hNormM m)),
      hinter _ _ hGridM (fun m => (hDesignM m).inter (hNormM m)) hGridL
        (hinter _ _ hDesignM hNormM hDesignL hNormL), ?_⟩
    intro m sample hsamp lam hlam
    obtain ⟨i, hi, hcell⟩ : ∃ i ∈ mesh, lam ∈ cell i := by
      simpa only [Set.mem_iUnion, exists_prop] using hmesh hlam
    let ell := anchor i
    have hell : ell ∈ I := haI i
    have hleft : ell ≤ lam := max_le hlam.1 hcell.1.le
    have hnear : lam - ell < r := by
      have hlow : (i : ℝ) - r/2 ≤ ell := le_max_right _ _
      have hu := hcell.2
      change lam < (i : ℝ) + r/2 at hu
      linarith
    have hdist : dist lam ell = lam - ell := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleft)]
    have hfosc : |fd ell - fd lam| < q := by
      rw [← Real.dist_eq, dist_comm (fd ell) (fd lam)]
      exact hoscF lam hlam ell hell (hdist ▸ hnear.trans_le
        ((min_le_right h _).trans (min_le_left rF rT)))
    have htosc : |td ell - td lam| < q := by
      rw [← Real.dist_eq, dist_comm (td ell) (td lam)]
      exact hoscT lam hlam ell hell (hdist ▸ hnear.trans_le
        ((min_le_right h _).trans (min_le_right rF rT)))
    have hw := hGrid m sample hsamp.1 i hi
    change W ell m sample at hw
    rcases hw with ⟨hf, ht, hv, hb⟩
    have hp0 : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    have hKKT (x : ℝ) (hx : x ∈ I) := hkkt m sample.1 (lassoResponse sample) x (hl.trans_le hx.1)
    have hsub : S m sample ell ⊆ A m sample ell := by
      intro j hj
      have hnz : b m sample ell j ≠ 0 := by
        simpa [S, lassoSupport] using hj
      have hg : g m sample ell j = Real.sign (b m sample ell j) := (hKKT ell hell j).2 hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change 1 - a ≤ |g m sample ell j|
      rw [hg]
      rcases lt_or_gt_of_ne hnz with hb' | hb'
      · rw [Real.sign_of_neg hb']; norm_num; linarith
      · rw [Real.sign_of_pos hb']; norm_num; linarith
    have hcount : frac m (S m sample ell) = frac m (F m sample ell) + frac m (T m sample ell) := by
      have he := Finset.card_sdiff_add_card_inter (S m sample ell) (lassoSupport sample.2.1)
      have hr' : ((F m sample ell).card : ℝ) + (T m sample ell).card = (S m sample ell).card := by
        exact_mod_cast he
      simp only [frac, ← add_div, hr']
    have hACount : frac m (A m sample ell) = frac m (V m sample ell) + frac m (S m sample ell) := by
      have he := Finset.card_sdiff_add_card_eq_card hsub
      have hr' : ((V m sample ell).card : ℝ) + (S m sample ell).card = (A m sample ell).card := by
        exact_mod_cast he
      simp only [frac, ← add_div, hr']
    have hcap : ((A m sample ell).card : ℝ) + c * (p m : ℝ) ≤ rho * (p m : ℝ) := by
      have hsmall : frac m (A m sample ell) + c ≤ rho := by
        have hgap : selection (st (s, ell)).1 (st (s, ell)).2 ≤ delta - kappa := (hbounds ell hell).2
        have hc' : 8*c = rho - (delta-kappa) := by dsimp [c]; ring
        linarith [hACount, hcount, (abs_le.mp hf).2, (abs_le.mp ht).2, hsel ell hell]
      have hmul := mul_le_mul_of_nonneg_right hsmall hp0.le
      rwa [add_mul, show frac m (A m sample ell) * (p m : ℝ) = (A m sample ell).card by
        exact div_mul_cancel₀ _ hp0.ne'] at hmul
    have hDesign := hsamp.2.1
    change _ ∧ _ at hDesign
    have hNorms := hsamp.2.2.1
    change ∀ x ∈ I, _ at hNorms
    have hsparse (w : LassoVec (p m)) (hw' : ((lassoSupport w).card : ℝ) ≤ rho * (p m : ℝ)) :
        b0 * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (p m)))‖ ≤
          ‖(WithLp.toLp 2 (sample.1.mulVec w) : EuclideanSpace ℝ (Fin (n m)))‖ := by
      have hs' := hDesign.2 (WithLp.toLp 2 w) hw'
      have he : Matrix.toEuclideanLin sample.1 (WithLp.toLp 2 w) =
          (WithLp.toLp 2 (sample.1.mulVec w) : EuclideanSpace ℝ (Fin (n m))) := by
        rw [← WithLp.toLp_ofLp 2 (Matrix.toEuclideanLin sample.1 (WithLp.toLp 2 w)),
          Matrix.ofLp_toEuclideanLin_apply]
      rwa [he] at hs'
    have hopp : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin sample.1)‖ ≤ K := hDesign.1
    have hcap' : ((@Finset.filter _ (fun j => 1 - a ≤ |g m sample ell j|)
        (Classical.decPred _) Finset.univ).card : ℝ) + c * (p m : ℝ) ≤ rho * (p m : ℝ) := by
      have he : @Finset.filter _ (fun j => 1 - a ≤ |g m sample ell j|)
          (Classical.decPred _) Finset.univ = A m sample ell := by
        ext j; simp [A]
      rwa [he]
    have hstab := hstep (n m) (p m) hp0 sample.1 (lassoResponse sample) (fitPath m) ell lam
      hell.1 hleft (hnear.le.trans (min_le_left _ _))
      (fun j => (hKKT ell hell j).1) (fun j => (hKKT lam hlam j).1)
      (fun j => (hKKT ell hell j).2) (fun j => (hKKT lam hlam j).2)
      (hNorms ell hell) (hNorms lam hlam) (by rwa [Matrix.l2_opNorm_def]) hsparse hcap'
    have hv' : frac m (S m sample lam \ S m sample ell) ≤ 3*q := by
      have he : @Finset.filter _ (fun j => 1 - a ≤ |g m sample ell j|)
          (Classical.decPred _) Finset.univ = A m sample ell := by
        ext j; simp [A]
      have ha' := hstab.1
      change frac m (S m sample lam \ S m sample ell) ≤
        frac m (@Finset.filter _ (fun j => 1 - a ≤ |g m sample ell j|)
          (Classical.decPred _) Finset.univ \ S m sample ell) + q at ha'
      rw [he] at ha'
      change _ ≤ frac m (V m sample ell) + q at ha'
      linarith
    have hb' : frac m (S m sample ell \ S m sample lam) ≤ 3*q := by
      have ha' : frac m (S m sample ell \ S m sample lam) ≤ frac m (B m sample ell) + q := hstab.2
      linarith
    have hcountDiff (U V' A' B' : Finset (Fin (p m)))
        (hUV : U \ V' ⊆ A') (hVU : V' \ U ⊆ B')
        (hA' : frac m A' ≤ 3*q) (hB' : frac m B' ≤ 3*q) :
        |frac m U - frac m V'| ≤ 3*q := by
      have hF (x y : Finset (Fin (p m))) : frac m x = frac m (x \ y) + frac m (x ∩ y) := by
        have hc' : (((x \ y).card : ℝ) + (x ∩ y).card) = x.card := by
          exact_mod_cast Finset.card_sdiff_add_card_inter x y
        simp only [frac, ← add_div, hc']
      have hmon (x y : Finset (Fin (p m))) (hxy : x ⊆ y) : frac m x ≤ frac m y :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hxy) hp0.le
      have h1 := (hmon _ _ hUV).trans hA'
      have h2 := (hmon _ _ hVU).trans hB'
      have hnn (x : Finset (Fin (p m))) : 0 ≤ frac m x :=
        div_nonneg (Nat.cast_nonneg x.card) hp0.le
      have hn1 := hnn (U \ V')
      have hn2 := hnn (V' \ U)
      have hEq := hF V' U
      rw [Finset.inter_comm V' U] at hEq
      have hex' := hF U V'
      exact abs_le.mpr ⟨by linarith only [hex', hEq, h2, hn1],
        by linarith only [hex', hEq, h1, hn2]⟩
    have hFdiff : |frac m (F m sample lam) - frac m (F m sample ell)| ≤ 3*q := by
      refine hcountDiff _ _ _ _ ?_ ?_ hv' hb'
      · intro j hj
        simp only [F, Finset.mem_sdiff] at hj ⊢
        exact ⟨hj.1.1, fun hk => hj.2 ⟨hk, hj.1.2⟩⟩
      · intro j hj
        simp only [F, Finset.mem_sdiff] at hj ⊢
        exact ⟨hj.1.1, fun hk => hj.2 ⟨hk, hj.1.2⟩⟩
    have hTdiff : |frac m (T m sample lam) - frac m (T m sample ell)| ≤ 3*q := by
      refine hcountDiff _ _ _ _ ?_ ?_ hv' hb'
      · intro j hj
        simp only [T, Finset.mem_sdiff, Finset.mem_inter] at hj ⊢
        exact ⟨hj.1.1, fun hk => hj.2 ⟨hk, hj.1.2⟩⟩
      · intro j hj
        simp only [T, Finset.mem_sdiff, Finset.mem_inter] at hj ⊢
        exact ⟨hj.1.1, fun hk => hj.2 ⟨hk, hj.1.2⟩⟩
    change |frac m (F m sample lam) - fd lam| ≤ e0 ∧ |frac m (T m sample lam) - td lam| ≤ e0
    have budget (x y z w : ℝ) (hxy : |x-y| ≤ 3*q) (hyz : |y-z| ≤ q)
        (hzw : |z-w| < q) : |x-w| ≤ e0 := by
      have h₁ := abs_add_le (x-y) (y-z)
      have h₂ := abs_add_le (x-z) (z-w)
      rw [sub_add_sub_cancel] at h₁ h₂
      linarith only [h₁, h₂, hxy, hyz, hzw, hqe, he0]
    exact ⟨budget _ _ _ _ hFdiff hf hfosc, budget _ _ _ _ hTdiff ht htosc⟩
  /- @proof-region region.target-node.session.2c0c7cc986fc637d end -/

end

end Statlib.Imported

