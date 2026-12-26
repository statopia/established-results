import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_3177763870_daa930d4_1ca7b2e9

namespace PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5

open scoped NNReal
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported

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
theorem state_scalar_reduction_9ae10e44 : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (sigma : ℝ≥0) (hSigma : 0 < sigma)
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (lam : ℝ) (hLam : 0 < lam) (tau alpha : ℝ)
    (hState : LassoState delta sigma prior lam tau alpha),
    let b : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
    let v : ℝ := lassoTPPInfinity eps prior tau alpha
    ∃ z : ℝ, z ∈ Set.Ioo (0 : ℝ) 1 ∧
      v = (1 - z) * b alpha + z ∧
      lassoRisk (eps * z) alpha < delta ∧
      (1 - eps * z) * b alpha + eps * z < min 1 delta ∧
      (∀ z' : ℝ, z' ∈ Set.Ioo (0 : ℝ) 1 → v = (1 - z') * b alpha + z' → z' = z) := by
  /- @proof-region region.target-node.session.025470249bb262c8 begin -/
  intro delta eps hDelta hEpsPos hEpsLt sigma hSigma prior hPrior lam hLam tau alpha hState
  dsimp only
  obtain ⟨htau, halpha', hstateRisk, hcal⟩ := hState
  have halpha : 0 < alpha := lt_of_le_of_lt (le_max_right _ _) halpha'
  obtain ⟨hprob, _, hmass⟩ := hPrior
  letI : IsProbabilityMeasure prior := hprob
  let g : Measure ℝ := gaussianReal 0 1
  let B : ℝ := 2 * lassoPhi (-alpha)
  let R : ℝ := 2 * lassoH alpha
  let L : ℝ := 1 + alpha ^ 2
  let X : ℝ → ℝ := fun s => g.real {w : ℝ | alpha < |s + w|}
  let Y : ℝ → ℝ := fun s => ∫ w : ℝ, (lassoSoftThreshold alpha (s + w) - s) ^ 2 ∂g
  let v := lassoTPPInfinity eps prior tau alpha
  have hc := gaussian_threshold_chord_daa930d4.1 alpha halpha
  change X 0 = B ∧ Y 0 = R ∧ _ ∧
    (∀ s, 0 < s → B < X s ∧ X s < 1) ∧
    (∀ s, 0 ≤ s → R + (L - R) * (X s - B) / (1 - B) ≤ Y s) at hc
  obtain ⟨hx0, hy0, _, hx, hy⟩ := hc
  have hB : B < 1 := (hx 1 zero_lt_one).1.trans (hx 1 zero_lt_one).2
  let q : ℝ → ℝ := fun a => |a / tau|
  let F : ℝ × ℝ → ℝ := fun bw =>
    (lassoSoftThreshold (alpha * tau) (bw.1 + tau * bw.2) - bw.1) ^ 2
  let N : Set ℝ := {a | a ≠ 0}
  let E := lassoSelectionEvent tau alpha
  have hmN : MeasurableSet N := by
    change MeasurableSet ({0}ᶜ : Set ℝ)
    exact (measurableSet_singleton 0).compl
  have hmE : MeasurableSet E := by
    change MeasurableSet {bw : ℝ × ℝ | alpha * tau < |bw.1 + tau * bw.2|}
    exact measurableSet_lt measurable_const (measurable_fst.add (measurable_const.mul measurable_snd)).abs
  have hmX (s : ℝ) : MeasurableSet {w : ℝ | alpha < |s + w|} :=
    measurableSet_lt measurable_const (measurable_const.add measurable_id).abs
  have hnegm : Measurable (fun w : ℝ => -w) := measurable_id.neg
  have hneg : Measure.map (fun w : ℝ => -w) g = g := by
    simpa [g, neg_one_sq] using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))
  have hxeven (s : ℝ) : X (-s) = X s := by
    have hh := Measure.map_apply (μ := g) hnegm (hmX s)
    rw [hneg] at hh
    have he : (fun w : ℝ => -w) ⁻¹' {w : ℝ | alpha < |s + w|} =
        {w : ℝ | alpha < |-s + w|} := by
      ext w
      change (alpha < |s + -w|) ↔ (alpha < |-s + w|)
      rw [show -s + w = -(s + -w) by ring, abs_neg]
    rw [he] at hh
    exact congrArg ENNReal.toReal hh.symm
  have hXabs (s : ℝ) : X |s| = X s := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, hxeven]
  have hscale (a w : ℝ) : tau * (a / tau + w) = a + tau * w := by
    rw [mul_add, mul_comm tau (a / tau), div_mul_cancel₀ _ htau.ne']
  have hsec (a : ℝ) : Prod.mk a ⁻¹' E = {w : ℝ | alpha < |a / tau + w|} := by
    ext w
    change (alpha * tau < |a + tau * w|) ↔ (alpha < |a / tau + w|)
    rw [← hscale, abs_mul, abs_of_pos htau, mul_comm alpha tau]
    constructor
    · intro h
      by_contra! hh
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hh htau.le)) h
    · exact fun h => mul_lt_mul_of_pos_left h htau
  have hFub (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
      (hsecA : ∀ a : ℝ, MeasurableSet (Prod.mk a ⁻¹' A)) :
      Integrable (fun a : ℝ => g.real (Prod.mk a ⁻¹' A)) prior ∧
        (prior.prod g).real A = ∫ a, g.real (Prod.mk a ⁻¹' A) ∂prior := by
    let G := A.indicator (fun _ : ℝ × ℝ => (1 : ℝ))
    have hi : Integrable G (prior.prod g) := (integrable_const _).indicator hA
    have hinner (a : ℝ) : (∫ w, G (a, w) ∂g) = g.real (Prod.mk a ⁻¹' A) := by
      change (∫ w, (Prod.mk a ⁻¹' A).indicator (fun _ : ℝ => (1 : ℝ)) w ∂g) = _
      rw [integral_indicator (hsecA a), integral_const]
      simp [measureReal_def]
    refine ⟨?_, ?_⟩
    · simpa only [hinner] using hi.integral_prod_left
    · have hh := integral_prod G hi
      simp only [hinner] at hh
      rw [show G = A.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) from rfl,
        integral_indicator hA, integral_const] at hh
      simpa [measureReal_def, Measure.restrict_apply_univ] using hh
  have hses (a : ℝ) : g.real (Prod.mk a ⁻¹' E) = X (q a) := by
    rw [hsec, show X (q a) = X (a / tau) from hXabs _]
  have hE := hFub E hmE (fun a => hsec a ▸ hmX (a / tau))
  have hiX : Integrable (fun a => X (q a)) prior := by simpa only [hses] using hE.1
  have hsel : (lassoStateLaw prior).real (lassoSelectionEvent tau alpha) =
      ∫ a, X (q a) ∂prior := by
    simpa only [hses] using hE.2
  have htd : lassoTDInfinity prior tau alpha = ∫ a in N, X (q a) ∂prior := by
    have hmD : MeasurableSet (E ∩ Prod.fst ⁻¹' N) := hmE.inter (measurable_fst hmN)
    have hdsec (a : ℝ) : Prod.mk a ⁻¹' (E ∩ Prod.fst ⁻¹' N) =
        if a ∈ N then Prod.mk a ⁻¹' E else ∅ := by
      ext w
      by_cases ha : a ∈ N <;> simp [ha]
    have hh := (hFub _ hmD (fun a => by
      rw [hdsec]
      split_ifs
      · rw [hsec]; exact hmX _
      · exact MeasurableSet.empty)).2
    have hker (a : ℝ) : g.real (Prod.mk a ⁻¹' (E ∩ Prod.fst ⁻¹' N)) =
        N.indicator (fun a => X (q a)) a := by
      by_cases ha : a ∈ N <;> simp [hdsec, ha, hses, measureReal_def]
    change (prior.prod g).real (E ∩ Prod.fst ⁻¹' N) = _
    rw [hh]
    simp only [hker, integral_indicator hmN]
  have hmn : (prior.restrict N).real Set.univ = eps := by
    rw [measureReal_def, Measure.restrict_apply_univ, hmass, ENNReal.toReal_ofReal hEpsPos.le]
  have htd' : (∫ a in N, X (q a) ∂prior) = eps * v := by
    have hh : v * eps = lassoTDInfinity prior tau alpha := div_mul_cancel₀ _ hEpsPos.ne'
    rw [← htd, ← hh, mul_comm]
  have hsel' : ∫ a, X (q a) ∂prior = (1 - eps) * B + eps * v := by
    have hh := integral_add_compl hmN hiX
    have hnull : (∫ a in Nᶜ, X (q a) ∂prior) = (1 - eps) * B := by
      calc
        (∫ a in Nᶜ, X (q a) ∂prior) = ∫ _ in Nᶜ, B ∂prior := by
          apply setIntegral_congr_fun hmN.compl
          intro a ha
          have ha0 : a = 0 := by simpa [N] using ha
          simp [ha0, q, hx0]
        _ = (1 - eps) * B := by
          rw [integral_const, measureReal_def, Measure.restrict_apply_univ,
            ← measureReal_def, measureReal_compl hmN]
          have he : prior.real N = eps := by simpa only [measureReal_def, Measure.restrict_apply_univ] using hmn
          simp [he, measureReal_def, smul_eq_mul]
    rw [htd', hnull] at hh
    rw [← hh, add_comm]
  have hqpos (a : ℝ) (ha : a ∈ N) : 0 < q a := by
    exact abs_pos.mpr (div_ne_zero ha htau.ne')
  have hv : B < v ∧ v < 1 := by
    let m := prior.restrict N
    have hmpos : 0 < m Set.univ := by
      change 0 < (prior.restrict N) Set.univ
      rw [Measure.restrict_apply_univ, hmass]
      exact ENNReal.ofReal_pos.mpr hEpsPos
    have hi : Integrable (fun a => X (q a)) m := hiX.restrict
    have hlo : ∀ᵐ a ∂m, B < X (q a) := by
      filter_upwards [ae_restrict_mem hmN] with a ha
      exact (hx _ (hqpos a ha)).1
    have hhi : ∀ᵐ a ∂m, X (q a) < 1 := by
      filter_upwards [ae_restrict_mem hmN] with a ha
      exact (hx _ (hqpos a ha)).2
    have hpos (f : ℝ → ℝ) (hf : Integrable f m) (hp : ∀ᵐ a ∂m, 0 < f a) :
        0 < ∫ a, f a ∂m := by
      apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hf).2
      have he : Function.support f =ᶠ[ae m] Set.univ := by
        filter_upwards [hp] with a ha
        apply propext
        change f a ≠ 0 ↔ True
        simp [ha.ne']
      rwa [measure_congr he]
    have hlt := hpos (fun a => X (q a) - B) (hi.sub (integrable_const B))
      (hlo.mono fun _ h => sub_pos.mpr h)
    have hgt := hpos (fun a => 1 - X (q a)) ((integrable_const (1 : ℝ)).sub hi)
      (hhi.mono fun _ h => sub_pos.mpr h)
    rw [integral_sub hi (integrable_const B), htd', integral_const, hmn, smul_eq_mul] at hlt
    rw [integral_sub (integrable_const (1 : ℝ)) hi, htd', integral_const, hmn, smul_eq_mul,
      mul_one] at hgt
    exact ⟨lt_of_mul_lt_mul_left (sub_pos.mp hlt) hEpsPos.le,
      lt_of_mul_lt_mul_left (show eps * v < eps * 1 by simpa using sub_pos.mp hgt) hEpsPos.le⟩
  let z := (v - B) / (1 - B)
  have hden : 0 < 1 - B := sub_pos.mpr hB
  have hz : z ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hv.1) hden, (div_lt_one hden).2 (by linarith [hv.2])⟩
  have hzmul : z * (1 - B) = v - B := div_mul_cancel₀ _ hden.ne'
  have hzv : v = (1 - z) * B + z := by linarith only [hzmul]
  have hQ : (lassoStateLaw prior).real (lassoSelectionEvent tau alpha) =
      (1 - eps * z) * B + eps * z := by
    rw [hsel, hsel', hzv]
    ring
  have hcal' : (lassoStateLaw prior).real (lassoSelectionEvent tau alpha) < delta := by
    have hfac : 0 < 1 - (1 / delta) *
        (lassoStateLaw prior).real (lassoSelectionEvent tau alpha) :=
      pos_of_mul_pos_right (hcal ▸ hLam) (mul_nonneg halpha.le htau.le)
    rw [one_div, ← div_eq_inv_mul] at hfac
    exact (div_lt_one hDelta).1 (sub_pos.mp hfac)
  have hbound : (1 - eps * z) * B + eps * z < min 1 delta := by
    apply lt_min
    · have hp : 0 < 1 - eps * z := by nlinarith [mul_pos hEpsPos (sub_pos.mpr hz.2)]
      nlinarith only [mul_pos hp hden]
    · exact hQ ▸ hcal'
  have hsoft (c x : ℝ) (hc : 0 ≤ c) :
      lassoSoftThreshold c x = max (x - c) 0 - max (-x - c) 0 := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [lassoSoftThreshold, Real.sign_of_neg h, abs_of_neg h,
        max_eq_right (by linarith : x - c ≤ 0)]
      ring
    · simp [lassoSoftThreshold, max_eq_right (by linarith : -c ≤ 0)]
    · rw [lassoSoftThreshold, Real.sign_of_pos h, abs_of_pos h,
        max_eq_right (by linarith : -x - c ≤ 0)]
      ring
  have hodd (x : ℝ) : lassoSoftThreshold alpha (-x) = -lassoSoftThreshold alpha x := by
    simp only [hsoft _ _ halpha.le, neg_neg]
    ring
  have hhom (x : ℝ) : lassoSoftThreshold (alpha * tau) (tau * x) =
      tau * lassoSoftThreshold alpha x := by
    rw [hsoft _ _ (mul_nonneg halpha.le htau.le), hsoft _ _ halpha.le, mul_sub]
    congr 1
    · rw [show tau * x - alpha * tau = tau * (x - alpha) by ring]
      by_cases h : 0 ≤ x - alpha
      · rw [max_eq_left h, max_eq_left (mul_nonneg htau.le h)]
      · have h' := le_of_not_ge h
        rw [max_eq_right h', max_eq_right (mul_nonpos_of_nonneg_of_nonpos htau.le h'), mul_zero]
    · rw [show -(tau * x) - alpha * tau = tau * (-x - alpha) by ring]
      by_cases h : 0 ≤ -x - alpha
      · rw [max_eq_left h, max_eq_left (mul_nonneg htau.le h)]
      · have h' := le_of_not_ge h
        rw [max_eq_right h', max_eq_right (mul_nonpos_of_nonneg_of_nonpos htau.le h'), mul_zero]
  have hclip (x : ℝ) : |lassoSoftThreshold alpha x - x| ≤ alpha := by
    have hplus (u : ℝ) (hu : 0 ≤ u) : |lassoSoftThreshold alpha u - u| ≤ alpha := by
      rw [hsoft _ _ halpha.le, max_eq_right (by linarith : -u - alpha ≤ 0), sub_zero]
      by_cases h : 0 ≤ u - alpha
      · rw [max_eq_left h, show u - alpha - u = -alpha by ring, abs_neg, abs_of_pos halpha]
      · rw [max_eq_right (le_of_not_ge h), zero_sub, abs_neg, abs_of_nonneg hu]
        linarith [le_of_not_ge h]
    rcases le_total 0 x with hx' | hx'
    · exact hplus x hx'
    · have hp := hplus (-x) (neg_nonneg.mpr hx')
      rw [hodd, show -lassoSoftThreshold alpha x - -x =
        -(lassoSoftThreshold alpha x - x) by ring, abs_neg] at hp
      exact hp
  let K : ℝ × ℝ → ℝ := fun bw =>
    (lassoSoftThreshold alpha (bw.1 / tau + bw.2) - bw.1 / tau) ^ 2
  have hK (bw : ℝ × ℝ) : F bw = tau ^ 2 * K bw := by
    dsimp only [F, K]
    rw [← hscale, hhom]
    have ha : tau * (bw.1 / tau) = bw.1 := by rw [mul_comm, div_mul_cancel₀ _ htau.ne']
    calc
      (tau * lassoSoftThreshold alpha (bw.1 / tau + bw.2) - bw.1) ^ 2 =
          (tau * lassoSoftThreshold alpha (bw.1 / tau + bw.2) - tau * (bw.1 / tau)) ^ 2 := by
        rw [ha]
      _ = _ := by ring
  have hmeasK : Measurable K := by
    dsimp only [K]
    simp only [hsoft _ _ halpha.le]
    fun_prop
  have hgi : Integrable (fun w : ℝ => w ^ 2) g := by
    exact (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
      (μ₀ := 0) (v := 1) 2 1 (by simp)).integrable le_rfl
  have hKi : Integrable K (prior.prod g) := by
    have hg' : Integrable (fun w : ℝ => 2 * (w ^ 2 + alpha ^ 2)) g :=
      (hgi.add (integrable_const _)).const_mul 2
    apply (hg'.comp_snd prior).mono' hmeasK.aestronglyMeasurable
    filter_upwards with bw
    let s := bw.1 / tau
    let w := bw.2
    change ‖(lassoSoftThreshold alpha (s + w) - s) ^ 2‖ ≤ 2 * (w ^ 2 + alpha ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh : |lassoSoftThreshold alpha (s + w) - s| ≤ alpha + |w| := by
      calc
        _ ≤ |lassoSoftThreshold alpha (s + w) - (s + w)| + |s + w - s| := abs_sub_le _ _ _
        _ ≤ _ := by
          rw [show s + w - s = w by ring]
          linarith only [hclip (s + w)]
    calc
      _ ≤ (alpha + |w|) ^ 2 := sq_le_sq.mpr (by
        rwa [abs_of_nonneg (add_nonneg halpha.le (abs_nonneg w))])
      _ ≤ _ := by
        have hs : |w| ^ 2 = w ^ 2 := by
          rcases le_total 0 w with hw | hw
          · rw [abs_of_nonneg hw]
          · rw [abs_of_nonpos hw]; ring
        nlinarith only [sq_nonneg (alpha - |w|), hs]
  have hYeven (s : ℝ) : Y (-s) = Y s := by
    have hm : Measurable (fun w : ℝ => (lassoSoftThreshold alpha (s + w) - s) ^ 2) := by
      simp only [hsoft _ _ halpha.le]
      fun_prop
    have hh := integral_map (μ := g) hnegm.aemeasurable hm.aestronglyMeasurable
    rw [hneg] at hh
    dsimp only [Y]
    rw [hh]
    apply integral_congr_ae
    filter_upwards with w
    change (lassoSoftThreshold alpha (-s + w) - -s) ^ 2 =
      (lassoSoftThreshold alpha (s + -w) - s) ^ 2
    rw [show -s + w = -(s + -w) by ring, hodd]
    ring
  have hYabs (s : ℝ) : Y |s| = Y s := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, hYeven]
  have hinnerY (a : ℝ) : (∫ w, K (a, w) ∂g) = Y (q a) := (hYabs (a / tau)).symm
  have hYi : Integrable (fun a => Y (q a)) prior := by
    simpa only [hinnerY] using hKi.integral_prod_left
  have hnormRisk : (∫ bw, F bw ∂(lassoStateLaw prior)) / tau ^ 2 = ∫ a, Y (q a) ∂prior := by
    simp only [hK, integral_const_mul, mul_div_cancel_left₀ _ (ne_of_gt (sq_pos_of_pos htau))]
    change (∫ bw, K bw ∂(prior.prod g)) = _
    simpa only [hinnerY] using integral_prod K hKi
  have hrisk : lassoRisk (eps * z) alpha ≤ (∫ bw, F bw ∂(lassoStateLaw prior)) / tau ^ 2 := by
    rw [hnormRisk]
    let C := (L - R) / (1 - B)
    have hiDiff : Integrable (fun a => X (q a) - B) prior := hiX.sub (integrable_const B)
    have hiSlope : Integrable (fun a => C * (X (q a) - B)) prior := hiDiff.const_mul C
    have hAE : (fun a => R + C * (X (q a) - B)) ≤ fun a => Y (q a) := by
      intro a
      have hh := hy (q a) (abs_nonneg _)
      change R + C * (X (q a) - B) ≤ Y (q a)
      convert hh using 1
      dsimp only [C]
      simp only [div_eq_mul_inv]
      ring
    have hAvg : (∫ a, R + C * (X (q a) - B) ∂prior) ≤ ∫ a, Y (q a) ∂prior :=
      integral_mono ((integrable_const R).add hiSlope) hYi hAE
    rw [integral_add (integrable_const R) hiSlope,
      integral_const_mul C (fun a => X (q a) - B),
      integral_sub hiX (integrable_const B), hsel'] at hAvg
    have huniv : prior.real Set.univ = 1 := by simp [measureReal_def]
    simp only [integral_const, huniv, one_smul] at hAvg
    have hdiff : (1 - eps) * B + eps * v - B = (eps * z) * (1 - B) := by rw [hzv]; ring
    have hC : C * (1 - B) = L - R := div_mul_cancel₀ _ hden.ne'
    rw [hdiff, mul_comm (eps * z) (1 - B), ← mul_assoc, hC] at hAvg
    have hform : lassoRisk (eps * z) alpha = R + (L - R) * (eps * z) := by
      dsimp only [lassoRisk, R, L]
      ring
    rw [hform]
    exact hAvg
  have hstrict : (∫ bw, F bw ∂(lassoStateLaw prior)) / tau ^ 2 < delta := by
    change tau ^ 2 = (sigma : ℝ) ^ 2 + (1 / delta) *
      (∫ bw, F bw ∂(lassoStateLaw prior)) at hstateRisk
    have hh := congrArg (fun x : ℝ => delta * x) hstateRisk
    have hd : delta * (1 / delta) = 1 := by field_simp
    have he : delta * tau ^ 2 = delta * (sigma : ℝ) ^ 2 +
        (∫ bw, F bw ∂(lassoStateLaw prior)) := by
      simpa only [mul_add, ← mul_assoc, hd, one_mul] using hh
    apply (div_lt_iff₀ (sq_pos_of_pos htau)).2
    have hs : 0 < (sigma : ℝ) := by exact_mod_cast hSigma
    nlinarith only [he, mul_pos hDelta (sq_pos_of_pos hs)]
  refine ⟨z, hz, hzv, hrisk.trans_lt hstrict, hbound, ?_⟩
  intro z' _ hz'
  change v = (1 - z') * B + z' at hz'
  apply mul_right_cancel₀ hden.ne'
  linarith only [hz', hzv]
  /- @proof-region region.target-node.session.025470249bb262c8 end -/

end

end Statlib.Imported

