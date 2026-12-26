import Lean
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Vocabulary
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.ProvedNodes
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Base

namespace PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b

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

theorem paper_8945e22e78e547b2b5e201640b6e9a9b
    (delta eps : ℝ) (sigma : ℝ≥0) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1) (hSigma : 0 < sigma) :
    (∀ (priorStar : Measure ℝ), LassoNonzeroPrior priorStar →
      ∀ (lam : ℝ), 0 < lam → ∀ (alpha tau : ℝ),
        LassoStateEquations delta eps sigma priorStar lam alpha tau →
        lassoSelectionProbability priorStar alpha tau < lassoUStar delta eps) ∧
    (∀ (h : ℝ), 0 < h →
      ∃ (priorStar : Measure ℝ) (lam alpha tau : ℝ),
        LassoNonzeroPrior priorStar ∧ 0 < lam ∧
        LassoStateEquations delta eps sigma priorStar lam alpha tau ∧
        lassoUStar delta eps - h < lassoSelectionProbability priorStar alpha tau)
:= by
  /- @proof-region region.root.23529269ca16 begin -/
  let x (a t : ℝ) := (gaussianReal 0 1).real {w : ℝ | a < |t + w|}
  let r (a t : ℝ) := ∫ w : ℝ, (lassoSoftThreshold a (t + w) - t) ^ 2 ∂(gaussianReal 0 1)
  let b (a : ℝ) := 2 * lassoPhi (-a)
  have profiles (a : ℝ) (ha : 0 < a) :
      x a 0 = b a ∧ r a 0 = 2 * lassoH a ∧ b a < 1 ∧
      (∀ t : ℝ, 0 ≤ t → b a ≤ x a t ∧ x a t < 1) ∧
      Continuous (x a) ∧ Continuous (r a) ∧
      Filter.Tendsto (x a) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (r a) Filter.atTop (nhds (1 + a ^ 2)) :=
    scalar_shift_profiles_c01f7127 a ha
  have largeDelta (hd : 1 ≤ delta) :
      ∃ a : ℝ, max (lassoAlphaZero delta) 0 < a ∧ lassoRisk eps a < delta := by
    have hpdf0 : 0 < lassoPhiDensity 0 := gaussianPDFReal_pos 0 1 0 (by norm_num)
    have hpdf : Continuous lassoPhiDensity := by
      unfold lassoPhiDensity gaussianPDFReal
      fun_prop
    let c := (1 - eps) * lassoPhiDensity 0
    have hc : 0 < c := mul_pos (sub_pos.mpr hEpsLt) hpdf0
    have ht : Filter.Tendsto (fun a : ℝ => 2 * (1 - eps) * lassoPhiDensity a - a)
        (nhds 0) (nhds (2 * c)) := by
      have he := ((hpdf.tendsto 0).const_mul (2 * (1 - eps))).sub continuous_id.continuousAt
      have heq : 2 * (1 - eps) * lassoPhiDensity 0 = 2 * c := by dsimp [c]; ring
      simpa [heq] using he
    have hnear := ht.eventually_const_lt (show 0 < 2 * c by positivity)
    have hsmall (t : ℝ) (ht : 0 < t) :
        ∃ a : ℝ, 0 < a ∧ a < t ∧ a < 2 * (1 - eps) * lassoPhiDensity a := by
      let F := nhdsWithin (0 : ℝ) (Set.Ioi 0)
      letI : F.NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hpos : ∀ᶠ a : ℝ in F, 0 < a := self_mem_nhdsWithin
      have hlt : ∀ᶠ a : ℝ in F, a < t := nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have hev := hpos.and (hlt.and (hnear.filter_mono (show F ≤ nhds 0 from nhdsWithin_le_nhds)))
      obtain ⟨a, ha, hat, hap⟩ := hev.exists
      exact ⟨a, ha, hat, sub_pos.mp hap⟩
    obtain ⟨a, ha, _, has⟩ := hsmall 1 zero_lt_one
    have hpa : lassoPhi (-a) ≤ 1 / 2 := by
      have hb := (profiles a ha).2.2.1
      dsimp [b] at hb
      linarith only [hb]
    have hR : lassoRisk eps a < 1 := by
      have hm := mul_le_mul_of_nonneg_left hpa (show 0 ≤ 1 + a ^ 2 by positivity)
      have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * (1 - eps) by linarith only [hEpsLt])
      have hh := mul_pos ha (sub_pos.mpr has)
      unfold lassoRisk lassoH
      linarith only [hm', hh]
    have hmono (v t : ℝ) (hv : 0 < v) (hvt : v ≤ t) : lassoH t ≤ lassoH v := by
      let γ := gaussianReal 0 1
      let f (q w : ℝ) := (max (|w| - q) 0) ^ 2
      have hsquare (q w : ℝ) (hq : 0 ≤ q) : lassoSoftThreshold q w ^ 2 = f q w := by
        rcases lt_trichotomy w 0 with hn | hz | hp
        · simp [lassoSoftThreshold, f, Real.sign_of_neg hn]
        · subst w
          simp [lassoSoftThreshold, f, max_eq_right (neg_nonpos.mpr hq)]
        · simp [lassoSoftThreshold, f, Real.sign_of_pos hp]
      have hi (q : ℝ) (hq : 0 ≤ q) : Integrable (f q) γ := by
        have hi2 : Integrable (fun w : ℝ => w ^ 2) γ := by
          simpa [γ] using (memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0)).integrable_sq
        have hf : Continuous (f q) := by dsimp [f]; fun_prop
        refine hi2.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
        have hm : max (|w| - q) 0 ≤ |w| := max_le (by linarith only [hq]) (abs_nonneg w)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs w]
        exact pow_le_pow_left₀ (le_max_right _ _) hm 2
      have he (q : ℝ) (hq : 0 < q) : (∫ w, f q w ∂γ) = 2 * lassoH q := by
        calc
          (∫ w, f q w ∂γ) = r q 0 := by
            simp only [r, γ, zero_add, sub_zero, hsquare q _ hq.le]
          _ = _ := (profiles q hq).2.1
      have htl := hv.trans_le hvt
      have hm : (∫ w, f t w ∂γ) ≤ ∫ w, f v w ∂γ := by
        apply integral_mono (hi t htl.le) (hi v hv.le)
        intro w
        dsimp [f]
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hvt _) le_rfl) 2
      rw [he t htl, he v hv] at hm
      linarith only [hm]
    have hHlt (t : ℝ) (ht : 0 < t) : lassoH t < 1 / 2 := by
      obtain ⟨v, hv, hvt, hvs⟩ := hsmall t ht
      have hpdfv : 0 < lassoPhiDensity v := gaussianPDFReal_pos 0 1 v (by norm_num)
      have hprod := mul_pos hEpsPos hpdfv
      have hv' : v < 2 * lassoPhiDensity v := by linarith only [hvs, hprod]
      have hb := (profiles v hv).2.2.1
      dsimp [b] at hb
      have hm := mul_le_mul_of_nonneg_left (show lassoPhi (-v) ≤ 1 / 2 by linarith only [hb])
        (show 0 ≤ 1 + v ^ 2 by positivity)
      have hh := mul_pos hv (sub_pos.mpr hv')
      have hlt : lassoH v < 1 / 2 := by unfold lassoH; linarith only [hm, hh]
      exact (hmono v t hv hvt.le).trans_lt hlt
    have hzero : lassoAlphaZero delta ≤ 0 := by
      unfold lassoAlphaZero
      let T := {t : ℝ | lassoH t = delta / 2}
      change sSup T ≤ 0
      by_cases hT : T.Nonempty
      · apply csSup_le hT
        intro t ht
        change lassoH t = delta / 2 at ht
        by_contra! hp
        linarith only [hHlt t hp, ht, hd]
      · rw [show T = ∅ from Set.not_nonempty_iff_eq_empty.mp hT, Real.sSup_empty]
    exact ⟨a, max_lt_iff.mpr ⟨hzero.trans_lt ha, ha⟩, hR.trans_le hd⟩
  constructor
  · intro nu hnu lam hlam alpha tau hstate
    obtain ⟨htau, hdom, hvar, hcal⟩ := hstate
    have ha : 0 < alpha := lt_of_le_of_lt (le_max_right _ _) hdom
    letI : IsProbabilityMeasure nu := hnu.1
    let S (z : ℝ) := |z| / tau
    let p := ∫ z, x alpha (S z) ∂nu
    let Q := (1 - eps) * b alpha + eps * p
    let R := (1 - eps) * (2 * lassoH alpha) + eps * (∫ z, r alpha (S z) ∂nu)
    obtain ⟨hx, hr, hp, hQ, hR⟩ := state_normalization_164f1238 eps tau alpha
      hEpsPos hEpsLt htau ha nu hnu
    change Integrable (fun z => x alpha (S z)) nu at hx
    change Integrable (fun z => r alpha (S z)) nu at hr
    change lassoSelectionProbability nu alpha tau = p at hp
    change lassoSelectionProbability (lassoPriorFromNonzero eps nu) alpha tau = Q at hQ
    rw [hR] at hvar
    rw [hQ] at hcal
    have hvar' : tau ^ 2 = (sigma : ℝ) ^ 2 + delta⁻¹ * (tau ^ 2 * R) := hvar
    have hcal' : lam = alpha * tau * (1 - delta⁻¹ * Q) := hcal
    have hsigma : 0 < (sigma : ℝ) := by exact_mod_cast hSigma
    have hRlt : R < delta := by
      have ht : 0 < tau ^ 2 := by positivity
      have hd : 0 < delta * (sigma : ℝ) ^ 2 := by positivity
      have he : delta * tau ^ 2 = delta * (sigma : ℝ) ^ 2 + tau ^ 2 * R := by
        calc
          delta * tau ^ 2 = delta * ((sigma : ℝ) ^ 2 + delta⁻¹ * (tau ^ 2 * R)) := by rw [← hvar']
          _ = _ := by field_simp
      by_contra! hn
      have := mul_le_mul_of_nonneg_left hn ht.le
      linarith [show delta * tau ^ 2 = tau ^ 2 * delta by ring]
    have hQlt : Q < delta := by
      have hprod : 0 < alpha * tau := mul_pos ha htau
      have hs : 0 < 1 - delta⁻¹ * Q := by
        by_contra! hn
        exact (not_le_of_gt hlam) (hcal'.trans_le (mul_nonpos_of_nonneg_of_nonpos hprod.le hn))
      rw [← div_eq_inv_mul] at hs
      have hq : Q / delta < 1 := by linarith only [hs]
      simpa using (div_lt_iff₀ hDelta).mp hq
    obtain ⟨_, _, hb, hbounds, _, _, _, _⟩ := profiles alpha ha
    have hS (z : ℝ) : 0 ≤ S z := div_nonneg (abs_nonneg _) htau.le
    have hbpos : 0 < 1 - b alpha := sub_pos.mpr hb
    have hbp : b alpha ≤ p := by
      have hm := integral_mono (integrable_const (b alpha)) hx
        (fun z => (hbounds (S z) (hS z)).1)
      simpa [p, integral_const] using hm
    have hp1 : p < 1 := by
      have hi := (integrable_const (1 : ℝ) (μ := nu)).sub hx
      have hsupp : Function.support (fun z => 1 - x alpha (S z)) = Set.univ := by
        ext z
        simp [Function.mem_support, ne_of_gt (sub_pos.mpr (hbounds (S z) (hS z)).2)]
      have hpos := (integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall (fun z => sub_nonneg.mpr (hbounds (S z) (hS z)).2.le)) hi).2
        (by rw [hsupp]; simp)
      simpa [integral_sub (integrable_const (1 : ℝ) (μ := nu)) hx, integral_const, p] using hpos
    let s := (p - b alpha) / (1 - b alpha)
    let a := eps * s
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hbp) hbpos.le
    have hs1 : s < 1 := by
      apply (div_lt_iff₀ hbpos).2
      linarith only [hp1]
    have ha1 : a < 1 := by
      have hm := mul_lt_mul_of_pos_left hs1 hEpsPos
      dsimp [a]
      linarith only [hm, hEpsLt]
    have hps : p = (1 - s) * b alpha + s := by
      dsimp [s]
      field_simp [hbpos.ne']
      ring
    have hch : lassoRisk a alpha ≤ R := by
      let k := 1 + alpha ^ 2 - 2 * lassoH alpha
      have hi : Integrable (fun z => (x alpha (S z) - b alpha) / (1 - b alpha) * k) nu :=
        ((hx.sub (integrable_const (b alpha))).div_const (1 - b alpha)).mul_const k
      have hm := integral_mono ((integrable_const (2 * lassoH alpha)).add hi) hr
        (fun z => scalar_risk_chord_1be39291 alpha ha (S z) (hS z))
      have he : (∫ z, (2 * lassoH alpha + (x alpha (S z) - b alpha) / (1 - b alpha) * k) ∂nu)
          = 2 * lassoH alpha + s * k := by
        rw [integral_add (integrable_const (2 * lassoH alpha)) hi,
          integral_mul_const k (fun z => (x alpha (S z) - b alpha) / (1 - b alpha)),
          integral_div (1 - b alpha) (fun z => x alpha (S z) - b alpha),
          integral_sub hx (integrable_const (b alpha))]
        simp [integral_const, s, p]
      change (∫ z, (2 * lassoH alpha + (x alpha (S z) - b alpha) / (1 - b alpha) * k) ∂nu) ≤ _ at hm
      rw [he] at hm
      have hm' := mul_le_mul_of_nonneg_left hm hEpsPos.le
      dsimp [lassoRisk, a, R]
      dsimp [k] at hm'
      linarith only [hm']
    have hQs : Q = (1 - a) * b alpha + a := by
      dsimp [Q, a]
      rw [hps]
      ring
    rw [hp]
    by_cases hc : delta < 1 ∧ lassoEpsStar delta < eps
    · obtain ⟨_, he1, _, hexcl⟩ := critical_sparsity_5d7bad61 delta hDelta hc.1
      let e := lassoEpsStar delta
      change e < 1 at he1
      have hae : a < e := by
        by_contra! hn
        exact (not_le_of_gt (hch.trans_lt hRlt)) (hexcl a alpha hn ha1 ha)
      have hgap : 1 - delta < (1 - a) * (1 - b alpha) := by
        rw [hQs] at hQlt
        linarith only [hQlt]
      have hratio : (eps - e) / (eps * (1 - e)) ≤ (1 - s) / (1 - a) := by
        apply (div_le_div_iff₀ (mul_pos hEpsPos (sub_pos.mpr he1)) (sub_pos.mpr ha1)).2
        have hh := mul_nonneg (sub_nonneg.mpr hEpsLt.le) (sub_nonneg.mpr hae.le)
        dsimp [a] at hh ⊢
        linarith only [hh]
      have hh := mul_lt_mul_of_pos_right hgap (div_pos (sub_pos.mpr hs1) (sub_pos.mpr ha1))
      have heq : (1 - a) * (1 - b alpha) * ((1 - s) / (1 - a)) = 1 - p := by
        rw [hps]
        field_simp [ne_of_gt (sub_pos.mpr ha1)]
        <;> ring
      rw [heq] at hh
      have hh' := mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hc.1.le)
      simp only [lassoUStar, if_pos hc]
      change p < 1 - (1 - delta) * (eps - e) / (eps * (1 - e))
      rw [mul_div_assoc]
      linarith only [hh, hh']
    · simpa only [lassoUStar, if_neg hc] using hp1
  · intro h hh
    let u := lassoUStar delta eps
    have endpoints : ∃ alpha s : ℝ, max (lassoAlphaZero delta) 0 < alpha ∧ 0 ≤ s ∧ s ≤ 1 ∧
        u - h < (1 - s) * b alpha + s ∧
        (1 - eps) * b alpha + eps * ((1 - s) * b alpha + s) < delta ∧
        lassoRisk (eps * s) alpha < delta := by
      by_cases hd : delta < 1
      · obtain ⟨he0, he1, ⟨alpha, hdom, heR, heQ⟩, _⟩ :=
          critical_sparsity_5d7bad61 delta hDelta hd
        let e := lassoEpsStar delta
        change 0 < e at he0
        change e < 1 at he1
        change lassoRisk e alpha = delta at heR
        have heQ' : (1 - e) * b alpha + e = delta := by
          simpa only [e, b, mul_assoc] using heQ
        have ha : 0 < alpha := lt_of_le_of_lt (le_max_right _ _) hdom
        have hb := (profiles alpha ha).2.2.1
        have hbpos := sub_pos.mpr hb
        let s0 := min eps e / eps
        have hs0 : 0 < s0 := div_pos (lt_min hEpsPos he0) hEpsPos
        have hs01 : s0 ≤ 1 := by
          apply (div_le_iff₀ hEpsPos).2
          simpa using (min_le_left eps e)
        have hs0e : eps * s0 ≤ e := by
          dsimp [s0]
          rw [mul_comm eps, div_mul_cancel₀ _ hEpsPos.ne']
          exact min_le_right _ _
        have hu : (1 - s0) * b alpha + s0 = u := by
          by_cases he : e < eps
          · have hbform : b alpha = (delta - e) / (1 - e) := by
              apply (eq_div_iff (sub_pos.mpr he1).ne').2
              linarith only [heQ']
            have hc : delta < 1 ∧ lassoEpsStar delta < eps := ⟨hd, he⟩
            dsimp only [s0, u, lassoUStar]
            rw [if_pos hc]
            change (1 - min eps e / eps) * b alpha + min eps e / eps =
              1 - (1 - delta) * (eps - e) / (eps * (1 - e))
            rw [min_eq_right he.le, hbform]
            field_simp [hEpsPos.ne', (sub_pos.mpr he1).ne']
            <;> ring
          · have hc : ¬ (delta < 1 ∧ lassoEpsStar delta < eps) := fun hc => he hc.2
            simp [s0, u, lassoUStar, hc, min_eq_left (le_of_not_gt he), hEpsPos.ne']
        have hcut : max 0 (s0 - h / (1 - b alpha)) < s0 := by
          apply max_lt hs0
          linarith only [div_pos hh hbpos]
        obtain ⟨s, hslo, hshi⟩ := exists_between hcut
        have hsnon : 0 ≤ s := ((le_max_left _ _).trans hslo.le)
        have hse : eps * s < e := (mul_lt_mul_of_pos_left hshi hEpsPos).trans_le hs0e
        refine ⟨alpha, s, hdom, hsnon, hshi.le.trans hs01, ?_, ?_, ?_⟩
        · have hdiff : s0 - h / (1 - b alpha) < s := (le_max_right _ _).trans_lt hslo
          have hmul := (lt_div_iff₀ hbpos).1 (show s0 - s < h / (1 - b alpha) by linarith only [hdiff])
          linarith only [hu, hmul]
        · have hmul := mul_pos (sub_pos.mpr hse) hbpos
          linarith only [heQ', hmul]
        · have hk : 0 < 1 + alpha ^ 2 - 2 * lassoH alpha := by
            have hp : 0 < 1 + alpha ^ 2 - delta := by linarith only [sq_nonneg alpha, hd]
            unfold lassoRisk at heR
            have heq : (1 - e) * (1 + alpha ^ 2 - 2 * lassoH alpha) = 1 + alpha ^ 2 - delta := by
              linarith only [heR]
            by_contra! hn
            have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he1.le) hn
            linarith only [heq, hp, this]
          have hm := mul_pos (sub_pos.mpr hse) hk
          unfold lassoRisk at heR ⊢
          linarith only [heR, hm]
      · obtain ⟨alpha, hdom, hR⟩ := largeDelta (le_of_not_gt hd)
        have ha : 0 < alpha := lt_of_le_of_lt (le_max_right _ _) hdom
        have hb := (profiles alpha ha).2.2.1
        have hu : u = 1 := by simp [u, lassoUStar, hd]
        refine ⟨alpha, 1, hdom, zero_le_one, le_rfl, ?_, ?_, by simpa using hR⟩
        · rw [hu]
          simp
          exact hh
        · have hm := mul_pos (sub_pos.mpr hEpsLt) (sub_pos.mpr hb)
          simp only [sub_self, zero_mul, zero_add, mul_one]
          linarith only [hm, le_of_not_gt hd]
    obtain ⟨alpha, s, hdom, hs0, hs1, hpEnd, hQEnd, hREnd⟩ := endpoints
    have ha : 0 < alpha := lt_of_le_of_lt (le_max_right _ _) hdom
    obtain ⟨hx0, hr0, _, _, hxc, hrc, hxInf, hrInf⟩ := profiles alpha ha
    let p (m : ℝ) := (1 - s) * x alpha m⁻¹ + s * x alpha m
    let Q (m : ℝ) := (1 - eps) * b alpha + eps * p m
    let R (m : ℝ) := (1 - eps) * (2 * lassoH alpha) +
      eps * ((1 - s) * r alpha m⁻¹ + s * r alpha m)
    have hpt : Filter.Tendsto p Filter.atTop (nhds ((1 - s) * b alpha + s)) := by
      have ht := ((hxc.tendsto 0).comp tendsto_inv_atTop_zero).const_mul (1 - s)
      simpa [p, hx0, Function.comp_def] using ht.add (hxInf.const_mul s)
    have hQt : Filter.Tendsto Q Filter.atTop
        (nhds ((1 - eps) * b alpha + eps * ((1 - s) * b alpha + s))) :=
      (tendsto_const_nhds (x := (1 - eps) * b alpha)).add (hpt.const_mul eps)
    have hRt : Filter.Tendsto R Filter.atTop (nhds (lassoRisk (eps * s) alpha)) := by
      have ht := ((hrc.tendsto 0).comp tendsto_inv_atTop_zero).const_mul (1 - s)
      have ht' := (tendsto_const_nhds (x := (1 - eps) * (2 * lassoH alpha))).add
        (((ht.add (hrInf.const_mul s))).const_mul eps)
      have he : (1 - eps) * (2 * lassoH alpha) +
          eps * ((1 - s) * (2 * lassoH alpha) + s * (1 + alpha ^ 2)) =
          lassoRisk (eps * s) alpha := by unfold lassoRisk; ring
      simpa [R, hr0, Function.comp_def, he] using ht'
    have hmEv : ∀ᶠ m : ℝ in Filter.atTop, 1 ≤ m ∧ u - h < p m ∧ Q m < delta ∧ R m < delta :=
      (Filter.eventually_ge_atTop 1).and ((hpt.eventually_const_lt hpEnd).and
        ((hQt.eventually_lt_const hQEnd).and (hRt.eventually_lt_const hREnd)))
    obtain ⟨m, hm, hpM, hQM, hRM⟩ := hmEv.exists
    have hm0 : 0 < m := zero_lt_one.trans_le hm
    let d := 1 - delta⁻¹ * R m
    have hd : 0 < d := by
      dsimp [d]
      rw [← div_eq_inv_mul]
      exact sub_pos.mpr ((div_lt_one hDelta).2 hRM)
    let tau := (sigma : ℝ) / Real.sqrt d
    have hsigma : 0 < (sigma : ℝ) := by exact_mod_cast hSigma
    have htau : 0 < tau := div_pos hsigma (Real.sqrt_pos.2 hd)
    let lam := alpha * tau * (1 - delta⁻¹ * Q m)
    have hlam : 0 < lam := by
      dsimp [lam]
      rw [← div_eq_inv_mul]
      exact mul_pos (mul_pos ha htau) (sub_pos.mpr ((div_lt_one hDelta).2 hQM))
    let c := tau * m⁻¹
    let z := tau * m
    have hc : 0 < c := mul_pos htau (inv_pos.mpr hm0)
    have hz : 0 < z := mul_pos htau hm0
    let nu : Measure ℝ := ENNReal.ofReal (1 - s) • Measure.dirac c + ENNReal.ofReal s • Measure.dirac z
    have intc (f : ℝ → ℝ) : Integrable f (ENNReal.ofReal (1 - s) • Measure.dirac c) :=
      (integrable_dirac (by simp : ‖f c‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
    have intz (f : ℝ → ℝ) : Integrable f (ENNReal.ofReal s • Measure.dirac z) :=
      (integrable_dirac (by simp : ‖f z‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
    have hw : ENNReal.ofReal (1 - s) + ENNReal.ofReal s = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hs1) hs0, sub_add_cancel]
      simp
    have hnu : LassoNonzeroPrior nu := by
      refine ⟨⟨?_⟩, (intc _).add_measure (intz _), ?_⟩
      · simpa [nu, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply'] using hw
      · simp [nu, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply', hc.ne', hz.ne']
    have hmix (f : ℝ → ℝ) : (∫ y, f y ∂nu) = (1 - s) * f c + s * f z := by
      dsimp only [nu]
      rw [integral_add_measure (intc f) (intz f), integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hs1), ENNReal.toReal_ofReal hs0]
      <;> rfl
    have hcs : |c| / tau = m⁻¹ := by
      rw [abs_of_pos hc]
      dsimp [c]
      field_simp [htau.ne']
    have hzs : |z| / tau = m := by
      rw [abs_of_pos hz]
      dsimp [z]
      field_simp [htau.ne']
    obtain ⟨_, _, hnP, hnQ, hnR⟩ := state_normalization_164f1238 eps tau alpha
      hEpsPos hEpsLt htau ha nu hnu
    change lassoSelectionProbability nu alpha tau = ∫ y, x alpha (|y| / tau) ∂nu at hnP
    have hP : lassoSelectionProbability nu alpha tau = p m := by
      rw [hnP, hmix, hcs, hzs]
    have hQ : lassoSelectionProbability (lassoPriorFromNonzero eps nu) alpha tau = Q m := by
      change lassoSelectionProbability (lassoPriorFromNonzero eps nu) alpha tau =
        (1 - eps) * b alpha + eps * (∫ y, x alpha (|y| / tau) ∂nu) at hnQ
      rw [hnQ, hmix, hcs, hzs]
    change _ = tau ^ 2 * ((1 - eps) * (2 * lassoH alpha) +
      eps * (∫ y, r alpha (|y| / tau) ∂nu)) at hnR
    rw [hmix, hcs, hzs] at hnR
    have hdEq : tau ^ 2 * d = (sigma : ℝ) ^ 2 := by
      dsimp only [tau]
      rw [div_pow, Real.sq_sqrt hd.le, div_mul_cancel₀ _ hd.ne']
    have hvar : tau ^ 2 = (sigma : ℝ) ^ 2 + delta⁻¹ * (tau ^ 2 * R m) := by
      dsimp [d] at hdEq
      linarith only [hdEq]
    refine ⟨nu, lam, alpha, tau, hnu, hlam, ⟨htau, hdom, ?_, ?_⟩, ?_⟩
    · rw [hnR]
      exact hvar
    · rw [hQ]
    · rwa [hP]
  /- @proof-region region.root.23529269ca16 end -/

end

end Statlib.Imported

