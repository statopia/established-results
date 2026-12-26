import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1558731445_0972f6a6_fa083d75
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3874008163_80cf76b2_34d415ff
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_713255634_9242fb52_0fbd3e14
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_857842466_5d24d087_205515ea
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_fe5361a482b929246a7a
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_6feb554408b5a14b67be
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_dd56d6832140998411b7
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_6a906ddb55dadd3ef02b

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
theorem noisy_anchor_bands_c193304f : ∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1) (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior) (s : ℝ≥0) (hs : 0 < s)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)) (ell : ℝ) (hEll : 0 < ell),
    let law := fun m : ℕ => lassoWorkingLaw (n m) (p m) prior s
    let normal : Measure ℝ := gaussianReal 0 1
    let joint : Measure (ℝ × ℝ) := prior.prod normal
    let soft := Statlib.HighDim.MatrixAnalysis.soft
    let u := fun (t : ℝ) (bw : ℝ × ℝ) => bw.1 + t * bw.2
    let selection := fun (a t : ℝ) => joint.real {bw : ℝ × ℝ | a * t < |u t bw|}
    let calibrated := fun z : ℝ × ℝ =>
      let a := z.1
      let t := z.2
      0 < a ∧ 0 < t ∧
        t ^ 2 = (s : ℝ) ^ 2 +
          (∫ bw : ℝ × ℝ, (soft (u t bw) (a * t) - bw.1) ^ 2 ∂joint) / delta ∧
        ell = a * t * (1 - selection a t / delta)
    let b := fun (m : ℕ) (sample : LassoSample (n m) (p m)) =>
      (fitPath m).fit sample.1 (lassoResponse sample) ell
    let support := fun (m : ℕ) (sample : LassoSample (n m) (p m)) =>
      lassoSupport (b m sample)
    let g := fun (m : ℕ) (sample : LassoSample (n m) (p m)) (j : Fin (p m)) =>
      let r : LassoVec (n m) := lassoResponse sample - Matrix.mulVec sample.1 (b m sample)
      Matrix.mulVec (Matrix.transpose sample.1) r j / ell
    let nearActive := fun (a : ℝ) (m : ℕ) (sample : LassoSample (n m) (p m)) =>
      Finset.univ.filter (fun j : Fin (p m) => 1 - a ≤ |g m sample j|)
    let countConverges := fun (indices : ∀ m : ℕ, LassoSample (n m) (p m) → Finset (Fin (p m)))
        (limit : ℝ) =>
      ∀ tol : ℝ, 0 < tol →
        Tendsto (fun m : ℕ => (law m).real
          {sample : LassoSample (n m) (p m) |
            tol < |((indices m sample).card : ℝ) / (p m : ℝ) - limit|}) atTop (𝓝 (0 : ℝ))
    ∃ alpha tau : ℝ, calibrated (alpha, tau) ∧ lassoRisk 0 alpha < delta ∧
      (∀ z : ℝ × ℝ, calibrated z → z = (alpha, tau)) ∧
      let theta := alpha * tau
      let fd := 2 * (1 - eps) * lassoPhi (-alpha)
      let td := joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ theta < |u tau bw|}
      countConverges (fun m sample => support m sample \ lassoSupport sample.2.1) fd ∧
      countConverges (fun m sample => support m sample ∩ lassoSupport sample.2.1) td ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        let band := joint.real {bw : ℝ × ℝ | (1 - a) * theta ≤ |u tau bw| ∧ |u tau bw| < theta}
        countConverges (fun m sample => nearActive a m sample \ support m sample) band ∧
        band ≤ 2 * a * alpha / Real.sqrt (2 * Real.pi)) ∧
      (∀ nu : ℝ, 0 < nu →
        let band := joint.real {bw : ℝ × ℝ | theta < |u tau bw| ∧ |u tau bw| < theta + nu}
        countConverges (fun m sample => Finset.univ.filter
          (fun j : Fin (p m) => 0 < |b m sample j| ∧ |b m sample j| < nu)) band ∧
        band ≤ 2 * nu / (tau * Real.sqrt (2 * Real.pi))) := by
  /- @proof-region region.target-node.session.271992cc8b4609d0 begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s hs fitPath ell hEll
  intro law normal joint soft u selection calibrated b support g nearActive countConverges
  obtain ⟨alphaZero, hz, huz, alpha, tau, hstate, hunique, hfalse, htrue⟩ :=
    ext_lemma_a_1_fixed_penalty_discovery_limits_theorem_6515c10a
      delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s hs fitPath ell hEll
  have hsoft (x t : ℝ) : soft x t = Real.sign x * max (|x| - t) 0 := by
    rfl
  have hAlpha : 0 < alpha := (le_max_right alphaZero 0).trans_lt hstate.2.1
  have hTau : 0 < tau := hstate.1
  have hcal : calibrated (alpha, tau) := by
    refine ⟨hAlpha, hTau, ?_, ?_⟩
    · simpa only [hsoft, div_eq_mul_inv, mul_comm delta⁻¹] using hstate.2.2.1
    · simpa only [div_eq_mul_inv, mul_comm delta⁻¹] using hstate.2.2.2
  letI : IsProbabilityMeasure prior := hPrior.1
  haveI hLaw (m : ℕ) : IsProbabilityMeasure (law m) := by
    change IsProbabilityMeasure (lassoWorkingLaw (n m) (p m) prior s)
    unfold lassoWorkingLaw
    infer_instance
  have hfalse' : countConverges (fun m sample => support m sample \ lassoSupport sample.2.1)
      (2 * (1 - eps) * lassoPhi (-alpha)) := by
    intro tol htol
    refine squeeze_zero (fun m => measureReal_nonneg) (fun m => ?_) (hfalse tol htol)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro sample hsample
    simp only [Set.mem_setOf_eq] at hsample ⊢
    exact hsample.le
  have hAdmiss (s' : ℝ≥0) (a t : ℝ) (hs' : 0 < s') (ha : 0 < a) (ht : 0 < t)
      (hv : t ^ 2 = (s' : ℝ) ^ 2 + (∫ bw, (soft (u t bw) (a * t) - bw.1) ^ 2 ∂joint) / delta) :=
    positive_noisy_state_strict_null_risk_0972f6a6 delta a t s' prior hDelta ha ht hs'
      hPrior.1 hPrior.2.1 (by simpa only [div_eq_mul_inv, mul_comm delta⁻¹] using hv)
  have hAlphaRisk := hAdmiss s alpha tau hs hAlpha hTau hcal.2.2.1
  have hCalUnique : ∀ z : ℝ × ℝ, calibrated z → z = (alpha, tau) := by
    rintro ⟨a,t⟩ hc
    obtain ⟨ha, ht, hv, hl⟩ : 0 < a ∧ 0 < t ∧
        t ^ 2 = (s : ℝ) ^ 2 + (∫ bw, (soft (u t bw) (a * t) - bw.1) ^ 2 ∂joint) / delta ∧
        ell = a * t * (1 - selection a t / delta) := hc
    have hdom := (hAdmiss s a t hs ha ht hv).2.2 alphaZero hz
    obtain ⟨rfl, rfl⟩ := hunique a t ⟨ht, hdom,
      by simpa only [hsoft, div_eq_mul_inv, mul_comm delta⁻¹] using hv,
      by simpa only [div_eq_mul_inv, mul_comm delta⁻¹] using hl⟩
    rfl
  have hu (t : ℝ) : Measurable (u t) := by
    exact measurable_fst.add (measurable_const.mul measurable_snd)
  let A : Set (ℝ × ℝ) := {bw | alpha * tau < |u tau bw|}
  let N : Set ℝ := {x | x ≠ 0}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (hu tau).abs
  have hNZ : A ∩ (N ×ˢ Set.univ) = {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ alpha * tau < |u tau bw|} := by
    ext bw
    simp [A, N, and_comm]
  have htd : eps * (((ENNReal.ofReal eps)⁻¹ • prior.restrict N).prod normal).real A =
      joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ alpha * tau < |u tau bw|} := by
    rw [Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ, measureReal_def,
      Measure.smul_apply]
    change eps * (((ENNReal.ofReal eps)⁻¹) * ((prior.prod normal).restrict (N ×ˢ Set.univ)) A).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hEpsPos.le,
      Measure.restrict_apply hAm, hNZ]
    rw [← mul_assoc, mul_inv_cancel₀ hEpsPos.ne', one_mul]
    rfl
  have htrue' : countConverges (fun m sample => support m sample ∩ lassoSupport sample.2.1)
      (joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ alpha * tau < |u tau bw|}) := by
    intro tol htol
    have ht := htrue tol htol
    change Tendsto (fun m => (law m).real
      {sample : LassoSample (n m) (p m) | tol ≤
        |((support m sample ∩ lassoSupport sample.2.1).card : ℝ) / (p m : ℝ) -
          eps * (((ENNReal.ofReal eps)⁻¹ • prior.restrict N).prod normal).real A|}) atTop (𝓝 0) at ht
    rw [htd] at ht
    refine squeeze_zero (fun m => measureReal_nonneg) (fun m => ?_) ht
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro sample hsample
    simp only [Set.mem_setOf_eq] at hsample ⊢
    exact hsample.le
  let calAll (s' : ℝ≥0) (ell' : ℝ) (z : ℝ × ℝ) :=
    0 < z.1 ∧ 0 < z.2 ∧
      z.2 ^ 2 = (s' : ℝ) ^ 2 + (∫ bw, (soft (u z.2 bw) (z.1 * z.2) - bw.1) ^ 2 ∂joint) / delta ∧
      ell' = z.1 * z.2 * (1 - selection z.1 z.2 / delta)
  have hFamily : ∀ q : ℝ≥0 × ℝ, ∃ z : ℝ × ℝ,
      0 < q.1 → 0 < q.2 → calAll q.1 q.2 z ∧ ∀ z', calAll q.1 q.2 z' → z' = z := by
    rintro ⟨s', ell'⟩
    by_cases h : 0 < s' ∧ 0 < ell'
    · obtain ⟨cut, hcut, -, a, t, hst, huniq, -⟩ :=
        ext_lemma_a_1_fixed_penalty_discovery_limits_theorem_6515c10a
          delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s' h.1 fitPath ell' h.2
      refine ⟨(a,t), fun _ _ => ⟨?_, ?_⟩⟩
      · refine ⟨(le_max_right cut 0).trans_lt hst.2.1, hst.1, ?_, ?_⟩
        · simpa only [hsoft, div_eq_mul_inv, mul_comm delta⁻¹] using hst.2.2.1
        · simpa only [div_eq_mul_inv, mul_comm delta⁻¹] using hst.2.2.2
      · rintro ⟨a', t'⟩ hc
        have hdom := (hAdmiss s' a' t' h.1 hc.1 hc.2.1 hc.2.2.1).2.2 cut hcut
        obtain ⟨rfl, rfl⟩ := huniq a' t' ⟨hc.2.1, hdom,
          by simpa only [hsoft, div_eq_mul_inv, mul_comm delta⁻¹] using hc.2.2.1,
          by simpa only [div_eq_mul_inv, mul_comm delta⁻¹] using hc.2.2.2⟩
        rfl
    · exact ⟨(0,0), fun hs' he' => (h ⟨hs',he'⟩).elim⟩
  choose state hState using hFamily
  have hcpt := state_compactness_5d24d087 delta eps hDelta hEpsPos hEpsLt prior hPrior state
    (fun s' ell' hs' he' => hState (s',ell') hs' he')
  have hStateAnchor : state (s,ell) = (alpha,tau) := ((hState (s,ell) hs hEll).2 _ hcal).symm
  let risk (x a : ℝ) := ∫ w, (soft (x + w) a - x) ^ 2 ∂normal
  let vi : ℕ → ℝ := Nat.rec ((s : ℝ) ^ 2 + (∫ b : ℝ, b ^ 2 ∂prior) / delta)
    (fun _ v => (s : ℝ) ^ 2 + (∫ b, v * risk (b / Real.sqrt v) alpha ∂prior) / delta)
  have hviLim := hcpt.2.2 s ell hs hEll
  dsimp only at hviLim
  rw [hStateAnchor] at hviLim
  have hVlim : Tendsto vi atTop (𝓝 (tau ^ 2)) := hviLim
  have hsignIf (y : ℝ) : Real.sign y = (if y < 0 then -1 else if 0 < y then 1 else 0) := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [Real.sign_of_neg hy, hy]
    · simp
    · simp [Real.sign_of_pos hy, hy, not_lt.mpr hy.le]
  have hsignIf' (y : ℝ) : Real.sign y = (if y < 0 then -1 else if y = 0 then 0 else 1) := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [Real.sign_of_neg hy, hy]
    · simp
    · simp [Real.sign_of_pos hy, hy.ne', not_lt.mpr hy.le]
  let eta (y a : ℝ) := max (y - a) 0 - max (-y - a) 0
  have hEta (y a : ℝ) (ha : 0 ≤ a) : soft y a = eta y a := by
    rw [hsoft]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [eta, Real.sign_of_neg hy, abs_of_neg hy, max_eq_right (show y - a ≤ 0 by linarith)]
    · simp [eta]
    · simp [eta, Real.sign_of_pos hy, abs_of_pos hy, max_eq_right (show -y - a ≤ 0 by linarith)]
  have hEtaErr (y a : ℝ) (ha : 0 ≤ a) : |eta y a - y| ≤ a := by
    dsimp [eta]
    apply abs_le.mpr
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right (show y - a ≤ 0 by linarith)]
      rcases le_total (-y - a) 0 with h | h
      · rw [max_eq_right h]; constructor <;> linarith
      · rw [max_eq_left h]; constructor <;> linarith
    · rw [max_eq_right (show -y - a ≤ 0 by linarith)]
      rcases le_total (y - a) 0 with h | h
      · rw [max_eq_right h]; constructor <;> linarith
      · rw [max_eq_left h]; constructor <;> linarith
  have hViPos (k : ℕ) : 0 < vi k := by
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    cases k with
    | zero =>
        change 0 < (s : ℝ) ^ 2 + (∫ b : ℝ, b ^ 2 ∂prior) / delta
        exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hsR)
          (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hDelta.le)
    | succ k =>
        induction k with
        | zero =>
            have h0 : 0 < vi 0 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hsR)
              (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hDelta.le)
            change 0 < (s : ℝ) ^ 2 + (∫ b, vi 0 * risk (b / Real.sqrt (vi 0)) alpha ∂prior) / delta
            exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hsR)
              (div_nonneg (integral_nonneg (fun _ => mul_nonneg h0.le
                (integral_nonneg (fun _ => sq_nonneg _)))) hDelta.le)
        | succ k hk =>
            change 0 < (s : ℝ) ^ 2 + (∫ b, vi (k + 1) * risk (b / Real.sqrt (vi (k + 1))) alpha ∂prior) / delta
            exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hsR)
              (div_nonneg (integral_nonneg (fun _ => mul_nonneg hk.le
                (integral_nonneg (fun _ => sq_nonneg _)))) hDelta.le)
  let taui (k : ℕ) := Real.sqrt (vi k)
  have hTauiPos (k : ℕ) : 0 < taui k := Real.sqrt_pos.mpr (hViPos k)
  have hTauiSq (k : ℕ) : taui k ^ 2 = vi k := Real.sq_sqrt (hViPos k).le
  have hTauiLim : Tendsto taui atTop (𝓝 tau) := by
    simpa only [Real.sqrt_sq hTau.le] using (Real.continuous_sqrt.continuousAt.tendsto.comp hVlim)
  have hEtaScale (y a t : ℝ) (ht : 0 ≤ t) : eta (t * y) (t * a) = t * eta y a := by
    dsimp [eta]
    rw [show t*y-t*a = t*(y-a) by ring, show -(t*y)-t*a = t*(-y-a) by ring]
    have hm (d : ℝ) : max (t*d) 0 = t * max d 0 := by
      simpa only [mul_zero] using (mul_max_of_nonneg d 0 ht).symm
    rw [hm, hm]
    ring
  have hG2 : Integrable (fun w : ℝ => w ^ 2) normal :=
    (show MemLp id 2 normal from memLp_id_gaussianReal 2).integrable_sq
  have hRiskSplit (t : ℝ) (ht : 0 < t) :
      (∫ bw, (soft (u t bw) (alpha * t) - bw.1) ^ 2 ∂joint) =
        ∫ b, t ^ 2 * risk (b / t) alpha ∂prior := by
    let F := fun bw : ℝ × ℝ => (eta (bw.1 + t * bw.2) (alpha * t) - bw.1) ^ 2
    have hFc : Continuous F := by dsimp [F, eta]; fun_prop
    have hFi : Integrable F joint := by
      have hdom : Integrable (fun bw : ℝ × ℝ => 2 * t ^ 2 * bw.2 ^ 2 + 2 * (alpha * t) ^ 2) joint :=
        ((hG2.comp_snd prior).const_mul (2 * t ^ 2)).add (integrable_const _)
      apply hdom.mono' hFc.aestronglyMeasurable
      refine Eventually.of_forall fun bw => ?_
      let y := bw.1 + t * bw.2
      have hb : |eta y (alpha * t) - bw.1| ≤ t * |bw.2| + alpha * t := by
        calc
          |eta y (alpha * t) - bw.1| = |(eta y (alpha * t) - y) + t * bw.2| := by congr 1; dsimp [y]; ring
          _ ≤ |eta y (alpha * t) - y| + |t * bw.2| := abs_add_le _ _
          _ ≤ t * |bw.2| + alpha * t := by
            rw [abs_mul, abs_of_pos ht, add_comm]
            exact add_le_add_right (hEtaErr _ _ (mul_nonneg hAlpha.le ht.le)) _
      have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hb)).mpr hb
      rw [sq_abs] at hsq
      change ‖(eta y (alpha * t) - bw.1) ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (t * |bw.2| + alpha * t)^2 := hsq
        _ ≤ 2 * (t * |bw.2|)^2 + 2 * (alpha * t)^2 := by nlinarith [sq_nonneg (t * |bw.2| - alpha * t)]
        _ = _ := by rw [mul_pow, sq_abs]; ring
    simp only [hEta _ _ (mul_nonneg hAlpha.le ht.le)]
    change (∫ bw, F bw ∂joint) = _
    rw [integral_prod F hFi]
    apply integral_congr_ae
    refine Eventually.of_forall fun b => ?_
    simp only [risk, hEta _ _ hAlpha.le, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    change (eta (b + t * w) (alpha * t) - b)^2 = _
    rw [mul_comm alpha t, show b + t * w = t * (b/t + w) by field_simp, hEtaScale _ _ _ ht.le]
    change (t * eta (b / t + w) alpha - b) ^ 2 = t ^ 2 * (eta (b / t + w) alpha - b / t) ^ 2
    rw [← mul_pow, mul_sub t (eta (b / t + w) alpha) (b/t), show t * (b/t) = b by field_simp [ht.ne']]
  have hTauiInit : taui 0 ^ 2 = (s : ℝ) ^ 2 + (∫ b : ℝ, b ^ 2 ∂prior) / delta := hTauiSq 0
  have hTauiStep (k : ℕ) : taui (k+1) ^ 2 = (s : ℝ) ^ 2 +
      (∫ bw, (soft (u (taui k) bw) (alpha * taui k) - bw.1) ^ 2 ∂joint) / delta := by
    rw [hTauiSq (k+1), hRiskSplit (taui k) (hTauiPos k)]
    change vi (k+1) = (s : ℝ)^2 + (∫ b, taui k ^ 2 * risk (b / taui k) alpha ∂prior) / delta
    rw [hTauiSq k]
  let theta (k : ℕ) := alpha * taui k
  let etaD (y a : ℝ) : ℝ := if a < |y| then 1 else 0
  let ampStep (m k : ℕ) (a : LassoSample (n m) (p m))
      (xz : LassoVec (p m) × LassoVec (n m)) : LassoVec (p m) × LassoVec (n m) :=
    let q : LassoVec (p m) := fun j => xz.1 j + ∑ i, a.1 i j * xz.2 i
    let xNew : LassoVec (p m) := fun j => soft (q j) (theta k)
    (xNew, fun i => lassoResponse a i - (∑ j, a.1 i j * xNew j) +
      ((p m : ℝ) / (n m : ℝ)) * xz.2 i * ((∑ j, etaD (q j) (theta k)) / (p m : ℝ)))
  let amp (m : ℕ) (a : LassoSample (n m) (p m)) : ℕ → LassoVec (p m) × LassoVec (n m) :=
    Nat.rec (0, lassoResponse a) (fun k xz => ampStep m k a xz)
  let x (m k : ℕ) (a : LassoSample (n m) (p m)) := (amp m a k).1
  let z (m k : ℕ) (a : LassoSample (n m) (p m)) := (amp m a k).2
  let q (m k : ℕ) (a : LassoSample (n m) (p m)) (j : Fin (p m)) :=
    x m k a j + ∑ i : Fin (n m), a.1 i j * z m k a i
  have hXinit (m : ℕ) (a : LassoSample (n m) (p m)) : x m 0 a = 0 := rfl
  have hZinit (m : ℕ) (a : LassoSample (n m) (p m)) : z m 0 a = lassoResponse a := rfl
  have hXstep (m k : ℕ) (a : LassoSample (n m) (p m)) (j : Fin (p m)) :
      x m (k+1) a j = soft (q m k a j) (theta k) := rfl
  have hZstep (m k : ℕ) (a : LassoSample (n m) (p m)) (i : Fin (n m)) :
      z m (k+1) a i = lassoResponse a i - (∑ j, a.1 i j * x m (k+1) a j) +
        ((p m : ℝ) / (n m : ℝ)) * z m k a i *
          ((∑ j, etaD (q m k a j) (theta k)) / (p m : ℝ)) := rfl
  have hsoftIf (y a : ℝ) : soft y a =
      (if y < 0 then -1 else if 0 < y then 1 else 0) * max (|y| - a) 0 := by
    rw [hsoft, hsignIf]
  have hClip := amp_clip_counts_iid_working_law_80cf76b2
    delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s hs
    ell alphaZero alpha hEll hz hstate.2.1 taui hTauiPos hTauiInit tau hTau hTauiLim
    x z hXinit hZinit
    (fun k => by simpa only [hsoftIf] using hTauiStep k)
    (by simpa only [hsoftIf] using hcal.2.2.1) hcal.2.2.2
    (fun m k a j => by simpa only [hsoftIf] using hXstep m k a j) hZstep
  have hAmpDomain : (1 / delta) * (∫ w : ℝ, (max (|w| - alpha) 0)^2 ∂normal) < 1 := by
    rw [hAlphaRisk.1, one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_lt_one hDelta).mpr hAlphaRisk.2.1
  have hClose := ext_theorem_1_8_of_3_6a906ddb
    delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s hs ell hEll fitPath
    alpha tau hAlpha hTau hAmpDomain
    (by simpa only [div_eq_mul_inv, one_mul, hsoft, mul_comm delta⁻¹] using hcal.2.2.1)
    (by simpa only [div_eq_mul_inv, one_mul, mul_comm delta⁻¹] using hcal.2.2.2)
    taui hTauiPos hTauiInit
    (fun k => by simpa only [div_eq_mul_inv, one_mul, hsoft, mul_comm delta⁻¹] using hTauiStep k)
    (fun m a k => x m k a) (fun m a k => z m k a) hXinit hZinit
    (fun m a k => ⟨fun j => by simpa only [hsoft] using hXstep m k a j,
      fun i => by simpa only [etaD, div_eq_mul_inv, one_mul, mul_comm ((p m : ℝ)⁻¹)] using hZstep m k a i⟩)
  let K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hPdf (w : ℝ) : gaussianPDF 0 1 w ≤ ENNReal.ofReal K := by
    have hPdfR : gaussianPDFReal 0 1 w ≤ K := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      change K * Real.exp (-w ^ 2 / 2) ≤ K
      have hw : Real.exp (-w ^ 2 / 2) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w])
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hw)]
    exact ENNReal.ofReal_le_ofReal hPdfR
  have hNormalIcc (l r : ℝ) : normal (Set.Icc l r) ≤ ENNReal.ofReal (K * (r-l)) := by
    change gaussianReal 0 1 (Set.Icc l r) ≤ _
    rw [gaussianReal_apply 0 one_ne_zero]
    calc
      _ ≤ ∫⁻ _ in Set.Icc l r, ENNReal.ofReal K := lintegral_mono hPdf
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul hK]
  have hInterval (t l r : ℝ) (ht : 0 < t) (hlr : l ≤ r) :
      joint.real {bw | l ≤ u t bw ∧ u t bw ≤ r} ≤ K * (r-l) / t := by
    let E : Set (ℝ × ℝ) := {bw | l ≤ u t bw ∧ u t bw ≤ r}
    have hEm : MeasurableSet E :=
      (measurableSet_le measurable_const (hu t)).inter (measurableSet_le (hu t) measurable_const)
    change joint.real E ≤ _
    rw [measureReal_def, show joint = prior.prod normal from rfl, Measure.prod_apply hEm]
    have hs (x : ℝ) : Prod.mk x ⁻¹' E = Set.Icc ((l-x)/t) ((r-x)/t) := by
      ext w
      change (l ≤ x + t*w ∧ x + t*w ≤ r) ↔ (l-x)/t ≤ w ∧ w ≤ (r-x)/t
      rw [div_le_iff₀ ht, le_div_iff₀ ht]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have hC : 0 ≤ K * (r-l) / t := div_nonneg (mul_nonneg hK (sub_nonneg.mpr hlr)) ht.le
    rw [← ENNReal.toReal_ofReal hC]
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (K * (r-l) / t) ∂prior := by
        apply lintegral_mono
        intro x
        change normal (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal (K * (r-l) / t)
        rw [hs x]
        have he : K * ((r-x)/t - (l-x)/t) = K * (r-l)/t := by ring
        simpa only [he] using hNormalIcc ((l-x)/t) ((r-x)/t)
      _ = _ := by rw [lintegral_const]; simp
  have hAbsBand (t l r : ℝ) (ht : 0 < t) (hlr : l ≤ r) :
      joint.real {bw | l ≤ |u t bw| ∧ |u t bw| ≤ r} ≤ 2 * K * (r-l) / t := by
    let E₁ : Set (ℝ × ℝ) := {bw | l ≤ u t bw ∧ u t bw ≤ r}
    let E₂ : Set (ℝ × ℝ) := {bw | -r ≤ u t bw ∧ u t bw ≤ -l}
    calc
      _ ≤ joint.real (E₁ ∪ E₂) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro bw hbw
        change l ≤ |u t bw| ∧ |u t bw| ≤ r at hbw
        rcases le_total 0 (u t bw) with h | h
        · exact Or.inl (by simpa only [abs_of_nonneg h] using hbw)
        · rw [abs_of_nonpos h] at hbw
          exact Or.inr ⟨by linarith [hbw.2], by linarith [hbw.1]⟩
      _ ≤ joint.real E₁ + joint.real E₂ := measureReal_union_le _ _
      _ ≤ K * (r-l) / t + K * (-l - -r) / t :=
        add_le_add (hInterval t l r ht hlr) (hInterval t (-r) (-l) ht (by linarith))
      _ = _ := by ring
  let th := alpha * tau
  have hth : 0 < th := mul_pos hAlpha hTau
  have hInactiveBound (a : ℝ) (ha : 0 < a) :
      joint.real {bw | (1-a)*th ≤ |u tau bw| ∧ |u tau bw| < th} ≤
        2*a*alpha / Real.sqrt (2*Real.pi) := by
    calc
      _ ≤ joint.real {bw | (1-a)*th ≤ |u tau bw| ∧ |u tau bw| ≤ th} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro bw hbw
        exact ⟨hbw.1, hbw.2.le⟩
      _ ≤ 2*K*(th - (1-a)*th)/tau := hAbsBand tau _ _ hTau (by nlinarith [mul_nonneg ha.le hth.le])
      _ = _ := by dsimp [th, K]; field_simp [hTau.ne']; ring
  have hSmallBound (v : ℝ) (hv : 0 < v) :
      joint.real {bw | th < |u tau bw| ∧ |u tau bw| < th+v} ≤
        2*v / (tau * Real.sqrt (2*Real.pi)) := by
    calc
      _ ≤ joint.real {bw | th ≤ |u tau bw| ∧ |u tau bw| ≤ th+v} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro bw hbw
        exact ⟨hbw.1.le, hbw.2.le⟩
      _ ≤ 2*K*(th+v-th)/tau := hAbsBand tau _ _ hTau (by linarith)
      _ = _ := by dsimp [K]; simp only [show th+v-th=v by ring, div_eq_mul_inv, mul_inv_rev]; ring
  have hAbsAtom (t y : ℝ) (ht : 0 < t) : joint.real {bw | |u t bw| = y} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    calc
      _ ≤ joint.real {bw | y ≤ |u t bw| ∧ |u t bw| ≤ y} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro bw hbw
        change |u t bw| = y at hbw
        exact ⟨hbw.ge, hbw.le⟩
      _ ≤ 2 * K * (y-y) / t := hAbsBand t y y ht le_rfl
      _ = 0 := by simp
  have hNormalAtom (y : ℝ) : normal.real ({y} : Set ℝ) = 0 := by
    have hS : ({y} : Set ℝ) = Set.Icc y y := by ext v; simp [le_antisymm_iff, and_comm]
    rw [hS, measureReal_def]
    have h0 := hNormalIcc y y
    have he : normal (Set.Icc y y) = 0 := by
      apply le_antisymm _ bot_le
      simpa only [sub_self, mul_zero, ENNReal.ofReal_zero] using h0
    rw [he, ENNReal.toReal_zero]
  have hNormalTail : normal.real {w | alpha < |w|} = 2 * lassoPhi (-alpha) := by
    have hN₁ : normal.real (Set.Iio (-alpha)) = normal.real (Set.Iic (-alpha)) := by
      have hE : Set.Iio (-alpha) ∪ ({-alpha} : Set ℝ) = Set.Iic (-alpha) := by
        ext w
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Iic]
        exact le_iff_lt_or_eq.symm
      have hd : Disjoint (Set.Iio (-alpha)) ({-alpha} : Set ℝ) := by
        rw [Set.disjoint_left]
        intro w hw he
        change w < -alpha at hw
        change w = -alpha at he
        linarith
      have hm : MeasurableSet ({-alpha} : Set ℝ) := measurableSet_singleton _
      have he := measureReal_union (μ := normal) hd hm
        (measure_ne_top normal _) (measure_ne_top normal _)
      rw [hE, hNormalAtom, add_zero] at he
      exact he.symm
    have hN₂ : normal.real (Set.Ioi alpha) = normal.real (Set.Iio (-alpha)) := by
      have hm : Measure.map (fun w : ℝ => -w) normal = normal := by
        simpa only [normal, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
      have he : (fun w : ℝ => -w) ⁻¹' Set.Ioi alpha = Set.Iio (-alpha) := by
        ext w
        change alpha < -w ↔ w < -alpha
        constructor <;> intro h <;> linarith
      have hmap := Measure.map_apply (μ := normal) (show Measurable (fun w : ℝ => -w) by fun_prop)
        (measurableSet_Ioi (a := alpha))
      rw [hm, he] at hmap
      exact congrArg ENNReal.toReal hmap
    have hE : {w : ℝ | alpha < |w|} = Set.Iio (-alpha) ∪ Set.Ioi alpha := by
      ext w
      change alpha < |w| ↔ w < -alpha ∨ alpha < w
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw, or_iff_right (show ¬ w < -alpha by linarith [hAlpha])]
      · rw [abs_of_nonpos hw, or_iff_left (show ¬ alpha < w by linarith [hAlpha])]
        constructor <;> intro h <;> linarith [hAlpha]
    have hd : Disjoint (Set.Iio (-alpha)) (Set.Ioi alpha) := by
      rw [Set.disjoint_left]
      intro w hw hww
      change w < -alpha at hw
      change alpha < w at hww
      linarith
    rw [hE, measureReal_union hd measurableSet_Ioi (measure_ne_top _ _) (measure_ne_top _ _), hN₂, hN₁]
    unfold lassoPhi
    rw [cdf_eq_real]
    ring
  let fd := 2 * (1 - eps) * lassoPhi (-alpha)
  let td := joint.real {bw | bw.1 ≠ 0 ∧ th < |u tau bw|}
  have hSelectionSum : selection alpha tau = fd + td := by
    let E₀ : Set (ℝ × ℝ) := {0} ×ˢ {w | alpha < |w|}
    let E₁ : Set (ℝ × ℝ) := {bw | bw.1 ≠ 0 ∧ th < |u tau bw|}
    have hE : A = E₀ ∪ E₁ := by
      ext bw
      change th < |u tau bw| ↔ (bw.1 = 0 ∧ alpha < |bw.2|) ∨ (bw.1 ≠ 0 ∧ th < |u tau bw|)
      by_cases hb : bw.1 = 0
      · have he : |u tau bw| = |bw.2| * tau := by
          change |bw.1 + tau * bw.2| = _
          rw [hb, zero_add, abs_mul, abs_of_pos hTau, mul_comm]
        simp only [hb, true_and, ne_eq, not_true_eq_false, false_and, or_false, he]
        change alpha * tau < |bw.2| * tau ↔ alpha < |bw.2|
        constructor
        · intro h
          by_contra! hh
          exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hh hTau.le)) h
        · intro h
          exact mul_lt_mul_of_pos_right h hTau
      · simp only [hb, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    have hD : Disjoint E₀ E₁ := by
      rw [Set.disjoint_left]
      intro bw h0 h1
      exact h1.1 h0.1
    have hNm : MeasurableSet N := by
      change MeasurableSet (({0} : Set ℝ)ᶜ)
      exact (measurableSet_singleton _).compl
    have hm : MeasurableSet E₁ := (hNm.preimage measurable_fst).inter hAm
    have hp0 : prior.real ({0} : Set ℝ) = 1 - eps := by
      have he : ({0} : Set ℝ) = Nᶜ := by ext w; simp [N]
      rw [he]
      have hN : prior.real N = eps := by
        rw [measureReal_def, show prior N = ENNReal.ofReal eps from hPrior.2.2, ENNReal.toReal_ofReal hEpsPos.le]
      rw [measureReal_compl hNm, measureReal_univ_eq_one, hN]
    have h0 : joint.real E₀ = fd := by
      change (prior.prod normal).real ({0} ×ˢ {w | alpha < |w|}) = _
      rw [measureReal_prod_prod, hp0, hNormalTail]
      dsimp [fd]; ring
    change joint.real A = fd + td
    rw [hE, measureReal_union hD hm (measure_ne_top joint _) (measure_ne_top joint _), h0]
  let cv (F : ∀ m : ℕ, LassoSample (n m) (p m) → ℝ) (v : ℝ) :=
    ∀ r : ℝ, 0 < r → Tendsto (fun m => (law m).real {a | r < |F m a - v|}) atTop (𝓝 0)
  have cvAdd (F G : ∀ m : ℕ, LassoSample (n m) (p m) → ℝ) (v w : ℝ)
      (hF : cv F v) (hG : cv G w) : cv (fun m a => F m a + G m a) (v+w) := by
    intro r hr
    have hp : 0 < r/2 := by positivity
    have H := (hF (r/2) hp).add (hG (r/2) hp)
    rw [zero_add] at H
    refine squeeze_zero (fun m => measureReal_nonneg) (fun m => ?_) H
    refine (measureReal_mono ?_ (measure_ne_top (law m) _)).trans (measureReal_union_le _ _)
    intro a ha
    change r < |F m a + G m a - (v+w)| at ha
    change r/2 < |F m a-v| ∨ r/2 < |G m a-w|
    by_contra! hh
    have he : F m a + G m a - (v+w) = (F m a-v) + (G m a-w) := by ring
    rw [he] at ha
    linarith [abs_add_le (F m a-v) (G m a-w), hh.1, hh.2]
  have cvCongr (F G : ∀ m : ℕ, LassoSample (n m) (p m) → ℝ) (v : ℝ)
      (he : ∀ m a, F m a = G m a) (hF : cv F v) : cv G v := by
    intro r hr
    simpa only [← he] using hF r hr
  let frac (I : ∀ m : ℕ, LassoSample (n m) (p m) → Finset (Fin (p m))) :=
    fun m a => ((I m a).card : ℝ) / (p m : ℝ)
  have hSupport : cv (frac support) (selection alpha tau) := by
    rw [hSelectionSum]
    refine cvCongr _ _ _ ?_ (cvAdd (frac (fun m a => support m a \ lassoSupport a.2.1))
      (frac (fun m a => support m a ∩ lassoSupport a.2.1)) fd td hfalse' htrue')
    intro m a
    change ((support m a \ lassoSupport a.2.1).card : ℝ) / (p m : ℝ) +
      ((support m a ∩ lassoSupport a.2.1).card : ℝ) / (p m : ℝ) = ((support m a).card : ℝ) / (p m : ℝ)
    rw [← add_div, ← Nat.cast_add, Finset.card_sdiff_add_card_inter]
  have hSoftAbs (y t : ℝ) (ht : 0 ≤ t) : |soft y t| = max (|y|-t) 0 := by
    rw [hsoft, abs_mul, abs_of_nonneg (le_max_right (|y|-t) 0)]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [Real.sign_of_neg hy]
    · simp [max_eq_right (neg_nonpos.mpr ht)]
    · simp [Real.sign_of_pos hy]
  have hLargeSet (v : ℝ) (hv : 0 < v) :
      {bw | v ≤ |soft (u tau bw) th|} = {bw | th+v ≤ |u tau bw|} := by
    ext bw
    change v ≤ |soft (u tau bw) th| ↔ th+v ≤ |u tau bw|
    rw [hSoftAbs _ _ hth.le, le_max_iff]
    constructor
    · rintro (h | h)
      · linarith
      · linarith
    · intro h
      exact Or.inl (by linarith)
  have hPL := (ext_theorem_1_5_of_3_6feb5544
      delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s hs fitPath).2.1
  have hsoftIf' (y a : ℝ) : soft y a =
      (if y < 0 then -1 else if y = 0 then 0 else 1) * max (|y| - a) 0 := by
    rw [hsoft, hsignIf']
  have hPLAnchor : ∀ (f : (ℝ × ℝ) → ℝ),
      (∃ L : ℝ, 0 ≤ L ∧ ∀ y z : ℝ × ℝ,
        |f y - f z| ≤ L * (1 + Real.sqrt (y.1^2+y.2^2) + Real.sqrt (z.1^2+z.2^2)) *
          Real.sqrt ((y-z).1^2+(y-z).2^2)) →
      cv (fun m a => (p m : ℝ)⁻¹ * ∑ j : Fin (p m), f (b m a j, a.2.1 j))
        (∫ bw, f (soft (u tau bw) th, bw.1) ∂joint) := by
    intro f hf
    have hr : 2 * ((1 + alpha ^ 2) * lassoPhi (-alpha) - alpha * lassoPhiDensity alpha) < delta := by
      simpa [lassoRisk] using hAlphaRisk.2.1
    intro r hr'
    have H := hPL ell (alpha,tau) f hEll ⟨hAlpha, hr, hTau,
      by simpa only [hsoftIf', div_eq_mul_inv, mul_comm delta⁻¹] using hcal.2.2.1,
      by simpa only [div_eq_mul_inv, mul_comm delta⁻¹] using hcal.2.2.2⟩ hf r hr'
    simpa only [hsoftIf'] using H
  let ramp (c h y : ℝ) := min (max ((|y|-c)/h) 0) 1
  have hRampBounds (c h y : ℝ) : 0 ≤ ramp c h y ∧ ramp c h y ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hRamp0 (c h y : ℝ) (hh : 0 < h) (hy : |y| ≤ c) : ramp c h y = 0 := by
    simp [ramp, max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hh.le)]
  have hRamp1 (c h y : ℝ) (hh : 0 < h) (hy : c+h ≤ |y|) : ramp c h y = 1 := by
    have hd : 1 ≤ (|y|-c)/h := (le_div_iff₀ hh).mpr (by linarith)
    exact min_eq_right (hd.trans (le_max_left _ _))
  have hRampPL (c h : ℝ) (hh : 0 < h) : cv
      (fun m a => (p m : ℝ)⁻¹ * ∑ j : Fin (p m), ramp c h (b m a j))
      (∫ bw, ramp c h (soft (u tau bw) th) ∂joint) := by
    apply hPLAnchor (fun z => ramp c h z.1)
    refine ⟨h⁻¹, inv_nonneg.mpr hh.le, fun y z => ?_⟩
    let d : ℝ := Real.sqrt ((y-z).1^2+(y-z).2^2)
    have hd : |y.1-z.1| ≤ d := (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by
      change |y.1-z.1|^2 ≤ (y.1-z.1)^2+(y.2-z.2)^2
      rw [sq_abs]
      nlinarith [sq_nonneg (y.2-z.2)])
    have hLip : |ramp c h y.1 - ramp c h z.1| ≤ |y.1-z.1| * h⁻¹ := by
      dsimp only [ramp]
      calc
        _ ≤ |max ((|y.1|-c)/h) 0 - max ((|z.1|-c)/h) 0| := by
          have H := abs_min_sub_min_le_max (max ((|y.1|-c)/h) 0) 1 (max ((|z.1|-c)/h) 0) 1
          rw [sub_self, abs_zero, max_eq_left (abs_nonneg (max ((|y.1|-c)/h) 0 - max ((|z.1|-c)/h) 0))] at H
          exact H
        _ ≤ |(|y.1|-c)/h - (|z.1|-c)/h| := abs_max_sub_max_le_abs _ _ _
        _ = |(|y.1| - |z.1|)| * h⁻¹ := by
          rw [← sub_div, show |y.1|-c-(|z.1|-c) = |y.1|-|z.1| by ring, abs_div, abs_of_pos hh, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) (inv_nonneg.mpr hh.le)
    calc
      _ ≤ |y.1-z.1| * h⁻¹ := hLip
      _ ≤ d * h⁻¹ := mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hh.le)
      _ ≤ _ := by
        rw [mul_comm d]
        have hsum : 1 ≤ 1 + Real.sqrt (y.1^2+y.2^2) + Real.sqrt (z.1^2+z.2^2) := by
          linarith [Real.sqrt_nonneg (y.1^2+y.2^2), Real.sqrt_nonneg (z.1^2+z.2^2)]
        have h' := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hh.le)
        simp only [mul_one] at h'
        exact mul_le_mul_of_nonneg_right h' (Real.sqrt_nonneg _)
  let tail (t c : ℝ) := joint.real {bw | c ≤ |u t bw|}
  have hTailDiff (t l r : ℝ) (ht : 0 < t) (hlr : l ≤ r) :
      tail t l - tail t r ≤ 2*K*(r-l)/t := by
    let E : Set (ℝ × ℝ) := {bw | l ≤ |u t bw|}
    let F : Set (ℝ × ℝ) := {bw | r ≤ |u t bw|}
    have hFm : MeasurableSet F := measurableSet_le measurable_const (hu t).abs
    have hFE : F ⊆ E := by
      intro a ha
      exact hlr.trans ha
    change joint.real E - joint.real F ≤ _
    rw [← measureReal_diff hFE hFm (measure_ne_top joint E)]
    refine (measureReal_mono ?_ (measure_ne_top joint _)).trans (hAbsBand t l r ht hlr)
    intro a ha
    exact ⟨ha.1, le_of_lt (lt_of_not_ge ha.2)⟩
  let Large (v : ℝ) (m : ℕ) (a : LassoSample (n m) (p m)) :=
    Finset.univ.filter (fun j : Fin (p m) => v ≤ |b m a j|)
  have hAbsSoftMeas : Measurable (fun bw : ℝ × ℝ => |soft (u tau bw) th|) := by
    simp only [hSoftAbs _ _ hth.le]
    exact (((hu tau).abs.sub measurable_const).max measurable_const)
  have hRampInt (c h : ℝ) (hh : 0 < h) (hc : 0 < c) :
      tail tau (th+(c+h)) ≤ (∫ bw, ramp c h (soft (u tau bw) th) ∂joint) ∧
      (∫ bw, ramp c h (soft (u tau bw) th) ∂joint) ≤ tail tau (th+c) := by
    let B (v : ℝ) : Set (ℝ × ℝ) := {bw | v ≤ |soft (u tau bw) th|}
    have hBm (v : ℝ) : MeasurableSet (B v) := measurableSet_le measurable_const hAbsSoftMeas
    have hInd (v : ℝ) : Integrable ((B v).indicator (fun _ => (1 : ℝ))) joint :=
      (integrable_const _).indicator (hBm v)
    have hId (v : ℝ) (hv : 0 < v) :
        (∫ bw, (B v).indicator (fun _ => (1 : ℝ)) bw ∂joint) = tail tau (th+v) := by
      rw [integral_indicator (hBm v), setIntegral_one_eq_measureReal]
      change joint.real {bw | v ≤ |soft (u tau bw) th|} = _
      rw [hLargeSet v hv]
    have hInt : Integrable (fun bw => ramp c h (soft (u tau bw) th)) joint := by
      have hm : Measurable (fun bw => ramp c h (soft (u tau bw) th)) := by
        dsimp only [ramp]
        exact ((((hAbsSoftMeas.sub measurable_const).div_const h).max measurable_const).min measurable_const)
      apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      refine Eventually.of_forall fun bw => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hRampBounds _ _ _).1]
      exact (hRampBounds _ _ _).2
    constructor
    · rw [← hId (c+h) (by linarith)]
      apply integral_mono (hInd _) hInt
      intro bw
      by_cases hb : bw ∈ B (c+h)
      · change (B (c+h)).indicator (fun _ => (1 : ℝ)) bw ≤ ramp c h (soft (u tau bw) th)
        rw [Set.indicator_of_mem hb, hRamp1 _ _ _ hh hb]
      · rw [Set.indicator_of_notMem hb]
        exact (hRampBounds _ _ _).1
    · rw [← hId c hc]
      apply integral_mono hInt (hInd _)
      intro bw
      by_cases hb : bw ∈ B c
      · rw [Set.indicator_of_mem hb]
        exact (hRampBounds _ _ _).2
      · change ramp c h (soft (u tau bw) th) ≤ (B c).indicator (fun _ => (1 : ℝ)) bw
        have hb' : ¬ c ≤ |soft (u tau bw) th| := hb
        rw [Set.indicator_of_notMem hb, hRamp0 _ _ _ hh (lt_of_not_ge hb').le]
  have hLarge : ∀ v : ℝ, 0 < v → cv (frac (Large v)) (tail tau (th+v)) := by
    intro v hv r hr
    let h := min (v/2) (r*tau / (16*(K+1)))
    have hh : 0 < h := by dsimp [h]; exact lt_min (by positivity) (by positivity)
    have hhv : h ≤ v/2 := min_le_left _ _
    have hhh : h ≤ r*tau / (16*(K+1)) := min_le_right _ _
    have hvm : 0 < v-h := by linarith
    have hW : 2*K*h/tau ≤ r/4 := by
      have hden : 0 < 16*(K+1) := by positivity
      have hd := (le_div_iff₀ hden).mp hhh
      apply (div_le_iff₀ hTau).mpr
      nlinarith [mul_nonneg hK hh.le, mul_nonneg hr.le hTau.le]
    let F (c : ℝ) (m : ℕ) (a : LassoSample (n m) (p m)) :=
      (p m : ℝ)⁻¹ * ∑ j : Fin (p m), ramp c h (b m a j)
    let J (c : ℝ) := ∫ bw, ramp c h (soft (u tau bw) th) ∂joint
    have hFlo (m : ℕ) (a : LassoSample (n m) (p m)) : F v m a ≤ frac (Large v) m a := by
      change _ ≤ _ / (p m : ℝ)
      rw [div_eq_mul_inv, mul_comm _ ((p m : ℝ)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change (∑ j : Fin (p m), ramp v h (b m a j)) ≤ ((Large v m a).card : ℝ)
      rw [show ((Large v m a).card : ℝ) = ∑ j : Fin (p m), if v ≤ |b m a j| then (1:ℝ) else 0 from
        (Finset.sum_boole _ _).symm]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : v ≤ |b m a j|
      · rw [if_pos hj]; exact (hRampBounds _ _ _).2
      · rw [if_neg hj, hRamp0 _ _ _ hh (lt_of_not_ge hj).le]
    have hFhi (m : ℕ) (a : LassoSample (n m) (p m)) : frac (Large v) m a ≤ F (v-h) m a := by
      change _ / (p m : ℝ) ≤ _
      rw [div_eq_mul_inv, mul_comm _ ((p m : ℝ)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change ((Large v m a).card : ℝ) ≤ ∑ j : Fin (p m), ramp (v-h) h (b m a j)
      rw [show ((Large v m a).card : ℝ) = ∑ j : Fin (p m), if v ≤ |b m a j| then (1:ℝ) else 0 from
        (Finset.sum_boole _ _).symm]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : v ≤ |b m a j|
      · rw [if_pos hj, hRamp1 _ _ _ hh (by linarith)]
      · rw [if_neg hj]; exact (hRampBounds _ _ _).1
    have hJlo : tail tau (th+v) - J v ≤ r/4 := by
      have H := hTailDiff tau (th+v) (th+(v+h)) hTau (by linarith)
      rw [show th+(v+h)-(th+v)=h by ring] at H
      have hJ := (hRampInt v h hh hv).1
      change tail tau (th+(v+h)) ≤ J v at hJ
      linarith
    have hJhi : J (v-h) - tail tau (th+v) ≤ r/4 := by
      have H := hTailDiff tau (th+(v-h)) (th+v) hTau (by linarith)
      rw [show th+v-(th+(v-h))=h by ring] at H
      have hJ := (hRampInt (v-h) h hh hvm).2
      change J (v-h) ≤ tail tau (th+(v-h)) at hJ
      linarith
    have hp : 0 < r/2 := by positivity
    have H := ((hRampPL v h hh) (r/2) hp).add ((hRampPL (v-h) h hh) (r/2) hp)
    rw [zero_add] at H
    refine squeeze_zero (fun m => measureReal_nonneg) (fun m => ?_) H
    refine (measureReal_mono ?_ (measure_ne_top (law m) _)).trans (measureReal_union_le _ _)
    intro a ha
    change r < |frac (Large v) m a - tail tau (th+v)| at ha
    change r/2 < |F v m a - J v| ∨ r/2 < |F (v-h) m a - J (v-h)|
    by_contra! hn
    have h1 := abs_le.mp hn.1
    have h2 := abs_le.mp hn.2
    have h3 := hFlo m a
    have h4 := hFhi m a
    have h5 : |frac (Large v) m a - tail tau (th+v)| ≤ r := by
      apply abs_le.mpr
      constructor <;> linarith [h1.1,h2.2]
    exact (not_lt_of_ge h5) ha
  have cvSub (F G : ∀ m : ℕ, LassoSample (n m) (p m) → ℝ) (v w : ℝ)
      (hF : cv F v) (hG : cv G w) : cv (fun m a => F m a - G m a) (v-w) := by
    have hneg : cv (fun m a => -G m a) (-w) := by
      intro r hr
      have he (m : ℕ) (a : LassoSample (n m) (p m)) : |-G m a - -w| = |G m a - w| := by
        rw [show -G m a - -w = -(G m a-w) by ring, abs_neg]
      simpa only [he] using hG r hr
    simpa only [sub_eq_add_neg] using cvAdd F (fun m a => -G m a) v (-w) hF hneg
  have hSmall : ∀ v : ℝ, 0 < v → cv
      (frac (fun m a => Finset.univ.filter (fun j : Fin (p m) => 0 < |b m a j| ∧ |b m a j| < v)))
      (joint.real {bw | th < |u tau bw| ∧ |u tau bw| < th+v}) := by
    intro v hv
    let B : Set (ℝ × ℝ) := {bw | th+v ≤ |u tau bw|}
    have hBA : B ⊆ A := by
      intro bw hb
      change th+v ≤ |u tau bw| at hb
      change th < |u tau bw|
      linarith
    have hBm : MeasurableSet B := measurableSet_le measurable_const (hu tau).abs
    have hE : A \ B = {bw : ℝ × ℝ | th < |u tau bw| ∧ |u tau bw| < th+v} := by
      ext bw
      change (th < |u tau bw| ∧ ¬ (th+v ≤ |u tau bw|)) ↔ _
      simp only [Set.mem_setOf_eq, not_le]
    rw [← hE, measureReal_diff hBA hBm (measure_ne_top joint A)]
    refine cvCongr _ _ _ ?_ (cvSub (frac support) (frac (Large v))
      (selection alpha tau) (tail tau (th+v)) hSupport (hLarge v hv))
    intro m a
    have hsub : Large v m a ⊆ support m a := by
      intro j hj
      change j ∈ Finset.univ.filter (fun j : Fin (p m) => v ≤ |b m a j|) at hj
      have hh := (Finset.mem_filter.mp hj).2
      change j ∈ lassoSupport (b m a)
      simp only [lassoSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz
      rw [hz, abs_zero] at hh
      exact (not_le_of_gt hv) hh
    have he : support m a \ Large v m a = Finset.univ.filter
        (fun j : Fin (p m) => 0 < |b m a j| ∧ |b m a j| < v) := by
      ext j
      simp [support, lassoSupport, Large, abs_pos]
    change ((support m a).card : ℝ) / (p m : ℝ) - ((Large v m a).card : ℝ) / (p m : ℝ) =
      ((Finset.univ.filter (fun j : Fin (p m) => 0 < |b m a j| ∧ |b m a j| < v)).card : ℝ) / (p m : ℝ)
    rw [← he, Finset.cast_card_sdiff hsub, sub_div]
  have hDesign (m : ℕ) : (law m).map (fun a : LassoSample (n m) (p m) => a.1) =
      Measure.pi (fun _ : Fin (n m) => Measure.pi (fun _ : Fin (p m) =>
        gaussianReal 0 ((n m : ℝ≥0)⁻¹))) := by
    dsimp [law, lassoWorkingLaw]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hSpectral := ext_gaussian_largest_singular_value_limit_7ea1fb34
    delta hDelta n p hnPos hpPos hn hp hRatio law
    (fun m (a : LassoSample (n m) (p m)) => a.1) (fun _ => measurable_fst) hDesign
  have hKKT := (model_kkt_tail_9242fb52 delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp
    hRatio prior hPrior s fitPath).2.1
  let clip (k : ℕ) (m : ℕ) (a : LassoSample (n m) (p m)) (j : Fin (p m)) :=
    (q m k a j - x m (k+1) a j) / theta k
  let clipCount (k : ℕ) (c : ℝ) (m : ℕ) (a : LassoSample (n m) (p m)) :=
    Finset.univ.filter (fun j : Fin (p m) => 1-c ≤ |clip k m a j|)
  have hClipCv (k : ℕ) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
      cv (frac (clipCount k c)) (tail (taui k) ((1-c)*theta k)) :=
    hClip k c hc hc1
  have hKKT' (m : ℕ) (a : LassoSample (n m) (p m)) (j : Fin (p m)) :
      |g m a j| ≤ 1 ∧ (j ∈ support m a → g m a j = Real.sign (b m a j)) :=
    hKKT m a.1 (lassoResponse a) ell hEll j
  have hSuppSub (c : ℝ) (hc : 0 < c) (m : ℕ) (a : LassoSample (n m) (p m)) :
      support m a ⊆ nearActive c m a := by
    intro j hj
    have hb : b m a j ≠ 0 := by
      simpa only [support, lassoSupport, Finset.mem_filter, Finset.mem_univ, true_and] using hj
    have hg := (hKKT' m a j).2 hj
    change j ∈ Finset.univ.filter (fun j : Fin (p m) => 1-c ≤ |g m a j|)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hg]
    obtain h | h | h := Real.sign_apply_eq (b m a j)
    · rw [h]; norm_num; linarith
    · exact (hb (Real.sign_eq_zero_iff.mp h)).elim
    · rw [h]; norm_num; linarith
  let smallIter (F : ℕ → ∀ m : ℕ, LassoSample (n m) (p m) → ℝ) :=
    ∀ r e : ℝ, 0 < r → 0 < e → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      (law m).real {a | r < F k m a} < e
  let sqErr (k m : ℕ) (a : LassoSample (n m) (p m)) :=
    (1 / (p m : ℝ)) * ∑ j : Fin (p m), (x m k a j - b m a j)^2
  have hErrSmall : smallIter sqErr := by
    intro r e hr he
    have h := (tendsto_order.mp (hClose r hr)).2 e he
    filter_upwards [h] with k hk
    exact eventually_lt_of_limsup_lt hk
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (fun m =>
        show (law m).real {a | r < sqErr k m a} ≤ 1 from measureReal_le_one)))
  have shiftEvent {P : ℕ → Prop} (hP : ∀ᶠ k : ℕ in atTop, P k) (j : ℕ) :
      ∀ᶠ k : ℕ in atTop, P (k+j) := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp hP
    exact eventually_atTop.mpr ⟨K, fun k hk => hK _ (hk.trans (Nat.le_add_right _ _))⟩
  have dimCv {F : ∀ m : ℕ, LassoSample (n m) (p m) → ℝ} {v : ℝ} (hF : cv F v)
      {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
      ∀ᶠ m : ℕ in atTop, (law m).real {a | r < |F m a-v|} < e :=
    (tendsto_order.mp (hF r hr)).2 e he
  have eventBound {m : ℕ} {E F : Set (LassoSample (n m) (p m))} (hEF : E ⊆ F) :
      (law m).real E ≤ (law m).real F := measureReal_mono hEF (measure_ne_top _ _)
  have eventUnion {m : ℕ} {E F G : Set (LassoSample (n m) (p m))}
      (hEFG : E ⊆ F ∪ G) : (law m).real E ≤ (law m).real F + (law m).real G :=
    (eventBound hEFG).trans (measureReal_union_le _ _)
  have hTailCont (t c : ℕ → ℝ) (t₀ c₀ : ℝ) (ht₀ : 0 < t₀)
      (ht : Tendsto t atTop (𝓝 t₀)) (hc : Tendsto c atTop (𝓝 c₀)) :
      Tendsto (fun k => tail (t k) (c k)) atTop (𝓝 (tail t₀ c₀)) := by
    let E (t c : ℝ) : Set (ℝ × ℝ) := {bw | c ≤ |u t bw|}
    let I (t c : ℝ) := (E t c).indicator (fun _ : ℝ × ℝ => (1 : ℝ))
    have hE (t c : ℝ) : MeasurableSet (E t c) := measurableSet_le measurable_const (hu t).abs
    have hI (t c : ℝ) : (∫ bw, I t c bw ∂joint) = tail t c := by
      dsimp only [I]
      rw [integral_indicator (hE t c), setIntegral_one_eq_measureReal]
    have hNull : ∀ᵐ bw ∂joint, |u t₀ bw| ≠ c₀ := by
      rw [ae_iff]
      simpa only [not_not] using (measureReal_eq_zero_iff (measure_ne_top joint _)).mp (hAbsAtom t₀ c₀ ht₀)
    have hconv := tendsto_integral_of_dominated_convergence (μ := joint)
      (F := fun k => I (t k) (c k)) (f := I t₀ c₀) (fun _ => 1)
      (fun k => (measurable_const.indicator (hE (t k) (c k))).aestronglyMeasurable)
      (integrable_const 1) (fun k => ?_) (by
        filter_upwards [hNull] with bw hb
        have hU : Tendsto (fun k => |u (t k) bw|) atTop (𝓝 |u t₀ bw|) := by
          have hC : Continuous (fun t' => |u t' bw|) := by dsimp [u]; fun_prop
          exact hC.continuousAt.tendsto.comp ht
        have hD := hU.sub hc
        rcases lt_or_gt_of_ne hb with hn | hp
        · have hn' := (tendsto_order.mp hD).2 0 (sub_neg.mpr hn)
          have hZ : I t₀ c₀ bw = 0 := Set.indicator_of_notMem (show bw ∉ E t₀ c₀ from not_le_of_gt hn) _
          rw [hZ]
          apply tendsto_const_nhds.congr'
          filter_upwards [hn'] with k hk
          exact (Set.indicator_of_notMem (show bw ∉ E (t k) (c k) from not_le_of_gt (sub_neg.mp hk)) _).symm
        · have hp' := (tendsto_order.mp hD).1 0 (sub_pos.mpr hp)
          have hO : I t₀ c₀ bw = 1 := Set.indicator_of_mem (show bw ∈ E t₀ c₀ from hp.le) _
          rw [hO]
          apply tendsto_const_nhds.congr'
          filter_upwards [hp'] with k hk
          exact (Set.indicator_of_mem (show bw ∈ E (t k) (c k) from (sub_pos.mp hk).le)
            (fun _ : ℝ × ℝ => (1 : ℝ))).symm)
    · rw [hI] at hconv
      exact hconv.congr fun k => hI (t k) (c k)
    · refine Eventually.of_forall fun bw => ?_
      by_cases hb : bw ∈ E (t k) (c k)
      · simp [I, Set.indicator_of_mem hb]
      · simp [I, Set.indicator_of_notMem hb]
  have hClipLim (c : ℝ) : Tendsto (fun k => tail (taui k) ((1-c)*theta k)) atTop
      (𝓝 (tail tau ((1-c)*th))) := by
    apply hTailCont taui (fun k => (1-c)*theta k) tau ((1-c)*th) hTau hTauiLim
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hTauiLim)
  have hTailTh : tail tau th = selection alpha tau := by
    let B : Set (ℝ × ℝ) := {bw | |u tau bw| = th}
    have hBm : MeasurableSet B := measurableSet_eq_fun (hu tau).abs measurable_const
    have hD : Disjoint A B := by
      rw [Set.disjoint_left]
      intro bw ha hb
      exact (ne_of_gt ha) hb
    have hE : {bw | th ≤ |u tau bw|} = A ∪ B := by
      ext bw
      change th ≤ |u tau bw| ↔ th < |u tau bw| ∨ |u tau bw| = th
      constructor
      · intro h
        rcases lt_or_eq_of_le h with h | h
        · exact Or.inl h
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact h.le
        · exact h.ge
    change joint.real {bw | th ≤ |u tau bw|} = joint.real A
    rw [hE, measureReal_union hD hBm (measure_ne_top joint _) (measure_ne_top joint _)]
    rw [show joint.real B = 0 from hAbsAtom tau th hTau, add_zero]
  have hClipAbs (k m : ℕ) (a : LassoSample (n m) (p m)) (j : Fin (p m)) :
      |clip k m a j| = min (|q m k a j| / theta k) 1 := by
    have ht : 0 < theta k := mul_pos hAlpha (hTauiPos k)
    have h (y : ℝ) : |y - soft y (theta k)| = min |y| (theta k) := by
      rw [hsoft]
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [Real.sign_of_neg hy, abs_of_neg hy]
        by_cases hc : theta k ≤ -y
        · rw [max_eq_left (sub_nonneg.mpr hc), min_eq_right hc]
          rw [show y - -1 * (-y - theta k) = -theta k by ring, abs_neg, abs_of_pos ht]
        · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hc)), mul_zero, sub_zero,
            min_eq_left (le_of_not_ge hc), abs_of_neg hy]
      · simp [min_eq_left ht.le]
      · rw [Real.sign_of_pos hy, abs_of_pos hy, one_mul]
        by_cases hc : theta k ≤ y
        · rw [max_eq_left (sub_nonneg.mpr hc), min_eq_right hc,
            show y - (y - theta k) = theta k by ring, abs_of_pos ht]
        · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hc)), sub_zero,
            min_eq_left (le_of_not_ge hc), abs_of_pos hy]
    change |(q m k a j - x m (k+1) a j) / theta k| = _
    rw [hXstep, abs_div, abs_of_pos ht, h]
    by_cases hc : theta k ≤ |q m k a j|
    · rw [min_eq_right hc, div_self ht.ne', min_eq_right ((le_div_iff₀ ht).mpr (by simpa using hc))]
    · have hc' := le_of_not_ge hc
      rw [min_eq_left hc', min_eq_left ((div_le_iff₀ ht).mpr (by simpa using hc'))]
  have hAmpSupp (k m : ℕ) (a : LassoSample (n m) (p m)) (j : Fin (p m)) :
      j ∈ lassoSupport (x m (k+1) a) ↔ theta k < |q m k a j| := by
    have ht : 0 < theta k := mul_pos hAlpha (hTauiPos k)
    simp only [lassoSupport, Finset.mem_filter, Finset.mem_univ, true_and, hXstep]
    rw [← abs_pos, hSoftAbs _ _ ht.le, lt_max_iff]
    simp only [lt_self_iff_false, or_false, sub_pos]
  let ampSupp (k : ℕ) (m : ℕ) (a : LassoSample (n m) (p m)) := lassoSupport (x m (k+1) a)
  have hAmpUpper (k : ℕ) (c : ℝ) (hc : 0 < c) (m : ℕ) (a : LassoSample (n m) (p m)) :
      frac (ampSupp k) m a ≤ frac (clipCount k c) m a := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show (ampSupp k m a).card ≤ (clipCount k c m a).card from by
      apply Finset.card_le_card
      intro j hj
      have h := (hAmpSupp k m a j).mp hj
      change j ∈ Finset.univ.filter (fun j : Fin (p m) => 1-c ≤ |clip k m a j|)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hClipAbs, min_eq_right ((le_div_iff₀ (mul_pos hAlpha (hTauiPos k))).mpr (by simpa using h.le))]
      linarith)
  have fracLe {F G : ∀ m : ℕ, LassoSample (n m) (p m) → Finset (Fin (p m))}
      {m : ℕ} {a : LassoSample (n m) (p m)} (h : F m a ⊆ G m a) : frac F m a ≤ frac G m a :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (by positivity)
  have countCompare {m : ℕ} (J L : Finset (Fin (p m))) (v : LassoVec (p m)) (c : ℝ)
      (hc : 0 < c) (h : ∀ j ∈ J \ L, c ≤ |v j|) :
      (J.card : ℝ) / (p m : ℝ) ≤ (L.card : ℝ) / (p m : ℝ) +
        ((1 / (p m : ℝ)) * ∑ j, (v j)^2) / c^2 := by
    have hpR : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    have hcards : (J.card : ℝ) ≤ (J \ L).card + (L.card : ℝ) := by
      exact_mod_cast (calc
        J.card = (J \ L).card + (J ∩ L).card := (Finset.card_sdiff_add_card_inter _ _).symm
        _ ≤ _ := Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _)
    have hmiss : ((J \ L).card : ℝ) * c^2 ≤ ∑ j, (v j)^2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      calc
        _ ≤ ∑ j ∈ J \ L, (v j)^2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hh := h j hj
          have hsq := (sq_le_sq₀ hc.le (abs_nonneg _)).mpr hh
          simpa only [sq_abs] using hsq
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_univ _) (fun j _ _ => sq_nonneg _)
    calc
      _ ≤ (((J \ L).card : ℝ) + (L.card : ℝ)) / (p m : ℝ) := div_le_div_of_nonneg_right hcards hpR.le
      _ = (L.card : ℝ) / (p m : ℝ) + ((J \ L).card : ℝ) / (p m : ℝ) := by rw [add_div, add_comm]
      _ ≤ _ := by
        apply add_le_add_right
        calc
          _ ≤ ((∑ j, (v j)^2)/c^2) / (p m : ℝ) :=
            div_le_div_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos hc)).mpr hmiss) hpR.le
          _ = _ := by ring
  have hAmpLower (k m : ℕ) (a : LassoSample (n m) (p m)) (v : ℝ) (hv : 0 < v) :
      frac (Large v) m a ≤ frac (ampSupp k) m a + sqErr (k+1) m a / v^2 := by
    apply countCompare (Large v m a) (ampSupp k m a) (fun j => x m (k+1) a j - b m a j) v hv
    intro j hj
    obtain ⟨hL, hS⟩ := Finset.mem_sdiff.mp hj
    have hL' : v ≤ |b m a j| := (Finset.mem_filter.mp hL).2
    have hx : x m (k+1) a j = 0 := by
      by_contra h
      exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [hx, zero_sub, abs_neg]
    exact hL'
  have hAmpSuppSmall : smallIter (fun k m a => |frac (ampSupp k) m a - selection alpha tau|) := by
    intro r e hr he
    let c := min (1/2) (r / (16*(K+1)*(alpha+1)))
    have hc : 0 < c := lt_min (by norm_num) (by positivity)
    have hc1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hcd : 2*K*c*alpha ≤ r/4 := by
      have h := (le_div_iff₀ (show 0 < 16*(K+1)*(alpha+1) by positivity)).mp
        (show c ≤ r / (16*(K+1)*(alpha+1)) from min_le_right _ _)
      nlinarith [mul_nonneg hc.le hK, mul_nonneg hc.le hAlpha.le]
    have hUpper : tail tau ((1-c)*th) ≤ selection alpha tau + r/4 := by
      have H := hTailDiff tau ((1-c)*th) th hTau (by nlinarith [mul_nonneg hc.le hth.le])
      have heq : 2*K*(th-(1-c)*th)/tau = 2*K*c*alpha := by
        dsimp [th]
        field_simp [hTau.ne']
        ring
      rw [hTailTh, heq] at H
      linarith
    let v := r*tau / (16*(K+1))
    have hv : 0 < v := by dsimp [v]; positivity
    have hvb : 2*K*v/tau ≤ r/4 := by
      have h : v * (16*(K+1)) = r*tau := by
        dsimp [v]; field_simp [show (K+1) ≠ 0 by positivity]
      apply (div_le_iff₀ hTau).mpr
      nlinarith
    have hLower : selection alpha tau - r/4 ≤ tail tau (th+v) := by
      have H := hTailDiff tau th (th+v) hTau (by linarith)
      rw [hTailTh, show th+v-th=v by ring] at H
      linarith
    have ht := (tendsto_order.mp (hClipLim c)).2 (tail tau ((1-c)*th) + r/4) (by linarith)
    have he' : 0 < e/3 := by positivity
    have hr' : 0 < r/4 := by positivity
    have hErr := shiftEvent (hErrSmall ((r/4)*v^2) (e/3) (by positivity) he') 1
    filter_upwards [ht, hErr] with k hk herr
    have hclip := dimCv (hClipCv k c hc hc1) hr' he'
    have hlarge := dimCv (hLarge v hv) hr' he'
    filter_upwards [hclip, hlarge, herr] with m hC hL hE
    let E₁ : Set (LassoSample (n m) (p m)) := {a | r/4 < |frac (clipCount k c) m a - tail (taui k) ((1-c)*theta k)|}
    let E₂ : Set (LassoSample (n m) (p m)) := {a | r/4 < |frac (Large v) m a - tail tau (th+v)|}
    let E₃ : Set (LassoSample (n m) (p m)) := {a | (r/4)*v^2 < sqErr (k+1) m a}
    have H₁ : (law m).real E₁ < e/3 := hC
    have H₂ : (law m).real E₂ < e/3 := hL
    have H₃ : (law m).real E₃ < e/3 := hE
    have hsub : {a | r < |frac (ampSupp k) m a - selection alpha tau|} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
      intro a ha
      by_contra! hn
      change ¬ (_ ∨ _ ∨ _) at hn
      have h1 : |frac (clipCount k c) m a - tail (taui k) ((1-c)*theta k)| ≤ r/4 :=
        le_of_not_gt (fun h => hn (Or.inl h))
      have h2 : |frac (Large v) m a - tail tau (th+v)| ≤ r/4 :=
        le_of_not_gt (fun h => hn (Or.inr (Or.inl h)))
      have h3 : sqErr (k+1) m a / v^2 ≤ r/4 := (div_le_iff₀ (sq_pos_of_pos hv)).mpr
        (le_of_not_gt (fun h => hn (Or.inr (Or.inr h))))
      have hu := hAmpUpper k c hc m a
      have hl := hAmpLower k m a v hv
      have hb : |frac (ampSupp k) m a - selection alpha tau| ≤ r := by
        apply abs_le.mpr
        constructor <;> linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
      exact (not_lt_of_ge hb) ha
    have hb := eventUnion hsub
    have hb' : (law m).real (E₂ ∪ E₃) ≤ (law m).real E₂ + (law m).real E₃ := measureReal_union_le _ _
    linarith
  let coeff (k m : ℕ) (a : LassoSample (n m) (p m)) := ((n m : ℝ) / (p m : ℝ))⁻¹ * frac (ampSupp k) m a
  let cStar := selection alpha tau / delta
  have hcStar0 : 0 ≤ cStar := div_nonneg measureReal_nonneg hDelta.le
  have hcStar1 : cStar < 1 := by
    have he : ell = th * (1-cStar) := hcal.2.2.2
    have hp : 0 < th * (1-cStar) := he ▸ hEll
    by_contra! hh
    have hn : 1-cStar ≤ 0 := by linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hth.le hn)) hp
  have hFrac01 (J : ∀ m : ℕ, LassoSample (n m) (p m) → Finset (Fin (p m))) (m : ℕ)
      (a : LassoSample (n m) (p m)) : 0 ≤ frac J m a ∧ frac J m a ≤ 1 := by
    have hpR : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    refine ⟨div_nonneg (by positivity) hpR.le, (div_le_iff₀ hpR).mpr ?_⟩
    rw [one_mul, Nat.cast_le]
    simpa using Finset.card_le_univ (J m a)
  have hRatioInv := hRatio.inv₀ hDelta.ne'
  have hCoeffSmall : smallIter (fun k m a => |coeff k m a - cStar|) := by
    intro r e hr he
    have h1 : ∀ᶠ m : ℕ in atTop, |((n m : ℝ)/(p m : ℝ))⁻¹ - delta⁻¹| < r/2 := by
      have hh := (hRatioInv.sub (show Tendsto (fun _ : ℕ => delta⁻¹) atTop (𝓝 delta⁻¹) from tendsto_const_nhds)).abs
      have hh' : Tendsto (fun m => |((n m : ℝ)/(p m : ℝ))⁻¹-delta⁻¹|) atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero] using hh
      exact (tendsto_order.mp hh').2 (r/2) (by positivity)
    have h2 := hAmpSuppSmall (r*delta/2) e (by positivity) he
    filter_upwards [h2] with k hk
    filter_upwards [h1, hk] with m hm hk'
    refine (eventBound (m := m) (E := {a | r < |coeff k m a-cStar|})
      (F := {a | r*delta/2 < |frac (ampSupp k) m a-selection alpha tau|}) ?_).trans_lt hk'
    intro a ha
    by_contra hn
    change ¬ (r*delta/2 < |frac (ampSupp k) m a-selection alpha tau|) at hn
    have hns := le_of_not_gt hn
    change r < |coeff k m a - cStar| at ha
    let D := ((n m : ℝ)/(p m : ℝ))⁻¹
    let P := frac (ampSupp k) m a
    have heq : coeff k m a-cStar = (D-delta⁻¹)*P + delta⁻¹*(P-selection alpha tau) := by
      dsimp [coeff, cStar, D, P]
      rw [div_eq_mul_inv]
      ring
    have hPA : |P| ≤ 1 := by rw [abs_of_nonneg (hFrac01 _ m a).1]; exact (hFrac01 _ m a).2
    have hX : |(D-delta⁻¹)*P| ≤ r/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hPA (abs_nonneg _)).trans (by simpa only [mul_one] using hm.le)
    have hY : |delta⁻¹*(P-selection alpha tau)| ≤ r/2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hDelta)]
      calc
        _ ≤ delta⁻¹ * (r*delta/2) := mul_le_mul_of_nonneg_left hns (inv_nonneg.mpr hDelta.le)
        _ = _ := by field_simp
    rw [heq] at ha
    linarith [abs_add_le ((D-delta⁻¹)*P) (delta⁻¹*(P-selection alpha tau))]
  let vnorm (m : ℕ) (v : LassoVec (p m)) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (p m)))‖ / Real.sqrt (p m : ℝ)
  have hpR (m : ℕ) : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
  have vnorm0 (m : ℕ) (v : LassoVec (p m)) : 0 ≤ vnorm m v := by dsimp [vnorm]; positivity
  have vnormSq (m : ℕ) (v : LassoVec (p m)) : vnorm m v ^ 2 = (1 / (p m : ℝ)) * ∑ j, (v j)^2 := by
    dsimp only [vnorm]
    rw [div_pow, Real.sq_sqrt (hpR m).le, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have vnormAdd (m : ℕ) (v w : LassoVec (p m)) : vnorm m (v+w) ≤ vnorm m v + vnorm m w := by
    simp only [vnorm, WithLp.toLp_add, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)
  have vnormSMul (m : ℕ) (c : ℝ) (v : LassoVec (p m)) : vnorm m (c • v) = |c| * vnorm m v := by
    simp only [vnorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    ring
  have vnormSub (m : ℕ) (v w : LassoVec (p m)) : vnorm m (v-w) ≤ vnorm m v + vnorm m w := by
    simp only [vnorm, WithLp.toLp_sub, ← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)
  have vnormInf (m : ℕ) (v : LassoVec (p m)) (c : ℝ) (hc : 0 ≤ c) (h : ∀ j, |v j| ≤ c) :
      vnorm m v ≤ c := by
    apply le_of_not_gt
    intro hn
    have hsq := (sq_lt_sq₀ hc (vnorm0 _ _)).mpr hn
    rw [vnormSq] at hsq
    have hh : (∑ j, (v j)^2) ≤ (p m : ℝ) * c^2 := by
      calc
        _ ≤ ∑ _ : Fin (p m), c^2 := Finset.sum_le_sum (fun j _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hc).mpr (h j))
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hle : (∑ j, (v j)^2) / (p m : ℝ) ≤ c^2 :=
      (div_le_iff₀ (hpR m)).mpr (by rwa [mul_comm])
    rw [one_div, mul_comm, ← div_eq_mul_inv] at hsq
    exact (not_lt_of_ge hle) hsq
  let op (m : ℕ) (a : LassoSample (n m) (p m)) := ‖(Matrix.toEuclideanLin a.1).toContinuousLinearMap‖
  have hOp : cv op (1 + (Real.sqrt delta)⁻¹) := hSpectral
  have vnormGram (m : ℕ) (a : LassoSample (n m) (p m)) (v : LassoVec (p m)) :
      vnorm m (a.1.transpose.mulVec (a.1.mulVec v)) ≤ op m a ^ 2 * vnorm m v := by
    let T := (Matrix.toEuclideanLin a.1).toContinuousLinearMap
    let U := (Matrix.toEuclideanLin a.1.transpose).toContinuousLinearMap
    let V : EuclideanSpace ℝ (Fin (p m)) := WithLp.toLp 2 v
    have hUV : (U (T V)).ofLp = a.1.transpose.mulVec (a.1.mulVec v) := by
      change ((Matrix.toEuclideanLin a.1.transpose) (T V)).ofLp = _
      rw [Matrix.ofLp_toEuclideanLin_apply]
      congr 1
    have hadj : U = ContinuousLinearMap.adjoint T := by
      change (Matrix.toEuclideanLin a.1.transpose).toContinuousLinearMap = _
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    have hUn : ‖U‖ = op m a := by rw [hadj, ContinuousLinearMap.adjoint.norm_map]
    have hev : WithLp.toLp 2 (a.1.transpose.mulVec (a.1.mulVec v)) = U (T V) := by rw [← hUV]
    have hb : ‖U (T V)‖ ≤ op m a ^ 2 * ‖V‖ := by
      calc
        _ ≤ ‖U‖ * ‖T V‖ := U.le_opNorm _
        _ ≤ ‖U‖ * (‖T‖ * ‖V‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
        _ = _ := by rw [hUn]; change op m a * (op m a * _) = _; ring
    simp only [vnorm, hev]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)
  let xErr (k m : ℕ) (a : LassoSample (n m) (p m)) := vnorm m (x m k a - b m a)
  have hXErrSmall : smallIter xErr := by
    intro r e hr he
    have h := hErrSmall (r^2) e (sq_pos_of_pos hr) he
    filter_upwards [h] with k hk
    filter_upwards [hk] with m hm
    refine (eventBound (m := m) (E := {a | r < xErr k m a}) (F := {a | r^2 < sqErr k m a}) ?_).trans_lt hm
    intro a ha
    change r < vnorm m (x m k a - b m a) at ha
    have h := (sq_lt_sq₀ hr.le (vnorm0 _ _)).mpr ha
    rw [vnormSq] at h
    exact h
  let w (k m : ℕ) (a : LassoSample (n m) (p m)) := a.1.transpose.mulVec (z m k a)
  let wStar (m : ℕ) (a : LassoSample (n m) (p m)) : LassoVec (p m) := th • g m a
  let wErr (k m : ℕ) (a : LassoSample (n m) (p m)) := vnorm m (w k m a - wStar m a)
  have hStarNorm (m : ℕ) (a : LassoSample (n m) (p m)) : vnorm m (wStar m a) ≤ th := by
    change vnorm m (th • g m a) ≤ th
    rw [vnormSMul, abs_of_pos hth]
    have h := vnormInf m (g m a) 1 zero_le_one (fun j => (hKKT' m a j).1)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hth.le
  have hStarEq (m : ℕ) (a : LassoSample (n m) (p m)) :
      a.1.transpose.mulVec (lassoResponse a - a.1.mulVec (b m a)) = (1-cStar) • wStar m a := by
    ext j
    let y := a.1.transpose.mulVec (lassoResponse a - a.1.mulVec (b m a)) j
    change y = (1-cStar) * (th * (y/ell))
    have he : (1-cStar)*th = ell := by
      rw [mul_comm]; exact hcal.2.2.2.symm
    rw [← mul_assoc, he]
    field_simp [hEll.ne']
  have hCoeffNonneg (k m : ℕ) (a : LassoSample (n m) (p m)) : 0 ≤ coeff k m a :=
    mul_nonneg (by positivity) (hFrac01 _ m a).1
  have hZrec (k m : ℕ) (a : LassoSample (n m) (p m)) :
      z m (k+1) a = lassoResponse a - a.1.mulVec (x m (k+1) a) + coeff k m a • z m k a := by
    have hsum : (∑ j : Fin (p m), etaD (q m k a j) (theta k)) = ((ampSupp k m a).card : ℝ) := by
      change (∑ j : Fin (p m), if theta k < |q m k a j| then (1:ℝ) else 0) = _
      rw [Finset.sum_boole]
      have he : Finset.univ.filter (fun j : Fin (p m) => theta k < |q m k a j|) = ampSupp k m a := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hAmpSupp k m a j).symm
      rw [he]
    ext i
    rw [hZstep, hsum]
    change lassoResponse a i - (∑ j, a.1 i j * x m (k+1) a j) +
      ((p m : ℝ) / (n m : ℝ)) * z m k a i * (((ampSupp k m a).card : ℝ) / (p m : ℝ)) =
      lassoResponse a i - (∑ j, a.1 i j * x m (k+1) a j) +
      ((((n m : ℝ)/(p m : ℝ))⁻¹) * (((ampSupp k m a).card : ℝ) / (p m : ℝ))) * z m k a i
    rw [inv_div]; ring
  have hWrec (k m : ℕ) (a : LassoSample (n m) (p m)) :
      w (k+1) m a - wStar m a =
        (a.1.transpose.mulVec (a.1.mulVec (b m a - x m (k+1) a)) +
          (coeff k m a-cStar) • wStar m a) + coeff k m a • (w k m a-wStar m a) := by
    let X := a.1
    have hΔ : lassoResponse a - X.mulVec (x m (k+1) a) =
        (lassoResponse a - X.mulVec (b m a)) + X.mulVec (b m a-x m (k+1) a) := by
      rw [Matrix.mulVec_sub]
      abel
    change X.transpose.mulVec (z m (k+1) a) - wStar m a = _
    rw [hZrec, hΔ, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hStarEq]
    ext j
    change (1-cStar) * wStar m a j + X.transpose.mulVec (X.mulVec (b m a-x m (k+1) a)) j +
      coeff k m a * w k m a j - wStar m a j =
      X.transpose.mulVec (X.mulVec (b m a-x m (k+1) a)) j + (coeff k m a-cStar) * wStar m a j +
      coeff k m a * (w k m a j-wStar m a j)
    ring
  have vnormSwap (m : ℕ) (y z : LassoVec (p m)) : vnorm m (y-z) = vnorm m (z-y) := by
    simp only [vnorm, WithLp.toLp_sub, norm_sub_rev]
  have hWbound (k m : ℕ) (a : LassoSample (n m) (p m)) :
      wErr (k+1) m a ≤ op m a ^ 2 * xErr (k+1) m a +
        |coeff k m a-cStar| * th + coeff k m a * wErr k m a := by
    change vnorm m (w (k+1) m a - wStar m a) ≤ _
    rw [hWrec]
    refine (vnormAdd _ _ _).trans (add_le_add ?_ ?_)
    · refine (vnormAdd _ _ _).trans (add_le_add ?_ ?_)
      · exact (vnormGram m a _).trans_eq (by rw [vnormSwap])
      · rw [vnormSMul]; exact mul_le_mul_of_nonneg_left (hStarNorm m a) (abs_nonneg _)
    · rw [vnormSMul, abs_of_nonneg (hCoeffNonneg k m a)]
  have hWclip (k m : ℕ) (a : LassoSample (n m) (p m)) :
      w k m a = theta k • clip k m a + (x m (k+1) a - x m k a) := by
    ext j
    change (∑ i, a.1 i j * z m k a i) =
      theta k * ((q m k a j - x m (k+1) a j) / theta k) + (x m (k+1) a j - x m k a j)
    have ht : theta k ≠ 0 := (mul_pos hAlpha (hTauiPos k)).ne'
    rw [show theta k * ((q m k a j - x m (k+1) a j) / theta k) = q m k a j - x m (k+1) a j by field_simp]
    dsimp [q]
    ring
  have hClipNorm (k m : ℕ) (a : LassoSample (n m) (p m)) : vnorm m (clip k m a) ≤ 1 :=
    vnormInf _ _ _ zero_le_one (fun j => by rw [hClipAbs]; exact min_le_right _ _)
  have hXdiff (k m : ℕ) (a : LassoSample (n m) (p m)) :
      vnorm m (x m (k+1) a-x m k a) ≤ xErr (k+1) m a + xErr k m a := by
    rw [← sub_sub_sub_cancel_right (x m (k+1) a) (x m k a) (b m a)]
    exact vnormSub _ _ _
  have hWbase (k m : ℕ) (a : LassoSample (n m) (p m)) :
      wErr k m a ≤ theta k + xErr (k+1) m a + xErr k m a + th := by
    change vnorm m (w k m a-wStar m a) ≤ _
    rw [hWclip]
    have hθ : 0 < theta k := mul_pos hAlpha (hTauiPos k)
    have hc := mul_le_mul_of_nonneg_left (hClipNorm k m a) hθ.le
    rw [mul_one] at hc
    have h := (vnormSub m (theta k • clip k m a + (x m (k+1) a - x m k a)) (wStar m a)).trans
      (add_le_add (vnormAdd m (theta k • clip k m a) (x m (k+1) a - x m k a)) (hStarNorm m a))
    rw [vnormSMul, abs_of_pos hθ] at h
    linarith [hXdiff k m a]
  have hThetaLim : Tendsto theta atTop (𝓝 th) := tendsto_const_nhds.mul hTauiLim
  have smallShift {F : ℕ → ∀ m : ℕ, LassoSample (n m) (p m) → ℝ} (hf : smallIter F) (j : ℕ) :
      smallIter (fun k => F (k+j)) := fun r e hr he => shiftEvent (hf r e hr he) j
  have smallLe {F G : ℕ → ∀ m : ℕ, LassoSample (n m) (p m) → ℝ}
      (hf : smallIter F) (hle : ∀ k m a, G k m a ≤ F k m a) : smallIter G := by
    intro r e hr he
    filter_upwards [hf r e hr he] with k hk
    filter_upwards [hk] with m hm
    exact (eventBound (m := m) (fun a ha => lt_of_lt_of_le ha (hle k m a))).trans_lt hm
  have smallAdd {F G : ℕ → ∀ m : ℕ, LassoSample (n m) (p m) → ℝ}
      (hf : smallIter F) (hg : smallIter G) : smallIter (fun k m a => F k m a + G k m a) := by
    intro r e hr he
    have hr' : 0 < r/2 := by positivity
    have he' : 0 < e/2 := by positivity
    filter_upwards [hf (r/2) (e/2) hr' he', hg (r/2) (e/2) hr' he'] with k hk hk'
    filter_upwards [hk, hk'] with m hm hm'
    have hsub : {a | r < F k m a + G k m a} ⊆ {a | r/2 < F k m a} ∪ {a | r/2 < G k m a} := by
      intro a ha
      change r < F k m a + G k m a at ha
      change r/2 < F k m a ∨ r/2 < G k m a
      by_contra! nh
      linarith [nh.1, nh.2]
    linarith [eventUnion (m := m) hsub]
  have smallMul {F : ℕ → ∀ m : ℕ, LassoSample (n m) (p m) → ℝ}
      (hf : smallIter F) (c : ℝ) (hc : 0 < c) : smallIter (fun k m a => c*F k m a) := by
    intro r e hr he
    filter_upwards [hf (r/c) e (div_pos hr hc) he] with k hk
    filter_upwards [hk] with m hm
    refine (eventBound (m := m) (E := {a | r < c*F k m a}) (F := {a | r/c < F k m a}) ?_).trans_lt hm
    intro a ha
    exact (div_lt_iff₀ hc).mpr (by simpa only [mul_comm] using (show r < c*F k m a from ha))
  have smallSucc {F : ℕ → ∀ m : ℕ, LassoSample (n m) (p m) → ℝ}
      (hf : smallIter (fun k => F (k+1))) : smallIter F := by
    intro r e hr he
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hf r e hr he)
    refine eventually_atTop.mpr ⟨L+1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k => exact hL k (by omega)
  have hWErrSmall : smallIter wErr := by
    intro r e hr he
    let Q := (1+cStar)/2
    have hQ : 0 < Q := by dsimp [Q]; linarith
    have hQ1 : Q < 1 := by dsimp [Q]; linarith
    have hQgap : 0 < Q-cStar := by dsimp [Q]; linarith
    let L := 2 + (Real.sqrt delta)⁻¹
    have hL : 0 < L := by dsimp [L]; positivity
    let B := 2*th+3
    have hB : 0 < B := by dsimp [B]; positivity
    obtain ⟨J,hJ⟩ : ∃ J : ℕ, Q^J*B < r/2 := by
      have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hQ.le hQ1).mul
        (show Tendsto (fun _ : ℕ => B) atTop (𝓝 B) from tendsto_const_nhds)
      rw [zero_mul] at hlim
      exact ((tendsto_order.mp hlim).2 (r/2) (by positivity)).exists
    let d := r / (2*(J+1 : ℝ))
    have hd : 0 < d := by dsimp [d]; positivity
    have hde : 0 < e / (3*(J+1 : ℝ)+1) := by positivity
    let bad (k m : ℕ) : Set (LassoSample (n m) (p m)) :=
      {a | min 1 (d/(2*L^2)) < xErr k m a} ∪
        {a | min (Q-cStar) (d/(2*th)) < |coeff k m a-cStar|}
    have hbad (i : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        (law m).real (bad (k+i) m) < 2*(e / (3*(J+1 : ℝ)+1)) := by
      have h1 := smallShift hXErrSmall i (min 1 (d/(2*L^2))) _ (lt_min one_pos (by positivity)) hde
      have h2 := smallShift hCoeffSmall i (min (Q-cStar) (d/(2*th))) _ (lt_min hQgap (by positivity)) hde
      filter_upwards [h1,h2] with k hk hk'
      filter_upwards [hk,hk'] with m hm hm'
      have hb := measureReal_union_le (μ := law m)
        {a | min 1 (d/(2*L^2)) < xErr (k+i) m a}
        {a | min (Q-cStar) (d/(2*th)) < |coeff (k+i) m a-cStar|}
      change (law m).real (bad (k+i) m) ≤ _ at hb
      change (law m).real {a | min 1 (d/(2*L^2)) < xErr (k+i) m a} < _ at hm
      change (law m).real {a | min (Q-cStar) (d/(2*th)) < |coeff (k+i) m a-cStar|} < _ at hm'
      linarith only [hb, hm, hm']
    let Eop (m : ℕ) : Set (LassoSample (n m) (p m)) := {a | 1 < |op m a-(1+(Real.sqrt delta)⁻¹)|}
    have hOpEv : ∀ᶠ m : ℕ in atTop, (law m).real (Eop m) < e / (3*(J+1 : ℝ)+1) :=
      dimCv hOp one_pos hde
    let badBlock (k m : ℕ) : ℕ → Set (LassoSample (n m) (p m)) :=
      Nat.rec (bad k m) (fun i E => E ∪ bad (k+i+1) m)
    have hBlock : ∀ i : ℕ, ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        (law m).real (badBlock k m i) < 2*(i+1 : ℝ)*(e / (3*(J+1 : ℝ)+1)) := by
      intro i
      induction i with
      | zero => simpa [badBlock] using hbad 0
      | succ i hi =>
          filter_upwards [hi,hbad (i+1)] with k hk hk'
          filter_upwards [hk,hk'] with m hm hm'
          have hU := measureReal_union_le (μ := law m) (badBlock k m i) (bad (k+i+1) m)
          change (law m).real (badBlock k m (i+1)) ≤ _ at hU
          rw [Nat.cast_succ]
          have hh : (law m).real (badBlock k m i) + (law m).real (bad (k+i+1) m) <
              2*((i:ℝ)+1)*(e/(3*(J+1 : ℝ)+1)) + 2*(e/(3*(J+1 : ℝ)+1)) := by
            exact add_lt_add hm (by simpa only [Nat.add_assoc] using hm')
          refine (hU.trans_lt hh).trans_eq ?_
          ring
    have hInBlock (k m i j : ℕ) (a : LassoSample (n m) (p m)) (hj : j ≤ i) :
        a ∈ bad (k+j) m → a ∈ badBlock k m i := by
      induction i with
      | zero =>
          have hj0 : j = 0 := by omega
          subst j
          simpa only [Nat.add_zero] using (fun ha : a ∈ bad k m => ha)
      | succ i hi =>
          intro ha
          change a ∈ badBlock k m i ∨ a ∈ bad (k+i+1) m
          by_cases h : j ≤ i
          · exact Or.inl (hi h ha)
          · exact Or.inr (by rwa [show j = i+1 by omega, ← Nat.add_assoc] at ha)
    have hθ := (tendsto_order.mp hThetaLim).2 (th+1) (by linarith)
    have hx1 : ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        (law m).real {a | 1 < xErr (k+1) m a} < e / (3*(J+1 : ℝ)+1) :=
      smallShift hXErrSmall 1 1 _ one_pos hde
    have hEst : ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        (law m).real {a | r < wErr (k+J) m a} < e := by
      filter_upwards [hθ, hBlock J, hx1] with k hk hBprob hxprob
      filter_upwards [hBprob,hxprob,hOpEv] with m hbp hxpo hop
      have hsub : {a | r < wErr (k+J) m a} ⊆ (badBlock k m J ∪ {a | 1 < xErr (k+1) m a}) ∪ Eop m := by
        intro a ha
        apply Classical.byContradiction
        intro hn'
        change ¬ ((a ∈ badBlock k m J ∨ 1 < xErr (k+1) m a) ∨ a ∈ Eop m) at hn'
        have hgood (i : ℕ) (hi : i ≤ J) : a ∉ bad (k+i) m := fun he => hn' (Or.inl (Or.inl (hInBlock k m J i a hi he)))
        have hx (i : ℕ) (hi : i ≤ J) : xErr (k+i) m a ≤ min 1 (d/(2*L^2)) :=
          le_of_not_gt (fun hx => hgood i hi (Or.inl hx))
        have hc (i : ℕ) (hi : i ≤ J) : |coeff (k+i) m a-cStar| ≤ min (Q-cStar) (d/(2*th)) :=
          le_of_not_gt (fun hx => hgood i hi (Or.inr hx))
        have ho : op m a ≤ L := by
          have hh : |op m a-(1+(Real.sqrt delta)⁻¹)| ≤ 1 := le_of_not_gt (fun h => hn' (Or.inr h))
          dsimp [L]
          linarith [(abs_le.mp hh).2]
        have hbase : wErr k m a ≤ B := by
          have h1 := (hx 0 (Nat.zero_le J)).trans (min_le_left _ _)
          have h2 : xErr (k+1) m a ≤ 1 := le_of_not_gt (fun h => hn' (Or.inl (Or.inr h)))
          dsimp [B]
          simp only [Nat.add_zero] at h1
          linarith [hWbase k m a]
        have hstep (i : ℕ) (hi : i < J) : wErr (k+i+1) m a ≤ d + Q*wErr (k+i) m a := by
          have ho2 := (sq_le_sq₀ (show 0 ≤ op m a from norm_nonneg _) hL.le).mpr ho
          have hx' := (hx (i+1) (by omega)).trans (min_le_right _ _)
          rw [← Nat.add_assoc] at hx'
          have hf : op m a^2*xErr (k+i+1) m a ≤ d/2 := by
            calc
              _ ≤ L^2*xErr (k+i+1) m a := mul_le_mul_of_nonneg_right ho2 (vnorm0 _ _)
              _ ≤ L^2*(d/(2*L^2)) := mul_le_mul_of_nonneg_left hx' (sq_nonneg _)
              _ = _ := by field_simp [hL.ne'] <;> ring
          have hg : |coeff (k+i) m a-cStar| * th ≤ d/2 := by
            calc
              _ ≤ (d/(2*th))*th := mul_le_mul_of_nonneg_right ((hc i hi.le).trans (min_le_right _ _)) hth.le
              _ = _ := by field_simp [hth.ne']
          have hq : coeff (k+i) m a ≤ Q := by
            linarith [le_trans (le_abs_self (coeff (k+i) m a-cStar)) ((hc i hi.le).trans (min_le_left _ _))]
          have hh := mul_le_mul_of_nonneg_right hq (vnorm0 m (w (k+i) m a-wStar m a))
          change coeff (k+i) m a * wErr (k+i) m a ≤ _ at hh
          linarith [hWbound (k+i) m a]
        have hpow (i : ℕ) (hi : i ≤ J) : wErr (k+i) m a ≤ Q^i*B + i*d := by
          induction i with
          | zero => simpa using hbase
          | succ i ih =>
              have h₁ := hstep i (by omega)
              have h₂ := mul_le_mul_of_nonneg_left (ih (by omega)) hQ.le
              have h₃ := mul_le_mul_of_nonneg_right hQ1.le (show 0 ≤ (i:ℝ)*d by positivity)
              rw [Nat.cast_succ, pow_succ, ← Nat.add_assoc]
              nlinarith only [h₁,h₂,h₃]
        have hJd : (J : ℝ)*d ≤ r/2 := by
          dsimp [d]
          have hden : 0 < (2:ℝ)*(J+1) := by positivity
          rw [← mul_div_assoc, div_le_iff₀ hden]
          nlinarith only [hr]
        change r < wErr (k+J) m a at ha
        linarith [hpow J le_rfl]
      have hu := eventUnion (m := m) hsub
      have hu' := measureReal_union_le (μ := law m) (badBlock k m J) {a | 1 < xErr (k+1) m a}
      have hnum : (2*(J+1 : ℝ)+2) * (e / (3*(J+1 : ℝ)+1)) ≤ e := by
        have h₁ : 2*(J+1 : ℝ)+2 ≤ 3*(J+1 : ℝ)+1 := by linarith only [show 0 ≤ (J:ℝ) by positivity]
        calc
          _ ≤ (3*(J+1 : ℝ)+1) * (e / (3*(J+1 : ℝ)+1)) := mul_le_mul_of_nonneg_right h₁ hde.le
          _ = _ := by field_simp [show (3*(J+1 : ℝ)+1) ≠ 0 by positivity]
      linarith
    obtain ⟨M,hM⟩ := eventually_atTop.mp hEst
    refine eventually_atTop.mpr ⟨M+J, fun k hk => ?_⟩
    have heq : k-J+J = k := by omega
    simpa only [heq] using hM (k-J) (by omega)
  have hThetaSmall : smallIter (fun k _ _ => |th-theta k|) := by
    intro r e hr he
    have hl := ((show Tendsto (fun _ : ℕ => th) atTop (𝓝 th) from tendsto_const_nhds).sub hThetaLim).abs
    rw [sub_self, abs_zero] at hl
    filter_upwards [(tendsto_order.mp hl).2 r hr] with k hk
    refine Eventually.of_forall fun m => ?_
    have hE : {a : LassoSample (n m) (p m) | r < |th-theta k|} = ∅ := by
      ext a
      simp [not_lt_of_ge hk.le]
    simpa only [hE, measureReal_def, measure_empty, ENNReal.toReal_zero] using he
  let clipErr (k m : ℕ) (a : LassoSample (n m) (p m)) := vnorm m (clip k m a-g m a)
  have hClipSmall : smallIter clipErr := by
    apply smallLe (smallMul (smallAdd (smallAdd hWErrSmall (smallAdd hXErrSmall (smallShift hXErrSmall 1))) hThetaSmall)
      th⁻¹ (inv_pos.mpr hth))
    intro k m a
    have heq : th • (clip k m a-g m a) =
        ((w k m a-wStar m a) + (x m k a-x m (k+1) a)) + (th-theta k) • clip k m a := by
      rw [hWclip]
      ext j
      change th*(clip k m a j-g m a j) =
        (theta k * clip k m a j + (x m (k+1) a j-x m k a j)-th*g m a j) +
        (x m k a j-x m (k+1) a j) + (th-theta k)*clip k m a j
      ring
    have h := (vnormAdd m ((w k m a-wStar m a)+(x m k a-x m (k+1) a)) ((th-theta k) • clip k m a)).trans
      (add_le_add (vnormAdd m (w k m a-wStar m a) (x m k a-x m (k+1) a)) (le_refl _))
    rw [← heq, vnormSMul, abs_of_pos hth, vnormSMul, vnormSwap m (x m k a) (x m (k+1) a)] at h
    have hh := mul_le_mul_of_nonneg_left (hClipNorm k m a) (abs_nonneg (th-theta k))
    rw [mul_one] at hh
    have hb : th * clipErr k m a ≤ wErr k m a + (xErr k m a+xErr (k+1) m a) + |th-theta k| := by
      change th * vnorm m (clip k m a-g m a) ≤ _
      change th * vnorm m (clip k m a-g m a) ≤
        wErr k m a + vnorm m (x m (k+1) a-x m k a) + |th-theta k| * vnorm m (clip k m a) at h
      linarith only [h, hh, hXdiff k m a]
    rw [mul_comm th⁻¹, ← div_eq_mul_inv]
    exact (le_div_iff₀ hth).mpr (by rwa [mul_comm])
  have hNear : ∀ c : ℝ, 0 < c → c < 1 → cv (frac (nearActive c)) (tail tau ((1-c)*th)) := by
    intro c hc hc1 r hr
    apply tendsto_order.mpr
    refine ⟨fun y hy => Eventually.of_forall (fun m => hy.trans_le measureReal_nonneg), ?_⟩
    intro e he
    let d := min (c/2) (min ((1-c)/2) (r/(16*(K+1)*(alpha+1))))
    have hd : 0 < d := lt_min (by positivity) (lt_min (by linarith) (by positivity))
    have hd₁ : d ≤ c/2 := min_le_left _ _
    have hd₂ : d ≤ (1-c)/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hdm : 0 < c-d := by linarith
    have hdp : c+d < 1 := by linarith
    have hdb : 2*K*d*alpha ≤ r/4 := by
      have h := (le_div_iff₀ (show 0 < 16*(K+1)*(alpha+1) by positivity)).mp
        ((min_le_right (c/2) _).trans (min_le_right ((1-c)/2) (r/(16*(K+1)*(alpha+1)))))
      nlinarith [mul_nonneg hd.le hK, mul_nonneg hd.le hAlpha.le]
    let T (u : ℝ) := tail tau ((1-u)*th)
    let Ti (k : ℕ) (u : ℝ) := tail (taui k) ((1-u)*theta k)
    have hgap (f : ℝ) : 2*K*((1-f)*th-(1-(f+d))*th)/tau = 2*K*d*alpha := by
      dsimp [th]; field_simp [hTau.ne']; ring
    have hU : T (c+d) - T c ≤ r/4 :=
      (hTailDiff tau _ _ hTau (by nlinarith only [mul_nonneg hd.le hth.le])).trans (by rw [hgap]; exact hdb)
    have hL : T c - T (c-d) ≤ r/4 := by
      have hh := hTailDiff tau ((1-c)*th) ((1-(c-d))*th) hTau (by nlinarith only [mul_nonneg hd.le hth.le])
      have hf : (1-(c-d+d))*th = (1-c)*th := by ring
      have hg := hgap (c-d)
      rw [hf] at hg
      exact hh.trans (hg ▸ hdb)
    have hv : 0 < d*Real.sqrt (r/4) := mul_pos hd (Real.sqrt_pos.mpr (by positivity))
    have he' : 0 < e/3 := by positivity
    have htimeU := (tendsto_order.mp (hClipLim (c+d))).2 (T (c+d)+r/4) (by linarith)
    have htimeL := (tendsto_order.mp (hClipLim (c-d))).1 (T (c-d)-r/4) (by linarith)
    obtain ⟨k,hkU,hkL,hkE⟩ := (htimeU.and (htimeL.and (hClipSmall _ _ hv he'))).exists
    have hC₁ := dimCv (hClipCv k (c-d) hdm (by linarith)) (show 0 < r/4 by positivity) he'
    have hC₂ := dimCv (hClipCv k (c+d) (by linarith) hdp) (show 0 < r/4 by positivity) he'
    filter_upwards [hC₁,hC₂,hkE] with m hm₁ hm₂ hm₃
    let E₁ : Set (LassoSample (n m) (p m)) := {a | r/4 < |frac (clipCount k (c-d)) m a - Ti k (c-d)|}
    let E₂ : Set (LassoSample (n m) (p m)) := {a | r/4 < |frac (clipCount k (c+d)) m a - Ti k (c+d)|}
    let E₃ : Set (LassoSample (n m) (p m)) := {a | d*Real.sqrt (r/4) < clipErr k m a}
    have hP₁ : (law m).real E₁ < e/3 := hm₁
    have hP₂ : (law m).real E₂ < e/3 := hm₂
    have hP₃ : (law m).real E₃ < e/3 := hm₃
    have hsub : {a | r < |frac (nearActive c) m a - T c|} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
      intro a ha
      apply Classical.byContradiction
      intro hn'
      change ¬ (_ ∨ _ ∨ _) at hn'
      have h₁ : |frac (clipCount k (c-d)) m a - Ti k (c-d)| ≤ r/4 := le_of_not_gt (fun h => hn' (Or.inl h))
      have h₂ : |frac (clipCount k (c+d)) m a - Ti k (c+d)| ≤ r/4 := le_of_not_gt (fun h => hn' (Or.inr (Or.inl h)))
      have h₃ : clipErr k m a ≤ d*Real.sqrt (r/4) := le_of_not_gt (fun h => hn' (Or.inr (Or.inr h)))
      have hsq : clipErr k m a ^ 2 / d^2 ≤ r/4 := by
        apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
        have hh := (sq_le_sq₀ (vnorm0 m (clip k m a-g m a)) hv.le).mpr h₃
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ r/4), mul_comm] at hh
        exact hh
      have hcLo : frac (clipCount k (c-d)) m a ≤ frac (nearActive c) m a + clipErr k m a^2/d^2 := by
        dsimp only [clipErr]
        rw [vnormSq]
        apply countCompare _ _ _ _ hd
        intro j hj
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
        have hl : 1-(c-d) ≤ |clip k m a j| := (Finset.mem_filter.mp h₁).2
        have hh : |g m a j| < 1-c := lt_of_not_ge (fun h => h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        have hA := (le_abs_self (|clip k m a j|-|g m a j|)).trans (abs_abs_sub_abs_le_abs_sub _ _)
        change d ≤ |clip k m a j-g m a j|
        linarith only [hl,hh,hA]
      have hcHi : frac (nearActive c) m a ≤ frac (clipCount k (c+d)) m a + clipErr k m a^2/d^2 := by
        dsimp only [clipErr]
        rw [vnormSq]
        apply countCompare _ _ _ _ hd
        intro j hj
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
        have hl : 1-c ≤ |g m a j| := (Finset.mem_filter.mp h₁).2
        have hh : |clip k m a j| < 1-(c+d) := lt_of_not_ge (fun h => h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        have hA : |g m a j|-|clip k m a j| ≤ |clip k m a j-g m a j| := by
          rw [abs_sub_comm]
          exact (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _)
        change d ≤ |clip k m a j-g m a j|
        linarith only [hl,hh,hA]
      change Ti k (c+d) < T (c+d)+r/4 at hkU
      change T (c-d)-r/4 < Ti k (c-d) at hkL
      change r < |frac (nearActive c) m a - T c| at ha
      have hfin : |frac (nearActive c) m a - T c| ≤ r := by
        apply abs_le.mpr
        constructor <;> linarith only [hU,hL,hkU,hkL,hsq,hcLo,hcHi,(abs_le.mp h₁).1,(abs_le.mp h₂).2]
      exact (not_lt_of_ge hfin) ha
    have hh := eventUnion (m := m) hsub
    have hh' := measureReal_union_le (μ := law m) E₂ E₃
    linarith only [hh,hh',hP₁,hP₂,hP₃]
  refine ⟨alpha, tau, hcal, hAlphaRisk.2.1, hCalUnique, hfalse', htrue', ?_, ?_⟩
  · intro a ha ha1
    refine ⟨?_, hInactiveBound a ha⟩
    let C : Set (ℝ × ℝ) := {bw | (1-a)*th ≤ |u tau bw|}
    let D : Set (ℝ × ℝ) := {bw | th ≤ |u tau bw|}
    have hDC : D ⊆ C := by
      intro bw hbw
      change th ≤ |u tau bw| at hbw
      change (1-a)*th ≤ |u tau bw|
      nlinarith only [hbw, mul_nonneg ha.le hth.le]
    have hDm : MeasurableSet D := measurableSet_le measurable_const (hu tau).abs
    have hE : C \ D = {bw | (1-a)*th ≤ |u tau bw| ∧ |u tau bw| < th} := by
      ext bw
      change ((1-a)*th ≤ |u tau bw| ∧ ¬ (th ≤ |u tau bw|)) ↔
        ((1-a)*th ≤ |u tau bw| ∧ |u tau bw| < th)
      simp only [not_le]
    change cv (frac (fun m sample => nearActive a m sample \ support m sample)) (joint.real {bw | (1-a)*th ≤ |u tau bw| ∧ |u tau bw| < th})
    rw [← hE, measureReal_diff hDC hDm (measure_ne_top joint C)]
    change cv _ (tail tau ((1-a)*th)-tail tau th)
    rw [hTailTh]
    refine cvCongr _ _ _ ?_ (cvSub _ _ _ _ (hNear a ha ha1) hSupport)
    intro m sample
    change ((nearActive a m sample).card : ℝ)/(p m : ℝ) - ((support m sample).card : ℝ)/(p m : ℝ) =
      (((nearActive a m sample \ support m sample).card : ℕ) : ℝ)/(p m : ℝ)
    rw [Finset.cast_card_sdiff (hSuppSub a ha m sample), sub_div]
  · intro v hv
    exact ⟨hSmall v hv, hSmallBound v hv⟩
  /- @proof-region region.target-node.session.271992cc8b4609d0 end -/

end

end Statlib.Imported

