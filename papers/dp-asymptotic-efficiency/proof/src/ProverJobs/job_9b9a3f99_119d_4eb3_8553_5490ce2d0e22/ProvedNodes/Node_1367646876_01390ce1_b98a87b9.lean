import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem first_order_dqm_01390ce1 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef),
    let P0 : Measure X := (P theta0 : Measure X)
    let q : Vec p → ℝ := qZero P0 score
    (∀ theta : Vec p, theta ∈ Theta → Integrable (density theta) mu) ∧
    (∀ t : Vec p, Integrable (fun x : X => scoreEval score t x * density theta0 x) mu) ∧
    Asymptotics.IsLittleO (nhdsWithin (0 : Vec p) {t : Vec p | theta0 + t ∈ Theta})
      (fun t : Vec p => ∫ x, |density (theta0 + t) x - density theta0 x -
        scoreEval score t x * density theta0 x| ∂mu)
      (fun t : Vec p => t) ∧
    (∀ t : Vec p, Integrable (scoreEval score t) P0 ∧
      (∫ x, scoreEval score t x ∂P0) = 0) ∧
    (∀ t : Vec p, (∀ᵐ x ∂P0, scoreEval score t x = 0) → t = 0) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : Vec p,
      c * ‖t‖ ≤ q t ∧ q t ≤ C * ‖t‖) ∧
    (∀ R : ℝ, 0 ≤ R → IsCompact {t : Vec p | q t ≤ R}) := by
  /- @proof-region region.target-node.session.d04ec882c22fafc6 begin -/
  classical
  intro X _ _ p Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher
  dsimp only
  let P0 : Measure X := (P theta0 : Measure X)
  let q := qZero P0 score
  haveI : IsProbabilityMeasure P0 := inferInstanceAs (IsProbabilityMeasure (P theta0 : Measure X))
  have hdw (theta : Vec p) (ht : theta ∈ Theta) (g : X → ℝ) :
      Integrable g (P theta : Measure X) ↔ Integrable (fun x => g x * density theta x) mu := by
    obtain ⟨hm, hn, he⟩ := hdensity theta ht
    rw [he, integrable_withDensity_iff hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integrable_congr
    filter_upwards [hn] with x hx
    simp [ENNReal.toReal_ofReal hx]
  have hdi (theta : Vec p) (ht : theta ∈ Theta) (g : X → ℝ) :
      (∫ x, g x ∂(P theta : Measure X)) = ∫ x, g x * density theta x ∂mu := by
    obtain ⟨hm, hn, he⟩ := hdensity theta ht
    rw [he, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    simp [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  have hpint (theta : Vec p) (ht : theta ∈ Theta) : Integrable (density theta) mu := by
    simpa using (hdw theta ht (fun _ => 1)).mp (integrable_const 1)
  have hmass (theta : Vec p) (ht : theta ∈ Theta) : (∫ x, density theta x ∂mu) = 1 := by
    simpa using (hdi theta ht (fun _ => 1)).symm
  have hev_meas (t : Vec p) : Measurable (scoreEval score t) := by
    unfold scoreEval
    fun_prop
  have hev_bound (t : Vec p) (x : X) :
      ‖scoreEval score t x‖ ≤ ((p : ℝ) * ‖t‖) * ‖score x‖ := by
    unfold scoreEval
    calc
      ‖∑ j : Fin p, t j * score x j‖ ≤ ∑ j : Fin p, ‖t j * score x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin p, ‖t‖ * ‖score x‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul (PiLp.norm_apply_le t j) (PiLp.norm_apply_le (score x) j)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [mul_assoc]
  have hevLp (t : Vec p) : MemLp (scoreEval score t) 2 P0 := by
    have hb := hscoreL2.norm.const_mul ((p : ℝ) * ‖t‖)
    apply hb.of_le (hev_meas t).aestronglyMeasurable
    exact ae_of_all _ fun x => (hev_bound t x).trans (Real.le_norm_self _)
  have hevInt (t : Vec p) : Integrable (scoreEval score t) P0 :=
    (hevLp t).integrable (by norm_num)
  have hderInt (t : Vec p) : Integrable (fun x => scoreEval score t x * density theta0 x) mu :=
    (hdw theta0 hzero _).mp (hevInt t)
  let a (theta : Vec p) (x : X) := Real.sqrt (density theta x)
  let b (t : Vec p) (x : X) := (1 / 2 : ℝ) * scoreEval score t x * a theta0 x
  let d (t : Vec p) := a (theta0 + t) - a theta0
  let e (t : Vec p) := d t - b t
  let N (g : X → ℝ) := (eLpNorm g 2 mu).toReal
  have ha_sq (theta : Vec p) (ht : theta ∈ Theta) :
      (fun x => a theta x ^ 2) =ᶠ[ae mu] density theta := by
    filter_upwards [(hdensity theta ht).2.1] with x hx
    exact Real.sq_sqrt hx
  have haLp (theta : Vec p) (ht : theta ∈ Theta) : MemLp (a theta) 2 mu :=
    (memLp_two_iff_integrable_sq ((hdensity theta ht).1.sqrt.aestronglyMeasurable)).mpr
      ((hpint theta ht).congr (ha_sq theta ht).symm)
  have hN (g : X → ℝ) (hg : MemLp g 2 mu) : N g = Real.sqrt (∫ x, g x ^ 2 ∂mu) := by
    have hi : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ) ∂mu :=
      integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    unfold N
    rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    norm_num at hi ⊢
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), Real.sqrt_eq_rpow]
  have haN : N (a theta0) = 1 := by
    rw [hN _ (haLp theta0 hzero), integral_congr_ae (ha_sq theta0 hzero), hmass theta0 hzero]
    simp
  have hbLp (t : Vec p) : MemLp (b t) 2 mu := by
    have hi := (hdw theta0 hzero (fun x => ((1 / 2 : ℝ) * scoreEval score t x) ^ 2)).mp
      ((memLp_two_iff_integrable_sq ((hevLp t).const_mul (1 / 2)).1).1
        ((hevLp t).const_mul (1 / 2)))
    apply (memLp_two_iff_integrable_sq (((hev_meas t).const_mul (1 / 2)).mul
      (hdensity theta0 hzero).1.sqrt).aestronglyMeasurable).mpr
    apply hi.congr
    filter_upwards [ha_sq theta0 hzero] with x hx
    change _ = (_ * a theta0 x) ^ 2
    rw [← hx]
    ring
  have hdLp (t : Vec p) (ht : theta0 + t ∈ Theta) : MemLp (d t) 2 mu :=
    (haLp _ ht).sub (haLp _ hzero)
  have heLp (t : Vec p) (ht : theta0 + t ∈ Theta) : MemLp (e t) 2 mu :=
    (hdLp t ht).sub (hbLp t)
  let L := nhdsWithin (0 : Vec p) {t : Vec p | theta0 + t ∈ Theta}
  let r (t : Vec p) (x : X) := density (theta0 + t) x - density theta0 x -
    scoreEval score t x * density theta0 x
  have hrInt (t : Vec p) (ht : theta0 + t ∈ Theta) : Integrable (r t) mu :=
    ((hpint _ ht).sub (hpint _ hzero)).sub (hderInt t)
  have hsqInt {nu : Measure X} (g : X → ℝ) (hg : MemLp g 2 nu) :
      Integrable (fun x => g x ^ 2) nu := (memLp_two_iff_integrable_sq hg.1).mp hg
  have hb_bound (t : Vec p) :
      N (b t) ≤ ((p : ℝ) * Real.sqrt (∫ x, ‖score x‖ ^ 2 ∂P0)) * ‖t‖ := by
    have hi : Integrable (fun x => ‖score x‖ ^ 2) P0 := hsqInt _ hscoreL2.norm
    have h0 : 0 ≤ ∫ x, ‖score x‖ ^ 2 ∂P0 := integral_nonneg fun x => sq_nonneg _
    have hnon : 0 ≤ (p : ℝ) * ‖t‖ := by positivity
    have hbI : (∫ x, b t x ^ 2 ∂mu) = ∫ x, ((1 / 2 : ℝ) * scoreEval score t x) ^ 2 ∂P0 := by
      rw [hdi theta0 hzero]
      apply integral_congr_ae
      filter_upwards [ha_sq theta0 hzero] with x hx
      change (_ * a theta0 x) ^ 2 = _
      rw [← hx]
      ring
    rw [hN _ (hbLp t), hbI]
    calc
      _ ≤ Real.sqrt (∫ x, (((p : ℝ) * ‖t‖) ^ 2) * ‖score x‖ ^ 2 ∂P0) := by
        apply Real.sqrt_le_sqrt
        apply integral_mono_ae (hsqInt _ ((hevLp t).const_mul (1 / 2))) (hi.const_mul _)
        exact ae_of_all _ fun x => by
          have hh := hev_bound t x
          rw [Real.norm_eq_abs] at hh
          change ((1 / 2 : ℝ) * scoreEval score t x) ^ 2 ≤ ((p : ℝ) * ‖t‖) ^ 2 * ‖score x‖ ^ 2
          rw [← mul_pow]
          have hsq : (scoreEval score t x) ^ 2 ≤ (((p : ℝ) * ‖t‖) * ‖score x‖) ^ 2 := by
            rw [← sq_abs (scoreEval score t x)]
            nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (abs_nonneg (scoreEval score t x))
              (mul_nonneg hnon (norm_nonneg (score x))))]
          nlinarith [sq_nonneg (scoreEval score t x)]
      _ = _ := by rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnon]; ring
  have hd_bound (t : Vec p) (ht : theta0 + t ∈ Theta) : N (d t) ≤ N (e t) + N (b t) := by
    have heq : d t = e t + b t := by simp [e]
    conv_lhs => rw [heq]
    have h1 := (heLp t ht).eLpNorm_ne_top
    have h2 := (hbLp t).eLpNorm_ne_top
    exact (ENNReal.toReal_mono (by simp [h1, h2])
      (eLpNorm_add_le (heLp t ht).1 (hbLp t).1 (by norm_num : (1 : ℝ≥0∞) ≤ 2))).trans_eq
      (ENNReal.toReal_add h1 h2)
  have hr_bound (t : Vec p) (ht : theta0 + t ∈ Theta) :
      (∫ x, |r t x| ∂mu) ≤ 2 * N (e t) + N (d t) ^ 2 := by
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using haLp theta0 hzero : MemLp (a theta0) (ENNReal.ofReal 2) mu)
      (by simpa using heLp t ht : MemLp (e t) (ENNReal.ofReal 2) mu)
    have hh' : (∫ x, ‖a theta0 x‖ * ‖e t x‖ ∂mu) ≤ N (e t) := by
      have hcs : (∫ x, ‖a theta0 x‖ * ‖e t x‖ ∂mu) ≤ N (a theta0) * N (e t) := by
        rw [hN _ (haLp theta0 hzero), hN _ (heLp t ht)]
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] using hh
      simpa only [haN, one_mul] using hcs
    have hp : Integrable (fun x => ‖a theta0 x‖ * ‖e t x‖) mu :=
      (haLp theta0 hzero).norm.integrable_mul (heLp t ht).norm
    have hsplit : (∫ x, |r t x| ∂mu) ≤
        ∫ x, 2 * (‖a theta0 x‖ * ‖e t x‖) + d t x ^ 2 ∂mu := by
      apply integral_mono_ae (hrInt t ht).abs ((hp.const_mul 2).add (hsqInt _ (hdLp t ht)))
      filter_upwards [ha_sq _ ht, ha_sq theta0 hzero] with x hx hy
      have hidentity : r t x = 2 * a theta0 x * e t x + d t x ^ 2 := by
        dsimp [r, e, d, b, Pi.sub_apply]
        rw [← hx, ← hy]
        ring
      rw [hidentity]
      calc
        _ ≤ |2 * a theta0 x * e t x| + |d t x ^ 2| := abs_add_le _ _
        _ = _ := by simp [abs_mul, abs_of_nonneg (sq_nonneg (d t x)), Real.norm_eq_abs, mul_assoc]
    rw [integral_add (hp.const_mul 2) (hsqInt _ (hdLp t ht)), integral_const_mul] at hsplit
    have hs : N (d t) ^ 2 = ∫ x, d t x ^ 2 ∂mu := by
      rw [hN _ (hdLp t ht), Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    rw [hs]
    linarith
  have ht_event : ∀ᶠ t in L, theta0 + t ∈ Theta := self_mem_nhdsWithin
  have hsmall : ∀ ε > (0 : ℝ), ∀ᶠ t in L, ‖t‖ < ε := by
    intro ε hε
    have hh : ∀ᶠ t in nhds (0 : Vec p), t ∈ Metric.ball (0 : Vec p) ε :=
      Metric.ball_mem_nhds _ hε
    exact mem_nhdsWithin_of_mem_nhds (hh.mono fun t ht => by
      simpa only [Metric.mem_ball, dist_zero_right] using ht)
  let K := 1 + (p : ℝ) * Real.sqrt (∫ x, ‖score x‖ ^ 2 ∂P0)
  have hK : 0 < K := by dsimp [K]; positivity
  have hKbound : ∀ᶠ t in L, N (d t) ≤ K * ‖t‖ := by
    have hh := Asymptotics.isLittleO_iff.mp hdqm zero_lt_one
    filter_upwards [ht_event, hh] with t ht he
    change ‖N (e t)‖ ≤ 1 * ‖t‖ at he
    have he' := (Real.le_norm_self (N (e t))).trans he
    have hd := hd_bound t ht
    have hb := hb_bound t
    dsimp [K]
    nlinarith only [he', hd, hb]
  have hfirst : Asymptotics.IsLittleO L (fun t => ∫ x, |r t x| ∂mu) (fun t => t) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro c hc
    have hε : 0 < c / (2 * K ^ 2) := by positivity
    filter_upwards [ht_event, hKbound, hsmall _ hε,
      Asymptotics.isLittleO_iff.mp hdqm (show 0 < c / 4 by positivity)] with t ht hdk htε he
    change ‖N (e t)‖ ≤ (c / 4) * ‖t‖ at he
    have he' := (Real.le_norm_self (N (e t))).trans he
    have hdnon : 0 ≤ N (d t) := ENNReal.toReal_nonneg
    have hdsq : N (d t) ^ 2 ≤ (K * ‖t‖) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hdk) (add_nonneg (hdnon.trans hdk) hdnon)]
    have htε' := (lt_div_iff₀ (show 0 < 2 * K ^ 2 by positivity)).mp htε
    have hquad : (K * ‖t‖) ^ 2 ≤ (c / 2) * ‖t‖ := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr htε'.le) (norm_nonneg t)]
    rw [Real.norm_of_nonneg (integral_nonneg fun x => abs_nonneg (r t x))]
    linarith only [hr_bound t ht, he', hdsq, hquad]
  have hshift : L = nhds (0 : Vec p) := by
    apply nhdsWithin_eq_nhds.mpr
    have hop : IsOpen ((fun t : Vec p => theta0 + t) ⁻¹' Theta) :=
      hopen.preimage (by fun_prop)
    exact hop.mem_nhds (by simpa using hzero)
  have hev_smul (s : ℝ) (t : Vec p) (x : X) : scoreEval score (s • t) x = s * scoreEval score t x := by
    unfold scoreEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (s * t j) * score x j = _
    ring
  have hcenter (t : Vec p) : (∫ x, scoreEval score t x ∂P0) = 0 := by
    let m := ∫ x, scoreEval score t x ∂P0
    by_contra hne
    have habs : 0 < |m| := abs_pos.mpr hne
    let c := |m| / (2 * (‖t‖ + 1))
    have hc : 0 < c := by dsimp [c]; positivity
    have hloc : ∀ᶠ u in nhds (0 : Vec p), theta0 + u ∈ Theta ∧  
        ‖∫ x, |r u x| ∂mu‖ ≤ c * ‖u‖ := by
      rw [← hshift]
      exact ht_event.and (Asymptotics.isLittleO_iff.mp hfirst hc)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hloc
    let s := δ / (‖t‖ + 1)
    have hs : 0 < s := by dsimp [s]; positivity
    have hs_mul : s * (‖t‖ + 1) = δ := div_mul_cancel₀ _ (by positivity)
    have hdist : dist (s • t) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
      linarith only [hs, hs_mul]
    obtain ⟨ht, hbound⟩ := hball hdist
    have hi : (∫ x, r (s • t) x ∂mu) = -(s * m) := by
      have hdiff : Integrable (fun x => density (theta0 + s • t) x - density theta0 x) mu :=
        (hpint _ ht).sub (hpint _ hzero)
      dsimp [r]
      rw [integral_sub hdiff (hderInt (s • t)),
        integral_sub (hpint _ ht) (hpint _ hzero), hmass _ ht, hmass _ hzero,
        ← hdi theta0 hzero]
      simp only [sub_self, zero_sub, hev_smul, integral_const_mul, m, P0]
    have hh := norm_integral_le_integral_norm (μ := mu) (r (s • t))
    rw [hi, norm_neg, norm_mul, Real.norm_of_nonneg hs.le] at hh
    simp only [Real.norm_eq_abs, norm_smul, abs_of_pos hs] at hh hbound
    have hineq : s * |m| ≤ c * (s * ‖t‖) := hh.trans ((Real.le_norm_self _).trans hbound)
    have hcancel : |m| ≤ c * ‖t‖ := by
      apply le_of_mul_le_mul_left _ hs
      simpa only [mul_left_comm] using hineq
    have hc_mul : c * (2 * (‖t‖ + 1)) = |m| := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hcancel, hc_mul, hc, mul_nonneg hc.le (norm_nonneg t)]
  have hinj (t : Vec p) (hz : ∀ᵐ x ∂P0, scoreEval score t x = 0) : t = 0 := by
    by_contra ht
    have htz : (fun j : Fin p => t j) ≠ 0 := by
      intro heq
      apply ht
      apply PiLp.ext
      intro j
      simpa only [PiLp.zero_apply] using congrFun heq j
    have hpos := hFisher.dotProduct_mulVec_pos htz
    have hcoord (i : Fin p) : MemLp (fun x => score x i) 2 P0 := by
      apply hscoreL2.of_le _ (ae_of_all _ fun x => PiLp.norm_apply_le (score x) i)
      exact ((PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) i).measurable.comp hscore).aestronglyMeasurable
    have hmul (i j : Fin p) : Integrable (fun x => score x i * score x j) P0 :=
      (hcoord i).integrable_mul (hcoord j)
    have hi (i : Fin p) : (∫ x, score x i * scoreEval score t x ∂P0) =
        ∑ j : Fin p, (∫ x, score x i * score x j ∂P0) * t j := by
      simp only [scoreEval, Finset.mul_sum]
      have hh (j : Fin p) : Integrable (fun x => score x i * (t j * score x j)) P0 := by
        convert (hmul i j).const_mul (t j) using 1
        funext x
        ring
      rw [integral_finset_sum _ (fun j _ => hh j)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_comm _ (t j), ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by ring
    have hzeroInt (i : Fin p) : (∫ x, score x i * scoreEval score t x ∂P0) = 0 := by
      calc
        _ = ∫ _x : X, (0 : ℝ) ∂P0 := by
          apply integral_congr_ae
          filter_upwards [hz] with x hx
          simp [hx]
        _ = 0 := by simp
    have hmz : (fisher P0 score).mulVec (fun j : Fin p => t j) = 0 := by
      funext i
      change (∑ j : Fin p, (∫ x, score x i * score x j ∂P0) * t j) = 0
      rw [← hi i, hzeroInt i]
    change 0 < star (fun j : Fin p => t j) ⬝ᵥ (fisher P0 score).mulVec (fun j : Fin p => t j) at hpos
    simp [hmz, dotProduct] at hpos
  have hq_pos (t : Vec p) (ht : t ≠ 0) : 0 < q t := by
    have hge : 0 ≤ ∫ x, |scoreEval score t x| ∂P0 := integral_nonneg fun x => abs_nonneg _
    have hne : (∫ x, |scoreEval score t x| ∂P0) ≠ 0 := by
      intro he
      apply ht
      apply hinj t
      have hh := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x => abs_nonneg (scoreEval score t x)) (hevInt t).abs).mp he
      filter_upwards [hh] with x hx
      simpa using hx
    exact mul_pos (by norm_num) (lt_of_le_of_ne hge (Ne.symm hne))
  let C := 1 + (p : ℝ) * (∫ x, ‖score x‖ ∂P0)
  have hC : 0 < C := by
    have h0 : 0 ≤ ∫ x, ‖score x‖ ∂P0 := integral_nonneg fun x => norm_nonneg _
    dsimp [C]
    positivity
  have hIbound (t : Vec p) : (∫ x, |scoreEval score t x| ∂P0) ≤ C * ‖t‖ := by
    have hsI := (hscoreL2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
    have hh := integral_mono_ae (hevInt t).abs (hsI.const_mul ((p : ℝ) * ‖t‖))
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hev_bound t x)
    rw [integral_const_mul] at hh
    dsimp [C]
    nlinarith only [hh, norm_nonneg t]
  have hq_up (t : Vec p) : q t ≤ C * ‖t‖ := by
    have hh : 0 ≤ ∫ x, |scoreEval score t x| ∂P0 := integral_nonneg fun x => abs_nonneg _
    change (1 / 2 : ℝ) * (∫ x, |scoreEval score t x| ∂P0) ≤ _
    linarith only [hh, hIbound t]
  have hev_sub (u v : Vec p) (x : X) :
      scoreEval score (u - v) x = scoreEval score u x - scoreEval score v x := by
    unfold scoreEval
    simp only [PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hq_cont : Continuous q := by
    let C' : NNReal := ⟨C, hC.le⟩
    apply (show LipschitzWith C' q from LipschitzWith.of_dist_le_mul ?_).continuous
    intro u v
    rw [Real.dist_eq, dist_eq_norm]
    change |q u - q v| ≤ C * ‖u - v‖
    let f := fun x => |scoreEval score u x| - |scoreEval score v x|
    have hf : Integrable f P0 := (hevInt u).abs.sub (hevInt v).abs
    have hdiff : q u - q v = (1 / 2 : ℝ) * ∫ x, f x ∂P0 := by
      dsimp [q, qZero, f]
      rw [integral_sub (hevInt u).abs (hevInt v).abs]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hmono := integral_mono_ae hf.abs (hevInt (u - v)).abs (ae_of_all _ fun x => by
      change |(|scoreEval score u x| - |scoreEval score v x|)| ≤ |scoreEval score (u - v) x|
      rw [hev_sub]
      exact abs_abs_sub_abs_le_abs_sub _ _)
    have hfbound : |∫ x, f x ∂P0| ≤ ∫ x, |f x| ∂P0 := abs_integral_le_integral_abs
    have hb := hfbound.trans (hmono.trans (hIbound (u - v)))
    linarith only [hb, abs_nonneg (∫ x, f x ∂P0)]
  have hq_smul (s : ℝ) (t : Vec p) : q (s • t) = |s| * q t := by
    dsimp [q, qZero]
    simp only [hev_smul, abs_mul, integral_const_mul]
    ring
  have hq_zero : q 0 = 0 := by
    simpa using hq_smul 0 (0 : Vec p)
  have hlo : ∃ c : ℝ, 0 < c ∧ ∀ t : Vec p, c * ‖t‖ ≤ q t := by
    let S := Metric.sphere (0 : Vec p) 1
    have hunit (t : Vec p) (ht : t ≠ 0) : ‖t‖⁻¹ • t ∈ S := by
      have hnt : 0 < ‖t‖ := norm_pos_iff.mpr ht
      change ‖t‖⁻¹ • t ∈ Metric.sphere (0 : Vec p) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ hnt.ne'
    by_cases hS : S.Nonempty
    · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec p) 1).exists_isMinOn hS hq_cont.continuousOn
      have huN : ‖u‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hu
      have hu0 : u ≠ 0 := by intro he; simp [he] at huN
      refine ⟨q u, hq_pos u hu0, ?_⟩
      intro t
      by_cases ht : t = 0
      · simp [ht, hq_zero]
      have hnt : 0 < ‖t‖ := norm_pos_iff.mpr ht
      have hh : q u ≤ q (‖t‖⁻¹ • t) := hmin (hunit t ht)
      rw [hq_smul, abs_of_nonneg (by positivity), ← div_eq_inv_mul] at hh
      exact (le_div_iff₀ hnt).mp hh
    · refine ⟨1, zero_lt_one, ?_⟩
      intro t
      have ht : t = 0 := by
        by_contra hn
        exact hS ⟨_, hunit t hn⟩
      simp [ht, hq_zero]
  obtain ⟨c, hc, hlow⟩ := hlo
  have hcompact (R : ℝ) (_ : 0 ≤ R) : IsCompact {t : Vec p | q t ≤ R} := by
    apply (ProperSpace.isCompact_closedBall (0 : Vec p) (R / c)).of_isClosed_subset
      (isClosed_le hq_cont continuous_const)
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc]
    exact (mul_comm c ‖t‖ ▸ hlow t).trans ht
  exact ⟨hpint, hderInt, hfirst, fun t => ⟨hevInt t, hcenter t⟩, hinj,
    ⟨c, C, hc, hC, fun t => ⟨hlow t, hq_up t⟩⟩, hcompact⟩
  /- @proof-region region.target-node.session.d04ec882c22fafc6 end -/

end Statlib.Imported

